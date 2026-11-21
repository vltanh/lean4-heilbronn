module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(684173/1000000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((327059/1000000),(378263/500000)), ((24103/200000),(556079/1000000)), ((9/40),(94299/125000)), ((186657/500000),(35443/40000)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(17117/40000)⟩, ⟨areaIndex (1,4,9),false,(41920164703/50000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(30582513541/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(12039905583/20000000000)⟩, ⟨areaIndex (0,2,9),false,(1378043347/2000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(880612158179/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(19417486459/50000000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (41920164703/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (30582513541/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12039905583/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (1378043347/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (880612158179/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (19417486459/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (8079835297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 4 0 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 1 3 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 7 2 3 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 3 8 0 1 2 4

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 9 0 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,3,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,5,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,4,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,2,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,4,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (0,2,9) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 7 2 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (1,3,4) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 43, 22],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 35, 23],⟨areaIndex (1,4,7),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 29, 23],⟨areaIndex (1,2,8),false,(294941/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 25, 23],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 22, 38, 25, 1],⟨areaIndex (2,4,7),true,(124077/1000000)⟩⟩, .regular ⟨.polynomial 5,[31, 25, 30, 0, 5],⟨areaIndex (2,3,7),true,(110169/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 19, 47, 30, 7],⟨areaIndex (0,3,9),true,(147131/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 28, 51, 34, 12],⟨areaIndex (0,4,8),true,(51277/500000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 19, 0, 3, 7],⟨areaIndex (2,4,8),true,(55541/500000)⟩⟩, .regular ⟨.polynomial 9,[38, 0, 36, 32, 14],⟨areaIndex (4,5,8),true,(4337/31250)⟩⟩,
   .regular ⟨.polynomial 10,[45, 21, 37, 5, 8],⟨areaIndex (2,4,8),true,(8061/62500)⟩⟩, .regular ⟨.polynomial 11,[31, 41, 29, 43, 30, 42, 17],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (2,4,8),true,(8061/62500)⟩, ⟨areaIndex (4,5,8),true,(4337/31250)⟩,
   ⟨areaIndex (2,4,8),true,(55541/500000)⟩, ⟨areaIndex (0,4,8),true,(51277/500000)⟩, ⟨areaIndex (0,3,9),true,(147131/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(110169/1000000)⟩, ⟨areaIndex (2,4,7),true,(124077/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(294941/500000)⟩, ⟨areaIndex (1,4,7),false,(294941/500000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 39, 24, 61, 51, 41, 16],⟨areaIndex (0,5,8),true,(126039/1000000)⟩⟩, .regular ⟨.polynomial 13,[63, 2, 52, 48, 59, 39, 22],⟨areaIndex (1,3,8),true,(110759/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 25, 26, 9, 33, 29, 10],⟨areaIndex (2,3,8),true,(146681/1000000)⟩⟩, .regular ⟨.polynomial 15,[41, 3, 31, 33, 40, 26, 15],⟨areaIndex (3,7,8),true,(25157/250000)⟩⟩,
   .regular ⟨.polynomial 16,[25, 59, 11],⟨areaIndex (0,4,7),false,(1329/2000)⟩⟩, .regular ⟨.polynomial 17,[56, 4, 29],⟨areaIndex (0,3,5),true,(312039/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 49, 12],⟨areaIndex (1,2,3),true,(296169/1000000)⟩⟩, .regular ⟨.polynomial 19,[24, 53, 14],⟨areaIndex (1,4,7),false,(111761/200000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 47, 9],⟨areaIndex (1,2,8),false,(276953/500000)⟩⟩, .regular ⟨.polynomial 21,[41, 39, 9],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 22,[34, 6, 10],⟨areaIndex (3,5,7),true,(324693/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 34, 11],⟨areaIndex (4,5,7),true,(362849/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(362849/1000000)⟩, ⟨areaIndex (3,5,7),true,(324693/1000000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩,
   ⟨areaIndex (1,2,8),false,(276953/500000)⟩, ⟨areaIndex (1,4,7),false,(111761/200000)⟩, ⟨areaIndex (1,2,3),true,(296169/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(312039/1000000)⟩, ⟨areaIndex (0,4,7),false,(1329/2000)⟩, ⟨areaIndex (3,7,8),true,(25157/250000)⟩,
   ⟨areaIndex (2,3,8),true,(146681/1000000)⟩, ⟨areaIndex (1,3,8),true,(110759/1000000)⟩, ⟨areaIndex (0,5,8),true,(126039/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[5],⟨areaIndex (1,2,5),true,(296169/1000000)⟩⟩, .regular ⟨.polynomial 25,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[49],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[36, 16, 19, 69, 20, 51, 40],⟨areaIndex (3,8,9),true,(100919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[36, 45, 64, 71, 67, 13, 0],⟨areaIndex (3,7,8),true,(50657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[36, 43, 21, 68, 76, 60, 57],⟨areaIndex (1,7,8),true,(60867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[13, 41, 67, 22, 75, 56, 24],⟨areaIndex (2,3,8),true,(18951/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[37, 25, 62, 65, 77, 73, 70],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,4, true⟩,[37, 21, 59, 65, 81, 76],⟨areaIndex (0,4,8),true,(110047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[38, 22, 60, 66, 8, 33],⟨areaIndex (2,5,8),false,(58013/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[39, 23, 61, 67, 63, 57],⟨areaIndex (4,5,8),true,(147741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[14, 53, 5, 69, 70, 24],⟨areaIndex (2,4,7),true,(2159/15625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(2159/15625)⟩, ⟨areaIndex (4,5,8),true,(147741/1000000)⟩, ⟨areaIndex (2,5,8),false,(58013/100000)⟩,
   ⟨areaIndex (0,4,8),true,(110047/1000000)⟩, ⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (2,3,8),true,(18951/125000)⟩,
   ⟨areaIndex (1,7,8),true,(60867/500000)⟩, ⟨areaIndex (3,7,8),true,(50657/500000)⟩, ⟨areaIndex (3,8,9),true,(100919/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(296169/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[40, 50, 63, 22, 84, 18, 74],⟨areaIndex (0,5,8),true,(3947/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[17, 48, 7, 64, 72, 1],⟨areaIndex (2,4,8),true,(2164/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 15, 58, 32, 89, 88, 86],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 51, 17, 8, 90, 89, 87],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[40, 16, 60, 4, 75, 15],⟨areaIndex (1,2,7),true,(7477/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[41, 17, 61, 5, 46, 70],⟨areaIndex (1,4,7),false,(255777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[42, 18, 62, 6, 42],⟨areaIndex (4,5,7),false,(650401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[43, 8, 21, 5, 69, 68],⟨areaIndex (2,3,8),true,(151619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 32, 62, 64, 69, 0],⟨areaIndex (2,3,7),true,(3389/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 33, 56, 10, 71, 70, 0],⟨areaIndex (2,3,8),true,(25577/125000)⟩⟩,
   .regular ⟨.polynomial 27,[64, 17],⟨areaIndex (2,3,5),true,(175291/250000)⟩⟩, .regular ⟨.polynomial 28,[90, 15, 65],⟨areaIndex (0,2,8),true,(12157/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(12157/40000)⟩, ⟨areaIndex (2,3,5),true,(175291/250000)⟩, ⟨areaIndex (2,3,8),true,(25577/125000)⟩,
   ⟨areaIndex (2,3,7),true,(3389/25000)⟩, ⟨areaIndex (2,3,8),true,(151619/1000000)⟩, ⟨areaIndex (4,5,7),false,(650401/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(255777/500000)⟩, ⟨areaIndex (1,2,7),true,(7477/62500)⟩, ⟨areaIndex (0,1,8),true,(60177/500000)⟩,
   ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (2,4,8),true,(2164/15625)⟩, ⟨areaIndex (0,5,8),true,(3947/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[87, 15, 62],⟨areaIndex (0,3,4),true,(296047/1000000)⟩⟩, .regular ⟨.polynomial 30,[88, 12, 61],⟨areaIndex (0,3,5),true,(19519/62500)⟩⟩,
   .regular ⟨.polynomial 2,[55, 77, 12],⟨areaIndex (1,2,8),false,(272193/500000)⟩⟩, .regular ⟨.polynomial 31,[10, 21, 69],⟨areaIndex (1,2,8),true,(167183/500000)⟩⟩,
   .regular ⟨.polynomial 32,[79, 22, 63],⟨areaIndex (1,4,7),true,(153867/500000)⟩⟩, .regular ⟨.polynomial 4,[88, 71, 12, 15, 2],⟨areaIndex (2,4,7),true,(74497/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 72, 8, 74, 20],⟨areaIndex (2,3,7),true,(36301/250000)⟩⟩, .regular ⟨.polynomial 6,[100, 68, 6, 79, 28],⟨areaIndex (0,3,9),true,(210937/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 69, 80, 72, 29],⟨areaIndex (3,5,9),true,(241363/1000000)⟩⟩, .regular ⟨.polynomial 7,[106, 19, 101, 84, 62],⟨areaIndex (0,4,8),true,(11203/100000)⟩⟩,
   .regular ⟨.polynomial 9,[87, 20, 85, 81, 63],⟨areaIndex (4,5,8),true,(76253/500000)⟩⟩, .regular ⟨.polynomial 10,[94, 70, 86, 5, 17],⟨areaIndex (2,4,8),true,(30651/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(30651/200000)⟩, ⟨areaIndex (4,5,8),true,(76253/500000)⟩, ⟨areaIndex (0,4,8),true,(11203/100000)⟩,
   ⟨areaIndex (3,5,9),true,(241363/1000000)⟩, ⟨areaIndex (0,3,9),true,(210937/1000000)⟩, ⟨areaIndex (2,3,7),true,(36301/250000)⟩,
   ⟨areaIndex (2,4,7),true,(74497/500000)⟩, ⟨areaIndex (1,4,7),true,(153867/500000)⟩, ⟨areaIndex (1,2,8),true,(167183/500000)⟩,
   ⟨areaIndex (1,2,8),false,(272193/500000)⟩, ⟨areaIndex (0,3,5),true,(19519/62500)⟩, ⟨areaIndex (0,3,4),true,(296047/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[108, 13, 10, 35, 63],⟨areaIndex (0,2,5),true,(39817/250000)⟩⟩, .regular ⟨.polynomial 11,[81, 47, 79, 93, 39, 92, 67],⟨areaIndex (5,7,8),true,(69273/500000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 89, 74, 111, 101, 91, 66],⟨areaIndex (0,5,8),true,(131103/1000000)⟩⟩, .regular ⟨.polynomial 36,[114, 77, 98, 102, 112, 17, 72],⟨areaIndex (1,3,8),true,(120529/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[103, 1, 76],⟨areaIndex (0,3,5),true,(317103/1000000)⟩⟩, .regular ⟨.polynomial 18,[24, 96, 10],⟨areaIndex (1,2,3),true,(89459/250000)⟩⟩,
   .regular ⟨.polynomial 19,[71, 25, 12],⟨areaIndex (1,4,7),false,(63407/125000)⟩⟩, .regular ⟨.polynomial 20,[72, 94, 7],⟨areaIndex (1,2,8),false,(529627/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[88, 86, 6],⟨areaIndex (2,5,8),true,(162273/500000)⟩⟩, .regular ⟨.polynomial 23,[10, 80, 7],⟨areaIndex (4,5,7),true,(96013/250000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(89459/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[80, 11, 13, 23, 15, 95, 84],⟨areaIndex (3,8,9),true,(56751/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(56751/500000)⟩, ⟨areaIndex (1,2,5),true,(89459/250000)⟩, ⟨areaIndex (4,5,7),true,(96013/250000)⟩,
   ⟨areaIndex (2,5,8),true,(162273/500000)⟩, ⟨areaIndex (1,2,8),false,(529627/1000000)⟩, ⟨areaIndex (1,4,7),false,(63407/125000)⟩,
   ⟨areaIndex (1,2,3),true,(89459/250000)⟩, ⟨areaIndex (0,3,5),true,(317103/1000000)⟩, ⟨areaIndex (1,3,8),true,(120529/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(131103/1000000)⟩, ⟨areaIndex (5,7,8),true,(69273/500000)⟩, ⟨areaIndex (0,2,5),true,(39817/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[80, 89, 108, 115, 111, 26, 0],⟨areaIndex (3,7,8),true,(6927/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[80, 87, 15, 112, 34, 104, 20],⟨areaIndex (1,7,8),true,(31853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[80, 19, 105, 33, 34, 26, 113],⟨areaIndex (0,7,8),true,(31747/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[80, 15, 102, 23, 81, 48],⟨areaIndex (2,3,8),false,(443607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[81, 16, 103, 24, 5, 76],⟨areaIndex (2,5,8),false,(106219/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[82, 17, 104, 25, 106, 100],⟨areaIndex (4,5,8),true,(159893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[10, 96, 4, 37, 113, 18],⟨areaIndex (2,4,7),true,(489/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[12, 90, 5, 106, 114, 0],⟨areaIndex (2,4,8),true,(77963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[54, 92, 11, 34, 131, 130, 128],⟨areaIndex (0,1,8),true,(121/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[81, 11, 101, 2, 125, 20],⟨areaIndex (0,2,7),true,(50741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[82, 12, 102, 3, 117, 11],⟨areaIndex (1,2,7),true,(136727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[83, 13, 103, 4, 83],⟨areaIndex (4,5,7),false,(632097/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(632097/1000000)⟩, ⟨areaIndex (1,2,7),true,(136727/1000000)⟩, ⟨areaIndex (0,2,7),true,(50741/500000)⟩,
   ⟨areaIndex (0,1,8),true,(121/1000)⟩, ⟨areaIndex (2,4,8),true,(77963/500000)⟩, ⟨areaIndex (2,4,7),true,(489/3125)⟩,
   ⟨areaIndex (4,5,8),true,(159893/1000000)⟩, ⟨areaIndex (2,5,8),false,(106219/200000)⟩, ⟨areaIndex (2,3,8),false,(443607/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(31747/250000)⟩, ⟨areaIndex (1,7,8),true,(31853/250000)⟩, ⟨areaIndex (3,7,8),true,(6927/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[84, 6, 15, 4, 108, 97, 27],⟨areaIndex (3,8,9),true,(119241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 23, 103, 105, 38, 39],⟨areaIndex (2,3,7),true,(158611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 24, 104, 106, 110, 29, 1],⟨areaIndex (3,7,9),true,(61787/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 25, 98, 9, 113, 40, 1],⟨areaIndex (2,3,8),true,(214327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 26, 99, 10, 101, 31, 1],⟨areaIndex (3,8,9),true,(61281/500000)⟩⟩, .regular ⟨.polynomial 27,[107, 16],⟨areaIndex (2,3,5),true,(355341/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 15, 108],⟨areaIndex (0,2,8),true,(32147/100000)⟩⟩, .regular ⟨.polynomial 1,[96, 8, 12],⟨areaIndex (1,4,7),false,(19307/40000)⟩⟩,
   .regular ⟨.polynomial 2,[97, 119, 12],⟨areaIndex (1,2,8),false,(131739/250000)⟩⟩, .regular ⟨.polynomial 31,[10, 19, 111],⟨areaIndex (1,2,8),true,(357139/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[121, 20, 105],⟨areaIndex (1,4,7),true,(78353/250000)⟩⟩, .regular ⟨.polynomial 4,[130, 113, 12, 15, 2],⟨areaIndex (2,4,7),true,(81469/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(81469/500000)⟩, ⟨areaIndex (1,4,7),true,(78353/250000)⟩, ⟨areaIndex (1,2,8),true,(357139/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(131739/250000)⟩, ⟨areaIndex (1,4,7),false,(19307/40000)⟩, ⟨areaIndex (0,2,8),true,(32147/100000)⟩,
   ⟨areaIndex (2,3,5),true,(355341/500000)⟩, ⟨areaIndex (3,8,9),true,(61281/500000)⟩, ⟨areaIndex (2,3,8),true,(214327/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(61787/500000)⟩, ⟨areaIndex (2,3,7),true,(158611/1000000)⟩, ⟨areaIndex (3,8,9),true,(119241/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[6, 114, 8, 116, 19],⟨areaIndex (2,3,7),true,(80989/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 110, 121, 113, 70],⟨areaIndex (3,5,9),true,(7633/31250)⟩⟩,
   .regular ⟨.polynomial 7,[147, 18, 142, 125, 103],⟨areaIndex (0,4,8),true,(5783/50000)⟩⟩, .regular ⟨.polynomial 9,[128, 19, 126, 122, 104],⟨areaIndex (4,5,8),true,(16123/100000)⟩⟩,
   .regular ⟨.polynomial 10,[135, 111, 127, 4, 8],⟨areaIndex (2,4,8),true,(165111/1000000)⟩⟩, .regular ⟨.polynomial 35,[149, 11, 36, 30, 104],⟨areaIndex (0,2,5),true,(90673/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 114, 141, 33, 26],⟨areaIndex (0,5,8),true,(67717/500000)⟩⟩, .regular ⟨.polynomial 11,[123, 39, 121, 135, 34, 134, 109],⟨areaIndex (5,7,8),true,(70429/500000)⟩⟩,
   .regular ⟨.polynomial 36,[155, 118, 139, 143, 153, 16, 113],⟨areaIndex (1,3,8),true,(122309/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 141, 40, 122, 3, 18, 115],⟨areaIndex (5,7,9),true,(13399/100000)⟩⟩,
   .regular ⟨.polynomial 17,[145, 3, 118],⟨areaIndex (0,3,5),true,(160717/500000)⟩⟩, .regular ⟨.polynomial 18,[24, 138, 10],⟨areaIndex (1,2,3),true,(78341/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(78341/200000)⟩, ⟨areaIndex (0,3,5),true,(160717/500000)⟩, ⟨areaIndex (5,7,9),true,(13399/100000)⟩,
   ⟨areaIndex (1,3,8),true,(122309/1000000)⟩, ⟨areaIndex (5,7,8),true,(70429/500000)⟩, ⟨areaIndex (0,5,8),true,(67717/500000)⟩,
   ⟨areaIndex (0,2,5),true,(90673/500000)⟩, ⟨areaIndex (2,4,8),true,(165111/1000000)⟩, ⟨areaIndex (4,5,8),true,(16123/100000)⟩,
   ⟨areaIndex (0,4,8),true,(5783/50000)⟩, ⟨areaIndex (3,5,9),true,(7633/31250)⟩, ⟨areaIndex (2,3,7),true,(80989/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[113, 25, 12],⟨areaIndex (1,4,7),false,(476217/1000000)⟩⟩, .regular ⟨.polynomial 20,[114, 136, 8],⟨areaIndex (1,2,8),false,(517771/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 137, 124],⟨areaIndex (1,3,4),true,(308309/1000000)⟩⟩, .regular ⟨.polynomial 21,[131, 129, 7],⟨areaIndex (2,5,8),true,(163429/500000)⟩⟩,
   .regular ⟨.polynomial 40,[132, 129, 6],⟨areaIndex (2,5,9),true,(31999/100000)⟩⟩, .regular ⟨.polynomial 23,[13, 124, 9],⟨areaIndex (4,5,7),true,(24693/62500)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (1,2,5),true,(78341/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[123, 132, 151, 33, 154, 27, 26],⟨areaIndex (3,7,8),true,(11373/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[123, 130, 17, 155, 77, 147, 21],⟨areaIndex (1,7,8),true,(12829/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[123, 20, 148, 34, 36, 26, 156],⟨areaIndex (0,7,8),true,(130151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,4, true⟩,[123, 17, 145, 24, 167, 162],⟨areaIndex (0,4,8),true,(117573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[124, 18, 146, 25, 125, 92],⟨areaIndex (2,3,8),false,(432219/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(432219/1000000)⟩, ⟨areaIndex (0,4,8),true,(117573/1000000)⟩, ⟨areaIndex (0,7,8),true,(130151/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(12829/100000)⟩, ⟨areaIndex (3,7,8),true,(11373/100000)⟩, ⟨areaIndex (1,2,5),true,(78341/200000)⟩,
   ⟨areaIndex (4,5,7),true,(24693/62500)⟩, ⟨areaIndex (2,5,9),true,(31999/100000)⟩, ⟨areaIndex (2,5,8),true,(163429/500000)⟩,
   ⟨areaIndex (1,3,4),true,(308309/1000000)⟩, ⟨areaIndex (1,2,8),false,(517771/1000000)⟩, ⟨areaIndex (1,4,7),false,(476217/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[125, 19, 147, 26, 5, 120],⟨areaIndex (2,5,8),false,(504949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[126, 20, 148, 27, 150, 144],⟨areaIndex (4,5,8),true,(165827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[12, 140, 5, 39, 157, 21],⟨areaIndex (2,4,7),true,(84127/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[13, 141, 6, 40, 8, 2],⟨areaIndex (2,5,7),false,(218783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[15, 135, 7, 151, 159, 1],⟨areaIndex (2,4,8),true,(42097/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[16, 136, 8, 152, 10, 125, 1],⟨areaIndex (2,5,8),false,(503483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[100, 138, 14, 38, 177, 176, 174],⟨areaIndex (0,1,8),true,(121199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[127, 13, 147, 4, 171, 25],⟨areaIndex (0,2,7),true,(53911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[128, 14, 148, 5, 163, 13],⟨areaIndex (1,2,7),true,(147971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[129, 15, 149, 6, 129],⟨areaIndex (4,5,7),false,(620323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 26, 148, 150, 40, 42],⟨areaIndex (2,3,7),true,(170861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 27, 149, 151, 155, 33, 42],⟨areaIndex (3,7,9),true,(126399/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(126399/1000000)⟩, ⟨areaIndex (2,3,7),true,(170861/1000000)⟩, ⟨areaIndex (4,5,7),false,(620323/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(147971/1000000)⟩, ⟨areaIndex (0,2,7),true,(53911/500000)⟩, ⟨areaIndex (0,1,8),true,(121199/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(503483/1000000)⟩, ⟨areaIndex (2,4,8),true,(42097/250000)⟩, ⟨areaIndex (2,5,7),false,(218783/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(84127/500000)⟩, ⟨areaIndex (4,5,8),true,(165827/1000000)⟩, ⟨areaIndex (2,5,8),false,(504949/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 28, 143, 10, 158, 42, 1],⟨areaIndex (2,3,8),true,(221233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 29, 144, 11, 146, 35, 1],⟨areaIndex (3,8,9),true,(31151/250000)⟩⟩,
   .regular ⟨.polynomial 27,[152, 18],⟨areaIndex (2,3,5),true,(35679/50000)⟩⟩, .regular ⟨.polynomial 28,[7, 17, 153],⟨areaIndex (0,2,8),true,(330973/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 18, 147],⟨areaIndex (0,4,7),true,(85181/250000)⟩⟩, .regular ⟨.polynomial 42,[8, 168, 6],⟨areaIndex (1,2,3),true,(51479/125000)⟩⟩,
   .regular ⟨.polynomial 1,[143, 9, 15],⟨areaIndex (1,4,7),false,(459657/1000000)⟩⟩, .regular ⟨.polynomial 1,[144, 10, 44],⟨areaIndex (2,4,7),false,(314499/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[145, 167, 15],⟨areaIndex (1,2,8),false,(257247/500000)⟩⟩, .regular ⟨.polynomial 32,[168, 24, 152],⟨areaIndex (1,4,7),true,(31429/100000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 153, 38],⟨areaIndex (4,5,7),true,(79937/200000)⟩⟩, .regular ⟨.polynomial 4,[178, 161, 14, 18, 2],⟨areaIndex (2,4,7),true,(43469/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(43469/250000)⟩, ⟨areaIndex (4,5,7),true,(79937/200000)⟩, ⟨areaIndex (1,4,7),true,(31429/100000)⟩,
   ⟨areaIndex (1,2,8),false,(257247/500000)⟩, ⟨areaIndex (2,4,7),false,(314499/1000000)⟩, ⟨areaIndex (1,4,7),false,(459657/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(51479/125000)⟩, ⟨areaIndex (0,4,7),true,(85181/250000)⟩, ⟨areaIndex (0,2,8),true,(330973/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(35679/50000)⟩, ⟨areaIndex (3,8,9),true,(31151/250000)⟩, ⟨areaIndex (2,3,8),true,(221233/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[170, 31, 168, 167, 118],⟨areaIndex (2,4,9),true,(112939/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 163, 12, 165, 19],⟨areaIndex (2,3,7),true,(2698/15625)⟩⟩,
   .regular ⟨.polynomial 45,[8, 159, 35, 170, 119],⟨areaIndex (1,3,9),true,(109433/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 160, 171, 163, 120],⟨areaIndex (3,5,9),true,(245137/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[183, 161, 37, 3, 150],⟨areaIndex (2,3,4),true,(118513/1000000)⟩⟩, .regular ⟨.polynomial 9,[178, 24, 176, 172, 154],⟨areaIndex (4,5,8),true,(41867/250000)⟩⟩,
   .regular ⟨.polynomial 10,[185, 161, 177, 6, 11],⟨areaIndex (2,4,8),true,(21949/125000)⟩⟩, .regular ⟨.polynomial 35,[199, 16, 44, 36, 154],⟨areaIndex (0,2,5),true,(97089/500000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 163, 15, 170, 12],⟨areaIndex (0,7,8),true,(66319/500000)⟩⟩, .regular ⟨.polynomial 48,[24, 164, 11, 171, 13],⟨areaIndex (1,7,8),true,(68347/500000)⟩⟩,
   .regular ⟨.polynomial 49,[174, 165, 172, 11, 14],⟨areaIndex (5,7,8),true,(145691/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 167, 194, 43, 35],⟨areaIndex (0,5,8),true,(17693/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17693/125000)⟩, ⟨areaIndex (5,7,8),true,(145691/1000000)⟩, ⟨areaIndex (1,7,8),true,(68347/500000)⟩,
   ⟨areaIndex (0,7,8),true,(66319/500000)⟩, ⟨areaIndex (0,2,5),true,(97089/500000)⟩, ⟨areaIndex (2,4,8),true,(21949/125000)⟩,
   ⟨areaIndex (4,5,8),true,(41867/250000)⟩, ⟨areaIndex (2,3,4),true,(118513/1000000)⟩, ⟨areaIndex (3,5,9),true,(245137/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(109433/500000)⟩, ⟨areaIndex (2,3,7),true,(2698/15625)⟩, ⟨areaIndex (2,4,9),true,(112939/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[206, 5, 195, 191, 29, 7, 165],⟨areaIndex (1,3,8),true,(61807/500000)⟩⟩, .regular ⟨.polynomial 17,[196, 1, 169],⟨areaIndex (0,3,5),true,(40943/125000)⟩⟩,
   .regular ⟨.polynomial 18,[29, 189, 12],⟨areaIndex (1,2,3),true,(413643/1000000)⟩⟩, .regular ⟨.polynomial 19,[164, 30, 15],⟨areaIndex (1,4,7),false,(90807/200000)⟩⟩,
   .regular ⟨.polynomial 20,[165, 187, 9],⟨areaIndex (1,2,8),false,(50729/100000)⟩⟩, .regular ⟨.polynomial 50,[32, 7, 179],⟨areaIndex (1,2,8),true,(75533/200000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 189, 176],⟨areaIndex (1,3,4),true,(154807/500000)⟩⟩, .regular ⟨.polynomial 51,[190, 9, 174],⟨areaIndex (1,4,7),true,(161347/500000)⟩⟩,
   .regular ⟨.polynomial 21,[184, 182, 9],⟨areaIndex (2,5,8),true,(331691/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 176, 10],⟨areaIndex (4,5,7),true,(406159/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (1,2,5),true,(413643/1000000)⟩⟩, .regular ⟨.polynomial 26,[18],⟨areaIndex (2,4,5),false,(881487/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881487/1000000)⟩, ⟨areaIndex (1,2,5),true,(413643/1000000)⟩, ⟨areaIndex (4,5,7),true,(406159/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(331691/1000000)⟩, ⟨areaIndex (1,4,7),true,(161347/500000)⟩, ⟨areaIndex (1,3,4),true,(154807/500000)⟩,
   ⟨areaIndex (1,2,8),true,(75533/200000)⟩, ⟨areaIndex (1,2,8),false,(50729/100000)⟩, ⟨areaIndex (1,4,7),false,(90807/200000)⟩,
   ⟨areaIndex (1,2,3),true,(413643/1000000)⟩, ⟨areaIndex (0,3,5),true,(40943/125000)⟩, ⟨areaIndex (1,3,8),true,(61807/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[176, 185, 204, 40, 207, 35, 34],⟨areaIndex (3,7,8),true,(115253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,4, true⟩,[174, 18, 196, 7, 218, 213],⟨areaIndex (0,4,8),true,(29939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,4, false⟩,[175, 19, 197, 8, 175],⟨areaIndex (1,4,8),false,(1781/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[176, 20, 198, 9, 4, 3],⟨areaIndex (2,5,8),false,(19309/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[177, 21, 199, 10, 201, 195],⟨areaIndex (4,5,8),true,(171073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[12, 191, 19, 44, 208, 22],⟨areaIndex (2,4,7),true,(178447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[13, 192, 20, 45, 7, 2],⟨areaIndex (2,5,7),false,(94161/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[14, 193, 21, 46, 12, 26, 189],⟨areaIndex (3,4,7),true,(27917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[16, 187, 22, 203, 211, 2],⟨areaIndex (2,4,8),true,(178703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[17, 188, 23, 204, 10, 9, 2],⟨areaIndex (2,5,8),false,(18969/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[18, 189, 24, 205, 31, 191, 46],⟨areaIndex (3,8,9),true,(62811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[153, 191, 14, 46, 230, 229, 227],⟨areaIndex (0,1,8),true,(7601/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(7601/62500)⟩, ⟨areaIndex (3,8,9),true,(62811/500000)⟩, ⟨areaIndex (2,5,8),false,(18969/40000)⟩,
   ⟨areaIndex (2,4,8),true,(178703/1000000)⟩, ⟨areaIndex (3,4,7),true,(27917/200000)⟩, ⟨areaIndex (2,5,7),false,(94161/500000)⟩,
   ⟨areaIndex (2,4,7),true,(178447/1000000)⟩, ⟨areaIndex (4,5,8),true,(171073/1000000)⟩, ⟨areaIndex (2,5,8),false,(19309/40000)⟩,
   ⟨areaIndex (1,4,8),false,(1781/8000)⟩, ⟨areaIndex (0,4,8),true,(29939/250000)⟩, ⟨areaIndex (3,7,8),true,(115253/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[12, 14, 200, 6, 224, 28],⟨areaIndex (0,2,7),true,(7033/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[13, 15, 201, 7, 216, 14],⟨areaIndex (1,2,7),true,(39239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[14, 9, 17, 5, 14],⟨areaIndex (4,5,8),false,(371093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[5, 28, 201, 203, 193, 25, 222],⟨areaIndex (0,3,7),false,(452747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[6, 29, 202, 204, 189, 213, 13],⟨areaIndex (1,4,7),false,(439067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 30, 203, 205, 50, 52],⟨areaIndex (2,3,7),true,(7333/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 31, 204, 206, 210, 38, 7],⟨areaIndex (3,7,9),true,(8077/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 32, 205, 207, 19, 4],⟨areaIndex (4,5,7),false,(304263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 33, 199, 15, 39, 53, 2],⟨areaIndex (2,3,8),true,(56919/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 34, 200, 16, 202, 41, 2],⟨areaIndex (3,8,9),true,(31609/250000)⟩⟩,
   .regular ⟨.polynomial 27,[208, 21],⟨areaIndex (2,3,5),true,(715103/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 227, 208],⟨areaIndex (0,2,9),true,(9329/31250)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(9329/31250)⟩, ⟨areaIndex (2,3,5),true,(715103/1000000)⟩, ⟨areaIndex (3,8,9),true,(31609/250000)⟩,
   ⟨areaIndex (2,3,8),true,(56919/250000)⟩, ⟨areaIndex (4,5,7),false,(304263/500000)⟩, ⟨areaIndex (3,7,9),true,(8077/62500)⟩,
   ⟨areaIndex (2,3,7),true,(7333/40000)⟩, ⟨areaIndex (1,4,7),false,(439067/1000000)⟩, ⟨areaIndex (0,3,7),false,(452747/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(371093/1000000)⟩, ⟨areaIndex (1,2,7),true,(39239/250000)⟩, ⟨areaIndex (0,2,7),true,(7033/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[22, 39, 203],⟨areaIndex (0,4,7),true,(172697/500000)⟩⟩, .regular ⟨.polynomial 1,[198, 11, 29],⟨areaIndex (2,4,7),false,(37029/125000)⟩⟩,
   .regular ⟨.polynomial 2,[199, 221, 17],⟨areaIndex (1,2,8),false,(504179/1000000)⟩⟩, .regular ⟨.polynomial 43,[22, 206, 40],⟨areaIndex (4,5,7),true,(102441/250000)⟩⟩,
   .regular ⟨.polynomial 53,[240, 220, 4, 47, 206],⟨areaIndex (2,4,9),true,(28367/250000)⟩⟩, .regular ⟨.polynomial 4,[232, 215, 15, 20, 2],⟨areaIndex (2,4,7),true,(91823/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 216, 9, 218, 20],⟨areaIndex (2,3,7),true,(184887/1000000)⟩⟩, .regular ⟨.polynomial 46,[234, 212, 36, 2, 201],⟨areaIndex (2,3,4),true,(29721/250000)⟩⟩,
   .regular ⟨.polynomial 10,[235, 211, 227, 2, 15],⟨areaIndex (2,4,8),true,(23237/125000)⟩⟩, .regular ⟨.polynomial 54,[38, 212, 228, 25, 16],⟨areaIndex (3,4,8),true,(47573/500000)⟩⟩,
   .regular ⟨.polynomial 48,[20, 213, 38, 220, 8],⟨areaIndex (1,7,8),true,(75291/500000)⟩⟩, .regular ⟨.polynomial 49,[223, 214, 221, 7, 9],⟨areaIndex (5,7,8),true,(157839/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(157839/1000000)⟩, ⟨areaIndex (1,7,8),true,(75291/500000)⟩, ⟨areaIndex (3,4,8),true,(47573/500000)⟩,
   ⟨areaIndex (2,4,8),true,(23237/125000)⟩, ⟨areaIndex (2,3,4),true,(29721/250000)⟩, ⟨areaIndex (2,3,7),true,(184887/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(91823/500000)⟩, ⟨areaIndex (2,4,9),true,(28367/250000)⟩, ⟨areaIndex (4,5,7),true,(102441/250000)⟩,
   ⟨areaIndex (1,2,8),false,(504179/1000000)⟩, ⟨areaIndex (2,4,7),false,(37029/125000)⟩, ⟨areaIndex (0,4,7),true,(172697/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 55,[4, 240, 217, 23, 228, 11, 20],⟨areaIndex (2,4,9),true,(118483/1000000)⟩⟩, .regular ⟨.polynomial 13,[255, 4, 244, 240, 25, 5, 214],⟨areaIndex (1,3,8),true,(125723/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 237, 7],⟨areaIndex (1,2,3),true,(434843/1000000)⟩⟩, .regular ⟨.polynomial 19,[212, 25, 9],⟨areaIndex (1,4,7),false,(5441/12500)⟩⟩,
   .regular ⟨.polynomial 20,[213, 235, 7],⟨areaIndex (1,2,8),false,(248493/500000)⟩⟩, .regular ⟨.polynomial 50,[27, 6, 227],⟨areaIndex (1,2,8),true,(200269/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 237, 8],⟨areaIndex (1,3,4),true,(313869/1000000)⟩⟩, .regular ⟨.polynomial 51,[238, 8, 222],⟨areaIndex (1,4,7),true,(168291/500000)⟩⟩,
   .regular ⟨.polynomial 21,[232, 230, 8],⟨areaIndex (2,5,8),true,(343839/1000000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (1,2,5),true,(434843/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14],⟨areaIndex (2,4,5),false,(220279/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[223, 232, 251, 34, 254, 26, 25],⟨areaIndex (3,7,8),true,(58319/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(58319/500000)⟩, ⟨areaIndex (2,4,5),false,(220279/250000)⟩, ⟨areaIndex (1,2,5),true,(434843/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(343839/1000000)⟩, ⟨areaIndex (1,4,7),true,(168291/500000)⟩, ⟨areaIndex (1,3,4),true,(313869/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(200269/500000)⟩, ⟨areaIndex (1,2,8),false,(248493/500000)⟩, ⟨areaIndex (1,4,7),false,(5441/12500)⟩,
   ⟨areaIndex (1,2,3),true,(434843/1000000)⟩, ⟨areaIndex (1,3,8),true,(125723/1000000)⟩, ⟨areaIndex (2,4,9),true,(118483/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,1,4, false⟩,[221, 15, 243, 6, 221],⟨areaIndex (1,4,8),false,(23681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[222, 16, 244, 7, 3, 2],⟨areaIndex (2,5,8),false,(28763/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[223, 17, 245, 8, 247, 241],⟨areaIndex (4,5,8),true,(176231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[10, 237, 16, 37, 254, 18],⟨areaIndex (2,4,7),true,(7543/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[11, 238, 17, 38, 6, 2],⟨areaIndex (2,5,7),false,(153281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[12, 239, 18, 39, 10, 21, 19],⟨areaIndex (3,4,7),true,(143267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,4, false⟩,[14, 233, 19, 249, 257, 2],⟨areaIndex (2,4,8),true,(188567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,5, false⟩,[15, 234, 20, 250, 9, 8, 2],⟨areaIndex (2,5,8),false,(444449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[16, 235, 21, 251, 13, 2],⟨areaIndex (3,4,8),true,(97669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[10, 6, 12, 2, 10],⟨areaIndex (4,5,8),false,(34871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 22, 244, 246, 12, 16],⟨areaIndex (1,2,7),true,(174801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[3, 23, 245, 247, 232, 256, 10],⟨areaIndex (1,4,7),false,(409559/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(409559/1000000)⟩, ⟨areaIndex (1,2,7),true,(174801/1000000)⟩, ⟨areaIndex (4,5,8),false,(34871/100000)⟩,
   ⟨areaIndex (3,4,8),true,(97669/1000000)⟩, ⟨areaIndex (2,5,8),false,(444449/1000000)⟩, ⟨areaIndex (2,4,8),true,(188567/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(143267/1000000)⟩, ⟨areaIndex (2,5,7),false,(153281/1000000)⟩, ⟨areaIndex (2,4,7),true,(7543/40000)⟩,
   ⟨areaIndex (4,5,8),true,(176231/1000000)⟩, ⟨areaIndex (2,5,8),false,(28763/62500)⟩, ⟨areaIndex (1,4,8),false,(23681/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 24, 246, 248, 37, 39],⟨areaIndex (2,3,7),true,(98637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 25, 247, 249, 14, 3],⟨areaIndex (4,5,7),false,(29267/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 26, 241, 11, 30, 39, 1],⟨areaIndex (2,3,8),true,(237213/1000000)⟩⟩, .regular ⟨.polynomial 27,[249, 15],⟨areaIndex (2,3,5),true,(89561/125000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 20, 12],⟨areaIndex (1,2,4),true,(349979/500000)⟩⟩, .regular ⟨.polynomial 1,[238, 6, 21],⟨areaIndex (2,4,7),false,(264499/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 31, 252],⟨areaIndex (1,2,8),true,(418383/1000000)⟩⟩, .regular ⟨.polynomial 56,[29, 262, 10],⟨areaIndex (1,3,4),true,(39549/125000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 263, 247],⟨areaIndex (1,7,8),false,(223559/1000000)⟩⟩, .regular ⟨.polynomial 57,[23, 255, 2, 257, 13],⟨areaIndex (1,2,7),true,(35707/200000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 256, 7, 258, 14],⟨areaIndex (2,3,7),true,(199559/1000000)⟩⟩, .regular ⟨.polynomial 46,[6, 252, 3, 34, 241],⟨areaIndex (2,3,4),true,(24471/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(24471/200000)⟩, ⟨areaIndex (2,3,7),true,(199559/1000000)⟩, ⟨areaIndex (1,2,7),true,(35707/200000)⟩,
   ⟨areaIndex (1,7,8),false,(223559/1000000)⟩, ⟨areaIndex (1,3,4),true,(39549/125000)⟩, ⟨areaIndex (1,2,8),true,(418383/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(264499/1000000)⟩, ⟨areaIndex (1,2,4),true,(349979/500000)⟩, ⟨areaIndex (2,3,5),true,(89561/125000)⟩,
   ⟨areaIndex (2,3,8),true,(237213/1000000)⟩, ⟨areaIndex (4,5,7),false,(29267/50000)⟩, ⟨areaIndex (2,3,7),true,(98637/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[2, 251, 28, 258, 6],⟨areaIndex (1,7,8),true,(181119/1000000)⟩⟩, .regular ⟨.polynomial 48,[3, 252, 29, 259, 4],⟨areaIndex (2,4,7),true,(214287/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 273, 3],⟨areaIndex (1,2,3),true,(235547/500000)⟩⟩, .regular ⟨.polynomial 51,[270, 2, 254],⟨areaIndex (1,4,7),true,(367119/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(235547/500000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,5),false,(175529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[251, 4, 2, 8, 1, 0],⟨areaIndex (2,5,7),false,(44937/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(44937/500000)⟩, ⟨areaIndex (2,4,5),false,(175529/200000)⟩, ⟨areaIndex (1,2,5),true,(235547/500000)⟩,
   ⟨areaIndex (1,4,7),true,(367119/1000000)⟩, ⟨areaIndex (1,2,3),true,(235547/500000)⟩, ⟨areaIndex (2,4,7),true,(214287/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(181119/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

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
  exact false_of_endpoints (l := 267) (u := 0)
    (index := areaIndex (2,5,7)) (low := (93/1000))
    (high := (44937/500000)) hb21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmppmStage0
