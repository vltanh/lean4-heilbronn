module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((131083/1000000),(325017/500000)), ((107029/1000000),(201211/500000)), ((101759/200000),(407063/500000)), ((606967/1000000),(907/1000)), ((107029/1000000),(201427/250000)), ((303399/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((193973/500000),(708859/1000000)), ((28977/200000),(58471/125000)), ((31747/125000),(407063/500000)), ((440593/1000000),(883381/1000000)), ((831567/1000000),(1)), ((203331/500000),(71767/100000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(17127038153/20000000000)⟩, ⟨areaIndex (2,4,5),false,(202254493609/250000000000)⟩, ⟨areaIndex (2,3,5),false,(190536413/200000000)⟩,
   ⟨areaIndex (1,3,5),false,(990046303/1000000000)⟩, ⟨areaIndex (1,2,9),false,(50746230399/100000000000)⟩, ⟨areaIndex (1,2,3),false,(641336979/1000000000)⟩,
   ⟨areaIndex (0,3,5),false,(868917/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(214809175429/250000000000)⟩,
   ⟨areaIndex (0,1,3),false,(188360692913/250000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(212027031537/500000000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606816087901/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(118262655217/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(18660519989/50000000000)⟩,
   ⟨areaIndex (0,1,9),true,(34624810463/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(107029/1000000)⟩, ⟨areaIndex (0,1,3),true,(45504097159/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (17127038153/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (202254493609/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (190536413/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990046303/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (50746230399/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (641336979/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (868917/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (214809175429/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (188360692913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (212027031537/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606816087901/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (118262655217/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (18660519989/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (34624810463/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (107029/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (45504097159/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 4 1 2 7 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 7 0 2 3 5

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 7 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 9 0 2 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 9 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 1 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[(1,2,8),(1,2,9)]), ((-1023/1000),[(1,2,8)]), ((-1023/1000),[(1,8,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 8) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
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

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,4,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 4 0 3 5 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 1 3 4 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 5 0 2 4 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 8 1 3 5 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,2,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,4,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,2,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[(0,2,8),(0,2,9)]), ((-1023/1000),[(0,2,8)]), ((-1023/1000),[(0,8,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation49 : Relation := .fan (1,2,4) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 1 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 3 2 5 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 3 0 1 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 9 1 2 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,2,7,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,5,7,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,2,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,2,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 38, 34],⟨areaIndex (2,3,7),false,(455337/1000000)⟩⟩, .regular ⟨.polynomial 1,[58, 36, 55, 41, 10],⟨areaIndex (1,2,5),true,(109339/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 25, 30, 27, 3],⟨areaIndex (2,3,7),true,(2237/20000)⟩⟩, .regular ⟨.polynomial 3,[53, 19, 48, 31, 9],⟨areaIndex (2,3,8),true,(114223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 32, 50, 2, 7],⟨areaIndex (0,2,5),true,(96003/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 47, 25, 60, 36, 54, 9],⟨areaIndex (0,4,7),true,(28523/250000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 40, 29, 42, 31, 41, 11],⟨areaIndex (4,5,7),true,(168909/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 60, 53, 45, 2, 41, 15],⟨areaIndex (1,5,7),true,(14463/125000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 39, 23, 46, 35, 0, 8],⟨areaIndex (1,3,7),true,(98033/1000000)⟩⟩, .regular ⟨.polynomial 9,[57, 39, 30, 60, 56, 40, 13],⟨areaIndex (0,7,8),true,(23389/250000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 40, 31, 42, 32, 41, 14],⟨areaIndex (5,7,8),true,(4559/31250)⟩⟩, .regular ⟨.polynomial 11,[57, 32, 27, 59, 56, 34, 10],⟨areaIndex (0,5,8),true,(94973/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(94973/1000000)⟩, ⟨areaIndex (5,7,8),true,(4559/31250)⟩, ⟨areaIndex (0,7,8),true,(23389/250000)⟩,
   ⟨areaIndex (1,3,7),true,(98033/1000000)⟩, ⟨areaIndex (1,5,7),true,(14463/125000)⟩, ⟨areaIndex (4,5,7),true,(168909/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(28523/250000)⟩, ⟨areaIndex (0,2,5),true,(96003/1000000)⟩, ⟨areaIndex (2,3,8),true,(114223/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2237/20000)⟩, ⟨areaIndex (1,2,5),true,(109339/1000000)⟩, ⟨areaIndex (2,3,7),false,(455337/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 28, 36, 47, 49, 31, 14],⟨areaIndex (1,4,8),true,(28427/250000)⟩⟩, .regular ⟨.polynomial 13,[61, 7, 38],⟨areaIndex (0,2,4),true,(75023/250000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 4, 35],⟨areaIndex (0,2,8),true,(69889/250000)⟩⟩, .regular ⟨.polynomial 15,[60, 3, 31],⟨areaIndex (0,3,5),true,(280973/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 7, 13],⟨areaIndex (1,2,3),true,(302883/1000000)⟩⟩, .regular ⟨.polynomial 17,[50, 4, 35],⟨areaIndex (1,3,4),true,(74927/250000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 42, 36],⟨areaIndex (2,3,4),true,(300223/1000000)⟩⟩, .regular ⟨.polynomial 19,[44, 42, 12],⟨areaIndex (2,4,5),true,(354909/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 41, 9],⟨areaIndex (2,5,8),true,(20743/62500)⟩⟩, .regular ⟨.polynomial 21,[37, 35, 10],⟨areaIndex (3,5,7),true,(20743/62500)⟩⟩,
   .support 22 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [59, 26] ⟨areaIndex (1,8,9),true,(140601/1000000)⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(302883/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(302883/1000000)⟩, ⟨areaIndex (1,8,9),true,(140601/1000000)⟩, ⟨areaIndex (3,5,7),true,(20743/62500)⟩,
   ⟨areaIndex (2,5,8),true,(20743/62500)⟩, ⟨areaIndex (2,4,5),true,(354909/1000000)⟩, ⟨areaIndex (2,3,4),true,(300223/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(74927/250000)⟩, ⟨areaIndex (1,2,3),true,(302883/1000000)⟩, ⟨areaIndex (0,3,5),true,(280973/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(69889/250000)⟩, ⟨areaIndex (0,2,4),true,(75023/250000)⟩, ⟨areaIndex (1,4,8),true,(28427/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(699777/1000000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,4),false,(645091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[34, 44, 16, 73, 81, 19, 20],⟨areaIndex (1,7,8),true,(4799/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[34, 26, 20, 67, 83, 24, 13],⟨areaIndex (0,5,7),true,(30179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[34, 50, 61, 68, 86, 80, 74],⟨areaIndex (0,3,7),true,(80333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[35, 51, 62, 69, 86, 17, 73],⟨areaIndex (0,4,7),true,(83071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[36, 52, 63, 70, 84, 17, 73],⟨areaIndex (0,7,8),true,(127189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[37, 53, 64, 71, 66, 29, 45],⟨areaIndex (3,7,8),true,(96889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 52, 58, 30, 6],⟨areaIndex (2,3,8),false,(459091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 13, 58, 32, 92, 91, 89],⟨areaIndex (0,1,7),true,(102127/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(102127/1000000)⟩, ⟨areaIndex (2,3,8),false,(459091/1000000)⟩, ⟨areaIndex (3,7,8),true,(96889/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(127189/1000000)⟩, ⟨areaIndex (0,4,7),true,(83071/500000)⟩, ⟨areaIndex (0,3,7),true,(80333/500000)⟩,
   ⟨areaIndex (0,5,7),true,(30179/250000)⟩, ⟨areaIndex (1,7,8),true,(4799/50000)⟩, ⟨areaIndex (2,3,4),false,(645091/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(699777/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 52, 15, 32, 93, 92, 90],⟨areaIndex (0,1,8),true,(31393/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 30, 60, 62, 18, 65],⟨areaIndex (2,3,7),true,(132131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 31, 61, 63, 10, 12],⟨areaIndex (3,4,7),false,(257147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 32, 62, 64, 14, 58],⟨areaIndex (3,5,7),false,(653561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 50, 6, 58, 24, 83, 10],⟨areaIndex (0,5,8),true,(132003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 30, 7, 57, 69, 3],⟨areaIndex (2,3,8),true,(24337/200000)⟩⟩,
   .regular ⟨.polynomial 26,[63, 8],⟨areaIndex (2,3,5),true,(696739/1000000)⟩⟩, .regular ⟨.polynomial 27,[91, 12, 5],⟨areaIndex (0,2,3),true,(385797/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[92, 12, 69],⟨areaIndex (0,2,4),true,(176071/500000)⟩⟩, .regular ⟨.polynomial 29,[93, 12, 66],⟨areaIndex (0,2,8),true,(313189/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[91, 5, 62],⟨areaIndex (0,3,5),true,(318003/1000000)⟩⟩, .regular ⟨.polynomial 31,[85, 18, 68],⟨areaIndex (1,2,8),true,(14099/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(14099/50000)⟩, ⟨areaIndex (0,3,5),true,(318003/1000000)⟩, ⟨areaIndex (0,2,8),true,(313189/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(176071/500000)⟩, ⟨areaIndex (0,2,3),true,(385797/1000000)⟩, ⟨areaIndex (2,3,5),true,(696739/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(24337/200000)⟩, ⟨areaIndex (0,5,8),true,(132003/1000000)⟩, ⟨areaIndex (3,5,7),false,(653561/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(257147/500000)⟩, ⟨areaIndex (2,3,7),true,(132131/1000000)⟩, ⟨areaIndex (0,1,8),true,(31393/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[6, 72, 66],⟨areaIndex (2,3,4),true,(61537/200000)⟩⟩, .regular ⟨.polynomial 33,[67, 15, 59],⟨areaIndex (3,4,7),true,(282889/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[66, 16, 39],⟨areaIndex (3,5,7),true,(335777/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 74, 8, 76, 24],⟨areaIndex (2,3,7),true,(133487/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 64, 97, 79, 17],⟨areaIndex (0,3,9),true,(96991/1000000)⟩⟩, .regular ⟨.polynomial 36,[88, 66, 44, 68, 13],⟨areaIndex (1,3,9),true,(50149/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 71, 81, 73, 26],⟨areaIndex (3,5,9),true,(113853/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 21, 3, 71, 15],⟨areaIndex (2,3,8),true,(30571/250000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 5, 91, 79, 31],⟨areaIndex (1,5,7),true,(174349/1000000)⟩⟩, .regular ⟨.polynomial 6,[37, 48, 80, 39, 82, 92, 62],⟨areaIndex (4,5,7),true,(37141/200000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 89, 3, 96, 85, 1, 58],⟨areaIndex (1,3,7),true,(26741/250000)⟩⟩, .regular ⟨.polynomial 10,[82, 36, 80, 91, 38, 90, 63],⟨areaIndex (5,7,8),true,(10269/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(10269/62500)⟩, ⟨areaIndex (1,3,7),true,(26741/250000)⟩, ⟨areaIndex (4,5,7),true,(37141/200000)⟩,
   ⟨areaIndex (1,5,7),true,(174349/1000000)⟩, ⟨areaIndex (2,3,8),true,(30571/250000)⟩, ⟨areaIndex (3,5,9),true,(113853/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(50149/500000)⟩, ⟨areaIndex (0,3,9),true,(96991/1000000)⟩, ⟨areaIndex (2,3,7),true,(133487/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(335777/1000000)⟩, ⟨areaIndex (3,4,7),true,(282889/1000000)⟩, ⟨areaIndex (2,3,4),true,(61537/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[13, 84, 76, 15, 105, 40, 32],⟨areaIndex (0,5,8),true,(147777/1000000)⟩⟩, .regular ⟨.polynomial 41,[43, 84, 11, 37, 2, 41, 36],⟨areaIndex (1,4,7),true,(167053/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[75, 38, 93, 19, 8, 85, 62],⟨areaIndex (1,3,7),true,(119451/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 79, 87, 16, 17, 82, 38],⟨areaIndex (0,4,8),true,(50413/500000)⟩⟩,
   .regular ⟨.polynomial 44,[99, 74, 7, 82, 1, 75, 24],⟨areaIndex (1,4,8),true,(25631/200000)⟩⟩, .regular ⟨.polynomial 45,[113, 34, 13],⟨areaIndex (0,2,3),true,(387153/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[111, 2, 84],⟨areaIndex (0,3,4),true,(143413/500000)⟩⟩, .regular ⟨.polynomial 15,[112, 6, 83],⟨areaIndex (0,3,5),true,(333777/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[106, 5, 16],⟨areaIndex (1,2,3),true,(172969/500000)⟩⟩, .regular ⟨.polynomial 47,[107, 7, 94],⟨areaIndex (1,2,4),true,(353053/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[103, 5, 88],⟨areaIndex (1,3,4),true,(62831/200000)⟩⟩, .regular ⟨.polynomial 18,[15, 95, 89],⟨areaIndex (2,3,4),true,(77071/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(77071/250000)⟩, ⟨areaIndex (1,3,4),true,(62831/200000)⟩, ⟨areaIndex (1,2,4),true,(353053/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(172969/500000)⟩, ⟨areaIndex (0,3,5),true,(333777/1000000)⟩, ⟨areaIndex (0,3,4),true,(143413/500000)⟩,
   ⟨areaIndex (0,2,3),true,(387153/1000000)⟩, ⟨areaIndex (1,4,8),true,(25631/200000)⟩, ⟨areaIndex (0,4,8),true,(50413/500000)⟩,
   ⟨areaIndex (1,3,7),true,(119451/1000000)⟩, ⟨areaIndex (1,4,7),true,(167053/1000000)⟩, ⟨areaIndex (0,5,8),true,(147777/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[97, 95, 14],⟨areaIndex (2,4,5),true,(74341/200000)⟩⟩, .regular ⟨.polynomial 20,[96, 94, 13],⟨areaIndex (2,5,8),true,(10947/31250)⟩⟩,
   .support 48 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [28, 81] ⟨areaIndex (0,8,9),true,(50361/500000)⟩, .support 22 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [27, 79] ⟨areaIndex (1,8,9),true,(71051/500000)⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (1,2,5),true,(172969/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(172929/250000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(125659/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[84, 27, 16, 117, 134, 34, 12],⟨areaIndex (0,4,7),true,(89377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[84, 100, 111, 118, 136, 14, 27],⟨areaIndex (0,3,7),true,(165749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[85, 101, 112, 119, 44, 35, 6],⟨areaIndex (0,7,8),true,(144213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[86, 102, 113, 120, 115, 26, 94],⟨areaIndex (3,7,8),true,(49183/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 101, 107, 27, 4],⟨areaIndex (2,3,8),false,(88459/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(88459/200000)⟩, ⟨areaIndex (3,7,8),true,(49183/500000)⟩, ⟨areaIndex (0,7,8),true,(144213/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(165749/1000000)⟩, ⟨areaIndex (0,4,7),true,(89377/500000)⟩, ⟨areaIndex (2,3,4),false,(125659/200000)⟩,
   ⟨areaIndex (2,4,5),false,(172929/250000)⟩, ⟨areaIndex (1,2,5),true,(172969/500000)⟩, ⟨areaIndex (1,8,9),true,(71051/500000)⟩,
   ⟨areaIndex (0,8,9),true,(50361/500000)⟩, ⟨areaIndex (2,5,8),true,(10947/31250)⟩, ⟨areaIndex (2,4,5),true,(74341/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[59, 100, 10, 28, 141, 140, 138],⟨areaIndex (0,1,8),true,(6369/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 27, 108, 110, 15, 8],⟨areaIndex (1,2,7),true,(46989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 28, 109, 111, 14, 43],⟨areaIndex (2,3,7),true,(135123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 29, 110, 112, 62, 106],⟨areaIndex (3,5,7),false,(40663/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 30, 111, 113, 115, 105, 33],⟨areaIndex (3,7,9),true,(95803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 29, 6, 105, 46, 2],⟨areaIndex (2,3,8),true,(24931/200000)⟩⟩,
   .regular ⟨.polynomial 26,[111, 7],⟨areaIndex (2,3,5),true,(87277/125000)⟩⟩, .regular ⟨.polynomial 27,[139, 10, 4],⟨areaIndex (0,2,3),true,(24617/62500)⟩⟩,
   .regular ⟨.polynomial 28,[140, 12, 117],⟨areaIndex (0,2,4),true,(182377/500000)⟩⟩, .regular ⟨.polynomial 29,[141, 11, 114],⟨areaIndex (0,2,8),true,(330213/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 31, 7],⟨areaIndex (1,2,3),true,(43569/125000)⟩⟩, .regular ⟨.polynomial 49,[9, 33, 120],⟨areaIndex (1,2,4),true,(354031/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(354031/1000000)⟩, ⟨areaIndex (1,2,3),true,(43569/125000)⟩, ⟨areaIndex (0,2,8),true,(330213/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(182377/500000)⟩, ⟨areaIndex (0,2,3),true,(24617/62500)⟩, ⟨areaIndex (2,3,5),true,(87277/125000)⟩,
   ⟨areaIndex (2,3,8),true,(24931/200000)⟩, ⟨areaIndex (3,7,9),true,(95803/1000000)⟩, ⟨areaIndex (3,5,7),false,(40663/62500)⟩,
   ⟨areaIndex (2,3,7),true,(135123/1000000)⟩, ⟨areaIndex (1,2,7),true,(46989/500000)⟩, ⟨areaIndex (0,1,8),true,(6369/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[6, 120, 114],⟨areaIndex (2,3,4),true,(62131/200000)⟩⟩, .regular ⟨.polynomial 33,[115, 14, 107],⟨areaIndex (3,4,7),true,(142183/500000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 121, 21, 123, 20],⟨areaIndex (1,2,7),true,(94109/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 122, 8, 124, 21],⟨areaIndex (2,3,7),true,(3391/25000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 112, 145, 127, 16],⟨areaIndex (0,3,9),true,(102373/1000000)⟩⟩, .regular ⟨.polynomial 36,[136, 12, 38, 46, 13],⟨areaIndex (1,3,9),true,(110257/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 119, 129, 121, 23],⟨areaIndex (3,5,9),true,(23423/200000)⟩⟩, .regular ⟨.polynomial 38,[12, 20, 3, 119, 15],⟨areaIndex (2,3,8),true,(15619/125000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 41, 127, 33, 129, 139, 109],⟨areaIndex (4,5,7),true,(10139/50000)⟩⟩, .regular ⟨.polynomial 10,[128, 29, 126, 137, 31, 136, 109],⟨areaIndex (5,7,8),true,(83977/500000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 130, 122, 13, 151, 33, 27],⟨areaIndex (0,5,8),true,(31683/200000)⟩⟩, .regular ⟨.polynomial 41,[36, 130, 9, 30, 44, 34, 82],⟨areaIndex (1,4,7),true,(1517/8000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(1517/8000)⟩, ⟨areaIndex (0,5,8),true,(31683/200000)⟩, ⟨areaIndex (5,7,8),true,(83977/500000)⟩,
   ⟨areaIndex (4,5,7),true,(10139/50000)⟩, ⟨areaIndex (2,3,8),true,(15619/125000)⟩, ⟨areaIndex (3,5,9),true,(23423/200000)⟩,
   ⟨areaIndex (1,3,9),true,(110257/1000000)⟩, ⟨areaIndex (0,3,9),true,(102373/1000000)⟩, ⟨areaIndex (2,3,7),true,(3391/25000)⟩,
   ⟨areaIndex (1,2,7),true,(94109/1000000)⟩, ⟨areaIndex (3,4,7),true,(142183/500000)⟩, ⟨areaIndex (2,3,4),true,(62131/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[19, 31, 139, 17, 6, 131, 108],⟨areaIndex (1,3,7),true,(126501/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 125, 133, 41, 15, 128, 84],⟨areaIndex (0,4,8),true,(105483/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 121, 145, 134, 33, 128, 85],⟨areaIndex (1,4,8),true,(13343/100000)⟩⟩, .regular ⟨.polynomial 45,[159, 30, 11],⟨areaIndex (0,2,3),true,(394389/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[157, 2, 130],⟨areaIndex (0,3,4),true,(291483/1000000)⟩⟩, .regular ⟨.polynomial 15,[158, 6, 129],⟨areaIndex (0,3,5),true,(68883/200000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 5, 14],⟨areaIndex (1,2,3),true,(57/160)⟩⟩, .regular ⟨.polynomial 47,[16, 7, 140],⟨areaIndex (1,2,4),true,(188367/500000)⟩⟩,
   .regular ⟨.polynomial 17,[149, 5, 134],⟨areaIndex (1,3,4),true,(31943/100000)⟩⟩, .regular ⟨.polynomial 18,[13, 141, 135],⟨areaIndex (2,3,4),true,(38869/125000)⟩⟩,
   .regular ⟨.polynomial 19,[143, 141, 13],⟨areaIndex (2,4,5),true,(19439/50000)⟩⟩, .regular ⟨.polynomial 20,[142, 140, 13],⟨areaIndex (2,5,8),true,(176977/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(176977/500000)⟩, ⟨areaIndex (2,4,5),true,(19439/50000)⟩, ⟨areaIndex (2,3,4),true,(38869/125000)⟩,
   ⟨areaIndex (1,3,4),true,(31943/100000)⟩, ⟨areaIndex (1,2,4),true,(188367/500000)⟩, ⟨areaIndex (1,2,3),true,(57/160)⟩,
   ⟨areaIndex (0,3,5),true,(68883/200000)⟩, ⟨areaIndex (0,3,4),true,(291483/1000000)⟩, ⟨areaIndex (0,2,3),true,(394389/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(13343/100000)⟩, ⟨areaIndex (0,4,8),true,(105483/1000000)⟩, ⟨areaIndex (1,3,7),true,(126501/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 48 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [26, 127] ⟨areaIndex (0,8,9),true,(106197/1000000)⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(57/160)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(86131/125000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(30561/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[129, 24, 15, 25, 179, 31, 11],⟨areaIndex (0,4,7),true,(18493/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[129, 145, 156, 26, 181, 13, 24],⟨areaIndex (0,3,7),true,(34097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[130, 146, 157, 27, 41, 32, 5],⟨areaIndex (0,7,8),true,(151133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[131, 147, 158, 28, 160, 23, 139],⟨areaIndex (3,7,8),true,(19771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 146, 152, 24, 4],⟨areaIndex (2,3,8),false,(21261/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[104, 145, 9, 25, 186, 185, 183],⟨areaIndex (0,1,8),true,(63869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 25, 153, 155, 14, 8],⟨areaIndex (1,2,7),true,(98929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 26, 154, 156, 13, 40],⟨areaIndex (2,3,7),true,(68103/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(68103/500000)⟩, ⟨areaIndex (1,2,7),true,(98929/1000000)⟩, ⟨areaIndex (0,1,8),true,(63869/500000)⟩,
   ⟨areaIndex (2,3,8),false,(21261/50000)⟩, ⟨areaIndex (3,7,8),true,(19771/200000)⟩, ⟨areaIndex (0,7,8),true,(151133/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(34097/200000)⟩, ⟨areaIndex (0,4,7),true,(18493/100000)⟩, ⟨areaIndex (2,3,4),false,(30561/50000)⟩,
   ⟨areaIndex (2,4,5),false,(86131/125000)⟩, ⟨areaIndex (1,2,5),true,(57/160)⟩, ⟨areaIndex (0,8,9),true,(106197/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 27, 155, 157, 107, 151],⟨areaIndex (3,5,7),false,(129923/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 28, 156, 158, 160, 150, 30],⟨areaIndex (3,7,9),true,(48127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 28, 6, 150, 43, 2],⟨areaIndex (2,3,8),true,(503/4000)⟩⟩, .regular ⟨.polynomial 26,[156, 7],⟨areaIndex (2,3,5),true,(139741/200000)⟩⟩,
   .regular ⟨.polynomial 27,[184, 10, 4],⟨areaIndex (0,2,3),true,(399691/1000000)⟩⟩, .regular ⟨.polynomial 28,[185, 12, 162],⟨areaIndex (0,2,4),true,(37093/100000)⟩⟩,
   .regular ⟨.polynomial 29,[186, 11, 159],⟨areaIndex (0,2,8),true,(337133/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 30, 7],⟨areaIndex (1,2,3),true,(90409/250000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 32, 165],⟨areaIndex (1,2,4),true,(190777/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 165, 159],⟨areaIndex (2,3,4),true,(1247/4000)⟩⟩,
   .regular ⟨.polynomial 33,[160, 14, 152],⟨areaIndex (3,4,7),true,(56971/200000)⟩⟩, .regular ⟨.polynomial 50,[2, 166, 21, 168, 20],⟨areaIndex (1,2,7),true,(4979/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(4979/50000)⟩, ⟨areaIndex (3,4,7),true,(56971/200000)⟩, ⟨areaIndex (2,3,4),true,(1247/4000)⟩,
   ⟨areaIndex (1,2,4),true,(190777/500000)⟩, ⟨areaIndex (1,2,3),true,(90409/250000)⟩, ⟨areaIndex (0,2,8),true,(337133/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(37093/100000)⟩, ⟨areaIndex (0,2,3),true,(399691/1000000)⟩, ⟨areaIndex (2,3,5),true,(139741/200000)⟩,
   ⟨areaIndex (2,3,8),true,(503/4000)⟩, ⟨areaIndex (3,7,9),true,(48127/500000)⟩, ⟨areaIndex (3,5,7),false,(129923/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 2,[2, 167, 8, 169, 21],⟨areaIndex (2,3,7),true,(136379/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 157, 190, 172, 16],⟨areaIndex (0,3,9),true,(26939/250000)⟩⟩,
   .regular ⟨.polynomial 36,[181, 12, 37, 43, 13],⟨areaIndex (1,3,9),true,(56359/500000)⟩⟩, .regular ⟨.polynomial 37,[11, 164, 174, 166, 23],⟨areaIndex (3,5,9),true,(120461/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 20, 3, 164, 15],⟨areaIndex (2,3,8),true,(125849/1000000)⟩⟩, .regular ⟨.polynomial 6,[30, 40, 172, 32, 174, 184, 154],⟨areaIndex (4,5,7),true,(210999/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[173, 183, 171, 185, 30, 41, 155],⟨areaIndex (5,7,8),true,(34259/200000)⟩⟩, .regular ⟨.polynomial 40,[37, 175, 167, 13, 196, 32, 27],⟨areaIndex (0,5,8),true,(167997/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[35, 175, 9, 30, 43, 33, 127],⟨areaIndex (1,4,7),true,(198861/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 31, 184, 17, 6, 176, 153],⟨areaIndex (1,3,7),true,(128163/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 170, 178, 40, 15, 173, 129],⟨areaIndex (0,4,8),true,(26979/250000)⟩⟩, .regular ⟨.polynomial 51,[15, 166, 190, 179, 33, 173, 130],⟨areaIndex (1,4,8),true,(135829/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(135829/1000000)⟩, ⟨areaIndex (0,4,8),true,(26979/250000)⟩, ⟨areaIndex (1,3,7),true,(128163/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(198861/1000000)⟩, ⟨areaIndex (0,5,8),true,(167997/1000000)⟩, ⟨areaIndex (5,7,8),true,(34259/200000)⟩,
   ⟨areaIndex (4,5,7),true,(210999/1000000)⟩, ⟨areaIndex (2,3,8),true,(125849/1000000)⟩, ⟨areaIndex (3,5,9),true,(120461/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(56359/500000)⟩, ⟨areaIndex (0,3,9),true,(26939/250000)⟩, ⟨areaIndex (2,3,7),true,(136379/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[204, 30, 11],⟨areaIndex (0,2,3),true,(49983/125000)⟩⟩, .regular ⟨.polynomial 46,[202, 2, 175],⟨areaIndex (0,3,4),true,(73479/250000)⟩⟩,
   .regular ⟨.polynomial 15,[203, 6, 174],⟨areaIndex (0,3,5),true,(353997/1000000)⟩⟩, .regular ⟨.polynomial 16,[15, 5, 14],⟨areaIndex (1,2,3),true,(182061/500000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 7, 185],⟨areaIndex (1,2,4),true,(391441/1000000)⟩⟩, .regular ⟨.polynomial 17,[194, 5, 179],⟨areaIndex (1,3,4),true,(321829/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 186, 180],⟨areaIndex (2,3,4),true,(311849/1000000)⟩⟩, .regular ⟨.polynomial 19,[188, 186, 13],⟨areaIndex (2,4,5),true,(396999/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[187, 185, 13],⟨areaIndex (2,5,8),true,(71459/200000)⟩⟩, .support 48 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [26, 172] ⟨areaIndex (0,8,9),true,(108423/1000000)⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(182061/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(688151/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(688151/1000000)⟩, ⟨areaIndex (1,2,5),true,(182061/500000)⟩, ⟨areaIndex (0,8,9),true,(108423/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(71459/200000)⟩, ⟨areaIndex (2,4,5),true,(396999/1000000)⟩, ⟨areaIndex (2,3,4),true,(311849/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(321829/1000000)⟩, ⟨areaIndex (1,2,4),true,(391441/1000000)⟩, ⟨areaIndex (1,2,3),true,(182061/500000)⟩,
   ⟨areaIndex (0,3,5),true,(353997/1000000)⟩, ⟨areaIndex (0,3,4),true,(73479/250000)⟩, ⟨areaIndex (0,2,3),true,(49983/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(603001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[174, 24, 15, 25, 224, 31, 11],⟨areaIndex (0,4,7),true,(11799/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[174, 190, 201, 26, 226, 13, 24],⟨areaIndex (0,3,7),true,(87449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[175, 191, 202, 27, 41, 32, 5],⟨areaIndex (0,7,8),true,(153877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[176, 192, 203, 28, 205, 23, 184],⟨areaIndex (3,7,8),true,(4951/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 191, 197, 24, 4],⟨areaIndex (2,3,8),false,(417001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[149, 190, 9, 25, 231, 230, 228],⟨areaIndex (0,1,8),true,(64033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 25, 198, 200, 14, 8],⟨areaIndex (1,2,7),true,(10211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 26, 199, 201, 13, 40],⟨areaIndex (2,3,7),true,(136571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 27, 200, 202, 152, 196],⟨areaIndex (3,5,7),false,(649279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 28, 201, 203, 205, 195, 30],⟨areaIndex (3,7,9),true,(96711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 28, 6, 195, 43, 2],⟨areaIndex (2,3,8),true,(126119/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(126119/1000000)⟩, ⟨areaIndex (3,7,9),true,(96711/1000000)⟩, ⟨areaIndex (3,5,7),false,(649279/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(136571/1000000)⟩, ⟨areaIndex (1,2,7),true,(10211/100000)⟩, ⟨areaIndex (0,1,8),true,(64033/500000)⟩,
   ⟨areaIndex (2,3,8),false,(417001/1000000)⟩, ⟨areaIndex (3,7,8),true,(4951/50000)⟩, ⟨areaIndex (0,7,8),true,(153877/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(87449/500000)⟩, ⟨areaIndex (0,4,7),true,(11799/62500)⟩, ⟨areaIndex (2,3,4),false,(603001/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[201, 7],⟨areaIndex (2,3,5),true,(69887/100000)⟩⟩, .regular ⟨.polynomial 27,[229, 10, 4],⟨areaIndex (0,2,3),true,(404469/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[230, 12, 207],⟨areaIndex (0,2,4),true,(5856/15625)⟩⟩, .regular ⟨.polynomial 29,[231, 11, 204],⟨areaIndex (0,2,8),true,(339877/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 30, 7],⟨areaIndex (1,2,3),true,(91711/250000)⟩⟩, .regular ⟨.polynomial 49,[9, 32, 210],⟨areaIndex (1,2,4),true,(393971/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 210, 204],⟨areaIndex (2,3,4),true,(312119/1000000)⟩⟩, .regular ⟨.polynomial 33,[205, 14, 197],⟨areaIndex (3,4,7),true,(14251/50000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 211, 21, 213, 20],⟨areaIndex (1,2,7),true,(25613/250000)⟩⟩, .regular ⟨.polynomial 2,[2, 212, 8, 214, 21],⟨areaIndex (2,3,7),true,(136629/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 202, 235, 217, 16],⟨areaIndex (0,3,9),true,(55473/500000)⟩⟩, .regular ⟨.polynomial 36,[226, 12, 37, 43, 13],⟨areaIndex (1,3,9),true,(28541/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(28541/250000)⟩, ⟨areaIndex (0,3,9),true,(55473/500000)⟩, ⟨areaIndex (2,3,7),true,(136629/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(25613/250000)⟩, ⟨areaIndex (3,4,7),true,(14251/50000)⟩, ⟨areaIndex (2,3,4),true,(312119/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(393971/1000000)⟩, ⟨areaIndex (1,2,3),true,(91711/250000)⟩, ⟨areaIndex (0,2,8),true,(339877/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(5856/15625)⟩, ⟨areaIndex (0,2,3),true,(404469/1000000)⟩, ⟨areaIndex (2,3,5),true,(69887/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[11, 209, 219, 211, 23],⟨areaIndex (3,5,9),true,(122129/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 20, 3, 209, 15],⟨areaIndex (2,3,8),true,(126153/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 40, 217, 32, 219, 229, 199],⟨areaIndex (4,5,7),true,(213997/1000000)⟩⟩, .regular ⟨.polynomial 52,[218, 228, 216, 230, 30, 41, 200],⟨areaIndex (5,7,8),true,(2161/12500)⟩⟩,
   .regular ⟨.polynomial 53,[160, 223, 227, 14, 247, 6, 201],⟨areaIndex (0,7,9),true,(51483/500000)⟩⟩, .regular ⟨.polynomial 40,[38, 221, 213, 14, 242, 33, 28],⟨areaIndex (0,5,8),true,(173627/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[36, 221, 10, 31, 44, 34, 173],⟨areaIndex (1,4,7),true,(636/3125)⟩⟩, .regular ⟨.polynomial 42,[20, 32, 230, 18, 7, 222, 199],⟨areaIndex (1,3,7),true,(129417/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 216, 224, 41, 16, 219, 175],⟨areaIndex (0,4,8),true,(4383/40000)⟩⟩, .regular ⟨.polynomial 51,[16, 212, 236, 225, 34, 219, 176],⟨areaIndex (1,4,8),true,(13717/100000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 233, 237, 222, 35, 23, 207],⟨areaIndex (5,7,9),true,(48849/200000)⟩⟩, .regular ⟨.polynomial 45,[251, 32, 13],⟨areaIndex (0,2,3),true,(404527/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(404527/1000000)⟩, ⟨areaIndex (5,7,9),true,(48849/200000)⟩, ⟨areaIndex (1,4,8),true,(13717/100000)⟩,
   ⟨areaIndex (0,4,8),true,(4383/40000)⟩, ⟨areaIndex (1,3,7),true,(129417/1000000)⟩, ⟨areaIndex (1,4,7),true,(636/3125)⟩,
   ⟨areaIndex (0,5,8),true,(173627/1000000)⟩, ⟨areaIndex (0,7,9),true,(51483/500000)⟩, ⟨areaIndex (5,7,8),true,(2161/12500)⟩,
   ⟨areaIndex (4,5,7),true,(213997/1000000)⟩, ⟨areaIndex (2,3,8),true,(126153/1000000)⟩, ⟨areaIndex (3,5,9),true,(122129/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 55,[252, 7, 224],⟨areaIndex (0,2,9),true,(144483/500000)⟩⟩, .regular ⟨.polynomial 46,[250, 4, 223],⟨areaIndex (0,3,4),true,(11823/40000)⟩⟩,
   .regular ⟨.polynomial 15,[251, 8, 222],⟨areaIndex (0,3,5),true,(359627/1000000)⟩⟩, .regular ⟨.polynomial 16,[18, 7, 17],⟨areaIndex (1,2,3),true,(184249/500000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 9, 233],⟨areaIndex (1,2,4),true,(99743/250000)⟩⟩, .regular ⟨.polynomial 17,[242, 7, 227],⟨areaIndex (1,3,4),true,(32317/100000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 234, 228],⟨areaIndex (2,3,4),true,(312153/1000000)⟩⟩, .regular ⟨.polynomial 19,[236, 234, 16],⟨areaIndex (2,4,5),true,(399997/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[235, 233, 16],⟨areaIndex (2,5,8),true,(2243/6250)⟩⟩, .regular ⟨.polynomial 56,[236, 233, 10],⟨areaIndex (2,5,9),true,(86049/200000)⟩⟩,
   .support 48 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (1023/1000)⟩ [30, 221] ⟨areaIndex (0,8,9),true,(21861/200000)⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (1,2,5),true,(184249/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(184249/500000)⟩, ⟨areaIndex (0,8,9),true,(21861/200000)⟩, ⟨areaIndex (2,5,9),true,(86049/200000)⟩,
   ⟨areaIndex (2,5,8),true,(2243/6250)⟩, ⟨areaIndex (2,4,5),true,(399997/1000000)⟩, ⟨areaIndex (2,3,4),true,(312153/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32317/100000)⟩, ⟨areaIndex (1,2,4),true,(99743/250000)⟩, ⟨areaIndex (1,2,3),true,(184249/500000)⟩,
   ⟨areaIndex (0,3,5),true,(359627/1000000)⟩, ⟨areaIndex (0,3,4),true,(11823/40000)⟩, ⟨areaIndex (0,2,9),true,(144483/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(687847/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(600003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[224, 234, 20, 263, 13, 245, 4],⟨areaIndex (2,8,9),true,(150069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[224, 29, 19, 30, 274, 36, 13],⟨areaIndex (0,4,7),true,(191179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[224, 240, 251, 31, 276, 16, 29],⟨areaIndex (0,3,7),true,(177773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[225, 241, 252, 32, 46, 37, 6],⟨areaIndex (0,7,8),true,(77499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[226, 242, 253, 33, 255, 28, 234],⟨areaIndex (3,7,8),true,(3963/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[5, 241, 247, 29, 5],⟨areaIndex (2,3,8),false,(414003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[199, 240, 11, 30, 281, 280, 278],⟨areaIndex (0,1,8),true,(128221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 30, 248, 250, 16, 9],⟨areaIndex (1,2,7),true,(20753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 31, 249, 251, 15, 45],⟨areaIndex (2,3,7),true,(68347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 32, 250, 252, 202, 246],⟨areaIndex (3,5,7),false,(324583/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(324583/500000)⟩, ⟨areaIndex (2,3,7),true,(68347/500000)⟩, ⟨areaIndex (1,2,7),true,(20753/200000)⟩,
   ⟨areaIndex (0,1,8),true,(128221/1000000)⟩, ⟨areaIndex (2,3,8),false,(414003/1000000)⟩, ⟨areaIndex (3,7,8),true,(3963/40000)⟩,
   ⟨areaIndex (0,7,8),true,(77499/500000)⟩, ⟨areaIndex (0,3,7),true,(177773/1000000)⟩, ⟨areaIndex (0,4,7),true,(191179/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(150069/1000000)⟩, ⟨areaIndex (2,3,4),false,(600003/1000000)⟩, ⟨areaIndex (2,4,5),false,(687847/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 33, 251, 253, 255, 245, 35],⟨areaIndex (3,7,9),true,(48469/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 33, 6, 245, 48, 2],⟨areaIndex (2,3,8),true,(126243/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[251, 7],⟨areaIndex (2,3,5),true,(27957/40000)⟩⟩, .regular ⟨.polynomial 27,[279, 10, 4],⟨areaIndex (0,2,3),true,(407467/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[280, 12, 257],⟨areaIndex (0,2,4),true,(377179/1000000)⟩⟩, .regular ⟨.polynomial 29,[281, 11, 254],⟨areaIndex (0,2,8),true,(170499/500000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 34, 7],⟨areaIndex (1,2,3),true,(92469/250000)⟩⟩, .regular ⟨.polynomial 49,[9, 36, 260],⟨areaIndex (1,2,4),true,(80057/200000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 260, 254],⟨areaIndex (2,3,4),true,(312243/1000000)⟩⟩, .regular ⟨.polynomial 33,[255, 14, 247],⟨areaIndex (3,4,7),true,(11403/40000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 261, 22, 263, 21],⟨areaIndex (1,2,7),true,(51971/500000)⟩⟩, .regular ⟨.polynomial 2,[2, 262, 8, 264, 22],⟨areaIndex (2,3,7),true,(68357/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(68357/500000)⟩, ⟨areaIndex (1,2,7),true,(51971/500000)⟩, ⟨areaIndex (3,4,7),true,(11403/40000)⟩,
   ⟨areaIndex (2,3,4),true,(312243/1000000)⟩, ⟨areaIndex (1,2,4),true,(80057/200000)⟩, ⟨areaIndex (1,2,3),true,(92469/250000)⟩,
   ⟨areaIndex (0,2,8),true,(170499/500000)⟩, ⟨areaIndex (0,2,4),true,(377179/1000000)⟩, ⟨areaIndex (0,2,3),true,(407467/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(27957/40000)⟩, ⟨areaIndex (2,3,8),true,(126243/1000000)⟩, ⟨areaIndex (3,7,9),true,(48469/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[8, 252, 285, 267, 16],⟨areaIndex (0,3,9),true,(56211/500000)⟩⟩, .regular ⟨.polynomial 36,[276, 12, 41, 48, 13],⟨areaIndex (1,3,9),true,(114961/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 259, 269, 261, 24],⟨areaIndex (3,5,9),true,(122747/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 20, 3, 259, 15],⟨areaIndex (2,3,8),true,(63127/500000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 256, 289, 25, 20],⟨areaIndex (0,8,9),true,(110311/1000000)⟩⟩, .regular ⟨.polynomial 6,[33, 45, 268, 35, 270, 280, 250],⟨areaIndex (4,5,7),true,(215573/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[269, 279, 267, 281, 33, 46, 251],⟨areaIndex (5,7,8),true,(173899/1000000)⟩⟩, .regular ⟨.polynomial 53,[211, 274, 278, 15, 298, 7, 252],⟨areaIndex (0,7,9),true,(103419/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 272, 264, 15, 293, 36, 30],⟨areaIndex (0,5,8),true,(176203/1000000)⟩⟩, .regular ⟨.polynomial 41,[39, 272, 11, 33, 49, 37, 224],⟨areaIndex (1,4,7),true,(206031/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 34, 281, 19, 8, 273, 250],⟨areaIndex (1,3,7),true,(130101/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 267, 275, 44, 17, 270, 226],⟨areaIndex (0,4,8),true,(110513/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(110513/1000000)⟩, ⟨areaIndex (1,3,7),true,(130101/1000000)⟩, ⟨areaIndex (1,4,7),true,(206031/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(176203/1000000)⟩, ⟨areaIndex (0,7,9),true,(103419/1000000)⟩, ⟨areaIndex (5,7,8),true,(173899/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(215573/1000000)⟩, ⟨areaIndex (0,8,9),true,(110311/1000000)⟩, ⟨areaIndex (2,3,8),true,(63127/500000)⟩,
   ⟨areaIndex (3,5,9),true,(122747/1000000)⟩, ⟨areaIndex (1,3,9),true,(114961/1000000)⟩, ⟨areaIndex (0,3,9),true,(56211/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 51,[17, 263, 287, 276, 36, 270, 227],⟨areaIndex (1,4,8),true,(13793/100000)⟩⟩, .regular ⟨.polynomial 54,[22, 284, 288, 273, 37, 24, 258],⟨areaIndex (5,7,9),true,(245043/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[302, 33, 14],⟨areaIndex (0,2,3),true,(407487/1000000)⟩⟩, .regular ⟨.polynomial 55,[303, 7, 275],⟨areaIndex (0,2,9),true,(289419/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[301, 4, 274],⟨areaIndex (0,3,4),true,(296513/1000000)⟩⟩, .regular ⟨.polynomial 15,[302, 8, 273],⟨areaIndex (0,3,5),true,(362203/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 7, 18],⟨areaIndex (1,2,3),true,(370757/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 9, 284],⟨areaIndex (1,2,4),true,(402973/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[293, 7, 278],⟨areaIndex (1,3,4),true,(32393/100000)⟩⟩, .regular ⟨.polynomial 18,[17, 285, 279],⟨areaIndex (2,3,4),true,(156127/500000)⟩⟩,
   .regular ⟨.polynomial 19,[287, 285, 16],⟨areaIndex (2,4,5),true,(401573/1000000)⟩⟩, .regular ⟨.polynomial 20,[286, 284, 16],⟨areaIndex (2,5,8),true,(359899/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(359899/1000000)⟩, ⟨areaIndex (2,4,5),true,(401573/1000000)⟩, ⟨areaIndex (2,3,4),true,(156127/500000)⟩,
   ⟨areaIndex (1,3,4),true,(32393/100000)⟩, ⟨areaIndex (1,2,4),true,(402973/1000000)⟩, ⟨areaIndex (1,2,3),true,(370757/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(362203/1000000)⟩, ⟨areaIndex (0,3,4),true,(296513/1000000)⟩, ⟨areaIndex (0,2,9),true,(289419/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(407487/1000000)⟩, ⟨areaIndex (5,7,9),true,(245043/1000000)⟩, ⟨areaIndex (1,4,8),true,(13793/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 56,[287, 284, 10],⟨areaIndex (2,5,9),true,(431043/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(370757/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(343873/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(598427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[274, 284, 19, 313, 12, 295, 3],⟨areaIndex (2,8,9),true,(150203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[274, 29, 18, 30, 324, 36, 12],⟨areaIndex (0,4,7),true,(192541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[274, 290, 301, 31, 326, 15, 29],⟨areaIndex (0,3,7),true,(179251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[275, 291, 302, 32, 46, 37, 26],⟨areaIndex (0,7,8),true,(15587/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[276, 292, 303, 33, 305, 28, 284],⟨areaIndex (3,7,8),true,(49547/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[5, 291, 297, 29, 5],⟨areaIndex (2,3,8),false,(412427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[249, 290, 10, 30, 331, 330, 328],⟨areaIndex (0,1,8),true,(128321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 29, 298, 300, 15, 9],⟨areaIndex (1,2,7),true,(104627/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(104627/1000000)⟩, ⟨areaIndex (0,1,8),true,(128321/1000000)⟩, ⟨areaIndex (2,3,8),false,(412427/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(49547/500000)⟩, ⟨areaIndex (0,7,8),true,(15587/100000)⟩, ⟨areaIndex (0,3,7),true,(179251/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(192541/1000000)⟩, ⟨areaIndex (2,8,9),true,(150203/1000000)⟩, ⟨areaIndex (2,3,4),false,(598427/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(343873/500000)⟩, ⟨areaIndex (1,2,5),true,(370757/1000000)⟩, ⟨areaIndex (2,5,9),true,(431043/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 30, 299, 301, 14, 45],⟨areaIndex (2,3,7),true,(4273/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 31, 300, 302, 252, 296],⟨areaIndex (3,5,7),false,(81141/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 32, 301, 303, 305, 295, 35],⟨areaIndex (3,7,9),true,(48511/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 32, 6, 295, 48, 2],⟨areaIndex (2,3,8),true,(25257/200000)⟩⟩,
   .regular ⟨.polynomial 26,[301, 7],⟨areaIndex (2,3,5),true,(10921/15625)⟩⟩, .regular ⟨.polynomial 27,[329, 10, 4],⟨areaIndex (0,2,3),true,(408987/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[330, 12, 307],⟨areaIndex (0,2,4),true,(378541/1000000)⟩⟩, .regular ⟨.polynomial 29,[331, 11, 304],⟨areaIndex (0,2,8),true,(34187/100000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 33, 7],⟨areaIndex (1,2,3),true,(46433/125000)⟩⟩, .regular ⟨.polynomial 49,[9, 35, 310],⟨areaIndex (1,2,4),true,(201829/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 310, 304],⟨areaIndex (2,3,4),true,(62457/200000)⟩⟩, .regular ⟨.polynomial 33,[305, 14, 297],⟨areaIndex (3,4,7),true,(142547/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(142547/500000)⟩, ⟨areaIndex (2,3,4),true,(62457/200000)⟩, ⟨areaIndex (1,2,4),true,(201829/500000)⟩,
   ⟨areaIndex (1,2,3),true,(46433/125000)⟩, ⟨areaIndex (0,2,8),true,(34187/100000)⟩, ⟨areaIndex (0,2,4),true,(378541/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(408987/1000000)⟩, ⟨areaIndex (2,3,5),true,(10921/15625)⟩, ⟨areaIndex (2,3,8),true,(25257/200000)⟩,
   ⟨areaIndex (3,7,9),true,(48511/500000)⟩, ⟨areaIndex (3,5,7),false,(81141/125000)⟩, ⟨areaIndex (2,3,7),true,(4273/31250)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 50,[2, 311, 22, 313, 21],⟨areaIndex (1,2,7),true,(104719/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 312, 8, 314, 22],⟨areaIndex (2,3,7),true,(68371/500000)⟩⟩,
   .regular ⟨.polynomial 36,[325, 11, 39, 47, 12],⟨areaIndex (1,3,9),true,(115299/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 308, 318, 310, 23],⟨areaIndex (3,5,9),true,(123073/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 19, 2, 308, 14],⟨areaIndex (2,3,8),true,(126289/1000000)⟩⟩, .regular ⟨.polynomial 57,[9, 305, 338, 24, 19],⟨areaIndex (0,8,9),true,(110959/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 43, 317, 33, 319, 329, 299],⟨areaIndex (4,5,7),true,(216429/1000000)⟩⟩, .regular ⟨.polynomial 52,[318, 328, 316, 330, 31, 44, 300],⟨areaIndex (5,7,8),true,(21811/125000)⟩⟩,
   .regular ⟨.polynomial 53,[260, 323, 327, 14, 347, 6, 301],⟨areaIndex (0,7,9),true,(51823/500000)⟩⟩, .regular ⟨.polynomial 40,[39, 321, 313, 14, 342, 34, 29],⟨areaIndex (0,5,8),true,(44381/250000)⟩⟩,
   .regular ⟨.polynomial 41,[37, 321, 10, 32, 47, 35, 273],⟨areaIndex (1,4,7),true,(41471/200000)⟩⟩, .regular ⟨.polynomial 42,[20, 33, 330, 18, 8, 322, 299],⟨areaIndex (1,3,7),true,(2038/15625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(2038/15625)⟩, ⟨areaIndex (1,4,7),true,(41471/200000)⟩, ⟨areaIndex (0,5,8),true,(44381/250000)⟩,
   ⟨areaIndex (0,7,9),true,(51823/500000)⟩, ⟨areaIndex (5,7,8),true,(21811/125000)⟩, ⟨areaIndex (4,5,7),true,(216429/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(110959/1000000)⟩, ⟨areaIndex (2,3,8),true,(126289/1000000)⟩, ⟨areaIndex (3,5,9),true,(123073/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(115299/1000000)⟩, ⟨areaIndex (2,3,7),true,(68371/500000)⟩, ⟨areaIndex (1,2,7),true,(104719/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[17, 316, 324, 42, 16, 319, 275],⟨areaIndex (0,4,8),true,(55503/500000)⟩⟩, .regular ⟨.polynomial 51,[16, 312, 336, 325, 35, 319, 276],⟨areaIndex (1,4,8),true,(34581/250000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 333, 337, 322, 36, 23, 307],⟨areaIndex (5,7,9),true,(61359/250000)⟩⟩, .regular ⟨.polynomial 55,[351, 6, 323],⟨areaIndex (0,2,9),true,(144823/500000)⟩⟩,
   .regular ⟨.polynomial 46,[349, 3, 322],⟨areaIndex (0,3,4),true,(148503/500000)⟩⟩, .regular ⟨.polynomial 15,[350, 7, 321],⟨areaIndex (0,3,5),true,(90881/250000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 6, 16],⟨areaIndex (1,2,3),true,(371893/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 8, 332],⟨areaIndex (1,2,4),true,(202537/500000)⟩⟩,
   .regular ⟨.polynomial 17,[341, 6, 326],⟨areaIndex (1,3,4),true,(81081/250000)⟩⟩, .regular ⟨.polynomial 18,[16, 333, 327],⟨areaIndex (2,3,4),true,(312289/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[335, 333, 15],⟨areaIndex (2,4,5),true,(402429/1000000)⟩⟩, .regular ⟨.polynomial 20,[334, 332, 15],⟨areaIndex (2,5,8),true,(45061/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(45061/125000)⟩, ⟨areaIndex (2,4,5),true,(402429/1000000)⟩, ⟨areaIndex (2,3,4),true,(312289/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(81081/250000)⟩, ⟨areaIndex (1,2,4),true,(202537/500000)⟩, ⟨areaIndex (1,2,3),true,(371893/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(90881/250000)⟩, ⟨areaIndex (0,3,4),true,(148503/500000)⟩, ⟨areaIndex (0,2,9),true,(144823/500000)⟩,
   ⟨areaIndex (5,7,9),true,(61359/250000)⟩, ⟨areaIndex (1,4,8),true,(34581/250000)⟩, ⟨areaIndex (0,4,8),true,(55503/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 56,[335, 332, 9],⟨areaIndex (2,5,9),true,(107859/250000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(371893/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(687711/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(597571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[322, 332, 18, 361, 12, 343, 3],⟨areaIndex (2,8,9),true,(150269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[322, 27, 17, 28, 372, 34, 12],⟨areaIndex (0,4,7),true,(193267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[322, 338, 349, 29, 43, 34, 24],⟨areaIndex (0,7,8),true,(78229/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[323, 339, 350, 30, 352, 26, 331],⟨areaIndex (3,7,8),true,(991/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 338, 344, 27, 4],⟨areaIndex (2,3,8),false,(411571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[296, 337, 9, 28, 378, 377, 375],⟨areaIndex (0,1,8),true,(128379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 27, 345, 347, 14, 8],⟨areaIndex (1,2,7),true,(10507/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 28, 346, 348, 13, 42],⟨areaIndex (2,3,7),true,(547/4000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(547/4000)⟩, ⟨areaIndex (1,2,7),true,(10507/100000)⟩, ⟨areaIndex (0,1,8),true,(128379/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(411571/1000000)⟩, ⟨areaIndex (3,7,8),true,(991/10000)⟩, ⟨areaIndex (0,7,8),true,(78229/500000)⟩,
   ⟨areaIndex (0,4,7),true,(193267/1000000)⟩, ⟨areaIndex (2,8,9),true,(150269/1000000)⟩, ⟨areaIndex (2,3,4),false,(597571/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(687711/1000000)⟩, ⟨areaIndex (1,2,5),true,(371893/1000000)⟩, ⟨areaIndex (2,5,9),true,(107859/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 29, 347, 349, 299, 343],⟨areaIndex (3,5,7),false,(129823/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 30, 348, 350, 352, 342, 33],⟨areaIndex (3,7,9),true,(48533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 30, 6, 342, 45, 2],⟨areaIndex (2,3,8),true,(126299/1000000)⟩⟩, .regular ⟨.polynomial 26,[348, 7],⟨areaIndex (2,3,5),true,(13979/20000)⟩⟩,
   .regular ⟨.polynomial 28,[376, 10, 353],⟨areaIndex (0,2,4),true,(379267/1000000)⟩⟩, .regular ⟨.polynomial 29,[377, 10, 350],⟨areaIndex (0,2,8),true,(171229/500000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 30, 6],⟨areaIndex (1,2,3),true,(93063/250000)⟩⟩, .regular ⟨.polynomial 49,[8, 32, 356],⟨areaIndex (1,2,4),true,(16217/40000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 356, 350],⟨areaIndex (2,3,4),true,(312299/1000000)⟩⟩, .regular ⟨.polynomial 33,[351, 13, 343],⟨areaIndex (3,4,7),true,(2851/10000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 357, 20, 359, 19],⟨areaIndex (1,2,7),true,(105117/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 358, 7, 360, 20],⟨areaIndex (2,3,7),true,(8547/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(8547/62500)⟩, ⟨areaIndex (1,2,7),true,(105117/1000000)⟩, ⟨areaIndex (3,4,7),true,(2851/10000)⟩,
   ⟨areaIndex (2,3,4),true,(312299/1000000)⟩, ⟨areaIndex (1,2,4),true,(16217/40000)⟩, ⟨areaIndex (1,2,3),true,(93063/250000)⟩,
   ⟨areaIndex (0,2,8),true,(171229/500000)⟩, ⟨areaIndex (0,2,4),true,(379267/1000000)⟩, ⟨areaIndex (2,3,5),true,(13979/20000)⟩,
   ⟨areaIndex (2,3,8),true,(126299/1000000)⟩, ⟨areaIndex (3,7,9),true,(48533/500000)⟩, ⟨areaIndex (3,5,7),false,(129823/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[371, 10, 36, 44, 11],⟨areaIndex (1,3,9),true,(11547/100000)⟩⟩, .regular ⟨.polynomial 37,[9, 354, 364, 356, 21],⟨areaIndex (3,5,9),true,(123251/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 18, 2, 354, 13],⟨areaIndex (2,3,8),true,(126301/1000000)⟩⟩, .regular ⟨.polynomial 57,[9, 351, 384, 22, 18],⟨areaIndex (0,8,9),true,(55669/500000)⟩⟩,
   .regular ⟨.polynomial 6,[29, 40, 363, 31, 365, 375, 345],⟨areaIndex (4,5,7),true,(54217/250000)⟩⟩, .regular ⟨.polynomial 52,[364, 374, 362, 376, 29, 41, 346],⟨areaIndex (5,7,8),true,(87397/500000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 366, 358, 13, 387, 31, 26],⟨areaIndex (0,5,8),true,(17823/100000)⟩⟩, .regular ⟨.polynomial 41,[34, 366, 9, 29, 43, 32, 318],⟨areaIndex (1,4,7),true,(26003/125000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 30, 375, 16, 7, 367, 344],⟨areaIndex (1,3,7),true,(130599/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 361, 369, 39, 15, 364, 320],⟨areaIndex (0,4,8),true,(27819/250000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 357, 381, 370, 32, 364, 321],⟨areaIndex (1,4,8),true,(138521/1000000)⟩⟩, .regular ⟨.polynomial 46,[392, 1, 365],⟨areaIndex (0,3,4),true,(74319/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(74319/250000)⟩, ⟨areaIndex (1,4,8),true,(138521/1000000)⟩, ⟨areaIndex (0,4,8),true,(27819/250000)⟩,
   ⟨areaIndex (1,3,7),true,(130599/1000000)⟩, ⟨areaIndex (1,4,7),true,(26003/125000)⟩, ⟨areaIndex (0,5,8),true,(17823/100000)⟩,
   ⟨areaIndex (5,7,8),true,(87397/500000)⟩, ⟨areaIndex (4,5,7),true,(54217/250000)⟩, ⟨areaIndex (0,8,9),true,(55669/500000)⟩,
   ⟨areaIndex (2,3,8),true,(126301/1000000)⟩, ⟨areaIndex (3,5,9),true,(123251/1000000)⟩, ⟨areaIndex (1,3,9),true,(11547/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 15,[393, 5, 364],⟨areaIndex (0,3,5),true,(36423/100000)⟩⟩, .regular ⟨.polynomial 16,[14, 4, 13],⟨areaIndex (1,2,3),true,(93117/250000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 6, 375],⟨areaIndex (1,2,4),true,(406141/1000000)⟩⟩, .regular ⟨.polynomial 17,[384, 4, 369],⟨areaIndex (1,3,4),true,(324521/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 376, 370],⟨areaIndex (2,3,4),true,(312301/1000000)⟩⟩, .regular ⟨.polynomial 19,[378, 376, 12],⟨areaIndex (2,4,5),true,(100717/250000)⟩⟩,
   .regular ⟨.polynomial 20,[377, 375, 12],⟨areaIndex (2,5,8),true,(180397/500000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(93117/250000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(687699/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(149283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[363, 22, 13, 23, 413, 29, 10],⟨areaIndex (0,4,7),true,(12103/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[363, 379, 390, 24, 37, 29, 19],⟨areaIndex (0,7,8),true,(156817/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(156817/1000000)⟩, ⟨areaIndex (0,4,7),true,(12103/62500)⟩, ⟨areaIndex (2,3,4),false,(149283/250000)⟩,
   ⟨areaIndex (2,4,5),false,(687699/1000000)⟩, ⟨areaIndex (1,2,5),true,(93117/250000)⟩, ⟨areaIndex (2,5,8),true,(180397/500000)⟩,
   ⟨areaIndex (2,4,5),true,(100717/250000)⟩, ⟨areaIndex (2,3,4),true,(312301/1000000)⟩, ⟨areaIndex (1,3,4),true,(324521/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(406141/1000000)⟩, ⟨areaIndex (1,2,3),true,(93117/250000)⟩, ⟨areaIndex (0,3,5),true,(36423/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[364, 380, 391, 25, 393, 21, 372],⟨areaIndex (3,7,8),true,(49551/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[4, 20, 384, 386, 10, 5],⟨areaIndex (1,2,7),true,(52647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 21, 385, 387, 9, 34],⟨areaIndex (2,3,7),true,(27351/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 22, 386, 388, 338, 382],⟨areaIndex (3,5,7),false,(64911/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 23, 387, 389, 391, 381, 26],⟨areaIndex (3,7,9),true,(9709/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 23, 4, 381, 37, 2],⟨areaIndex (2,3,8),true,(3947/31250)⟩⟩,
   .regular ⟨.polynomial 26,[387, 5],⟨areaIndex (2,3,5),true,(87369/125000)⟩⟩, .regular ⟨.polynomial 28,[415, 8, 392],⟨areaIndex (0,2,4),true,(5932/15625)⟩⟩,
   .regular ⟨.polynomial 29,[416, 8, 389],⟨areaIndex (0,2,8),true,(342817/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 24, 6],⟨areaIndex (1,2,3),true,(46581/125000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 26, 395],⟨areaIndex (1,2,4),true,(203159/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 395, 389],⟨areaIndex (2,3,4),true,(19519/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(19519/62500)⟩, ⟨areaIndex (1,2,4),true,(203159/500000)⟩, ⟨areaIndex (1,2,3),true,(46581/125000)⟩,
   ⟨areaIndex (0,2,8),true,(342817/1000000)⟩, ⟨areaIndex (0,2,4),true,(5932/15625)⟩, ⟨areaIndex (2,3,5),true,(87369/125000)⟩,
   ⟨areaIndex (2,3,8),true,(3947/31250)⟩, ⟨areaIndex (3,7,9),true,(9709/100000)⟩, ⟨areaIndex (3,5,7),false,(64911/100000)⟩,
   ⟨areaIndex (2,3,7),true,(27351/200000)⟩, ⟨areaIndex (1,2,7),true,(52647/500000)⟩, ⟨areaIndex (3,7,8),true,(49551/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 33,[390, 11, 382],⟨areaIndex (3,4,7),true,(142551/500000)⟩⟩, .regular ⟨.polynomial 34,[389, 12, 31],⟨areaIndex (3,5,7),true,(22931/62500)⟩⟩,
   .regular ⟨.polynomial 50,[3, 397, 18, 399, 17],⟨areaIndex (1,2,7),true,(52659/500000)⟩⟩, .regular ⟨.polynomial 36,[410, 10, 30, 37, 11],⟨areaIndex (1,3,9),true,(115561/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 393, 403, 395, 18],⟨areaIndex (3,5,9),true,(61671/500000)⟩⟩, .regular ⟨.polynomial 39,[21, 3, 412, 400, 352],⟨areaIndex (1,5,7),true,(212889/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[24, 33, 401, 26, 403, 413, 383],⟨areaIndex (4,5,7),true,(217091/1000000)⟩⟩, .regular ⟨.polynomial 52,[402, 412, 400, 414, 24, 34, 384],⟨areaIndex (5,7,8),true,(3499/20000)⟩⟩,
   .regular ⟨.polynomial 40,[31, 404, 396, 12, 425, 26, 22],⟨areaIndex (0,5,8),true,(178599/1000000)⟩⟩, .regular ⟨.polynomial 41,[29, 404, 8, 25, 36, 27, 356],⟨areaIndex (1,4,7),true,(208363/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 26, 413, 15, 6, 405, 382],⟨areaIndex (1,3,7),true,(26137/200000)⟩⟩, .regular ⟨.polynomial 43,[15, 399, 407, 34, 14, 402, 358],⟨areaIndex (0,4,8),true,(4457/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(4457/40000)⟩, ⟨areaIndex (1,3,7),true,(26137/200000)⟩, ⟨areaIndex (1,4,7),true,(208363/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(178599/1000000)⟩, ⟨areaIndex (5,7,8),true,(3499/20000)⟩, ⟨areaIndex (4,5,7),true,(217091/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(212889/1000000)⟩, ⟨areaIndex (3,5,9),true,(61671/500000)⟩, ⟨areaIndex (1,3,9),true,(115561/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(52659/500000)⟩, ⟨areaIndex (3,5,7),true,(22931/62500)⟩, ⟨areaIndex (3,4,7),true,(142551/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 51,[14, 395, 419, 408, 28, 402, 359],⟨areaIndex (1,4,8),true,(138621/1000000)⟩⟩, .regular ⟨.polynomial 46,[430, 1, 403],⟨areaIndex (0,3,4),true,(11897/40000)⟩⟩,
   .regular ⟨.polynomial 15,[431, 5, 402],⟨areaIndex (0,3,5),true,(364599/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 4, 24],⟨areaIndex (1,2,3),true,(186379/500000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 6, 413],⟨areaIndex (1,2,4),true,(406681/1000000)⟩⟩, .regular ⟨.polynomial 17,[422, 4, 407],⟨areaIndex (1,3,4),true,(324621/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[415, 413, 11],⟨areaIndex (2,4,5),true,(403091/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (1,2,5),true,(186379/500000)⟩⟩,
   .regular ⟨.polynomial 25,[20],⟨areaIndex (2,4,5),false,(42981/62500)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(596909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[400, 410, 13, 439, 358, 11, 16],⟨areaIndex (1,7,8),true,(119851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[400, 32, 12, 20, 450, 27, 9],⟨areaIndex (0,4,7),true,(96923/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(96923/500000)⟩, ⟨areaIndex (1,7,8),true,(119851/1000000)⟩, ⟨areaIndex (2,3,4),false,(596909/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(42981/62500)⟩, ⟨areaIndex (1,2,5),true,(186379/500000)⟩, ⟨areaIndex (2,4,5),true,(403091/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(324621/1000000)⟩, ⟨areaIndex (1,2,4),true,(406681/1000000)⟩, ⟨areaIndex (1,2,3),true,(186379/500000)⟩,
   ⟨areaIndex (0,3,5),true,(364599/1000000)⟩, ⟨areaIndex (0,3,4),true,(11897/40000)⟩, ⟨areaIndex (1,4,8),true,(138621/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[400, 416, 427, 21, 429, 30, 408],⟨areaIndex (3,7,8),true,(99103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[4, 18, 420, 422, 8, 5],⟨areaIndex (1,2,7),true,(52703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 19, 421, 423, 26, 31],⟨areaIndex (2,3,7),true,(34189/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 20, 422, 424, 374, 418],⟨areaIndex (3,5,7),false,(649109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 21, 423, 425, 427, 417, 23],⟨areaIndex (3,7,9),true,(97103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 21, 4, 417, 34, 2],⟨areaIndex (2,3,8),true,(63153/500000)⟩⟩,
   .regular ⟨.polynomial 26,[423, 5],⟨areaIndex (2,3,5),true,(698953/1000000)⟩⟩, .regular ⟨.polynomial 28,[451, 7, 428],⟨areaIndex (0,2,4),true,(189923/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 22, 429],⟨areaIndex (1,2,4),true,(406769/1000000)⟩⟩, .regular ⟨.polynomial 32,[3, 429, 423],⟨areaIndex (2,3,4),true,(156153/500000)⟩⟩,
   .regular ⟨.polynomial 33,[424, 9, 416],⟨areaIndex (3,4,7),true,(285103/1000000)⟩⟩, .regular ⟨.polynomial 50,[2, 430, 15, 432, 14],⟨areaIndex (1,2,7),true,(52709/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(52709/500000)⟩, ⟨areaIndex (3,4,7),true,(285103/1000000)⟩, ⟨areaIndex (2,3,4),true,(156153/500000)⟩,
   ⟨areaIndex (1,2,4),true,(406769/1000000)⟩, ⟨areaIndex (0,2,4),true,(189923/500000)⟩, ⟨areaIndex (2,3,5),true,(698953/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(63153/500000)⟩, ⟨areaIndex (3,7,9),true,(97103/1000000)⟩, ⟨areaIndex (3,5,7),false,(649109/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(34189/250000)⟩, ⟨areaIndex (1,2,7),true,(52703/500000)⟩, ⟨areaIndex (3,7,8),true,(99103/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 36,[443, 7, 25, 31, 8],⟨areaIndex (1,3,9),true,(14451/125000)⟩⟩, .regular ⟨.polynomial 6,[18, 26, 432, 19, 434, 444, 414],⟨areaIndex (4,5,7),true,(54301/250000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 434, 426, 6, 455, 19, 16],⟨areaIndex (0,5,8),true,(178789/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 434, 4, 19, 28, 20, 386],⟨areaIndex (1,4,7),true,(41707/200000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 20, 443, 9, 3, 435, 412],⟨areaIndex (1,3,7),true,(130729/1000000)⟩⟩, .regular ⟨.polynomial 15,[458, 2, 429],⟨areaIndex (0,3,5),true,(364789/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 1, 15],⟨areaIndex (1,2,3),true,(372903/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 3, 440],⟨areaIndex (1,2,4),true,(406953/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 21, 437],⟨areaIndex (1,2,8),true,(318269/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 448, 437],⟨areaIndex (1,2,9),true,(145709/500000)⟩⟩,
   .regular ⟨.polynomial 19,[443, 441, 8],⟨areaIndex (2,4,5),true,(100801/250000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(372903/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(372903/1000000)⟩, ⟨areaIndex (2,4,5),true,(100801/250000)⟩, ⟨areaIndex (1,2,9),true,(145709/500000)⟩,
   ⟨areaIndex (1,2,8),true,(318269/1000000)⟩, ⟨areaIndex (1,2,4),true,(406953/1000000)⟩, ⟨areaIndex (1,2,3),true,(372903/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(364789/1000000)⟩, ⟨areaIndex (1,3,7),true,(130729/1000000)⟩, ⟨areaIndex (1,4,7),true,(41707/200000)⟩,
   ⟨areaIndex (0,5,8),true,(178789/1000000)⟩, ⟨areaIndex (4,5,7),true,(54301/250000)⟩, ⟨areaIndex (1,3,9),true,(14451/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 25,[14],⟨areaIndex (2,4,5),false,(343847/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,3,4),false,(149199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[1, 12, 445, 447, 6, 2],⟨areaIndex (1,2,7),true,(105463/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(105463/1000000)⟩, ⟨areaIndex (2,3,4),false,(149199/250000)⟩, ⟨areaIndex (2,4,5),false,(343847/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(364789/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(372903/1000000)⟩, ⟨areaIndex (1,2,7),true,(105463/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(318269/1000000)⟩, ⟨areaIndex (1,2,9),true,(145709/500000)⟩, ⟨areaIndex (1,3,7),true,(130729/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(156153/500000)⟩, ⟨areaIndex (2,3,4),false,(149199/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpppStage1
