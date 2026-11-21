module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(356831/500000)), ((21139/200000),(52381/100000)), ((7446/15625),(881577/1000000)), ((42873/100000),(907/1000)), ((7446/15625),(881577/1000000)), ((115779/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((253369/1000000),(365599/500000)), ((14743/100000),(122657/200000)), ((114003/1000000),(734091/1000000)), ((193579/500000),(448199/500000)), ((71/100),(1)), ((119863/1000000),(342261/500000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(3318987703/3906250000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(7466261/7812500)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(442052167013/500000000000)⟩, ⟨areaIndex (0,1,9),false,(7105820477/10000000000)⟩, ⟨areaIndex (0,1,4),false,(389567356377/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(40746718889/50000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (3318987703/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (7466261/7812500) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442052167013/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (7105820477/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (389567356377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (40746718889/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 1 2 4 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,1,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,2,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,4,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,8) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,5,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 4 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 7 2 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 7 2 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 9 0 2 3 4

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,3,5,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,4,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,5,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (2,4,5) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,2,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation60 : Relation := .fan (0,1,4) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation63 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 7 0 1 3 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,2,7,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (4,5,7) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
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
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 45, 24],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 34, 17],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 49, 58, 55, 10],⟨areaIndex (0,2,5),true,(46969/500000)⟩⟩, .regular ⟨.polynomial 3,[61, 28, 0, 42, 8],⟨areaIndex (1,2,5),true,(102941/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 25, 56, 28, 3],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 20, 54, 31, 7],⟨areaIndex (0,3,9),true,(108601/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 21, 41, 32, 8],⟨areaIndex (1,3,9),true,(18937/200000)⟩⟩, .regular ⟨.polynomial 7,[60, 38, 52, 46, 15],⟨areaIndex (2,4,8),true,(5807/50000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 35, 57, 4, 11],⟨areaIndex (0,2,5),true,(23547/250000)⟩⟩, .regular ⟨.polynomial 9,[5, 25, 44, 31, 11],⟨areaIndex (1,5,8),true,(106311/500000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 26, 32, 29, 12],⟨areaIndex (4,5,8),true,(18937/200000)⟩⟩, .regular ⟨.polynomial 11,[0, 69, 33, 68, 3, 67, 12],⟨areaIndex (0,1,8),true,(110537/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(110537/1000000)⟩, ⟨areaIndex (4,5,8),true,(18937/200000)⟩, ⟨areaIndex (1,5,8),true,(106311/500000)⟩,
   ⟨areaIndex (0,2,5),true,(23547/250000)⟩, ⟨areaIndex (2,4,8),true,(5807/50000)⟩, ⟨areaIndex (1,3,9),true,(18937/200000)⟩,
   ⟨areaIndex (0,3,9),true,(108601/1000000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(102941/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(46969/500000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 53, 27, 64, 38, 56, 12],⟨areaIndex (0,3,7),true,(116679/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 34, 29, 51, 46, 36, 11],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 25, 33, 35, 41, 27, 15],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 15,[50, 56, 64, 44, 71, 29, 24],⟨areaIndex (5,7,9),true,(121651/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[71, 3, 50],⟨areaIndex (0,1,3),true,(302679/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 62, 48],⟨areaIndex (0,1,4),true,(296537/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 50, 13],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 49, 4],⟨areaIndex (1,3,8),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 40, 4],⟨areaIndex (2,5,9),true,(307651/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 34, 32],⟨areaIndex (4,5,7),true,(56137/200000)⟩⟩,
   .regular ⟨.polynomial 22,[72],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (0,3,4),false,(697321/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(697321/1000000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(56137/200000)⟩,
   ⟨areaIndex (2,5,9),true,(307651/1000000)⟩, ⟨areaIndex (1,3,8),true,(56303/200000)⟩, ⟨areaIndex (1,2,4),true,(291223/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(296537/1000000)⟩, ⟨areaIndex (0,1,3),true,(302679/1000000)⟩, ⟨areaIndex (5,7,9),true,(121651/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩, ⟨areaIndex (0,3,7),true,(116679/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[60],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (1,3,4),false,(703463/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[51],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (4,5,9),false,(692349/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 26,[56],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 27,[55],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 65, 18, 86, 82, 68, 57],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[7, 63, 77, 20, 90, 37],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 64, 78, 21, 86, 14],⟨areaIndex (2,4,8),true,(127081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[9, 65, 79, 22, 28, 27, 51],⟨areaIndex (3,8,9),true,(95229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[42, 64, 76, 90, 85, 71, 52],⟨areaIndex (3,4,7),true,(70843/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(70843/500000)⟩, ⟨areaIndex (3,8,9),true,(95229/1000000)⟩, ⟨areaIndex (2,4,8),true,(127081/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(642157/1000000)⟩, ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,5,9),false,(692349/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,3,4),false,(703463/1000000)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[43, 65, 77, 91, 84, 16, 1],⟨areaIndex (3,7,8),true,(29491/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[4, 58, 79, 89, 90, 3],⟨areaIndex (2,4,7),true,(1858/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[42, 6, 79, 90, 81, 60, 48],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 57, 84, 87, 16, 13],⟨areaIndex (1,3,8),false,(77813/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[43, 56, 30, 20, 43],⟨areaIndex (1,5,8),false,(76957/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[44, 57, 31, 21, 81, 68],⟨areaIndex (2,3,8),true,(41209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[45, 58, 32, 22, 38, 13],⟨areaIndex (2,5,8),false,(22171/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 6, 73, 77, 99, 92, 86],⟨areaIndex (0,5,7),true,(120787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[15, 60, 66, 2, 35, 93],⟨areaIndex (0,5,8),true,(2387/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[16, 61, 67, 3, 85, 48],⟨areaIndex (1,3,8),false,(574523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[17, 62, 68, 4, 17],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[18, 63, 69, 5, 72, 66],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(574523/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2387/25000)⟩, ⟨areaIndex (0,5,7),true,(120787/1000000)⟩, ⟨areaIndex (2,5,8),false,(22171/40000)⟩,
   ⟨areaIndex (2,3,8),true,(41209/200000)⟩, ⟨areaIndex (1,5,8),false,(76957/125000)⟩, ⟨areaIndex (1,3,8),false,(77813/125000)⟩,
   ⟨areaIndex (5,7,8),true,(4717/40000)⟩, ⟨areaIndex (2,4,7),true,(1858/15625)⟩, ⟨areaIndex (3,7,8),true,(29491/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[49, 26, 71, 10, 17, 18],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[50, 1, 71, 15, 18, 19],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[51, 2, 72, 16, 76, 67, 65],⟨areaIndex (3,8,9),true,(29953/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[52, 3, 73, 17, 52],⟨areaIndex (4,5,8),false,(59437/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 73, 75, 77, 18],⟨areaIndex (2,4,7),true,(68883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 14, 74, 76, 79, 68, 2],⟨areaIndex (3,7,9),true,(128707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[11, 15, 75, 77, 55, 2],⟨areaIndex (4,5,7),false,(332763/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 16, 68, 7, 72, 70, 1],⟨areaIndex (3,8,9),true,(15543/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[28, 66, 68, 8, 102, 12, 97],⟨areaIndex (0,7,8),true,(121717/1000000)⟩⟩, .regular ⟨.polynomial 28,[87, 18],⟨areaIndex (1,3,5),true,(28711/40000)⟩⟩,
   .regular ⟨.polynomial 29,[79, 21],⟨areaIndex (2,3,5),true,(358907/500000)⟩⟩, .regular ⟨.polynomial 30,[111, 2, 80],⟨areaIndex (0,2,8),true,(307717/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(307717/1000000)⟩, ⟨areaIndex (2,3,5),true,(358907/500000)⟩, ⟨areaIndex (1,3,5),true,(28711/40000)⟩,
   ⟨areaIndex (0,7,8),true,(121717/1000000)⟩, ⟨areaIndex (3,8,9),true,(15543/125000)⟩, ⟨areaIndex (4,5,7),false,(332763/500000)⟩,
   ⟨areaIndex (3,7,9),true,(128707/1000000)⟩, ⟨areaIndex (2,4,7),true,(68883/500000)⟩, ⟨areaIndex (4,5,8),false,(59437/125000)⟩,
   ⟨areaIndex (3,8,9),true,(29953/250000)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩, ⟨areaIndex (3,4,7),false,(6843/25000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 31,[112, 101, 28],⟨areaIndex (0,2,9),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 32,[109, 16, 77],⟨areaIndex (0,3,5),true,(7037/25000)⟩⟩,
   .regular ⟨.polynomial 33,[107, 5, 75],⟨areaIndex (0,4,7),true,(307717/1000000)⟩⟩, .regular ⟨.polynomial 34,[101, 95, 10],⟨areaIndex (1,2,4),true,(161883/500000)⟩⟩,
   .regular ⟨.polynomial 35,[98, 96, 28],⟨areaIndex (1,3,4),true,(163843/500000)⟩⟩, .regular ⟨.polynomial 36,[99, 95, 28],⟨areaIndex (1,3,8),true,(75991/250000)⟩⟩,
   .regular ⟨.polynomial 37,[89, 87, 27],⟨areaIndex (2,5,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 38,[90, 35, 51],⟨areaIndex (2,5,9),true,(165821/500000)⟩⟩,
   .regular ⟨.polynomial 39,[84, 12, 78],⟨areaIndex (3,5,9),true,(38793/125000)⟩⟩, .regular ⟨.polynomial 2,[127, 116, 125, 122, 44],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[128, 95, 0, 6, 75],⟨areaIndex (1,2,5),true,(110493/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 97, 108, 99, 44],⟨areaIndex (1,2,3),true,(13439/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(13439/100000)⟩, ⟨areaIndex (1,2,5),true,(110493/1000000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(38793/125000)⟩, ⟨areaIndex (2,5,9),true,(165821/500000)⟩, ⟨areaIndex (2,5,8),true,(12157/40000)⟩,
   ⟨areaIndex (1,3,8),true,(75991/250000)⟩, ⟨areaIndex (1,3,4),true,(163843/500000)⟩, ⟨areaIndex (1,2,4),true,(161883/500000)⟩,
   ⟨areaIndex (0,4,7),true,(307717/1000000)⟩, ⟨areaIndex (0,3,5),true,(7037/25000)⟩, ⟨areaIndex (0,2,9),true,(302991/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[100, 4, 98, 97, 43],⟨areaIndex (2,4,9),true,(5723/50000)⟩⟩, .regular ⟨.polynomial 42,[1, 89, 7, 14, 76],⟨areaIndex (2,3,8),true,(232977/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 90, 16, 7, 45],⟨areaIndex (1,5,8),true,(251847/1000000)⟩⟩, .regular ⟨.polynomial 10,[100, 91, 8, 94, 46],⟨areaIndex (4,5,8),true,(102323/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[63, 108, 13, 110, 27],⟨areaIndex (0,1,7),true,(72097/500000)⟩⟩, .regular ⟨.polynomial 44,[111, 24, 109, 63, 28],⟨areaIndex (1,2,7),true,(6331/62500)⟩⟩,
   .regular ⟨.polynomial 45,[126, 109, 123, 12, 28],⟨areaIndex (0,1,8),true,(88253/500000)⟩⟩, .regular ⟨.polynomial 46,[19, 95, 127, 12, 32],⟨areaIndex (0,5,8),true,(53161/500000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 133, 12, 130, 106, 127, 51],⟨areaIndex (0,4,9),true,(174507/500000)⟩⟩, .regular ⟨.polynomial 48,[109, 122, 98, 133, 107, 18, 54],⟨areaIndex (0,3,7),true,(157777/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[99, 4, 9, 116, 108, 114, 51],⟨areaIndex (1,7,9),true,(93837/1000000)⟩⟩, .regular ⟨.polynomial 13,[25, 104, 99, 5, 17, 106, 42],⟨areaIndex (2,3,7),true,(169643/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(169643/1000000)⟩, ⟨areaIndex (1,7,9),true,(93837/1000000)⟩, ⟨areaIndex (0,3,7),true,(157777/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(174507/500000)⟩, ⟨areaIndex (0,5,8),true,(53161/500000)⟩, ⟨areaIndex (0,1,8),true,(88253/500000)⟩,
   ⟨areaIndex (1,2,7),true,(6331/62500)⟩, ⟨areaIndex (0,1,7),true,(72097/500000)⟩, ⟨areaIndex (4,5,8),true,(102323/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(251847/1000000)⟩, ⟨areaIndex (2,3,8),true,(232977/1000000)⟩, ⟨areaIndex (2,4,9),true,(5723/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[26, 125, 22, 1, 140, 30, 61],⟨areaIndex (5,7,9),true,(145819/1000000)⟩⟩, .regular ⟨.polynomial 50,[113, 126, 135, 53, 138, 31, 91],⟨areaIndex (4,7,9),true,(18801/125000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 4, 120],⟨areaIndex (0,1,3),true,(394971/1000000)⟩⟩, .regular ⟨.polynomial 51,[135, 7, 103],⟨areaIndex (0,3,5),true,(146161/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 120, 35],⟨areaIndex (1,2,4),true,(166031/500000)⟩⟩, .regular ⟨.polynomial 52,[92, 23, 105],⟨areaIndex (1,5,8),false,(593207/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[122, 7, 4],⟨areaIndex (1,4,9),true,(67449/200000)⟩⟩, .regular ⟨.polynomial 54,[62, 24, 107],⟨areaIndex (2,3,8),false,(20403/40000)⟩⟩,
   .regular ⟨.polynomial 20,[115, 60, 7],⟨areaIndex (2,5,9),true,(35581/100000)⟩⟩, .regular ⟨.polynomial 21,[17, 106, 54],⟨areaIndex (4,5,7),true,(9789/31250)⟩⟩,
   .regular ⟨.polynomial 23,[29],⟨areaIndex (0,1,4),false,(336157/500000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (4,5,9),false,(64419/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(64419/100000)⟩, ⟨areaIndex (0,1,4),false,(336157/500000)⟩, ⟨areaIndex (4,5,7),true,(9789/31250)⟩,
   ⟨areaIndex (2,5,9),true,(35581/100000)⟩, ⟨areaIndex (2,3,8),false,(20403/40000)⟩, ⟨areaIndex (1,4,9),true,(67449/200000)⟩,
   ⟨areaIndex (1,5,8),false,(593207/1000000)⟩, ⟨areaIndex (1,2,4),true,(166031/500000)⟩, ⟨areaIndex (0,3,5),true,(146161/500000)⟩,
   ⟨areaIndex (0,1,3),true,(394971/1000000)⟩, ⟨areaIndex (4,7,9),true,(18801/125000)⟩, ⟨areaIndex (5,7,9),true,(145819/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 55,[24],⟨areaIndex (1,2,5),true,(13439/100000)⟩⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (3,4,5),false,(141093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[75, 132, 16, 21, 37, 135, 124],⟨areaIndex (2,7,9),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 130, 144, 20, 152, 10],⟨areaIndex (2,4,8),true,(141933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[5, 131, 145, 21, 19, 9],⟨areaIndex (4,8,9),true,(5933/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[108, 18, 142, 24, 151, 36, 118],⟨areaIndex (3,4,7),true,(148277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[109, 19, 143, 25, 150, 36, 46],⟨areaIndex (3,7,8),true,(126971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[107, 4, 144, 155, 23, 36, 113],⟨areaIndex (5,7,8),true,(12357/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[107, 120, 29, 38, 7, 75],⟨areaIndex (2,5,8),false,(265379/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 2, 135, 139, 161, 17, 25],⟨areaIndex (0,5,7),true,(127421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[77, 122, 39, 32, 164, 19, 162],⟨areaIndex (0,1,8),true,(97093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[78, 123, 40, 33, 37, 19],⟨areaIndex (0,5,8),true,(54181/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(54181/500000)⟩, ⟨areaIndex (0,1,8),true,(97093/500000)⟩, ⟨areaIndex (0,5,7),true,(127421/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(265379/500000)⟩, ⟨areaIndex (5,7,8),true,(12357/100000)⟩, ⟨areaIndex (3,7,8),true,(126971/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(148277/1000000)⟩, ⟨areaIndex (4,8,9),true,(5933/62500)⟩, ⟨areaIndex (2,4,8),true,(141933/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60043/500000)⟩, ⟨areaIndex (3,4,5),false,(141093/500000)⟩, ⟨areaIndex (1,2,5),true,(13439/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[79, 124, 41, 34, 36, 111],⟨areaIndex (1,3,8),false,(543069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[110, 15, 132, 56, 78, 11],⟨areaIndex (3,4,7),false,(134999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[111, 34, 43, 10, 136, 127, 41],⟨areaIndex (3,8,9),true,(15999/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[112, 35, 44, 11, 112],⟨areaIndex (4,5,8),false,(435719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 8, 133, 135, 137, 12],⟨areaIndex (2,4,7),true,(146473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 9, 134, 136, 139, 44, 2],⟨areaIndex (3,7,9),true,(68607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 10, 135, 137, 115, 2],⟨areaIndex (4,5,7),false,(648983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 11, 128, 39, 132, 46, 1],⟨areaIndex (3,8,9),true,(32779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 126, 15, 40, 53, 10, 157],⟨areaIndex (0,7,8),true,(12907/100000)⟩⟩, .regular ⟨.polynomial 28,[147, 13],⟨areaIndex (1,3,5),true,(36171/50000)⟩⟩,
   .regular ⟨.polynomial 29,[139, 15],⟨areaIndex (2,3,5),true,(726821/1000000)⟩⟩, .regular ⟨.polynomial 30,[171, 2, 140],⟨areaIndex (0,2,8),true,(31507/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(31507/100000)⟩, ⟨areaIndex (2,3,5),true,(726821/1000000)⟩, ⟨areaIndex (1,3,5),true,(36171/50000)⟩,
   ⟨areaIndex (0,7,8),true,(12907/100000)⟩, ⟨areaIndex (3,8,9),true,(32779/250000)⟩, ⟨areaIndex (4,5,7),false,(648983/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(68607/500000)⟩, ⟨areaIndex (2,4,7),true,(146473/1000000)⟩, ⟨areaIndex (4,5,8),false,(435719/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15999/125000)⟩, ⟨areaIndex (3,4,7),false,(134999/500000)⟩, ⟨areaIndex (1,3,8),false,(543069/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[172, 161, 21],⟨areaIndex (0,2,9),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 32,[169, 13, 137],⟨areaIndex (0,3,5),true,(147181/500000)⟩⟩,
   .regular ⟨.polynomial 33,[167, 5, 135],⟨areaIndex (0,4,7),true,(31507/100000)⟩⟩, .regular ⟨.polynomial 34,[45, 155, 10],⟨areaIndex (1,2,4),true,(340769/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[158, 156, 22],⟨areaIndex (1,3,4),true,(334277/1000000)⟩⟩, .regular ⟨.polynomial 36,[159, 155, 22],⟨areaIndex (1,3,8),true,(312971/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[127, 13, 149],⟨areaIndex (4,5,7),false,(80263/125000)⟩⟩, .regular ⟨.polynomial 37,[150, 148, 23],⟨areaIndex (2,5,8),true,(30957/100000)⟩⟩,
   .regular ⟨.polynomial 38,[151, 29, 43],⟨areaIndex (2,5,9),true,(71781/200000)⟩⟩, .regular ⟨.polynomial 39,[145, 13, 139],⟨areaIndex (3,5,9),true,(79279/250000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 156, 167, 158, 103],⟨areaIndex (1,2,3),true,(69779/500000)⟩⟩, .regular ⟨.polynomial 42,[0, 147, 5, 12, 134],⟨areaIndex (2,3,8),true,(242839/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(242839/1000000)⟩, ⟨areaIndex (1,2,3),true,(69779/500000)⟩, ⟨areaIndex (3,5,9),true,(79279/250000)⟩,
   ⟨areaIndex (2,5,9),true,(71781/200000)⟩, ⟨areaIndex (2,5,8),true,(30957/100000)⟩, ⟨areaIndex (4,5,7),false,(80263/125000)⟩,
   ⟨areaIndex (1,3,8),true,(312971/1000000)⟩, ⟨areaIndex (1,3,4),true,(334277/1000000)⟩, ⟨areaIndex (1,2,4),true,(340769/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(31507/100000)⟩, ⟨areaIndex (0,3,5),true,(147181/500000)⟩, ⟨areaIndex (0,2,9),true,(153043/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 9,[35, 148, 14, 4, 103],⟨areaIndex (1,5,8),true,(260691/1000000)⟩⟩, .regular ⟨.polynomial 10,[158, 149, 5, 152, 104],⟨areaIndex (4,5,8),true,(102901/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[52, 166, 11, 168, 24],⟨areaIndex (0,1,7),true,(16287/100000)⟩⟩, .regular ⟨.polynomial 44,[169, 22, 167, 51, 25],⟨areaIndex (1,2,7),true,(21777/200000)⟩⟩,
   .regular ⟨.polynomial 57,[170, 50, 168, 22, 26],⟨areaIndex (1,7,9),true,(9907/100000)⟩⟩, .regular ⟨.polynomial 46,[17, 153, 185, 9, 45],⟨areaIndex (0,5,8),true,(3559/31250)⟩⟩,
   .regular ⟨.polynomial 47,[8, 191, 9, 188, 164, 185, 109],⟨areaIndex (0,4,9),true,(181291/500000)⟩⟩, .regular ⟨.polynomial 48,[167, 180, 156, 191, 165, 16, 112],⟨areaIndex (0,3,7),true,(40003/250000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 161, 156, 4, 14, 163, 50],⟨areaIndex (2,3,7),true,(3591/20000)⟩⟩, .regular ⟨.polynomial 15,[23, 182, 19, 4, 197, 27, 118],⟨areaIndex (5,7,9),true,(75729/500000)⟩⟩,
   .regular ⟨.polynomial 50,[170, 183, 192, 43, 195, 28, 148],⟨areaIndex (4,7,9),true,(79031/500000)⟩⟩, .regular ⟨.polynomial 16,[8, 3, 177],⟨areaIndex (0,1,3),true,(207941/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(207941/500000)⟩, ⟨areaIndex (4,7,9),true,(79031/500000)⟩, ⟨areaIndex (5,7,9),true,(75729/500000)⟩,
   ⟨areaIndex (2,3,7),true,(3591/20000)⟩, ⟨areaIndex (0,3,7),true,(40003/250000)⟩, ⟨areaIndex (0,4,9),true,(181291/500000)⟩,
   ⟨areaIndex (0,5,8),true,(3559/31250)⟩, ⟨areaIndex (1,7,9),true,(9907/100000)⟩, ⟨areaIndex (1,2,7),true,(21777/200000)⟩,
   ⟨areaIndex (0,1,7),true,(16287/100000)⟩, ⟨areaIndex (4,5,8),true,(102901/1000000)⟩, ⟨areaIndex (1,5,8),true,(260691/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[192, 6, 160],⟨areaIndex (0,3,5),true,(18743/62500)⟩⟩, .regular ⟨.polynomial 18,[9, 177, 32],⟨areaIndex (1,2,4),true,(174179/500000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 176, 167],⟨areaIndex (1,2,8),true,(58977/200000)⟩⟩, .regular ⟨.polynomial 52,[150, 21, 163],⟨areaIndex (1,5,8),false,(2921/5000)⟩⟩,
   .regular ⟨.polynomial 53,[180, 11, 5],⟨areaIndex (1,4,9),true,(87533/250000)⟩⟩, .regular ⟨.polynomial 54,[120, 21, 165],⟨areaIndex (2,3,8),false,(50443/100000)⟩⟩,
   .regular ⟨.polynomial 20,[173, 51, 8],⟨areaIndex (2,5,9),true,(5696/15625)⟩⟩, .regular ⟨.polynomial 23,[26],⟨areaIndex (0,1,4),false,(665723/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (4,5,9),false,(9929/15625)⟩⟩, .support 59 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [6, 48] ⟨areaIndex (1,2,5),true,(141891/1000000)⟩,
   .regular ⟨.polynomial 26,[35],⟨areaIndex (3,4,5),false,(273179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[132, 189, 15, 20, 34, 192, 181],⟨areaIndex (2,7,9),true,(24097/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(24097/200000)⟩, ⟨areaIndex (3,4,5),false,(273179/1000000)⟩, ⟨areaIndex (1,2,5),true,(141891/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(9929/15625)⟩, ⟨areaIndex (0,1,4),false,(665723/1000000)⟩, ⟨areaIndex (2,5,9),true,(5696/15625)⟩,
   ⟨areaIndex (2,3,8),false,(50443/100000)⟩, ⟨areaIndex (1,4,9),true,(87533/250000)⟩, ⟨areaIndex (1,5,8),false,(2921/5000)⟩,
   ⟨areaIndex (1,2,8),true,(58977/200000)⟩, ⟨areaIndex (1,2,4),true,(174179/500000)⟩, ⟨areaIndex (0,3,5),true,(18743/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 187, 201, 49, 209, 10],⟨areaIndex (2,4,8),true,(29123/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[5, 188, 202, 50, 18, 8],⟨areaIndex (4,8,9),true,(24891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[165, 21, 199, 23, 208, 33, 175],⟨areaIndex (3,4,7),true,(15051/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[166, 22, 200, 24, 207, 33, 43],⟨areaIndex (3,7,8),true,(5221/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[164, 4, 201, 212, 15, 41, 30],⟨areaIndex (3,5,7),true,(22463/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[165, 5, 202, 213, 23, 33, 171],⟨areaIndex (5,7,8),true,(125647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[165, 178, 29, 36, 8, 133],⟨areaIndex (2,5,8),false,(521803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[54, 3, 193, 197, 219, 18, 25],⟨areaIndex (0,5,7),true,(66003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[135, 3, 187, 23, 133, 9],⟨areaIndex (3,4,7),false,(268127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[136, 181, 37, 33, 223, 21, 221],⟨areaIndex (0,1,8),true,(203203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[137, 182, 38, 34, 35, 169],⟨areaIndex (1,3,8),false,(67047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 5, 188, 190, 192, 10],⟨areaIndex (2,4,7),true,(149643/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(149643/1000000)⟩, ⟨areaIndex (1,3,8),false,(67047/125000)⟩, ⟨areaIndex (0,1,8),true,(203203/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(268127/1000000)⟩, ⟨areaIndex (0,5,7),true,(66003/500000)⟩, ⟨areaIndex (2,5,8),false,(521803/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125647/1000000)⟩, ⟨areaIndex (3,5,7),true,(22463/62500)⟩, ⟨areaIndex (3,7,8),true,(5221/40000)⟩,
   ⟨areaIndex (3,4,7),true,(15051/100000)⟩, ⟨areaIndex (4,8,9),true,(24891/250000)⟩, ⟨areaIndex (2,4,8),true,(29123/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 6, 189, 191, 194, 38, 52],⟨areaIndex (3,7,9),true,(139737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[42, 7, 182, 35, 186, 39, 0],⟨areaIndex (3,8,9),true,(2659/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[17, 180, 12, 36, 47, 6, 211],⟨areaIndex (0,7,8),true,(131611/1000000)⟩⟩, .regular ⟨.polynomial 28,[201, 9],⟨areaIndex (1,3,5),true,(725497/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[193, 12],⟨areaIndex (2,3,5),true,(5843/8000)⟩⟩, .regular ⟨.polynomial 60,[7, 218, 204],⟨areaIndex (0,1,4),true,(389203/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[226, 3, 195],⟨areaIndex (0,2,8),true,(317611/1000000)⟩⟩, .regular ⟨.polynomial 31,[227, 216, 19],⟨areaIndex (0,2,9),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 33,[221, 5, 189],⟨areaIndex (0,4,7),true,(317611/1000000)⟩⟩, .regular ⟨.polynomial 35,[211, 209, 18],⟨areaIndex (1,3,4),true,(33651/100000)⟩⟩,
   .regular ⟨.polynomial 36,[212, 208, 18],⟨areaIndex (1,3,8),true,(12661/40000)⟩⟩, .regular ⟨.polynomial 37,[202, 200, 17],⟨areaIndex (2,5,8),true,(311647/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(311647/1000000)⟩, ⟨areaIndex (1,3,8),true,(12661/40000)⟩, ⟨areaIndex (1,3,4),true,(33651/100000)⟩,
   ⟨areaIndex (0,4,7),true,(317611/1000000)⟩, ⟨areaIndex (0,2,9),true,(61297/200000)⟩, ⟨areaIndex (0,2,8),true,(317611/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(389203/1000000)⟩, ⟨areaIndex (2,3,5),true,(5843/8000)⟩, ⟨areaIndex (1,3,5),true,(725497/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(131611/1000000)⟩, ⟨areaIndex (3,8,9),true,(2659/20000)⟩, ⟨areaIndex (3,7,9),true,(139737/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[203, 24, 38],⟨areaIndex (2,5,9),true,(364943/1000000)⟩⟩, .regular ⟨.polynomial 39,[197, 11, 191],⟨areaIndex (3,5,9),true,(6379/20000)⟩⟩,
   .regular ⟨.polynomial 41,[210, 1, 208, 207, 153],⟨areaIndex (2,4,9),true,(14851/125000)⟩⟩, .regular ⟨.polynomial 61,[208, 200, 0, 202, 30],⟨areaIndex (2,3,4),true,(23791/200000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 200, 12, 4, 155],⟨areaIndex (1,5,8),true,(263831/1000000)⟩⟩, .regular ⟨.polynomial 10,[210, 201, 5, 204, 156],⟨areaIndex (4,5,8),true,(51557/500000)⟩⟩,
   .regular ⟨.polynomial 43,[46, 218, 9, 220, 21],⟨areaIndex (0,1,7),true,(165663/1000000)⟩⟩, .regular ⟨.polynomial 44,[221, 19, 219, 46, 22],⟨areaIndex (1,2,7),true,(5709/50000)⟩⟩,
   .regular ⟨.polynomial 57,[222, 45, 220, 19, 23],⟨areaIndex (1,7,9),true,(103291/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 205, 237, 9, 39],⟨areaIndex (0,5,8),true,(58007/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 243, 9, 240, 216, 237, 161],⟨areaIndex (0,4,9),true,(182921/500000)⟩⟩, .regular ⟨.polynomial 48,[7, 232, 208, 243, 217, 14, 164],⟨areaIndex (0,3,7),true,(80473/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(80473/500000)⟩, ⟨areaIndex (0,4,9),true,(182921/500000)⟩, ⟨areaIndex (0,5,8),true,(58007/500000)⟩,
   ⟨areaIndex (1,7,9),true,(103291/1000000)⟩, ⟨areaIndex (1,2,7),true,(5709/50000)⟩, ⟨areaIndex (0,1,7),true,(165663/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(51557/500000)⟩, ⟨areaIndex (1,5,8),true,(263831/1000000)⟩, ⟨areaIndex (2,3,4),true,(23791/200000)⟩,
   ⟨areaIndex (2,4,9),true,(14851/125000)⟩, ⟨areaIndex (3,5,9),true,(6379/20000)⟩, ⟨areaIndex (2,5,9),true,(364943/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[20, 213, 208, 4, 13, 215, 44],⟨areaIndex (2,3,7),true,(92029/500000)⟩⟩, .regular ⟨.polynomial 15,[21, 234, 48, 4, 249, 24, 170],⟨areaIndex (5,7,9),true,(77283/500000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 235, 244, 38, 247, 25, 200],⟨areaIndex (4,7,9),true,(5007/31250)⟩⟩, .regular ⟨.polynomial 16,[8, 3, 229],⟨areaIndex (0,1,3),true,(419609/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[244, 6, 212],⟨areaIndex (0,3,5),true,(151007/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 229, 29],⟨areaIndex (1,2,4),true,(356823/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 228, 219],⟨areaIndex (1,2,8),true,(15009/50000)⟩⟩, .regular ⟨.polynomial 52,[202, 20, 215],⟨areaIndex (1,5,8),false,(290323/500000)⟩⟩,
   .regular ⟨.polynomial 53,[232, 11, 5],⟨areaIndex (1,4,9),true,(71303/200000)⟩⟩, .regular ⟨.polynomial 54,[172, 21, 217],⟨areaIndex (2,3,8),false,(502353/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[225, 46, 8],⟨areaIndex (2,5,9),true,(368051/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 216, 41],⟨areaIndex (4,5,7),true,(321761/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(321761/1000000)⟩, ⟨areaIndex (2,5,9),true,(368051/1000000)⟩, ⟨areaIndex (2,3,8),false,(502353/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(71303/200000)⟩, ⟨areaIndex (1,5,8),false,(290323/500000)⟩, ⟨areaIndex (1,2,8),true,(15009/50000)⟩,
   ⟨areaIndex (1,2,4),true,(356823/1000000)⟩, ⟨areaIndex (0,3,5),true,(151007/500000)⟩, ⟨areaIndex (0,1,3),true,(419609/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(5007/31250)⟩, ⟨areaIndex (5,7,9),true,(77283/500000)⟩, ⟨areaIndex (2,3,7),true,(92029/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 23,[26],⟨areaIndex (0,1,4),false,(66349/100000)⟩⟩, .regular ⟨.polynomial 23,[31],⟨areaIndex (1,3,4),false,(610797/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (4,5,9),false,(631949/1000000)⟩⟩, .support 59 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 44] ⟨areaIndex (1,2,5),true,(73533/500000)⟩,
   .support 62 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,2,3),true,(4493/31250)⟩, .regular ⟨.polynomial 26,[36],⟨areaIndex (3,4,5),false,(2157/8000)⟩⟩,
   .regular ⟨.polynomial 27,[26],⟨areaIndex (2,4,5),false,(176209/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[188, 245, 19, 24, 35, 248, 237],⟨areaIndex (2,7,9),true,(15067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 243, 257, 46, 265, 14],⟨areaIndex (2,4,8),true,(147291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 244, 258, 47, 22, 12],⟨areaIndex (4,8,9),true,(101251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[221, 25, 255, 27, 264, 36, 231],⟨areaIndex (3,4,7),true,(151907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[222, 26, 256, 28, 263, 36, 45],⟨areaIndex (3,7,8),true,(8223/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(8223/62500)⟩, ⟨areaIndex (3,4,7),true,(151907/1000000)⟩, ⟨areaIndex (4,8,9),true,(101251/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(147291/1000000)⟩, ⟨areaIndex (2,7,9),true,(15067/125000)⟩, ⟨areaIndex (2,4,5),false,(176209/200000)⟩,
   ⟨areaIndex (3,4,5),false,(2157/8000)⟩, ⟨areaIndex (1,2,3),true,(4493/31250)⟩, ⟨areaIndex (1,2,5),true,(73533/500000)⟩,
   ⟨areaIndex (4,5,9),false,(631949/1000000)⟩, ⟨areaIndex (1,3,4),false,(610797/1000000)⟩, ⟨areaIndex (0,1,4),false,(66349/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[220, 4, 257, 268, 19, 43, 34],⟨areaIndex (3,5,7),true,(180843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[221, 5, 258, 269, 27, 37, 227],⟨areaIndex (5,7,8),true,(126297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[221, 234, 33, 39, 9, 45],⟨areaIndex (2,3,8),true,(12349/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[222, 235, 34, 40, 11, 190],⟨areaIndex (2,5,8),false,(518061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[53, 4, 250, 254, 276, 23, 30],⟨areaIndex (0,5,7),true,(13323/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[192, 4, 244, 28, 190, 11],⟨areaIndex (3,4,7),false,(267243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[193, 238, 42, 3, 280, 26, 278],⟨areaIndex (0,1,8),true,(205223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[194, 239, 43, 4, 14, 226],⟨areaIndex (1,3,8),false,(133419/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 20, 247, 56, 13],⟨areaIndex (4,5,7),false,(319201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 7, 246, 248, 250, 12],⟨areaIndex (2,4,7),true,(9439/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 8, 247, 249, 252, 44, 56],⟨areaIndex (3,7,9),true,(140733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 9, 240, 41, 244, 45, 0],⟨areaIndex (3,8,9),true,(1069/8000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(1069/8000)⟩, ⟨areaIndex (3,7,9),true,(140733/1000000)⟩, ⟨areaIndex (2,4,7),true,(9439/62500)⟩,
   ⟨areaIndex (4,5,7),false,(319201/500000)⟩, ⟨areaIndex (1,3,8),false,(133419/250000)⟩, ⟨areaIndex (0,1,8),true,(205223/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(267243/1000000)⟩, ⟨areaIndex (0,5,7),true,(13323/100000)⟩, ⟨areaIndex (2,5,8),false,(518061/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(12349/50000)⟩, ⟨areaIndex (5,7,8),true,(126297/1000000)⟩, ⟨areaIndex (3,5,7),true,(180843/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 238, 14, 42, 51, 7, 269],⟨areaIndex (0,7,8),true,(53/400)⟩⟩, .regular ⟨.polynomial 28,[259, 11],⟨areaIndex (1,3,5),true,(726147/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[251, 14],⟨areaIndex (2,3,5),true,(365709/500000)⟩⟩, .regular ⟨.polynomial 60,[8, 276, 262],⟨areaIndex (0,1,4),true,(391223/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[284, 3, 253],⟨areaIndex (0,2,8),true,(637/2000)⟩⟩, .regular ⟨.polynomial 31,[285, 274, 21],⟨areaIndex (0,2,9),true,(38317/125000)⟩⟩,
   .regular ⟨.polynomial 33,[279, 5, 247],⟨areaIndex (0,4,7),true,(637/2000)⟩⟩, .regular ⟨.polynomial 35,[269, 267, 20],⟨areaIndex (1,3,4),true,(337907/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[270, 266, 20],⟨areaIndex (1,3,8),true,(4962/15625)⟩⟩, .regular ⟨.polynomial 37,[260, 258, 19],⟨areaIndex (2,5,8),true,(312297/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[261, 26, 44],⟨areaIndex (2,5,9),true,(184051/500000)⟩⟩, .regular ⟨.polynomial 39,[255, 11, 249],⟨areaIndex (3,5,9),true,(2557/8000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(2557/8000)⟩, ⟨areaIndex (2,5,9),true,(184051/500000)⟩, ⟨areaIndex (2,5,8),true,(312297/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(4962/15625)⟩, ⟨areaIndex (1,3,4),true,(337907/1000000)⟩, ⟨areaIndex (0,4,7),true,(637/2000)⟩,
   ⟨areaIndex (0,2,9),true,(38317/125000)⟩, ⟨areaIndex (0,2,8),true,(637/2000)⟩, ⟨areaIndex (0,1,4),true,(391223/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(365709/500000)⟩, ⟨areaIndex (1,3,5),true,(726147/1000000)⟩, ⟨areaIndex (0,7,8),true,(53/400)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[56, 1, 266, 265, 211],⟨areaIndex (2,4,9),true,(119437/1000000)⟩⟩, .regular ⟨.polynomial 61,[266, 258, 0, 260, 34],⟨areaIndex (2,3,4),true,(29927/250000)⟩⟩,
   .regular ⟨.polynomial 9,[34, 258, 12, 4, 213],⟨areaIndex (1,5,8),true,(53021/200000)⟩⟩, .regular ⟨.polynomial 10,[268, 259, 5, 262, 214],⟨areaIndex (4,5,8),true,(103181/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[52, 276, 9, 278, 22],⟨areaIndex (0,1,7),true,(83423/500000)⟩⟩, .regular ⟨.polynomial 44,[279, 19, 277, 52, 23],⟨areaIndex (1,2,7),true,(116607/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[280, 51, 278, 19, 24],⟨areaIndex (1,7,9),true,(26183/250000)⟩⟩, .regular ⟨.polynomial 46,[14, 263, 295, 9, 45],⟨areaIndex (0,5,8),true,(58389/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 301, 9, 298, 274, 295, 219],⟨areaIndex (0,4,9),true,(36733/100000)⟩⟩, .regular ⟨.polynomial 48,[7, 290, 266, 301, 275, 14, 222],⟨areaIndex (0,3,7),true,(32289/200000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 271, 266, 4, 13, 273, 50],⟨areaIndex (2,3,7),true,(46461/250000)⟩⟩, .regular ⟨.polynomial 15,[21, 292, 54, 4, 307, 24, 228],⟨areaIndex (5,7,9),true,(155687/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(155687/1000000)⟩, ⟨areaIndex (2,3,7),true,(46461/250000)⟩, ⟨areaIndex (0,3,7),true,(32289/200000)⟩,
   ⟨areaIndex (0,4,9),true,(36733/100000)⟩, ⟨areaIndex (0,5,8),true,(58389/500000)⟩, ⟨areaIndex (1,7,9),true,(26183/250000)⟩,
   ⟨areaIndex (1,2,7),true,(116607/1000000)⟩, ⟨areaIndex (0,1,7),true,(83423/500000)⟩, ⟨areaIndex (4,5,8),true,(103181/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(53021/200000)⟩, ⟨areaIndex (2,3,4),true,(29927/250000)⟩, ⟨areaIndex (2,4,9),true,(119437/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 50,[10, 293, 302, 40, 305, 25, 258],⟨areaIndex (4,7,9),true,(80551/500000)⟩⟩, .regular ⟨.polynomial 16,[8, 3, 287],⟨areaIndex (0,1,3),true,(421291/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[302, 6, 270],⟨areaIndex (0,3,5),true,(151389/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 287, 29],⟨areaIndex (1,2,4),true,(360631/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 286, 277],⟨areaIndex (1,2,8),true,(302607/1000000)⟩⟩, .regular ⟨.polynomial 52,[260, 20, 273],⟨areaIndex (1,5,8),false,(579603/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[290, 11, 5],⟨areaIndex (1,4,9),true,(179417/500000)⟩⟩, .regular ⟨.polynomial 54,[230, 21, 275],⟨areaIndex (2,3,8),false,(501703/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[283, 48, 8],⟨areaIndex (2,5,9),true,(369223/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 274, 43],⟨areaIndex (4,5,7),true,(161239/500000)⟩⟩,
   .regular ⟨.polynomial 23,[26],⟨areaIndex (0,1,4),false,(662093/1000000)⟩⟩, .regular ⟨.polynomial 23,[31],⟨areaIndex (1,3,4),false,(608777/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(608777/1000000)⟩, ⟨areaIndex (0,1,4),false,(662093/1000000)⟩, ⟨areaIndex (4,5,7),true,(161239/500000)⟩,
   ⟨areaIndex (2,5,9),true,(369223/1000000)⟩, ⟨areaIndex (2,3,8),false,(501703/1000000)⟩, ⟨areaIndex (1,4,9),true,(179417/500000)⟩,
   ⟨areaIndex (1,5,8),false,(579603/1000000)⟩, ⟨areaIndex (1,2,8),true,(302607/1000000)⟩, ⟨areaIndex (1,2,4),true,(360631/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(151389/500000)⟩, ⟨areaIndex (0,1,3),true,(421291/1000000)⟩, ⟨areaIndex (4,7,9),true,(80551/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (4,5,9),false,(630777/1000000)⟩⟩, .support 59 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 45] ⟨areaIndex (1,2,5),true,(74681/500000)⟩,
   .support 62 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,2,3),true,(146023/1000000)⟩, .regular ⟨.polynomial 26,[36],⟨areaIndex (3,4,5),false,(134291/500000)⟩⟩,
   .regular ⟨.polynomial 27,[26],⟨areaIndex (2,4,5),false,(220073/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[246, 303, 19, 24, 35, 306, 295],⟨areaIndex (2,7,9),true,(120543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 301, 315, 47, 323, 14],⟨areaIndex (2,4,8),true,(148137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 302, 316, 48, 22, 12],⟨areaIndex (4,8,9),true,(101999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[279, 25, 313, 27, 322, 36, 289],⟨areaIndex (3,4,7),true,(152467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[280, 26, 314, 28, 321, 36, 45],⟨areaIndex (3,7,8),true,(131929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[278, 4, 315, 326, 19, 43, 34],⟨areaIndex (3,5,7),true,(14499/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[279, 5, 316, 327, 27, 37, 285],⟨areaIndex (5,7,8),true,(126517/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(126517/1000000)⟩, ⟨areaIndex (3,5,7),true,(14499/40000)⟩, ⟨areaIndex (3,7,8),true,(131929/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(152467/1000000)⟩, ⟨areaIndex (4,8,9),true,(101999/1000000)⟩, ⟨areaIndex (2,4,8),true,(148137/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120543/1000000)⟩, ⟨areaIndex (2,4,5),false,(220073/250000)⟩, ⟨areaIndex (3,4,5),false,(134291/500000)⟩,
   ⟨areaIndex (1,2,3),true,(146023/1000000)⟩, ⟨areaIndex (1,2,5),true,(74681/500000)⟩, ⟨areaIndex (4,5,9),false,(630777/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[279, 292, 33, 39, 9, 45],⟨areaIndex (2,3,8),true,(49659/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[280, 293, 34, 40, 11, 248],⟨areaIndex (2,5,8),false,(51689/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[54, 4, 308, 312, 334, 23, 30],⟨areaIndex (0,5,7),true,(1337/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[250, 4, 302, 28, 248, 11],⟨areaIndex (3,4,7),false,(133479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[251, 296, 42, 3, 338, 26, 336],⟨areaIndex (0,1,8),true,(51509/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[252, 297, 43, 4, 14, 284],⟨areaIndex (1,3,8),false,(8324/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 20, 305, 56, 13],⟨areaIndex (4,5,7),false,(159067/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 7, 304, 306, 308, 12],⟨areaIndex (2,4,7),true,(151519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 8, 305, 307, 310, 44, 56],⟨areaIndex (3,7,9),true,(35271/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 9, 298, 41, 302, 45, 0],⟨areaIndex (3,8,9),true,(66961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 296, 14, 42, 51, 7, 327],⟨areaIndex (0,7,8),true,(33207/250000)⟩⟩, .regular ⟨.polynomial 28,[317, 11],⟨areaIndex (1,3,5),true,(726367/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(726367/1000000)⟩, ⟨areaIndex (0,7,8),true,(33207/250000)⟩, ⟨areaIndex (3,8,9),true,(66961/500000)⟩,
   ⟨areaIndex (3,7,9),true,(35271/250000)⟩, ⟨areaIndex (2,4,7),true,(151519/1000000)⟩, ⟨areaIndex (4,5,7),false,(159067/250000)⟩,
   ⟨areaIndex (1,3,8),false,(8324/15625)⟩, ⟨areaIndex (0,1,8),true,(51509/250000)⟩, ⟨areaIndex (3,4,7),false,(133479/500000)⟩,
   ⟨areaIndex (0,5,7),true,(1337/10000)⟩, ⟨areaIndex (2,5,8),false,(51689/100000)⟩, ⟨areaIndex (2,3,8),true,(49659/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 29,[309, 14],⟨areaIndex (2,3,5),true,(731779/1000000)⟩⟩, .regular ⟨.polynomial 60,[8, 334, 320],⟨areaIndex (0,1,4),true,(98009/250000)⟩⟩,
   .regular ⟨.polynomial 30,[342, 3, 311],⟨areaIndex (0,2,8),true,(79707/250000)⟩⟩, .regular ⟨.polynomial 31,[343, 332, 21],⟨areaIndex (0,2,9),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[337, 5, 305],⟨areaIndex (0,4,7),true,(79707/250000)⟩⟩, .regular ⟨.polynomial 35,[327, 325, 20],⟨areaIndex (1,3,4),true,(338467/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[328, 324, 20],⟨areaIndex (1,3,8),true,(317929/1000000)⟩⟩, .regular ⟨.polynomial 37,[318, 316, 19],⟨areaIndex (2,5,8),true,(312517/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[319, 26, 44],⟨areaIndex (2,5,9),true,(36923/100000)⟩⟩, .regular ⟨.polynomial 39,[313, 11, 307],⟨areaIndex (3,5,9),true,(159961/500000)⟩⟩,
   .regular ⟨.polynomial 41,[56, 1, 324, 323, 269],⟨areaIndex (2,4,9),true,(119891/1000000)⟩⟩, .regular ⟨.polynomial 61,[324, 316, 0, 318, 34],⟨areaIndex (2,3,4),true,(119997/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(119997/1000000)⟩, ⟨areaIndex (2,4,9),true,(119891/1000000)⟩, ⟨areaIndex (3,5,9),true,(159961/500000)⟩,
   ⟨areaIndex (2,5,9),true,(36923/100000)⟩, ⟨areaIndex (2,5,8),true,(312517/1000000)⟩, ⟨areaIndex (1,3,8),true,(317929/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(338467/1000000)⟩, ⟨areaIndex (0,4,7),true,(79707/250000)⟩, ⟨areaIndex (0,2,9),true,(306543/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(79707/250000)⟩, ⟨areaIndex (0,1,4),true,(98009/250000)⟩, ⟨areaIndex (2,3,5),true,(731779/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 8,[356, 11, 45, 34, 303],⟨areaIndex (0,2,5),true,(114403/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 317, 13, 5, 272],⟨areaIndex (1,5,8),true,(33199/125000)⟩⟩,
   .regular ⟨.polynomial 10,[327, 318, 6, 321, 273],⟨areaIndex (4,5,8),true,(25801/250000)⟩⟩, .regular ⟨.polynomial 43,[53, 335, 10, 337, 23],⟨areaIndex (0,1,7),true,(10457/62500)⟩⟩,
   .regular ⟨.polynomial 44,[338, 20, 336, 53, 24],⟨areaIndex (1,2,7),true,(58763/500000)⟩⟩, .regular ⟨.polynomial 57,[339, 52, 337, 20, 25],⟨areaIndex (1,7,9),true,(13159/125000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 322, 354, 10, 46],⟨areaIndex (0,5,8),true,(117031/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 360, 10, 357, 333, 354, 278],⟨areaIndex (0,4,9),true,(73581/200000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 349, 325, 360, 334, 15, 281],⟨areaIndex (0,3,7),true,(161633/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 330, 325, 4, 14, 332, 51],⟨areaIndex (2,3,7),true,(186419/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 351, 55, 4, 366, 25, 287],⟨areaIndex (5,7,9),true,(78049/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 352, 361, 41, 364, 26, 317],⟨areaIndex (4,7,9),true,(16141/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(16141/100000)⟩, ⟨areaIndex (5,7,9),true,(78049/500000)⟩, ⟨areaIndex (2,3,7),true,(186419/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(161633/1000000)⟩, ⟨areaIndex (0,4,9),true,(73581/200000)⟩, ⟨areaIndex (0,5,8),true,(117031/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(13159/125000)⟩, ⟨areaIndex (1,2,7),true,(58763/500000)⟩, ⟨areaIndex (0,1,7),true,(10457/62500)⟩,
   ⟨areaIndex (4,5,8),true,(25801/250000)⟩, ⟨areaIndex (1,5,8),true,(33199/125000)⟩, ⟨areaIndex (0,2,5),true,(114403/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 16,[8, 3, 346],⟨areaIndex (0,1,3),true,(84389/200000)⟩⟩, .regular ⟨.polynomial 51,[361, 6, 329],⟨areaIndex (0,3,5),true,(303031/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 346, 30],⟨areaIndex (1,2,4),true,(72409/200000)⟩⟩, .regular ⟨.polynomial 58,[10, 345, 336],⟨areaIndex (1,2,8),true,(151763/500000)⟩⟩,
   .regular ⟨.polynomial 52,[319, 21, 332],⟨areaIndex (1,5,8),false,(289621/500000)⟩⟩, .regular ⟨.polynomial 53,[349, 11, 5],⟨areaIndex (1,4,9),true,(179841/500000)⟩⟩,
   .regular ⟨.polynomial 54,[289, 22, 334],⟨areaIndex (2,3,8),false,(501483/1000000)⟩⟩, .regular ⟨.polynomial 20,[342, 49, 8],⟨areaIndex (2,5,9),true,(369641/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 333, 44],⟨areaIndex (4,5,7),true,(322721/1000000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (0,1,4),false,(661533/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[32],⟨areaIndex (1,3,4),false,(151991/250000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (4,5,9),false,(630359/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(630359/1000000)⟩, ⟨areaIndex (1,3,4),false,(151991/250000)⟩, ⟨areaIndex (0,1,4),false,(661533/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(322721/1000000)⟩, ⟨areaIndex (2,5,9),true,(369641/1000000)⟩, ⟨areaIndex (2,3,8),false,(501483/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(179841/500000)⟩, ⟨areaIndex (1,5,8),false,(289621/500000)⟩, ⟨areaIndex (1,2,8),true,(151763/500000)⟩,
   ⟨areaIndex (1,2,4),true,(72409/200000)⟩, ⟨areaIndex (0,3,5),true,(303031/1000000)⟩, ⟨areaIndex (0,1,3),true,(84389/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 59 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 46] ⟨areaIndex (1,2,5),true,(150163/1000000)⟩, .support 62 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,2,3),true,(146883/1000000)⟩,
   .regular ⟨.polynomial 26,[37],⟨areaIndex (3,4,5),false,(268221/1000000)⟩⟩, .regular ⟨.polynomial 27,[27],⟨areaIndex (2,4,5),false,(880003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[305, 362, 19, 24, 36, 365, 354],⟨areaIndex (2,7,9),true,(3767/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 360, 374, 48, 382, 14],⟨areaIndex (2,4,8),true,(148461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 361, 375, 49, 22, 12],⟨areaIndex (4,8,9),true,(51143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[338, 25, 372, 27, 381, 37, 348],⟨areaIndex (3,4,7),true,(76341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[339, 26, 373, 28, 380, 37, 46],⟨areaIndex (3,7,8),true,(132073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[337, 4, 374, 385, 19, 44, 35],⟨areaIndex (3,5,7),true,(362749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[338, 5, 375, 386, 27, 38, 344],⟨areaIndex (5,7,8),true,(12659/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[338, 351, 33, 40, 9, 46],⟨areaIndex (2,3,8),true,(248759/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(248759/1000000)⟩, ⟨areaIndex (5,7,8),true,(12659/100000)⟩, ⟨areaIndex (3,5,7),true,(362749/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(132073/1000000)⟩, ⟨areaIndex (3,4,7),true,(76341/500000)⟩, ⟨areaIndex (4,8,9),true,(51143/500000)⟩,
   ⟨areaIndex (2,4,8),true,(148461/1000000)⟩, ⟨areaIndex (2,7,9),true,(3767/31250)⟩, ⟨areaIndex (2,4,5),false,(880003/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(268221/1000000)⟩, ⟨areaIndex (1,2,3),true,(146883/1000000)⟩, ⟨areaIndex (1,2,5),true,(150163/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[339, 352, 34, 41, 11, 307],⟨areaIndex (2,5,8),false,(129121/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[55, 4, 367, 371, 393, 23, 30],⟨areaIndex (0,5,7),true,(6693/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[309, 4, 361, 28, 307, 11],⟨areaIndex (3,4,7),false,(13343/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[310, 355, 43, 3, 397, 26, 395],⟨areaIndex (0,1,8),true,(206341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[311, 356, 44, 4, 14, 343],⟨areaIndex (1,3,8),false,(66551/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[13, 20, 364, 57, 394, 40],⟨areaIndex (0,2,7),true,(1163/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 21, 365, 58, 14],⟨areaIndex (4,5,7),false,(158871/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 8, 364, 366, 368, 13],⟨areaIndex (2,4,7),true,(9481/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 9, 365, 367, 370, 46, 58],⟨areaIndex (3,7,9),true,(35307/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 10, 358, 42, 362, 47, 0],⟨areaIndex (3,8,9),true,(134041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[22, 356, 15, 43, 53, 8, 387],⟨areaIndex (0,7,8),true,(132947/1000000)⟩⟩, .regular ⟨.polynomial 28,[377, 12],⟨areaIndex (1,3,5),true,(18161/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(18161/25000)⟩, ⟨areaIndex (0,7,8),true,(132947/1000000)⟩, ⟨areaIndex (3,8,9),true,(134041/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(35307/250000)⟩, ⟨areaIndex (2,4,7),true,(9481/62500)⟩, ⟨areaIndex (4,5,7),false,(158871/250000)⟩,
   ⟨areaIndex (0,2,7),true,(1163/12500)⟩, ⟨areaIndex (1,3,8),false,(66551/125000)⟩, ⟨areaIndex (0,1,8),true,(206341/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(13343/50000)⟩, ⟨areaIndex (0,5,7),true,(6693/50000)⟩, ⟨areaIndex (2,5,8),false,(129121/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 29,[369, 15],⟨areaIndex (2,3,5),true,(731923/1000000)⟩⟩, .regular ⟨.polynomial 60,[9, 394, 380],⟨areaIndex (0,1,4),true,(392341/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 3, 371],⟨areaIndex (0,2,8),true,(318987/1000000)⟩⟩, .regular ⟨.polynomial 33,[396, 4, 364],⟨areaIndex (0,4,7),true,(318947/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[386, 384, 20],⟨areaIndex (1,3,4),true,(169341/500000)⟩⟩, .regular ⟨.polynomial 36,[387, 383, 20],⟨areaIndex (1,3,8),true,(318073/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[377, 375, 19],⟨areaIndex (2,5,8),true,(31259/100000)⟩⟩, .regular ⟨.polynomial 38,[378, 26, 44],⟨areaIndex (2,5,9),true,(184821/500000)⟩⟩,
   .regular ⟨.polynomial 39,[372, 10, 366],⟨areaIndex (3,5,9),true,(320041/1000000)⟩⟩, .regular ⟨.polynomial 63,[410, 380, 56, 13, 29],⟨areaIndex (0,2,7),true,(93063/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[58, 2, 384, 383, 329],⟨areaIndex (2,4,9),true,(120063/1000000)⟩⟩, .regular ⟨.polynomial 61,[384, 376, 0, 378, 35],⟨areaIndex (2,3,4),true,(60051/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(60051/500000)⟩, ⟨areaIndex (2,4,9),true,(120063/1000000)⟩, ⟨areaIndex (0,2,7),true,(93063/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(320041/1000000)⟩, ⟨areaIndex (2,5,9),true,(184821/500000)⟩, ⟨areaIndex (2,5,8),true,(31259/100000)⟩,
   ⟨areaIndex (1,3,8),true,(318073/1000000)⟩, ⟨areaIndex (1,3,4),true,(169341/500000)⟩, ⟨areaIndex (0,4,7),true,(318947/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(318987/1000000)⟩, ⟨areaIndex (0,1,4),true,(392341/1000000)⟩, ⟨areaIndex (2,3,5),true,(731923/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 9,[35, 376, 12, 5, 331],⟨areaIndex (1,5,8),true,(132879/500000)⟩⟩, .regular ⟨.polynomial 10,[386, 377, 6, 380, 332],⟨areaIndex (4,5,8),true,(103211/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[53, 394, 10, 396, 23],⟨areaIndex (0,1,7),true,(4187/25000)⟩⟩, .regular ⟨.polynomial 44,[397, 19, 395, 53, 24],⟨areaIndex (1,2,7),true,(14729/125000)⟩⟩,
   .regular ⟨.polynomial 57,[398, 52, 396, 19, 25],⟨areaIndex (1,7,9),true,(26367/250000)⟩⟩, .regular ⟨.polynomial 46,[14, 381, 413, 10, 46],⟨areaIndex (0,5,8),true,(937/8000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 419, 10, 416, 392, 413, 337],⟨areaIndex (0,4,9),true,(368123/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 408, 384, 9, 393, 15, 340],⟨areaIndex (0,3,7),true,(4043/25000)⟩⟩,
   .regular ⟨.polynomial 64,[55, 391, 54, 4, 424, 58, 371],⟨areaIndex (0,2,7),true,(233/2500)⟩⟩, .regular ⟨.polynomial 13,[21, 390, 385, 5, 15, 392, 52],⟨areaIndex (2,3,7),true,(186619/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 411, 56, 5, 426, 25, 347],⟨areaIndex (5,7,9),true,(31249/200000)⟩⟩, .regular ⟨.polynomial 50,[11, 412, 421, 42, 424, 26, 377],⟨areaIndex (4,7,9),true,(80767/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(80767/500000)⟩, ⟨areaIndex (5,7,9),true,(31249/200000)⟩, ⟨areaIndex (2,3,7),true,(186619/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(233/2500)⟩, ⟨areaIndex (0,3,7),true,(4043/25000)⟩, ⟨areaIndex (0,4,9),true,(368123/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(937/8000)⟩, ⟨areaIndex (1,7,9),true,(26367/250000)⟩, ⟨areaIndex (1,2,7),true,(14729/125000)⟩,
   ⟨areaIndex (0,1,7),true,(4187/25000)⟩, ⟨areaIndex (4,5,8),true,(103211/1000000)⟩, ⟨areaIndex (1,5,8),true,(132879/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 16,[9, 4, 406],⟨areaIndex (0,1,3),true,(2111/5000)⟩⟩, .regular ⟨.polynomial 65,[4, 414, 44],⟨areaIndex (0,2,9),true,(38343/125000)⟩⟩,
   .regular ⟨.polynomial 51,[422, 8, 390],⟨areaIndex (0,3,5),true,(97/320)⟩⟩, .regular ⟨.polynomial 18,[11, 407, 31],⟨areaIndex (1,2,4),true,(11329/31250)⟩⟩,
   .regular ⟨.polynomial 58,[12, 406, 397],⟨areaIndex (1,2,8),true,(37979/125000)⟩⟩, .regular ⟨.polynomial 52,[380, 23, 393],⟨areaIndex (1,5,8),false,(289549/500000)⟩⟩,
   .regular ⟨.polynomial 53,[410, 13, 6],⟨areaIndex (1,4,9),true,(180001/500000)⟩⟩, .regular ⟨.polynomial 54,[350, 24, 395],⟨areaIndex (2,3,8),false,(50141/100000)⟩⟩,
   .regular ⟨.polynomial 20,[403, 51, 9],⟨areaIndex (2,5,9),true,(369789/1000000)⟩⟩, .regular ⟨.polynomial 21,[19, 394, 46],⟨areaIndex (4,5,7),true,(322801/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[29],⟨areaIndex (0,1,4),false,(330659/500000)⟩⟩, .regular ⟨.polynomial 23,[33],⟨areaIndex (1,3,4),false,(607659/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(607659/1000000)⟩, ⟨areaIndex (0,1,4),false,(330659/500000)⟩, ⟨areaIndex (4,5,7),true,(322801/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(369789/1000000)⟩, ⟨areaIndex (2,3,8),false,(50141/100000)⟩, ⟨areaIndex (1,4,9),true,(180001/500000)⟩,
   ⟨areaIndex (1,5,8),false,(289549/500000)⟩, ⟨areaIndex (1,2,8),true,(37979/125000)⟩, ⟨areaIndex (1,2,4),true,(11329/31250)⟩,
   ⟨areaIndex (0,3,5),true,(97/320)⟩, ⟨areaIndex (0,2,9),true,(38343/125000)⟩, ⟨areaIndex (0,1,3),true,(2111/5000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (4,5,9),false,(630211/1000000)⟩⟩, .support 59 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 48] ⟨areaIndex (1,2,5),true,(30087/200000)⟩,
   .support 62 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,2,3),true,(147187/1000000)⟩, .regular ⟨.polynomial 26,[38],⟨areaIndex (3,4,5),false,(268077/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[28],⟨areaIndex (2,4,5),false,(439949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[366, 423, 21, 26, 15, 426, 415],⟨areaIndex (2,7,9),true,(12057/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 421, 435, 50, 443, 14],⟨areaIndex (2,4,8),true,(148577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 422, 436, 51, 24, 12],⟨areaIndex (4,8,9),true,(51197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[399, 27, 433, 29, 442, 39, 409],⟨areaIndex (3,4,7),true,(152761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[400, 28, 434, 30, 441, 39, 47],⟨areaIndex (3,7,8),true,(13213/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[398, 4, 435, 25, 19, 45, 37],⟨areaIndex (3,5,7),true,(181429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[399, 5, 436, 26, 29, 40, 405],⟨areaIndex (5,7,8),true,(126617/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(126617/1000000)⟩, ⟨areaIndex (3,5,7),true,(181429/500000)⟩, ⟨areaIndex (3,7,8),true,(13213/100000)⟩,
   ⟨areaIndex (3,4,7),true,(152761/1000000)⟩, ⟨areaIndex (4,8,9),true,(51197/500000)⟩, ⟨areaIndex (2,4,8),true,(148577/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12057/100000)⟩, ⟨areaIndex (2,4,5),false,(439949/500000)⟩, ⟨areaIndex (3,4,5),false,(268077/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(147187/1000000)⟩, ⟨areaIndex (1,2,5),true,(30087/200000)⟩, ⟨areaIndex (4,5,9),false,(630211/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[399, 412, 35, 42, 9, 47],⟨areaIndex (2,3,8),true,(12447/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[400, 413, 36, 43, 11, 368],⟨areaIndex (2,5,8),false,(516327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 4, 428, 432, 454, 23, 32],⟨areaIndex (0,5,7),true,(66959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[370, 4, 422, 29, 368, 11],⟨areaIndex (3,4,7),false,(133411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[371, 416, 45, 3, 458, 27, 456],⟨areaIndex (0,1,8),true,(25807/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[372, 417, 46, 4, 14, 404],⟨areaIndex (1,3,8),false,(532297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 20, 425, 58, 13],⟨areaIndex (4,5,7),false,(317601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 7, 424, 426, 428, 12],⟨areaIndex (2,4,7),true,(151763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 8, 425, 427, 430, 47, 58],⟨areaIndex (3,7,9),true,(70643/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 9, 418, 43, 422, 48, 0],⟨areaIndex (3,8,9),true,(67043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 416, 14, 44, 54, 7, 447],⟨areaIndex (0,7,8),true,(132991/1000000)⟩⟩, .regular ⟨.polynomial 28,[437, 11],⟨areaIndex (1,3,5),true,(726467/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(726467/1000000)⟩, ⟨areaIndex (0,7,8),true,(132991/1000000)⟩, ⟨areaIndex (3,8,9),true,(67043/500000)⟩,
   ⟨areaIndex (3,7,9),true,(70643/500000)⟩, ⟨areaIndex (2,4,7),true,(151763/1000000)⟩, ⟨areaIndex (4,5,7),false,(317601/500000)⟩,
   ⟨areaIndex (1,3,8),false,(532297/1000000)⟩, ⟨areaIndex (0,1,8),true,(25807/125000)⟩, ⟨areaIndex (3,4,7),false,(133411/500000)⟩,
   ⟨areaIndex (0,5,7),true,(66959/500000)⟩, ⟨areaIndex (2,5,8),false,(516327/1000000)⟩, ⟨areaIndex (2,3,8),true,(12447/50000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 29,[429, 14],⟨areaIndex (2,3,5),true,(36599/50000)⟩⟩, .regular ⟨.polynomial 60,[8, 454, 440],⟨areaIndex (0,1,4),true,(49057/125000)⟩⟩,
   .regular ⟨.polynomial 30,[41, 3, 431],⟨areaIndex (0,2,8),true,(319191/1000000)⟩⟩, .regular ⟨.polynomial 33,[456, 4, 424],⟨areaIndex (0,4,7),true,(318991/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[446, 444, 19],⟨areaIndex (1,3,4),true,(338761/1000000)⟩⟩, .regular ⟨.polynomial 36,[447, 443, 19],⟨areaIndex (1,3,8),true,(31813/100000)⟩⟩,
   .regular ⟨.polynomial 37,[437, 435, 18],⟨areaIndex (2,5,8),true,(312617/1000000)⟩⟩, .regular ⟨.polynomial 38,[438, 25, 44],⟨areaIndex (2,5,9),true,(73963/200000)⟩⟩,
   .regular ⟨.polynomial 39,[432, 10, 426],⟨areaIndex (3,5,9),true,(160043/500000)⟩⟩, .regular ⟨.polynomial 41,[57, 1, 443, 442, 388],⟨areaIndex (2,4,9),true,(120129/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[443, 435, 0, 437, 33],⟨areaIndex (2,3,4),true,(6007/50000)⟩⟩, .regular ⟨.polynomial 9,[33, 435, 11, 4, 390],⟨areaIndex (1,5,8),true,(265817/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(265817/1000000)⟩, ⟨areaIndex (2,3,4),true,(6007/50000)⟩, ⟨areaIndex (2,4,9),true,(120129/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(160043/500000)⟩, ⟨areaIndex (2,5,9),true,(73963/200000)⟩, ⟨areaIndex (2,5,8),true,(312617/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(31813/100000)⟩, ⟨areaIndex (1,3,4),true,(338761/1000000)⟩, ⟨areaIndex (0,4,7),true,(318991/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(319191/1000000)⟩, ⟨areaIndex (0,1,4),true,(49057/125000)⟩, ⟨areaIndex (2,3,5),true,(36599/50000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 10,[445, 436, 5, 439, 391],⟨areaIndex (4,5,8),true,(51607/500000)⟩⟩, .regular ⟨.polynomial 43,[53, 453, 9, 455, 21],⟨areaIndex (0,1,7),true,(3351/20000)⟩⟩,
   .regular ⟨.polynomial 44,[456, 18, 454, 52, 22],⟨areaIndex (1,2,7),true,(58971/500000)⟩⟩, .regular ⟨.polynomial 57,[457, 51, 455, 18, 23],⟨areaIndex (1,7,9),true,(52773/500000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 440, 472, 9, 44],⟨areaIndex (0,5,8),true,(23437/200000)⟩⟩, .regular ⟨.polynomial 47,[8, 478, 9, 475, 451, 472, 396],⟨areaIndex (0,4,9),true,(36821/100000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 467, 443, 57, 452, 14, 399],⟨areaIndex (0,3,7),true,(80893/500000)⟩⟩, .regular ⟨.polynomial 64,[54, 450, 52, 4, 483, 57, 430],⟨areaIndex (0,2,7),true,(11661/125000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 449, 444, 5, 14, 451, 50],⟨areaIndex (2,3,7),true,(186697/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 470, 54, 5, 485, 24, 406],⟨areaIndex (5,7,9),true,(156303/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 471, 480, 40, 483, 25, 436],⟨areaIndex (4,7,9),true,(20199/125000)⟩⟩, .regular ⟨.polynomial 16,[9, 4, 465],⟨areaIndex (0,1,3),true,(6599/15625)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(6599/15625)⟩, ⟨areaIndex (4,7,9),true,(20199/125000)⟩, ⟨areaIndex (5,7,9),true,(156303/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(186697/1000000)⟩, ⟨areaIndex (0,2,7),true,(11661/125000)⟩, ⟨areaIndex (0,3,7),true,(80893/500000)⟩,
   ⟨areaIndex (0,4,9),true,(36821/100000)⟩, ⟨areaIndex (0,5,8),true,(23437/200000)⟩, ⟨areaIndex (1,7,9),true,(52773/500000)⟩,
   ⟨areaIndex (1,2,7),true,(58971/500000)⟩, ⟨areaIndex (0,1,7),true,(3351/20000)⟩, ⟨areaIndex (4,5,8),true,(51607/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 65,[4, 473, 42],⟨areaIndex (0,2,9),true,(153429/500000)⟩⟩, .regular ⟨.polynomial 51,[481, 8, 449],⟨areaIndex (0,3,5),true,(60637/200000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 466, 30],⟨areaIndex (1,2,4),true,(72541/200000)⟩⟩, .regular ⟨.polynomial 58,[12, 465, 456],⟨areaIndex (1,2,8),true,(151971/500000)⟩⟩,
   .regular ⟨.polynomial 52,[439, 22, 452],⟨areaIndex (1,5,8),false,(579041/1000000)⟩⟩, .regular ⟨.polynomial 53,[469, 13, 6],⟨areaIndex (1,4,9),true,(180069/500000)⟩⟩,
   .regular ⟨.polynomial 54,[409, 23, 454],⟨areaIndex (2,3,8),false,(501383/1000000)⟩⟩, .regular ⟨.polynomial 20,[462, 49, 9],⟨areaIndex (2,5,9),true,(369873/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 453, 44],⟨areaIndex (4,5,7),true,(322831/1000000)⟩⟩, .regular ⟨.polynomial 23,[28],⟨areaIndex (0,1,4),false,(661239/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[32],⟨areaIndex (1,3,4),false,(75943/125000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (4,5,9),false,(630127/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(630127/1000000)⟩, ⟨areaIndex (1,3,4),false,(75943/125000)⟩, ⟨areaIndex (0,1,4),false,(661239/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(322831/1000000)⟩, ⟨areaIndex (2,5,9),true,(369873/1000000)⟩, ⟨areaIndex (2,3,8),false,(501383/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(180069/500000)⟩, ⟨areaIndex (1,5,8),false,(579041/1000000)⟩, ⟨areaIndex (1,2,8),true,(151971/500000)⟩,
   ⟨areaIndex (1,2,4),true,(72541/200000)⟩, ⟨areaIndex (0,3,5),true,(60637/200000)⟩, ⟨areaIndex (0,2,9),true,(153429/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.support 59 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [8, 46] ⟨areaIndex (1,2,5),true,(18817/125000)⟩, .support 62 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 2] ⟨areaIndex (1,2,3),true,(1473/10000)⟩,
   .regular ⟨.polynomial 26,[37],⟨areaIndex (3,4,5),false,(13401/50000)⟩⟩, .regular ⟨.polynomial 27,[28],⟨areaIndex (2,4,5),false,(43993/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[425, 482, 21, 26, 15, 485, 474],⟨areaIndex (2,7,9),true,(24117/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 480, 494, 48, 502, 14],⟨areaIndex (2,4,8),true,(7431/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 481, 495, 49, 24, 12],⟨areaIndex (4,8,9),true,(51219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[458, 27, 492, 29, 501, 38, 468],⟨areaIndex (3,4,7),true,(19099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[459, 28, 493, 30, 500, 38, 46],⟨areaIndex (3,7,8),true,(16519/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[457, 4, 494, 25, 19, 44, 36],⟨areaIndex (3,5,7),true,(362917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[458, 5, 495, 26, 29, 39, 464],⟨areaIndex (5,7,8),true,(15829/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[458, 471, 35, 41, 9, 46],⟨areaIndex (2,3,8),true,(249011/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(249011/1000000)⟩, ⟨areaIndex (5,7,8),true,(15829/125000)⟩, ⟨areaIndex (3,5,7),true,(362917/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(16519/125000)⟩, ⟨areaIndex (3,4,7),true,(19099/125000)⟩, ⟨areaIndex (4,8,9),true,(51219/500000)⟩,
   ⟨areaIndex (2,4,8),true,(7431/50000)⟩, ⟨areaIndex (2,7,9),true,(24117/200000)⟩, ⟨areaIndex (2,4,5),false,(43993/50000)⟩,
   ⟨areaIndex (3,4,5),false,(13401/50000)⟩, ⟨areaIndex (1,2,3),true,(1473/10000)⟩, ⟨areaIndex (1,2,5),true,(18817/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[459, 472, 36, 42, 11, 427],⟨areaIndex (2,5,8),false,(103253/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[55, 4, 487, 491, 513, 23, 32],⟨areaIndex (0,5,7),true,(133947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[429, 4, 481, 29, 427, 11],⟨areaIndex (3,4,7),false,(266807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[430, 475, 44, 3, 517, 27, 515],⟨areaIndex (0,1,8),true,(12907/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[431, 476, 45, 4, 14, 463],⟨areaIndex (1,3,8),false,(16633/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 20, 484, 57, 13],⟨areaIndex (4,5,7),false,(635097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 7, 483, 485, 487, 12],⟨areaIndex (2,4,7),true,(151789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 8, 484, 486, 489, 46, 57],⟨areaIndex (3,7,9),true,(35327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 9, 477, 43, 481, 47, 0],⟨areaIndex (3,8,9),true,(16763/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 475, 14, 44, 53, 7, 506],⟨areaIndex (0,7,8),true,(13301/100000)⟩⟩,
   .regular ⟨.polynomial 28,[496, 11],⟨areaIndex (1,3,5),true,(363241/500000)⟩⟩, .regular ⟨.polynomial 29,[488, 14],⟨areaIndex (2,3,5),true,(366001/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(366001/500000)⟩, ⟨areaIndex (1,3,5),true,(363241/500000)⟩, ⟨areaIndex (0,7,8),true,(13301/100000)⟩,
   ⟨areaIndex (3,8,9),true,(16763/125000)⟩, ⟨areaIndex (3,7,9),true,(35327/250000)⟩, ⟨areaIndex (2,4,7),true,(151789/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(635097/1000000)⟩, ⟨areaIndex (1,3,8),false,(16633/31250)⟩, ⟨areaIndex (0,1,8),true,(12907/62500)⟩,
   ⟨areaIndex (3,4,7),false,(266807/1000000)⟩, ⟨areaIndex (0,5,7),true,(133947/1000000)⟩, ⟨areaIndex (2,5,8),false,(103253/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 60,[8, 513, 499],⟨areaIndex (0,1,4),true,(6133/15625)⟩⟩, .regular ⟨.polynomial 30,[41, 3, 490],⟨areaIndex (0,2,8),true,(159649/500000)⟩⟩,
   .regular ⟨.polynomial 33,[515, 4, 483],⟨areaIndex (0,4,7),true,(31901/100000)⟩⟩, .regular ⟨.polynomial 35,[505, 503, 19],⟨areaIndex (1,3,4),true,(42349/125000)⟩⟩,
   .regular ⟨.polynomial 36,[506, 502, 19],⟨areaIndex (1,3,8),true,(39769/125000)⟩⟩, .regular ⟨.polynomial 37,[496, 494, 18],⟨areaIndex (2,5,8),true,(39079/125000)⟩⟩,
   .regular ⟨.polynomial 38,[497, 25, 44],⟨areaIndex (2,5,9),true,(11559/31250)⟩⟩, .regular ⟨.polynomial 39,[491, 10, 485],⟨areaIndex (3,5,9),true,(40013/125000)⟩⟩,
   .regular ⟨.polynomial 41,[57, 1, 502, 501, 447],⟨areaIndex (2,4,9),true,(60077/500000)⟩⟩, .regular ⟨.polynomial 61,[502, 494, 0, 496, 33],⟨areaIndex (2,3,4),true,(751/6250)⟩⟩,
   .regular ⟨.polynomial 9,[33, 494, 11, 4, 449],⟨areaIndex (1,5,8),true,(66461/250000)⟩⟩, .regular ⟨.polynomial 10,[504, 495, 5, 498, 450],⟨areaIndex (4,5,8),true,(20643/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(20643/200000)⟩, ⟨areaIndex (1,5,8),true,(66461/250000)⟩, ⟨areaIndex (2,3,4),true,(751/6250)⟩,
   ⟨areaIndex (2,4,9),true,(60077/500000)⟩, ⟨areaIndex (3,5,9),true,(40013/125000)⟩, ⟨areaIndex (2,5,9),true,(11559/31250)⟩,
   ⟨areaIndex (2,5,8),true,(39079/125000)⟩, ⟨areaIndex (1,3,8),true,(39769/125000)⟩, ⟨areaIndex (1,3,4),true,(42349/125000)⟩,
   ⟨areaIndex (0,4,7),true,(31901/100000)⟩, ⟨areaIndex (0,2,8),true,(159649/500000)⟩, ⟨areaIndex (0,1,4),true,(6133/15625)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 43,[53, 512, 9, 514, 21],⟨areaIndex (0,1,7),true,(167589/1000000)⟩⟩, .regular ⟨.polynomial 44,[515, 18, 513, 52, 22],⟨areaIndex (1,2,7),true,(3687/31250)⟩⟩,
   .regular ⟨.polynomial 57,[516, 51, 514, 18, 23],⟨areaIndex (1,7,9),true,(5279/50000)⟩⟩, .regular ⟨.polynomial 46,[13, 499, 531, 9, 44],⟨areaIndex (0,5,8),true,(58607/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 537, 9, 534, 510, 531, 455],⟨areaIndex (0,4,9),true,(184123/500000)⟩⟩, .regular ⟨.polynomial 48,[7, 526, 502, 57, 511, 14, 458],⟨areaIndex (0,3,7),true,(6473/40000)⟩⟩,
   .regular ⟨.polynomial 64,[54, 509, 52, 4, 542, 57, 489],⟨areaIndex (0,2,7),true,(5833/62500)⟩⟩, .regular ⟨.polynomial 13,[20, 508, 503, 5, 14, 510, 50],⟨areaIndex (2,3,7),true,(23341/125000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 529, 54, 5, 544, 24, 465],⟨areaIndex (5,7,9),true,(156331/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 530, 539, 40, 542, 25, 495],⟨areaIndex (4,7,9),true,(10101/62500)⟩⟩,
   .regular ⟨.polynomial 16,[9, 4, 524],⟨areaIndex (0,1,3),true,(211207/500000)⟩⟩, .regular ⟨.polynomial 65,[4, 532, 42],⟨areaIndex (0,2,9),true,(306913/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(306913/1000000)⟩, ⟨areaIndex (0,1,3),true,(211207/500000)⟩, ⟨areaIndex (4,7,9),true,(10101/62500)⟩,
   ⟨areaIndex (5,7,9),true,(156331/1000000)⟩, ⟨areaIndex (2,3,7),true,(23341/125000)⟩, ⟨areaIndex (0,2,7),true,(5833/62500)⟩,
   ⟨areaIndex (0,3,7),true,(6473/40000)⟩, ⟨areaIndex (0,4,9),true,(184123/500000)⟩, ⟨areaIndex (0,5,8),true,(58607/500000)⟩,
   ⟨areaIndex (1,7,9),true,(5279/50000)⟩, ⟨areaIndex (1,2,7),true,(3687/31250)⟩, ⟨areaIndex (0,1,7),true,(167589/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 51,[540, 8, 508],⟨areaIndex (0,3,5),true,(151607/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 525, 30],⟨areaIndex (1,2,4),true,(362773/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 524, 515],⟨areaIndex (1,2,8),true,(18999/62500)⟩⟩, .regular ⟨.polynomial 53,[527, 12, 5],⟨areaIndex (1,4,9),true,(90049/250000)⟩⟩,
   .regular ⟨.polynomial 54,[467, 22, 512],⟨areaIndex (2,3,8),false,(62671/125000)⟩⟩, .regular ⟨.polynomial 20,[520, 48, 8],⟨areaIndex (2,5,9),true,(92479/250000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 511, 43],⟨areaIndex (4,5,7),true,(322847/1000000)⟩⟩, .regular ⟨.polynomial 23,[27],⟨areaIndex (0,1,4),false,(82651/125000)⟩⟩,
   .regular ⟨.polynomial 23,[31],⟨areaIndex (1,3,4),false,(9492/15625)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (4,5,9),false,(157521/250000)⟩⟩,
   .support 59 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [7, 45] ⟨areaIndex (1,2,5),true,(9411/62500)⟩, .support 62 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 2] ⟨areaIndex (1,2,3),true,(147347/1000000)⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(147347/1000000)⟩, ⟨areaIndex (1,2,5),true,(9411/62500)⟩, ⟨areaIndex (4,5,9),false,(157521/250000)⟩,
   ⟨areaIndex (1,3,4),false,(9492/15625)⟩, ⟨areaIndex (0,1,4),false,(82651/125000)⟩, ⟨areaIndex (4,5,7),true,(322847/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(92479/250000)⟩, ⟨areaIndex (2,3,8),false,(62671/125000)⟩, ⟨areaIndex (1,4,9),true,(90049/250000)⟩,
   ⟨areaIndex (1,2,8),true,(18999/62500)⟩, ⟨areaIndex (1,2,4),true,(362773/1000000)⟩, ⟨areaIndex (0,3,5),true,(151607/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 26,[36],⟨areaIndex (3,4,5),false,(133999/500000)⟩⟩, .regular ⟨.polynomial 27,[27],⟨areaIndex (2,4,5),false,(5499/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[483, 540, 20, 25, 14, 543, 532],⟨areaIndex (2,7,9),true,(7537/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 538, 552, 47, 560, 13],⟨areaIndex (2,4,8),true,(37159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 539, 553, 48, 23, 12],⟨areaIndex (4,8,9),true,(12807/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[516, 26, 550, 28, 559, 37, 526],⟨areaIndex (3,4,7),true,(30561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[517, 27, 551, 29, 558, 37, 45],⟨areaIndex (3,7,8),true,(132161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[515, 4, 552, 24, 18, 43, 35],⟨areaIndex (3,5,7),true,(72589/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[516, 5, 553, 25, 28, 38, 522],⟨areaIndex (5,7,8),true,(126639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[516, 529, 34, 40, 9, 45],⟨areaIndex (2,3,8),true,(249039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[517, 530, 35, 41, 11, 485],⟨areaIndex (2,5,8),false,(516241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[54, 4, 545, 549, 571, 22, 31],⟨areaIndex (0,5,7),true,(133961/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(133961/1000000)⟩, ⟨areaIndex (2,5,8),false,(516241/1000000)⟩, ⟨areaIndex (2,3,8),true,(249039/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(126639/1000000)⟩, ⟨areaIndex (3,5,7),true,(72589/200000)⟩, ⟨areaIndex (3,7,8),true,(132161/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(30561/200000)⟩, ⟨areaIndex (4,8,9),true,(12807/125000)⟩, ⟨areaIndex (2,4,8),true,(37159/250000)⟩,
   ⟨areaIndex (2,7,9),true,(7537/62500)⟩, ⟨areaIndex (2,4,5),false,(5499/6250)⟩, ⟨areaIndex (3,4,5),false,(133999/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[487, 4, 539, 28, 485, 11],⟨areaIndex (3,4,7),false,(266801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[488, 533, 43, 3, 575, 26, 573],⟨areaIndex (0,1,8),true,(41309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 19, 541, 55, 12],⟨areaIndex (4,5,7),false,(635051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 6, 540, 542, 544, 11],⟨areaIndex (2,4,7),true,(151799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 7, 541, 543, 546, 44, 55],⟨areaIndex (3,7,9),true,(141317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 8, 534, 41, 538, 45, 0],⟨areaIndex (3,8,9),true,(134111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 532, 13, 42, 51, 6, 563],⟨areaIndex (0,7,8),true,(133019/1000000)⟩⟩, .regular ⟨.polynomial 28,[553, 10],⟨areaIndex (1,3,5),true,(726489/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[545, 13],⟨areaIndex (2,3,5),true,(732011/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 570, 556],⟨areaIndex (0,1,4),true,(78509/200000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 3, 547],⟨areaIndex (0,2,8),true,(319347/1000000)⟩⟩, .regular ⟨.polynomial 33,[572, 4, 540],⟨areaIndex (0,4,7),true,(319019/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(319019/1000000)⟩, ⟨areaIndex (0,2,8),true,(319347/1000000)⟩, ⟨areaIndex (0,1,4),true,(78509/200000)⟩,
   ⟨areaIndex (2,3,5),true,(732011/1000000)⟩, ⟨areaIndex (1,3,5),true,(726489/1000000)⟩, ⟨areaIndex (0,7,8),true,(133019/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(134111/1000000)⟩, ⟨areaIndex (3,7,9),true,(141317/1000000)⟩, ⟨areaIndex (2,4,7),true,(151799/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(635051/1000000)⟩, ⟨areaIndex (0,1,8),true,(41309/200000)⟩, ⟨areaIndex (3,4,7),false,(266801/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 35,[562, 560, 18],⟨areaIndex (1,3,4),true,(67761/200000)⟩⟩, .regular ⟨.polynomial 36,[563, 559, 18],⟨areaIndex (1,3,8),true,(318161/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[553, 551, 17],⟨areaIndex (2,5,8),true,(312639/1000000)⟩⟩, .regular ⟨.polynomial 38,[554, 24, 42],⟨areaIndex (2,5,9),true,(369923/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[548, 10, 542],⟨areaIndex (3,5,9),true,(320111/1000000)⟩⟩, .regular ⟨.polynomial 66,[53, 546, 20],⟨areaIndex (4,5,7),true,(161427/500000)⟩⟩,
   .regular ⟨.polynomial 41,[56, 2, 560, 559, 505],⟨areaIndex (2,4,9),true,(120167/1000000)⟩⟩, .regular ⟨.polynomial 61,[560, 552, 0, 554, 33],⟨areaIndex (2,3,4),true,(12017/100000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 552, 12, 5, 507],⟨areaIndex (1,5,8),true,(265857/1000000)⟩⟩, .regular ⟨.polynomial 43,[51, 569, 9, 571, 20],⟨areaIndex (0,1,7),true,(167609/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[572, 18, 570, 50, 21],⟨areaIndex (1,2,7),true,(118001/1000000)⟩⟩, .regular ⟨.polynomial 67,[573, 5, 571, 27, 22],⟨areaIndex (1,5,7),true,(239051/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(239051/1000000)⟩, ⟨areaIndex (1,2,7),true,(118001/1000000)⟩, ⟨areaIndex (0,1,7),true,(167609/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(265857/1000000)⟩, ⟨areaIndex (2,3,4),true,(12017/100000)⟩, ⟨areaIndex (2,4,9),true,(120167/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(161427/500000)⟩, ⟨areaIndex (3,5,9),true,(320111/1000000)⟩, ⟨areaIndex (2,5,9),true,(369923/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(312639/1000000)⟩, ⟨areaIndex (1,3,8),true,(318161/1000000)⟩, ⟨areaIndex (1,3,4),true,(67761/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 46,[13, 556, 588, 9, 43],⟨areaIndex (0,5,8),true,(29307/250000)⟩⟩, .regular ⟨.polynomial 48,[5, 582, 558, 54, 567, 13, 514],⟨areaIndex (0,3,7),true,(161843/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[51, 565, 49, 3, 598, 54, 545],⟨areaIndex (0,2,7),true,(93347/1000000)⟩⟩, .regular ⟨.polynomial 65,[0, 584, 36],⟨areaIndex (0,2,9),true,(306939/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[592, 3, 560],⟨areaIndex (0,3,5),true,(75807/250000)⟩⟩, .regular ⟨.polynomial 18,[6, 577, 25],⟨areaIndex (1,2,4),true,(907/2500)⟩⟩,
   .regular ⟨.polynomial 58,[7, 576, 567],⟨areaIndex (1,2,8),true,(304001/1000000)⟩⟩, .regular ⟨.polynomial 23,[18],⟨areaIndex (0,1,4),false,(132239/200000)⟩⟩,
   .regular ⟨.polynomial 23,[22],⟨areaIndex (1,3,4),false,(121491/200000)⟩⟩, .support 59 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 34] ⟨areaIndex (1,2,5),true,(150591/1000000)⟩,
   .support 62 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 1] ⟨areaIndex (1,2,3),true,(14737/100000)⟩, .regular ⟨.polynomial 26,[26],⟨areaIndex (3,4,5),false,(267989/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(267989/1000000)⟩, ⟨areaIndex (1,2,3),true,(14737/100000)⟩, ⟨areaIndex (1,2,5),true,(150591/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(121491/200000)⟩, ⟨areaIndex (0,1,4),false,(132239/200000)⟩, ⟨areaIndex (1,2,8),true,(304001/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(907/2500)⟩, ⟨areaIndex (0,3,5),true,(75807/250000)⟩, ⟨areaIndex (0,2,9),true,(306939/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93347/1000000)⟩, ⟨areaIndex (0,3,7),true,(161843/1000000)⟩, ⟨areaIndex (0,5,8),true,(29307/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[529, 586, 10, 14, 8, 589, 578],⟨areaIndex (2,7,9),true,(24119/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 584, 598, 35, 606, 7],⟨areaIndex (2,4,8),true,(148643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[558, 1, 595, 11, 13, 23, 564],⟨areaIndex (5,7,8),true,(63321/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[558, 571, 18, 25, 4, 30],⟨areaIndex (2,3,8),true,(4981/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[559, 572, 19, 26, 6, 527],⟨areaIndex (2,5,8),false,(516231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[528, 573, 26, 1, 7, 33],⟨areaIndex (1,5,8),true,(132929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 3, 579, 581, 583, 4],⟨areaIndex (2,4,7),true,(151803/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(151803/1000000)⟩, ⟨areaIndex (1,5,8),true,(132929/500000)⟩, ⟨areaIndex (2,5,8),false,(516231/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(4981/20000)⟩, ⟨areaIndex (5,7,8),true,(63321/500000)⟩, ⟨areaIndex (2,4,8),true,(148643/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24119/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(75807/250000)⟩, ⟨areaIndex (0,5,8),true,(29307/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(907/2500)⟩, ⟨areaIndex (1,2,7),true,(118001/1000000)⟩, ⟨areaIndex (1,2,8),true,(304001/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(726489/1000000)⟩, ⟨areaIndex (1,5,7),true,(239051/1000000)⟩, ⟨areaIndex (1,5,8),true,(132929/500000)⟩,
   ⟨areaIndex (2,3,5),true,(732011/1000000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(151803/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(148643/1000000)⟩, ⟨areaIndex (3,4,5),false,(267989/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(320111/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpppmpmStage0
