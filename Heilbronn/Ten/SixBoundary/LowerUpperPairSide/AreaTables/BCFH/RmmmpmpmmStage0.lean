module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmmmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((596763/1000000),(881577/1000000)), ((658597/1000000),(907/1000)), ((596763/1000000),(881577/1000000)), ((658597/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((169177/500000),(73757/100000)), ((131971/1000000),(268427/500000)), ((340423/1000000),(184393/250000)), ((185849/500000),(777767/1000000)), ((188147/250000),(1)), ((119863/1000000),(586871/1000000))]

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
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(604951568221/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(944501041/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,2),false,(2982878349/5000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(658597/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(127992399577/1000000000000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1093542163/10000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (604951568221/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (944501041/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (2982878349/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (658597/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (127992399577/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1093542163/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 2 1 3 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 2 1 3 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 1 2 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 8 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 0 2 3 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 5 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 1 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 1 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 8 0 2 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 8 0 1 3 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,1,3,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,3) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,1,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 1 8 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 3 0 5 7 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 5 0 1 3 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 1 3 4 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 3 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,2,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 3 0 2 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,2,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 8 9 0 2 3 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,3,8,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,3,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (4,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[58, 45, 56, 53, 8],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩, .regular ⟨.polynomial 1,[55, 24, 52, 28, 7],⟨areaIndex (2,3,8),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 27, 52, 29, 9],⟨areaIndex (2,4,9),true,(109563/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 23, 1, 25, 3],⟨areaIndex (2,3,7),true,(61853/500000)⟩⟩,
   .regular ⟨.polynomial 4,[28, 24, 27, 26, 4],⟨areaIndex (2,4,7),true,(60493/500000)⟩⟩, .regular ⟨.polynomial 5,[43, 19, 38, 26, 7],⟨areaIndex (1,5,8),true,(51787/250000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 58, 23, 64, 38, 59, 13],⟨areaIndex (1,4,7),true,(24799/250000)⟩⟩, .regular ⟨.polynomial 7,[41, 58, 23, 65, 37, 61, 13],⟨areaIndex (1,3,8),true,(134603/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 55, 38, 62, 44, 57, 17],⟨areaIndex (2,4,8),true,(73379/500000)⟩⟩, .regular ⟨.polynomial 9,[36, 52, 27, 60, 33, 56, 11],⟨areaIndex (0,4,8),true,(53733/500000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 2, 30, 43, 31, 42, 15],⟨areaIndex (5,7,8),true,(449/3125)⟩⟩, .regular ⟨.polynomial 11,[65, 41, 58, 50, 62, 45, 19],⟨areaIndex (2,3,8),true,(8819/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(8819/50000)⟩, ⟨areaIndex (5,7,8),true,(449/3125)⟩, ⟨areaIndex (0,4,8),true,(53733/500000)⟩,
   ⟨areaIndex (2,4,8),true,(73379/500000)⟩, ⟨areaIndex (1,3,8),true,(134603/1000000)⟩, ⟨areaIndex (1,4,7),true,(24799/250000)⟩,
   ⟨areaIndex (1,5,8),true,(51787/250000)⟩, ⟨areaIndex (2,4,7),true,(60493/500000)⟩, ⟨areaIndex (2,3,7),true,(61853/500000)⟩,
   ⟨areaIndex (2,4,9),true,(109563/1000000)⟩, ⟨areaIndex (2,3,8),true,(11069/100000)⟩, ⟨areaIndex (0,2,5),true,(94949/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 9, 52, 36, 54, 7, 18],⟨areaIndex (5,7,9),true,(97533/1000000)⟩⟩, .regular ⟨.polynomial 13,[56, 10, 24, 66, 55, 4, 14],⟨areaIndex (0,8,9),true,(100251/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 35, 44, 13, 4, 52, 15],⟨areaIndex (0,1,8),true,(28479/250000)⟩⟩, .regular ⟨.polynomial 15,[64, 36, 31, 14, 62, 39, 17],⟨areaIndex (0,4,8),true,(54993/500000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 37, 32, 54, 46, 42, 17],⟨areaIndex (1,3,8),true,(27659/200000)⟩⟩, .regular ⟨.polynomial 17,[41, 64, 62, 5, 16, 33, 23],⟨areaIndex (3,5,8),true,(20367/200000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 2, 64, 48, 73, 34, 27],⟨areaIndex (4,8,9),true,(313/3125)⟩⟩, .regular ⟨.polynomial 19,[46, 8, 37, 39, 45, 31, 20],⟨areaIndex (3,7,8),true,(102323/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 67, 3],⟨areaIndex (0,1,3),true,(345211/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 62, 33],⟨areaIndex (0,4,7),true,(147993/500000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 54, 18],⟨areaIndex (1,2,3),true,(154853/500000)⟩⟩, .regular ⟨.polynomial 23,[45, 43, 12],⟨areaIndex (2,5,8),true,(4121/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(4121/12500)⟩, ⟨areaIndex (1,2,3),true,(154853/500000)⟩, ⟨areaIndex (0,4,7),true,(147993/500000)⟩,
   ⟨areaIndex (0,1,3),true,(345211/1000000)⟩, ⟨areaIndex (3,7,8),true,(102323/1000000)⟩, ⟨areaIndex (4,8,9),true,(313/3125)⟩,
   ⟨areaIndex (3,5,8),true,(20367/200000)⟩, ⟨areaIndex (1,3,8),true,(27659/200000)⟩, ⟨areaIndex (0,4,8),true,(54993/500000)⟩,
   ⟨areaIndex (0,1,8),true,(28479/250000)⟩, ⟨areaIndex (0,8,9),true,(100251/1000000)⟩, ⟨areaIndex (5,7,9),true,(97533/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[46, 43, 11],⟨areaIndex (2,5,9),true,(283533/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 5, 14],⟨areaIndex (3,5,7),true,(173919/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 39, 37],⟨areaIndex (3,5,9),true,(57567/200000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (4,5,9),false,(716467/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (1,2,5),true,(154853/500000)⟩⟩, .regular ⟨.polynomial 29,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[38, 60, 14, 15, 84, 7, 57],⟨areaIndex (2,3,8),true,(215157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[38, 0, 78, 82, 38],⟨areaIndex (0,2,8),false,(582489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,2, true⟩,[39, 1, 79, 83, 42, 37],⟨areaIndex (1,2,8),false,(597999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[40, 2, 80, 84, 32, 3],⟨areaIndex (2,5,8),false,(71281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[41, 3, 81, 85, 79, 58, 52],⟨areaIndex (4,5,8),true,(31151/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[3, 55, 76, 87, 89, 4],⟨areaIndex (2,3,7),true,(29031/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(29031/200000)⟩, ⟨areaIndex (4,5,8),true,(31151/200000)⟩, ⟨areaIndex (2,5,8),false,(71281/125000)⟩,
   ⟨areaIndex (1,2,8),false,(597999/1000000)⟩, ⟨areaIndex (0,2,8),false,(582489/1000000)⟩, ⟨areaIndex (2,3,8),true,(215157/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(154853/500000)⟩, ⟨areaIndex (4,5,9),false,(716467/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(57567/200000)⟩, ⟨areaIndex (3,5,7),true,(173919/500000)⟩, ⟨areaIndex (2,5,9),true,(283533/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[41, 0, 68, 73, 66, 27, 52],⟨areaIndex (4,7,8),true,(100203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[4, 57, 66, 74, 93, 36, 80],⟨areaIndex (0,5,7),true,(93303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[5, 58, 67, 75, 72, 65, 54],⟨areaIndex (3,4,7),true,(107837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[42, 4, 33, 69, 71, 0, 13],⟨areaIndex (3,7,8),true,(123369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[43, 5, 34, 70, 71, 55, 13],⟨areaIndex (3,8,9),true,(29283/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 15, 63, 5, 99, 20, 97],⟨areaIndex (0,1,7),true,(5943/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 24, 18, 11, 100, 21, 98],⟨areaIndex (0,1,8),true,(92337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[13, 25, 19, 12, 14, 76],⟨areaIndex (1,5,8),true,(137081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 33, 64, 66, 15, 80],⟨areaIndex (1,2,7),true,(9601/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 34, 65, 67, 69, 36],⟨areaIndex (2,4,7),true,(34279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 35, 66, 68, 71, 19, 5],⟨areaIndex (3,7,9),true,(66743/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[19, 58, 28, 12, 25, 9, 87],⟨areaIndex (0,7,8),true,(11939/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(11939/100000)⟩, ⟨areaIndex (3,7,9),true,(66743/500000)⟩, ⟨areaIndex (2,4,7),true,(34279/250000)⟩,
   ⟨areaIndex (1,2,7),true,(9601/100000)⟩, ⟨areaIndex (1,5,8),true,(137081/500000)⟩, ⟨areaIndex (0,1,8),true,(92337/500000)⟩,
   ⟨areaIndex (0,1,7),true,(5943/50000)⟩, ⟨areaIndex (3,8,9),true,(29283/200000)⟩, ⟨areaIndex (3,7,8),true,(123369/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(107837/1000000)⟩, ⟨areaIndex (0,5,7),true,(93303/1000000)⟩, ⟨areaIndex (4,7,8),true,(100203/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[68, 8],⟨areaIndex (0,2,3),true,(723219/1000000)⟩⟩, .regular ⟨.polynomial 31,[69, 12],⟨areaIndex (0,2,4),true,(700053/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[70, 10],⟨areaIndex (2,3,5),true,(723219/1000000)⟩⟩, .regular ⟨.polynomial 33,[71, 14],⟨areaIndex (2,4,5),true,(700053/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 99, 35],⟨areaIndex (0,1,3),true,(415969/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 93, 81],⟨areaIndex (0,1,9),true,(15243/50000)⟩⟩,
   .regular ⟨.polynomial 36,[106, 6, 74],⟨areaIndex (0,2,8),true,(30539/100000)⟩⟩, .regular ⟨.polynomial 37,[102, 41, 14],⟨areaIndex (0,3,9),true,(169833/500000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 49, 10],⟨areaIndex (1,2,4),true,(166161/500000)⟩⟩, .regular ⟨.polynomial 39,[12, 86, 77],⟨areaIndex (1,2,8),true,(28201/100000)⟩⟩,
   .regular ⟨.polynomial 40,[90, 86, 11],⟨areaIndex (1,3,9),true,(159743/500000)⟩⟩, .regular ⟨.polynomial 41,[30, 79, 1, 81, 25],⟨areaIndex (1,2,7),true,(96501/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96501/1000000)⟩, ⟨areaIndex (1,3,9),true,(159743/500000)⟩, ⟨areaIndex (1,2,8),true,(28201/100000)⟩,
   ⟨areaIndex (1,2,4),true,(166161/500000)⟩, ⟨areaIndex (0,3,9),true,(169833/500000)⟩, ⟨areaIndex (0,2,8),true,(30539/100000)⟩,
   ⟨areaIndex (0,1,9),true,(15243/50000)⟩, ⟨areaIndex (0,1,3),true,(415969/1000000)⟩, ⟨areaIndex (2,4,5),true,(700053/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(723219/1000000)⟩, ⟨areaIndex (0,2,4),true,(700053/1000000)⟩, ⟨areaIndex (0,2,3),true,(723219/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[9, 80, 29, 82, 26],⟨areaIndex (2,3,7),true,(38259/250000)⟩⟩, .regular ⟨.polynomial 42,[117, 9, 106, 32, 64],⟨areaIndex (0,2,5),true,(53261/500000)⟩⟩,
   .regular ⟨.polynomial 7,[96, 7, 78, 120, 92, 13, 68],⟨areaIndex (1,3,8),true,(28513/200000)⟩⟩, .regular ⟨.polynomial 8,[6, 110, 93, 14, 5, 112, 72],⟨areaIndex (2,4,8),true,(39117/250000)⟩⟩,
   .regular ⟨.polynomial 10,[86, 1, 84, 97, 40, 96, 69],⟨areaIndex (5,7,8),true,(151539/1000000)⟩⟩, .regular ⟨.polynomial 43,[92, 21, 83, 7, 14, 95, 66],⟨areaIndex (1,3,8),true,(17859/125000)⟩⟩,
   .regular ⟨.polynomial 44,[28, 91, 106, 15, 108, 5, 73],⟨areaIndex (5,7,9),true,(101239/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 43, 1, 5, 114, 38, 37],⟨areaIndex (0,1,8),true,(199733/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[117, 44, 84, 6, 115, 16, 38],⟨areaIndex (0,4,8),true,(122451/1000000)⟩⟩, .regular ⟨.polynomial 46,[103, 91, 30, 40, 101, 17, 39],⟨areaIndex (1,4,7),true,(62657/500000)⟩⟩,
   .regular ⟨.polynomial 16,[104, 46, 86, 41, 100, 19, 71],⟨areaIndex (1,3,8),true,(42479/250000)⟩⟩, .regular ⟨.polynomial 47,[103, 47, 31, 42, 0, 93, 41],⟨areaIndex (1,7,8),true,(11669/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(11669/125000)⟩, ⟨areaIndex (1,3,8),true,(42479/250000)⟩, ⟨areaIndex (1,4,7),true,(62657/500000)⟩,
   ⟨areaIndex (0,4,8),true,(122451/1000000)⟩, ⟨areaIndex (0,1,8),true,(199733/1000000)⟩, ⟨areaIndex (5,7,9),true,(101239/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(17859/125000)⟩, ⟨areaIndex (5,7,8),true,(151539/1000000)⟩, ⟨areaIndex (2,4,8),true,(39117/250000)⟩,
   ⟨areaIndex (1,3,8),true,(28513/200000)⟩, ⟨areaIndex (0,2,5),true,(53261/500000)⟩, ⟨areaIndex (2,3,7),true,(38259/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[20, 119, 117, 41, 10, 88, 78],⟨areaIndex (3,5,8),true,(21557/200000)⟩⟩, .regular ⟨.polynomial 18,[14, 4, 17, 103, 19, 89, 82],⟨areaIndex (4,8,9),true,(15019/125000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 121, 3],⟨areaIndex (0,1,3),true,(462649/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 27, 38],⟨areaIndex (0,4,7),true,(85511/250000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 108, 15],⟨areaIndex (1,2,3),true,(342537/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 5, 97],⟨areaIndex (1,2,8),true,(282853/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[100, 98, 13],⟨areaIndex (2,5,8),true,(337539/1000000)⟩⟩, .regular ⟨.polynomial 24,[101, 98, 12],⟨areaIndex (2,5,9),true,(287239/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 40, 15],⟨areaIndex (3,5,7),true,(382693/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 40, 92],⟨areaIndex (3,5,9),true,(217/625)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (4,5,9),false,(712761/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(342537/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(342537/1000000)⟩, ⟨areaIndex (4,5,9),false,(712761/1000000)⟩, ⟨areaIndex (3,5,9),true,(217/625)⟩,
   ⟨areaIndex (3,5,7),true,(382693/1000000)⟩, ⟨areaIndex (2,5,9),true,(287239/1000000)⟩, ⟨areaIndex (2,5,8),true,(337539/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(282853/1000000)⟩, ⟨areaIndex (1,2,3),true,(342537/1000000)⟩, ⟨areaIndex (0,4,7),true,(85511/250000)⟩,
   ⟨areaIndex (0,1,3),true,(462649/1000000)⟩, ⟨areaIndex (4,8,9),true,(15019/125000)⟩, ⟨areaIndex (3,5,8),true,(21557/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[93, 13, 131, 16, 94, 89],⟨areaIndex (1,2,8),false,(14891/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[93, 115, 16, 17, 36, 8, 112],⟨areaIndex (2,3,8),true,(22699/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[93, 0, 133, 31, 93],⟨areaIndex (0,2,8),false,(17833/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[94, 1, 134, 32, 25, 57],⟨areaIndex (2,5,8),false,(553987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[95, 2, 135, 33, 133, 36, 106],⟨areaIndex (4,5,8),true,(156387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[2, 109, 41, 141, 40, 3],⟨areaIndex (2,3,7),true,(30971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[3, 110, 42, 142, 40, 26],⟨areaIndex (2,4,7),true,(139587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[96, 1, 123, 31, 121, 27, 107],⟨areaIndex (4,7,8),true,(20301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[96, 1, 22, 32, 148, 30, 137],⟨areaIndex (0,5,7),true,(95183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[8, 113, 21, 33, 127, 120, 109],⟨areaIndex (3,4,7),true,(107911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[97, 5, 50, 124, 126, 0, 13],⟨areaIndex (3,7,8),true,(128197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[98, 6, 51, 125, 36, 110, 13],⟨areaIndex (3,8,9),true,(159993/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(159993/1000000)⟩, ⟨areaIndex (3,7,8),true,(128197/1000000)⟩, ⟨areaIndex (3,4,7),true,(107911/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(95183/1000000)⟩, ⟨areaIndex (4,7,8),true,(20301/200000)⟩, ⟨areaIndex (2,4,7),true,(139587/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(30971/200000)⟩, ⟨areaIndex (4,5,8),true,(156387/1000000)⟩, ⟨areaIndex (2,5,8),false,(553987/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(17833/31250)⟩, ⟨areaIndex (2,3,8),true,(22699/100000)⟩, ⟨areaIndex (1,2,8),false,(14891/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[66, 23, 17, 10, 154, 21, 152],⟨areaIndex (0,1,8),true,(57641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[67, 24, 18, 11, 13, 130],⟨areaIndex (1,5,8),true,(142901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 33, 118, 120, 14, 20],⟨areaIndex (1,2,7),true,(52493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 34, 119, 121, 48, 13],⟨areaIndex (2,3,7),true,(31903/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 35, 120, 122, 48, 36],⟨areaIndex (2,4,7),true,(143787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 36, 121, 123, 126, 19, 5],⟨areaIndex (3,7,9),true,(146919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[19, 113, 28, 13, 26, 9, 142],⟨areaIndex (0,7,8),true,(62931/500000)⟩⟩, .regular ⟨.polynomial 30,[123, 8],⟨areaIndex (0,2,3),true,(728047/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[124, 9],⟨areaIndex (2,3,5),true,(728047/1000000)⟩⟩, .regular ⟨.polynomial 33,[125, 13],⟨areaIndex (2,4,5),true,(140271/200000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 153, 35],⟨areaIndex (0,1,3),true,(12337/25000)⟩⟩, .regular ⟨.polynomial 36,[159, 4, 127],⟨areaIndex (0,2,8),true,(155931/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(155931/500000)⟩, ⟨areaIndex (0,1,3),true,(12337/25000)⟩, ⟨areaIndex (2,4,5),true,(140271/200000)⟩,
   ⟨areaIndex (2,3,5),true,(728047/1000000)⟩, ⟨areaIndex (0,2,3),true,(728047/1000000)⟩, ⟨areaIndex (0,7,8),true,(62931/500000)⟩,
   ⟨areaIndex (3,7,9),true,(146919/1000000)⟩, ⟨areaIndex (2,4,7),true,(143787/1000000)⟩, ⟨areaIndex (2,3,7),true,(31903/200000)⟩,
   ⟨areaIndex (1,2,7),true,(52493/500000)⟩, ⟨areaIndex (1,5,8),true,(142901/500000)⟩, ⟨areaIndex (0,1,8),true,(57641/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[9, 38, 7],⟨areaIndex (1,2,4),true,(374087/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 37, 129],⟨areaIndex (1,2,8),true,(145669/500000)⟩⟩,
   .regular ⟨.polynomial 40,[142, 138, 8],⟨areaIndex (1,3,9),true,(332919/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 133, 49, 11, 81],⟨areaIndex (0,2,7),true,(18677/200000)⟩⟩,
   .regular ⟨.polynomial 41,[28, 132, 2, 134, 24],⟨areaIndex (1,2,7),true,(106411/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 133, 27, 135, 25],⟨areaIndex (2,3,7),true,(6413/40000)⟩⟩,
   .regular ⟨.polynomial 42,[170, 8, 159, 30, 117],⟨areaIndex (0,2,5),true,(110123/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 162, 145, 11, 5, 164, 124],⟨areaIndex (2,4,8),true,(162961/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 45, 136, 9, 8, 148, 121],⟨areaIndex (0,7,8),true,(4087/31250)⟩⟩, .regular ⟨.polynomial 10,[139, 46, 137, 150, 38, 149, 122],⟨areaIndex (5,7,8),true,(156257/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 39, 47, 3, 165, 34, 88],⟨areaIndex (0,1,8),true,(1197/5000)⟩⟩, .regular ⟨.polynomial 15,[168, 40, 135, 4, 166, 13, 89],⟨areaIndex (0,4,8),true,(123901/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(123901/1000000)⟩, ⟨areaIndex (0,1,8),true,(1197/5000)⟩, ⟨areaIndex (5,7,8),true,(156257/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(4087/31250)⟩, ⟨areaIndex (2,4,8),true,(162961/1000000)⟩, ⟨areaIndex (0,2,5),true,(110123/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(6413/40000)⟩, ⟨areaIndex (1,2,7),true,(106411/1000000)⟩, ⟨areaIndex (0,2,7),true,(18677/200000)⟩,
   ⟨areaIndex (1,3,9),true,(332919/1000000)⟩, ⟨areaIndex (1,2,8),true,(145669/500000)⟩, ⟨areaIndex (1,2,4),true,(374087/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[154, 142, 26, 36, 152, 14, 90],⟨areaIndex (1,4,7),true,(129379/1000000)⟩⟩, .regular ⟨.polynomial 16,[155, 42, 137, 37, 151, 16, 122],⟨areaIndex (1,3,8),true,(87671/500000)⟩⟩,
   .regular ⟨.polynomial 47,[154, 43, 27, 38, 0, 144, 92],⟨areaIndex (1,7,8),true,(101003/1000000)⟩⟩, .regular ⟨.polynomial 17,[17, 170, 168, 37, 8, 139, 129],⟨areaIndex (3,5,8),true,(2191/20000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 171, 2],⟨areaIndex (0,1,3),true,(253871/500000)⟩⟩, .regular ⟨.polynomial 51,[13, 8, 145],⟨areaIndex (0,2,8),true,(317169/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 166, 145],⟨areaIndex (0,2,9),true,(55877/200000)⟩⟩, .regular ⟨.polynomial 22,[14, 159, 13],⟨areaIndex (1,2,3),true,(44967/125000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 5, 148],⟨areaIndex (1,2,8),true,(150207/500000)⟩⟩, .regular ⟨.polynomial 23,[151, 149, 11],⟨areaIndex (2,5,8),true,(342257/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 35, 12],⟨areaIndex (3,5,7),true,(98501/250000)⟩⟩, .regular ⟨.polynomial 26,[7, 35, 142],⟨areaIndex (3,5,9),true,(362543/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(362543/1000000)⟩, ⟨areaIndex (3,5,7),true,(98501/250000)⟩, ⟨areaIndex (2,5,8),true,(342257/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(150207/500000)⟩, ⟨areaIndex (1,2,3),true,(44967/125000)⟩, ⟨areaIndex (0,2,9),true,(55877/200000)⟩,
   ⟨areaIndex (0,2,8),true,(317169/1000000)⟩, ⟨areaIndex (0,1,3),true,(253871/500000)⟩, ⟨areaIndex (3,5,8),true,(2191/20000)⟩,
   ⟨areaIndex (1,7,8),true,(101003/1000000)⟩, ⟨areaIndex (1,3,8),true,(87671/500000)⟩, ⟨areaIndex (1,4,7),true,(129379/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(44967/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[142, 11, 180, 14, 143, 138],⟨areaIndex (1,2,8),false,(594999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[143, 12, 181, 15, 19, 1, 104],⟨areaIndex (2,5,8),false,(547801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[144, 13, 182, 16, 8, 170, 160],⟨areaIndex (2,8,9),true,(66319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[144, 166, 16, 17, 32, 8, 163],⟨areaIndex (2,3,8),true,(230759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[144, 0, 184, 11, 182, 31, 155],⟨areaIndex (4,5,8),true,(156523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[143, 24, 170, 25, 168, 22, 154],⟨areaIndex (4,7,8),true,(819/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[5, 159, 16, 26, 173, 166, 155],⟨areaIndex (3,4,7),true,(54127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[143, 2, 42, 170, 172, 0, 9],⟨areaIndex (3,7,8),true,(129699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[144, 3, 43, 171, 30, 156, 9],⟨areaIndex (3,8,9),true,(2563/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[112, 11, 164, 28, 38, 27],⟨areaIndex (0,2,7),true,(23529/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[113, 19, 13, 6, 201, 18, 199],⟨areaIndex (0,1,8),true,(249503/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(249503/1000000)⟩, ⟨areaIndex (0,2,7),true,(23529/250000)⟩, ⟨areaIndex (3,8,9),true,(2563/15625)⟩,
   ⟨areaIndex (3,7,8),true,(129699/1000000)⟩, ⟨areaIndex (3,4,7),true,(54127/500000)⟩, ⟨areaIndex (4,7,8),true,(819/8000)⟩,
   ⟨areaIndex (4,5,8),true,(156523/1000000)⟩, ⟨areaIndex (2,3,8),true,(230759/1000000)⟩, ⟨areaIndex (2,8,9),true,(66319/500000)⟩,
   ⟨areaIndex (2,5,8),false,(547801/1000000)⟩, ⟨areaIndex (1,2,8),false,(594999/1000000)⟩, ⟨areaIndex (1,2,5),true,(44967/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[114, 20, 14, 7, 11, 177],⟨areaIndex (1,5,8),true,(291971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[10, 27, 165, 167, 12, 16],⟨areaIndex (1,2,7),true,(112073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[11, 28, 166, 168, 41, 9],⟨areaIndex (2,3,7),true,(20347/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 29, 167, 169, 41, 31],⟨areaIndex (2,4,7),true,(73367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 30, 168, 170, 173, 16, 6],⟨areaIndex (3,7,9),true,(150819/1000000)⟩⟩, .regular ⟨.polynomial 30,[169, 8],⟨areaIndex (0,2,3),true,(729549/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[170, 9],⟨areaIndex (2,3,5),true,(729549/1000000)⟩⟩, .regular ⟨.polynomial 33,[171, 12],⟨areaIndex (2,4,5),true,(28089/40000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 199, 30],⟨areaIndex (0,1,3),true,(103569/200000)⟩⟩, .regular ⟨.polynomial 36,[10, 36, 173],⟨areaIndex (0,2,8),true,(3179/10000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 33, 6],⟨areaIndex (1,2,4),true,(194093/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 32, 175],⟨areaIndex (1,2,8),true,(76519/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(76519/250000)⟩, ⟨areaIndex (1,2,4),true,(194093/500000)⟩, ⟨areaIndex (0,2,8),true,(3179/10000)⟩,
   ⟨areaIndex (0,1,3),true,(103569/200000)⟩, ⟨areaIndex (2,4,5),true,(28089/40000)⟩, ⟨areaIndex (2,3,5),true,(729549/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(729549/1000000)⟩, ⟨areaIndex (3,7,9),true,(150819/1000000)⟩, ⟨areaIndex (2,4,7),true,(73367/500000)⟩,
   ⟨areaIndex (2,3,7),true,(20347/125000)⟩, ⟨areaIndex (1,2,7),true,(112073/1000000)⟩, ⟨areaIndex (1,5,8),true,(291971/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[188, 184, 7],⟨areaIndex (1,3,9),true,(336819/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 179, 42, 10, 127],⟨areaIndex (0,2,7),true,(11821/125000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 178, 2, 180, 23],⟨areaIndex (1,2,7),true,(56517/500000)⟩⟩, .regular ⟨.polynomial 3,[8, 179, 22, 181, 24],⟨areaIndex (2,3,7),true,(163031/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[216, 8, 205, 27, 163],⟨areaIndex (0,2,5),true,(112029/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 208, 191, 11, 5, 210, 170],⟨areaIndex (2,4,8),true,(6667/40000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 40, 182, 9, 8, 194, 167],⟨areaIndex (0,7,8),true,(135887/1000000)⟩⟩, .regular ⟨.polynomial 10,[185, 41, 183, 196, 33, 195, 168],⟨areaIndex (5,7,8),true,(157617/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 34, 42, 3, 211, 31, 134],⟨areaIndex (0,1,8),true,(3968/15625)⟩⟩, .regular ⟨.polynomial 15,[214, 35, 181, 4, 212, 13, 135],⟨areaIndex (0,4,8),true,(24951/200000)⟩⟩,
   .regular ⟨.polynomial 46,[200, 188, 26, 33, 198, 14, 136],⟨areaIndex (1,4,7),true,(2633/20000)⟩⟩, .regular ⟨.polynomial 16,[201, 37, 183, 34, 197, 16, 168],⟨areaIndex (1,3,8),true,(178187/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(178187/1000000)⟩, ⟨areaIndex (1,4,7),true,(2633/20000)⟩, ⟨areaIndex (0,4,8),true,(24951/200000)⟩,
   ⟨areaIndex (0,1,8),true,(3968/15625)⟩, ⟨areaIndex (5,7,8),true,(157617/1000000)⟩, ⟨areaIndex (0,7,8),true,(135887/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(6667/40000)⟩, ⟨areaIndex (0,2,5),true,(112029/1000000)⟩, ⟨areaIndex (2,3,7),true,(163031/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(56517/500000)⟩, ⟨areaIndex (0,2,7),true,(11821/125000)⟩, ⟨areaIndex (1,3,9),true,(336819/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[200, 38, 27, 35, 0, 190, 138],⟨areaIndex (1,7,8),true,(20961/200000)⟩⟩, .regular ⟨.polynomial 17,[17, 216, 214, 32, 8, 185, 175],⟨areaIndex (3,5,8),true,(110241/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[20, 181, 218, 34, 9, 28, 140],⟨areaIndex (0,8,9),true,(21733/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 218, 3],⟨areaIndex (0,1,3),true,(525139/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 9, 192],⟨areaIndex (0,2,8),true,(64691/200000)⟩⟩, .regular ⟨.polynomial 52,[15, 213, 192],⟨areaIndex (0,2,9),true,(35071/125000)⟩⟩,
   .regular ⟨.polynomial 54,[221, 3, 32],⟨areaIndex (0,3,9),true,(365697/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 207, 15],⟨areaIndex (1,2,3),true,(73813/200000)⟩⟩,
   .regular ⟨.polynomial 48,[17, 7, 196],⟨areaIndex (1,2,8),true,(310839/1000000)⟩⟩, .regular ⟨.polynomial 23,[199, 197, 13],⟨areaIndex (2,5,8),true,(343617/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 37, 14],⟨areaIndex (3,5,7),true,(397557/1000000)⟩⟩, .regular ⟨.polynomial 26,[9, 37, 190],⟨areaIndex (3,5,9),true,(367273/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(367273/1000000)⟩, ⟨areaIndex (3,5,7),true,(397557/1000000)⟩, ⟨areaIndex (2,5,8),true,(343617/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(310839/1000000)⟩, ⟨areaIndex (1,2,3),true,(73813/200000)⟩, ⟨areaIndex (0,3,9),true,(365697/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(35071/125000)⟩, ⟨areaIndex (0,2,8),true,(64691/200000)⟩, ⟨areaIndex (0,1,3),true,(525139/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(21733/200000)⟩, ⟨areaIndex (3,5,8),true,(110241/1000000)⟩, ⟨areaIndex (1,7,8),true,(20961/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(73813/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[190, 13, 228, 16, 191, 186],⟨areaIndex (1,2,8),false,(297331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[191, 14, 229, 17, 21, 1, 152],⟨areaIndex (2,5,8),false,(542827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[192, 15, 230, 18, 9, 218, 208],⟨areaIndex (2,8,9),true,(133537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[192, 214, 18, 19, 34, 8, 211],⟨areaIndex (2,3,8),true,(232717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[193, 215, 19, 20, 10, 28, 200],⟨areaIndex (3,8,9),true,(2067/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[193, 1, 233, 13, 231, 34, 204],⟨areaIndex (4,5,8),true,(78307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[192, 27, 219, 28, 217, 25, 203],⟨areaIndex (4,7,8),true,(12859/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[6, 208, 19, 29, 222, 215, 204],⟨areaIndex (3,4,7),true,(4337/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[192, 2, 44, 219, 221, 0, 10],⟨areaIndex (3,7,8),true,(130237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[160, 11, 212, 30, 40, 29],⟨areaIndex (0,2,7),true,(94941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[161, 21, 13, 6, 249, 19, 247],⟨areaIndex (0,1,8),true,(51343/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(51343/200000)⟩, ⟨areaIndex (0,2,7),true,(94941/1000000)⟩, ⟨areaIndex (3,7,8),true,(130237/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(4337/40000)⟩, ⟨areaIndex (4,7,8),true,(12859/125000)⟩, ⟨areaIndex (4,5,8),true,(78307/500000)⟩,
   ⟨areaIndex (3,8,9),true,(2067/12500)⟩, ⟨areaIndex (2,3,8),true,(232717/1000000)⟩, ⟨areaIndex (2,8,9),true,(133537/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(542827/1000000)⟩, ⟨areaIndex (1,2,8),false,(297331/500000)⟩, ⟨areaIndex (1,2,5),true,(73813/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 28, 212, 214, 11, 15],⟨areaIndex (1,2,7),true,(29121/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 29, 213, 215, 42, 8],⟨areaIndex (2,3,7),true,(8243/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 30, 214, 216, 42, 32],⟨areaIndex (2,4,7),true,(2326/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 31, 215, 217, 220, 15, 9],⟨areaIndex (3,7,9),true,(152387/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[216, 6],⟨areaIndex (0,2,3),true,(730087/1000000)⟩⟩, .regular ⟨.polynomial 32,[217, 7],⟨areaIndex (2,3,5),true,(730087/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[218, 10],⟨areaIndex (2,4,5),true,(351361/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 246, 31],⟨areaIndex (0,1,3),true,(263951/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 37, 220],⟨areaIndex (0,2,8),true,(80957/250000)⟩⟩, .regular ⟨.polynomial 38,[8, 34, 6],⟨areaIndex (1,2,4),true,(198499/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 33, 222],⟨areaIndex (1,2,8),true,(314289/1000000)⟩⟩, .regular ⟨.polynomial 40,[235, 231, 7],⟨areaIndex (1,3,9),true,(338387/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(338387/1000000)⟩, ⟨areaIndex (1,2,8),true,(314289/1000000)⟩, ⟨areaIndex (1,2,4),true,(198499/500000)⟩,
   ⟨areaIndex (0,2,8),true,(80957/250000)⟩, ⟨areaIndex (0,1,3),true,(263951/500000)⟩, ⟨areaIndex (2,4,5),true,(351361/500000)⟩,
   ⟨areaIndex (2,3,5),true,(730087/1000000)⟩, ⟨areaIndex (0,2,3),true,(730087/1000000)⟩, ⟨areaIndex (3,7,9),true,(152387/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(2326/15625)⟩, ⟨areaIndex (2,3,7),true,(8243/50000)⟩, ⟨areaIndex (1,2,7),true,(29121/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[7, 226, 43, 10, 174],⟨areaIndex (0,2,7),true,(47611/500000)⟩⟩, .regular ⟨.polynomial 41,[24, 225, 2, 227, 22],⟨areaIndex (1,2,7),true,(4683/40000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 226, 21, 228, 23],⟨areaIndex (2,3,7),true,(20619/125000)⟩⟩, .regular ⟨.polynomial 42,[263, 8, 252, 26, 210],⟨areaIndex (0,2,5),true,(22613/200000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 255, 238, 11, 5, 257, 217],⟨areaIndex (2,4,8),true,(168819/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 41, 229, 9, 8, 241, 214],⟨areaIndex (0,7,8),true,(27717/200000)⟩⟩,
   .regular ⟨.polynomial 10,[232, 42, 230, 243, 32, 242, 215],⟨areaIndex (5,7,8),true,(7909/50000)⟩⟩, .regular ⟨.polynomial 45,[11, 33, 43, 3, 258, 30, 181],⟨areaIndex (0,1,8),true,(5201/20000)⟩⟩,
   .regular ⟨.polynomial 15,[261, 34, 228, 4, 259, 13, 182],⟨areaIndex (0,4,8),true,(31269/250000)⟩⟩, .regular ⟨.polynomial 46,[247, 235, 24, 32, 245, 14, 183],⟨areaIndex (1,4,7),true,(33221/250000)⟩⟩,
   .regular ⟨.polynomial 16,[248, 36, 230, 33, 244, 16, 215],⟨areaIndex (1,3,8),true,(179479/1000000)⟩⟩, .regular ⟨.polynomial 47,[247, 37, 25, 34, 0, 237, 185],⟨areaIndex (1,7,8),true,(10663/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(10663/100000)⟩, ⟨areaIndex (1,3,8),true,(179479/1000000)⟩, ⟨areaIndex (1,4,7),true,(33221/250000)⟩,
   ⟨areaIndex (0,4,8),true,(31269/250000)⟩, ⟨areaIndex (0,1,8),true,(5201/20000)⟩, ⟨areaIndex (5,7,8),true,(7909/50000)⟩,
   ⟨areaIndex (0,7,8),true,(27717/200000)⟩, ⟨areaIndex (2,4,8),true,(168819/1000000)⟩, ⟨areaIndex (0,2,5),true,(22613/200000)⟩,
   ⟨areaIndex (2,3,7),true,(20619/125000)⟩, ⟨areaIndex (1,2,7),true,(4683/40000)⟩, ⟨areaIndex (0,2,7),true,(47611/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[17, 263, 261, 31, 8, 232, 222],⟨areaIndex (3,5,8),true,(110609/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 228, 265, 33, 9, 31, 187],⟨areaIndex (0,8,9),true,(21833/200000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 265, 3],⟨areaIndex (0,1,3),true,(532529/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 259, 238],⟨areaIndex (0,2,9),true,(140611/500000)⟩⟩,
   .regular ⟨.polynomial 55,[267, 10, 30],⟨areaIndex (0,3,7),true,(180911/500000)⟩⟩, .regular ⟨.polynomial 54,[268, 3, 35],⟨areaIndex (0,3,9),true,(14701/40000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 254, 15],⟨areaIndex (1,2,3),true,(375027/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 7, 243],⟨areaIndex (1,2,8),true,(63341/200000)⟩⟩,
   .regular ⟨.polynomial 23,[246, 244, 13],⟨areaIndex (2,5,8),true,(17209/50000)⟩⟩, .regular ⟨.polynomial 25,[8, 35, 14],⟨areaIndex (3,5,7),true,(199513/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 40, 237],⟨areaIndex (3,5,9),true,(368969/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(375027/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(375027/1000000)⟩, ⟨areaIndex (3,5,9),true,(368969/1000000)⟩, ⟨areaIndex (3,5,7),true,(199513/500000)⟩,
   ⟨areaIndex (2,5,8),true,(17209/50000)⟩, ⟨areaIndex (1,2,8),true,(63341/200000)⟩, ⟨areaIndex (1,2,3),true,(375027/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(14701/40000)⟩, ⟨areaIndex (0,3,7),true,(180911/500000)⟩, ⟨areaIndex (0,2,9),true,(140611/500000)⟩,
   ⟨areaIndex (0,1,3),true,(532529/1000000)⟩, ⟨areaIndex (0,8,9),true,(21833/200000)⟩, ⟨areaIndex (3,5,8),true,(110609/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[237, 13, 275, 16, 238, 233],⟨areaIndex (1,2,8),false,(59451/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[238, 14, 276, 17, 21, 1, 199],⟨areaIndex (2,5,8),false,(135083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[239, 15, 277, 18, 10, 265, 255],⟨areaIndex (2,8,9),true,(133973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[239, 261, 18, 19, 34, 8, 258],⟨areaIndex (2,3,8),true,(116927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[240, 262, 19, 20, 11, 264, 43],⟨areaIndex (3,7,8),true,(32659/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[241, 263, 20, 21, 11, 29, 248],⟨areaIndex (3,8,9),true,(10371/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[239, 27, 266, 28, 264, 25, 250],⟨areaIndex (4,7,8),true,(2579/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[6, 255, 19, 29, 269, 262, 251],⟨areaIndex (3,4,7),true,(108507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[206, 10, 258, 29, 39, 28],⟨areaIndex (0,2,7),true,(47711/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 26, 257, 259, 9, 13],⟨areaIndex (1,2,7),true,(59529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 27, 258, 260, 40, 6],⟨areaIndex (2,3,7),true,(16591/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 28, 259, 261, 40, 30],⟨areaIndex (2,4,7),true,(75003/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(75003/500000)⟩, ⟨areaIndex (2,3,7),true,(16591/100000)⟩, ⟨areaIndex (1,2,7),true,(59529/500000)⟩,
   ⟨areaIndex (0,2,7),true,(47711/500000)⟩, ⟨areaIndex (3,4,7),true,(108507/1000000)⟩, ⟨areaIndex (4,7,8),true,(2579/25000)⟩,
   ⟨areaIndex (3,8,9),true,(10371/62500)⟩, ⟨areaIndex (3,7,8),true,(32659/250000)⟩, ⟨areaIndex (2,3,8),true,(116927/500000)⟩,
   ⟨areaIndex (2,8,9),true,(133973/1000000)⟩, ⟨areaIndex (2,5,8),false,(135083/250000)⟩, ⟨areaIndex (1,2,8),false,(59451/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 29, 260, 262, 265, 13, 6],⟨areaIndex (3,7,9),true,(38263/250000)⟩⟩, .regular ⟨.polynomial 30,[261, 8],⟨areaIndex (0,2,3),true,(365243/500000)⟩⟩,
   .regular ⟨.polynomial 32,[262, 9],⟨areaIndex (2,3,5),true,(365243/500000)⟩⟩, .regular ⟨.polynomial 33,[263, 8],⟨areaIndex (2,4,5),true,(70301/100000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 34, 264],⟨areaIndex (0,2,8),true,(327007/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 31, 5],⟨areaIndex (1,2,4),true,(100487/250000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 30, 266],⟨areaIndex (1,2,8),true,(9959/31250)⟩⟩, .regular ⟨.polynomial 40,[279, 275, 6],⟨areaIndex (1,3,9),true,(84763/250000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 270, 40, 9, 218],⟨areaIndex (0,2,7),true,(95583/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 269, 2, 271, 19],⟨areaIndex (1,2,7),true,(119399/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 270, 18, 272, 20],⟨areaIndex (2,3,7),true,(82989/500000)⟩⟩, .regular ⟨.polynomial 42,[307, 7, 296, 23, 254],⟨areaIndex (0,2,5),true,(4549/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(4549/40000)⟩, ⟨areaIndex (2,3,7),true,(82989/500000)⟩, ⟨areaIndex (1,2,7),true,(119399/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(95583/1000000)⟩, ⟨areaIndex (1,3,9),true,(84763/250000)⟩, ⟨areaIndex (1,2,8),true,(9959/31250)⟩,
   ⟨areaIndex (1,2,4),true,(100487/250000)⟩, ⟨areaIndex (0,2,8),true,(327007/1000000)⟩, ⟨areaIndex (2,4,5),true,(70301/100000)⟩,
   ⟨areaIndex (2,3,5),true,(365243/500000)⟩, ⟨areaIndex (0,2,3),true,(365243/500000)⟩, ⟨areaIndex (3,7,9),true,(38263/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 8,[6, 299, 282, 10, 5, 301, 261],⟨areaIndex (2,4,8),true,(85003/500000)⟩⟩, .regular ⟨.polynomial 50,[4, 38, 273, 34, 8, 285, 258],⟨areaIndex (0,7,8),true,(69951/500000)⟩⟩,
   .regular ⟨.polynomial 10,[276, 39, 274, 287, 29, 286, 259],⟨areaIndex (5,7,8),true,(158429/1000000)⟩⟩, .regular ⟨.polynomial 45,[36, 30, 40, 3, 302, 27, 225],⟨areaIndex (0,1,8),true,(263037/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[305, 31, 272, 4, 303, 12, 226],⟨areaIndex (0,4,8),true,(125241/1000000)⟩⟩, .regular ⟨.polynomial 46,[291, 279, 21, 29, 289, 13, 227],⟨areaIndex (1,4,7),true,(133661/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[292, 33, 274, 30, 288, 15, 259],⟨areaIndex (1,3,8),true,(36051/200000)⟩⟩, .regular ⟨.polynomial 47,[291, 34, 26, 31, 0, 281, 229],⟨areaIndex (1,7,8),true,(26947/250000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 307, 305, 28, 8, 276, 266],⟨areaIndex (3,5,8),true,(110829/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 272, 309, 30, 9, 27, 231],⟨areaIndex (0,8,9),true,(27361/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 309, 3],⟨areaIndex (0,1,3),true,(134073/250000)⟩⟩, .regular ⟨.polynomial 52,[14, 303, 282],⟨areaIndex (0,2,9),true,(281583/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(281583/1000000)⟩, ⟨areaIndex (0,1,3),true,(134073/250000)⟩, ⟨areaIndex (0,8,9),true,(27361/250000)⟩,
   ⟨areaIndex (3,5,8),true,(110829/1000000)⟩, ⟨areaIndex (1,7,8),true,(26947/250000)⟩, ⟨areaIndex (1,3,8),true,(36051/200000)⟩,
   ⟨areaIndex (1,4,7),true,(133661/1000000)⟩, ⟨areaIndex (0,4,8),true,(125241/1000000)⟩, ⟨areaIndex (0,1,8),true,(263037/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(158429/1000000)⟩, ⟨areaIndex (0,7,8),true,(69951/500000)⟩, ⟨areaIndex (2,4,8),true,(85003/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 55,[311, 10, 31],⟨areaIndex (0,3,7),true,(181769/500000)⟩⟩, .regular ⟨.polynomial 54,[312, 3, 31],⟨areaIndex (0,3,9),true,(18419/50000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 298, 15],⟨areaIndex (1,2,3),true,(378377/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 7, 287],⟨areaIndex (1,2,8),true,(320187/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[290, 288, 13],⟨areaIndex (2,5,8),true,(344429/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 36, 14],⟨areaIndex (3,5,7),true,(199947/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 36, 281],⟨areaIndex (3,5,9),true,(73953/200000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(378377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[281, 13, 319, 16, 282, 277],⟨areaIndex (1,2,8),false,(297209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[282, 14, 320, 17, 21, 1, 243],⟨areaIndex (2,5,8),false,(10777/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[283, 15, 321, 18, 10, 309, 299],⟨areaIndex (2,8,9),true,(134229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[283, 305, 18, 19, 33, 8, 302],⟨areaIndex (2,3,8),true,(234501/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(234501/1000000)⟩, ⟨areaIndex (2,8,9),true,(134229/1000000)⟩, ⟨areaIndex (2,5,8),false,(10777/20000)⟩,
   ⟨areaIndex (1,2,8),false,(297209/500000)⟩, ⟨areaIndex (1,2,5),true,(378377/1000000)⟩, ⟨areaIndex (3,5,9),true,(73953/200000)⟩,
   ⟨areaIndex (3,5,7),true,(199947/500000)⟩, ⟨areaIndex (2,5,8),true,(344429/1000000)⟩, ⟨areaIndex (1,2,8),true,(320187/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(378377/1000000)⟩, ⟨areaIndex (0,3,9),true,(18419/50000)⟩, ⟨areaIndex (0,3,7),true,(181769/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[284, 306, 19, 20, 11, 308, 40],⟨areaIndex (3,7,8),true,(130931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[285, 307, 20, 21, 11, 29, 292],⟨areaIndex (3,8,9),true,(831/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[283, 27, 310, 28, 308, 25, 294],⟨areaIndex (4,7,8),true,(103319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[6, 299, 19, 29, 313, 306, 295],⟨areaIndex (3,4,7),true,(108559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[250, 10, 302, 29, 38, 28],⟨areaIndex (0,2,7),true,(2991/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 26, 301, 303, 9, 13],⟨areaIndex (1,2,7),true,(24113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 27, 302, 304, 39, 6],⟨areaIndex (2,3,7),true,(83273/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 28, 303, 305, 39, 30],⟨areaIndex (2,4,7),true,(150673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 29, 304, 306, 309, 13, 6],⟨areaIndex (3,7,9),true,(767/5000)⟩⟩, .regular ⟨.polynomial 30,[305, 8],⟨areaIndex (0,2,3),true,(730781/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[306, 9],⟨areaIndex (2,3,5),true,(730781/1000000)⟩⟩, .regular ⟨.polynomial 33,[307, 8],⟨areaIndex (2,4,5),true,(703169/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(703169/1000000)⟩, ⟨areaIndex (2,3,5),true,(730781/1000000)⟩, ⟨areaIndex (0,2,3),true,(730781/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(767/5000)⟩, ⟨areaIndex (2,4,7),true,(150673/1000000)⟩, ⟨areaIndex (2,3,7),true,(83273/500000)⟩,
   ⟨areaIndex (1,2,7),true,(24113/200000)⟩, ⟨areaIndex (0,2,7),true,(2991/31250)⟩, ⟨areaIndex (3,4,7),true,(108559/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(103319/1000000)⟩, ⟨areaIndex (3,8,9),true,(831/5000)⟩, ⟨areaIndex (3,7,8),true,(130931/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[7, 34, 308],⟨areaIndex (0,2,8),true,(164307/500000)⟩⟩, .regular ⟨.polynomial 38,[7, 31, 5],⟨areaIndex (1,2,4),true,(404899/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 30, 310],⟨areaIndex (1,2,8),true,(321353/1000000)⟩⟩, .regular ⟨.polynomial 40,[323, 319, 6],⟨areaIndex (1,3,9),true,(1697/5000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 314, 40, 9, 262],⟨areaIndex (0,2,7),true,(95813/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 313, 2, 315, 19],⟨areaIndex (1,2,7),true,(60383/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 314, 18, 316, 20],⟨areaIndex (2,3,7),true,(166597/1000000)⟩⟩, .regular ⟨.polynomial 42,[351, 7, 340, 23, 298],⟨areaIndex (0,2,5),true,(22819/200000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 343, 326, 10, 5, 345, 305],⟨areaIndex (2,4,8),true,(85363/500000)⟩⟩, .regular ⟨.polynomial 50,[4, 38, 317, 34, 8, 329, 302],⟨areaIndex (0,7,8),true,(35197/250000)⟩⟩,
   .regular ⟨.polynomial 10,[320, 39, 318, 331, 29, 330, 303],⟨areaIndex (5,7,8),true,(79283/500000)⟩⟩, .regular ⟨.polynomial 45,[36, 30, 40, 3, 346, 27, 269],⟨areaIndex (0,1,8),true,(132563/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(132563/500000)⟩, ⟨areaIndex (5,7,8),true,(79283/500000)⟩, ⟨areaIndex (0,7,8),true,(35197/250000)⟩,
   ⟨areaIndex (2,4,8),true,(85363/500000)⟩, ⟨areaIndex (0,2,5),true,(22819/200000)⟩, ⟨areaIndex (2,3,7),true,(166597/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(60383/500000)⟩, ⟨areaIndex (0,2,7),true,(95813/1000000)⟩, ⟨areaIndex (1,3,9),true,(1697/5000)⟩,
   ⟨areaIndex (1,2,8),true,(321353/1000000)⟩, ⟨areaIndex (1,2,4),true,(404899/1000000)⟩, ⟨areaIndex (0,2,8),true,(164307/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[349, 31, 316, 4, 347, 12, 270],⟨areaIndex (0,4,8),true,(5013/40000)⟩⟩, .regular ⟨.polynomial 46,[335, 323, 21, 29, 333, 13, 271],⟨areaIndex (1,4,7),true,(134099/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[336, 33, 318, 30, 332, 15, 303],⟨areaIndex (1,3,8),true,(36137/200000)⟩⟩, .regular ⟨.polynomial 47,[335, 34, 26, 31, 0, 325, 273],⟨areaIndex (1,7,8),true,(6779/62500)⟩⟩,
   .regular ⟨.polynomial 17,[16, 351, 349, 28, 8, 320, 310],⟨areaIndex (3,5,8),true,(110953/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 316, 353, 30, 9, 27, 275],⟨areaIndex (0,8,9),true,(109601/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 353, 3],⟨areaIndex (0,1,3),true,(538811/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 347, 326],⟨areaIndex (0,2,9),true,(281813/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[355, 10, 31],⟨areaIndex (0,3,7),true,(364719/1000000)⟩⟩, .regular ⟨.polynomial 54,[356, 3, 31],⟨areaIndex (0,3,9),true,(368801/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 342, 15],⟨areaIndex (1,2,3),true,(380363/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 7, 331],⟨areaIndex (1,2,8),true,(32223/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(32223/100000)⟩, ⟨areaIndex (1,2,3),true,(380363/1000000)⟩, ⟨areaIndex (0,3,9),true,(368801/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(364719/1000000)⟩, ⟨areaIndex (0,2,9),true,(281813/1000000)⟩, ⟨areaIndex (0,1,3),true,(538811/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(109601/1000000)⟩, ⟨areaIndex (3,5,8),true,(110953/1000000)⟩, ⟨areaIndex (1,7,8),true,(6779/62500)⟩,
   ⟨areaIndex (1,3,8),true,(36137/200000)⟩, ⟨areaIndex (1,4,7),true,(134099/1000000)⟩, ⟨areaIndex (0,4,8),true,(5013/40000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[334, 332, 13],⟨areaIndex (2,5,8),true,(172283/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 36, 14],⟨areaIndex (3,5,7),true,(8009/20000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 36, 325],⟨areaIndex (3,5,9),true,(370153/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(380363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[325, 13, 363, 16, 326, 321],⟨areaIndex (1,2,8),false,(594367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[326, 14, 364, 17, 21, 1, 287],⟨areaIndex (2,5,8),false,(134503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[327, 15, 365, 18, 10, 353, 343],⟨areaIndex (2,8,9),true,(67189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[327, 349, 18, 19, 33, 8, 346],⟨areaIndex (2,3,8),true,(29361/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[328, 350, 19, 20, 11, 352, 40],⟨areaIndex (3,7,8),true,(131133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[329, 351, 20, 21, 11, 29, 336],⟨areaIndex (3,8,9),true,(83167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[327, 27, 354, 28, 352, 25, 338],⟨areaIndex (4,7,8),true,(20683/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[6, 343, 19, 29, 357, 350, 339],⟨areaIndex (3,4,7),true,(108589/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(108589/1000000)⟩, ⟨areaIndex (4,7,8),true,(20683/200000)⟩, ⟨areaIndex (3,8,9),true,(83167/500000)⟩,
   ⟨areaIndex (3,7,8),true,(131133/1000000)⟩, ⟨areaIndex (2,3,8),true,(29361/125000)⟩, ⟨areaIndex (2,8,9),true,(67189/500000)⟩,
   ⟨areaIndex (2,5,8),false,(134503/250000)⟩, ⟨areaIndex (1,2,8),false,(594367/1000000)⟩, ⟨areaIndex (1,2,5),true,(380363/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(370153/1000000)⟩, ⟨areaIndex (3,5,7),true,(8009/20000)⟩, ⟨areaIndex (2,5,8),true,(172283/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[294, 10, 346, 29, 38, 28],⟨areaIndex (0,2,7),true,(5993/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 26, 345, 347, 9, 13],⟨areaIndex (1,2,7),true,(121449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 27, 346, 348, 39, 6],⟨areaIndex (2,3,7),true,(41731/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 28, 347, 349, 39, 30],⟨areaIndex (2,4,7),true,(7553/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 29, 348, 350, 353, 13, 6],⟨areaIndex (3,7,9),true,(9599/62500)⟩⟩, .regular ⟨.polynomial 30,[349, 8],⟨areaIndex (0,2,3),true,(730983/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[350, 9],⟨areaIndex (2,3,5),true,(730983/1000000)⟩⟩, .regular ⟨.polynomial 33,[351, 8],⟨areaIndex (2,4,5),true,(140653/200000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 34, 352],⟨areaIndex (0,2,8),true,(82419/250000)⟩⟩, .regular ⟨.polynomial 38,[7, 31, 5],⟨areaIndex (1,2,4),true,(25413/62500)⟩⟩,
   .regular ⟨.polynomial 39,[8, 30, 354],⟨areaIndex (1,2,8),true,(322913/1000000)⟩⟩, .regular ⟨.polynomial 40,[367, 363, 6],⟨areaIndex (1,3,9),true,(5306/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(5306/15625)⟩, ⟨areaIndex (1,2,8),true,(322913/1000000)⟩, ⟨areaIndex (1,2,4),true,(25413/62500)⟩,
   ⟨areaIndex (0,2,8),true,(82419/250000)⟩, ⟨areaIndex (2,4,5),true,(140653/200000)⟩, ⟨areaIndex (2,3,5),true,(730983/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(730983/1000000)⟩, ⟨areaIndex (3,7,9),true,(9599/62500)⟩, ⟨areaIndex (2,4,7),true,(7553/50000)⟩,
   ⟨areaIndex (2,3,7),true,(41731/250000)⟩, ⟨areaIndex (1,2,7),true,(121449/1000000)⟩, ⟨areaIndex (0,2,7),true,(5993/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 49,[6, 358, 40, 9, 306],⟨areaIndex (0,2,7),true,(95949/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 357, 2, 359, 19],⟨areaIndex (1,2,7),true,(121567/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 358, 18, 360, 20],⟨areaIndex (2,3,7),true,(166959/1000000)⟩⟩, .regular ⟨.polynomial 42,[395, 7, 384, 23, 342],⟨areaIndex (0,2,5),true,(57157/500000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 387, 370, 10, 5, 389, 349],⟨areaIndex (2,4,8),true,(42787/250000)⟩⟩, .regular ⟨.polynomial 50,[4, 38, 361, 34, 8, 373, 346],⟨areaIndex (0,7,8),true,(70681/500000)⟩⟩,
   .regular ⟨.polynomial 10,[364, 39, 362, 375, 29, 374, 347],⟨areaIndex (5,7,8),true,(79321/500000)⟩⟩, .regular ⟨.polynomial 45,[36, 30, 40, 3, 390, 27, 313],⟨areaIndex (0,1,8),true,(53293/200000)⟩⟩,
   .regular ⟨.polynomial 15,[393, 31, 360, 4, 391, 12, 314],⟨areaIndex (0,4,8),true,(62687/500000)⟩⟩, .regular ⟨.polynomial 46,[379, 367, 21, 29, 377, 13, 315],⟨areaIndex (1,4,7),true,(134359/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[380, 33, 362, 30, 376, 15, 347],⟨areaIndex (1,3,8),true,(180941/1000000)⟩⟩, .regular ⟨.polynomial 47,[379, 34, 26, 31, 0, 369, 317],⟨areaIndex (1,7,8),true,(871/8000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(871/8000)⟩, ⟨areaIndex (1,3,8),true,(180941/1000000)⟩, ⟨areaIndex (1,4,7),true,(134359/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(62687/500000)⟩, ⟨areaIndex (0,1,8),true,(53293/200000)⟩, ⟨areaIndex (5,7,8),true,(79321/500000)⟩,
   ⟨areaIndex (0,7,8),true,(70681/500000)⟩, ⟨areaIndex (2,4,8),true,(42787/250000)⟩, ⟨areaIndex (0,2,5),true,(57157/500000)⟩,
   ⟨areaIndex (2,3,7),true,(166959/1000000)⟩, ⟨areaIndex (1,2,7),true,(121567/1000000)⟩, ⟨areaIndex (0,2,7),true,(95949/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[16, 395, 393, 28, 8, 364, 354],⟨areaIndex (3,5,8),true,(111027/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 360, 397, 30, 9, 27, 319],⟨areaIndex (0,8,9),true,(54847/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 397, 3],⟨areaIndex (0,1,3),true,(270203/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 391, 370],⟨areaIndex (0,2,9),true,(281949/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[399, 10, 31],⟨areaIndex (0,3,7),true,(73099/200000)⟩⟩, .regular ⟨.polynomial 54,[400, 3, 31],⟨areaIndex (0,3,9),true,(92257/250000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 386, 15],⟨areaIndex (1,2,3),true,(190763/500000)⟩⟩, .regular ⟨.polynomial 48,[17, 7, 375],⟨areaIndex (1,2,8),true,(161721/500000)⟩⟩,
   .regular ⟨.polynomial 23,[378, 376, 13],⟨areaIndex (2,5,8),true,(172321/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 36, 14],⟨areaIndex (3,5,7),true,(200401/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 36, 369],⟨areaIndex (3,5,9),true,(370361/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(190763/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(190763/500000)⟩, ⟨areaIndex (3,5,9),true,(370361/1000000)⟩, ⟨areaIndex (3,5,7),true,(200401/500000)⟩,
   ⟨areaIndex (2,5,8),true,(172321/500000)⟩, ⟨areaIndex (1,2,8),true,(161721/500000)⟩, ⟨areaIndex (1,2,3),true,(190763/500000)⟩,
   ⟨areaIndex (0,3,9),true,(92257/250000)⟩, ⟨areaIndex (0,3,7),true,(73099/200000)⟩, ⟨areaIndex (0,2,9),true,(281949/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(270203/500000)⟩, ⟨areaIndex (0,8,9),true,(54847/500000)⟩, ⟨areaIndex (3,5,8),true,(111027/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[369, 13, 407, 16, 370, 365],⟨areaIndex (1,2,8),false,(594337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[370, 14, 408, 17, 21, 1, 331],⟨areaIndex (2,5,8),false,(134379/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[371, 15, 409, 18, 10, 397, 387],⟨areaIndex (2,8,9),true,(134467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[371, 393, 18, 19, 33, 8, 390],⟨areaIndex (2,3,8),true,(117559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[372, 394, 19, 20, 11, 396, 40],⟨areaIndex (3,7,8),true,(2051/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[373, 395, 20, 21, 11, 29, 380],⟨areaIndex (3,8,9),true,(166407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[371, 27, 398, 28, 396, 25, 382],⟨areaIndex (4,7,8),true,(6467/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[6, 387, 19, 29, 401, 394, 383],⟨areaIndex (3,4,7),true,(1697/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[338, 10, 390, 29, 38, 28],⟨areaIndex (0,2,7),true,(47997/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 26, 389, 391, 9, 13],⟨areaIndex (1,2,7),true,(30493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 27, 390, 392, 39, 6],⟨areaIndex (2,3,7),true,(10447/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 28, 391, 393, 39, 30],⟨areaIndex (2,4,7),true,(151289/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(151289/1000000)⟩, ⟨areaIndex (2,3,7),true,(10447/62500)⟩, ⟨areaIndex (1,2,7),true,(30493/250000)⟩,
   ⟨areaIndex (0,2,7),true,(47997/500000)⟩, ⟨areaIndex (3,4,7),true,(1697/15625)⟩, ⟨areaIndex (4,7,8),true,(6467/62500)⟩,
   ⟨areaIndex (3,8,9),true,(166407/1000000)⟩, ⟨areaIndex (3,7,8),true,(2051/15625)⟩, ⟨areaIndex (2,3,8),true,(117559/500000)⟩,
   ⟨areaIndex (2,8,9),true,(134467/1000000)⟩, ⟨areaIndex (2,5,8),false,(134379/250000)⟩, ⟨areaIndex (1,2,8),false,(594337/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 29, 392, 394, 397, 13, 6],⟨areaIndex (3,7,9),true,(153689/1000000)⟩⟩, .regular ⟨.polynomial 30,[393, 8],⟨areaIndex (0,2,3),true,(365557/500000)⟩⟩,
   .regular ⟨.polynomial 32,[394, 9],⟨areaIndex (2,3,5),true,(365557/500000)⟩⟩, .regular ⟨.polynomial 33,[395, 8],⟨areaIndex (2,4,5),true,(351661/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 34, 396],⟨areaIndex (0,2,8),true,(82589/250000)⟩⟩, .regular ⟨.polynomial 38,[7, 31, 5],⟨areaIndex (1,2,4),true,(20381/50000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 30, 398],⟨areaIndex (1,2,8),true,(323847/1000000)⟩⟩, .regular ⟨.polynomial 40,[411, 407, 6],⟨areaIndex (1,3,9),true,(339689/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 402, 40, 9, 350],⟨areaIndex (0,2,7),true,(3001/31250)⟩⟩, .regular ⟨.polynomial 41,[21, 401, 2, 403, 19],⟨areaIndex (1,2,7),true,(61021/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 402, 18, 404, 20],⟨areaIndex (2,3,7),true,(6687/40000)⟩⟩, .regular ⟨.polynomial 42,[439, 7, 428, 23, 386],⟨areaIndex (0,2,5),true,(114443/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(114443/1000000)⟩, ⟨areaIndex (2,3,7),true,(6687/40000)⟩, ⟨areaIndex (1,2,7),true,(61021/500000)⟩,
   ⟨areaIndex (0,2,7),true,(3001/31250)⟩, ⟨areaIndex (1,3,9),true,(339689/1000000)⟩, ⟨areaIndex (1,2,8),true,(323847/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(20381/50000)⟩, ⟨areaIndex (0,2,8),true,(82589/250000)⟩, ⟨areaIndex (2,4,5),true,(351661/500000)⟩,
   ⟨areaIndex (2,3,5),true,(365557/500000)⟩, ⟨areaIndex (0,2,3),true,(365557/500000)⟩, ⟨areaIndex (3,7,9),true,(153689/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 8,[6, 431, 414, 10, 5, 433, 393],⟨areaIndex (2,4,8),true,(171401/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 38, 405, 34, 8, 417, 390],⟨areaIndex (0,7,8),true,(35431/250000)⟩⟩,
   .regular ⟨.polynomial 10,[408, 39, 406, 419, 29, 418, 391],⟨areaIndex (5,7,8),true,(79343/500000)⟩⟩, .regular ⟨.polynomial 45,[36, 30, 40, 3, 434, 27, 357],⟨areaIndex (0,1,8),true,(133647/500000)⟩⟩,
   .regular ⟨.polynomial 15,[437, 31, 404, 4, 435, 12, 358],⟨areaIndex (0,4,8),true,(62701/500000)⟩⟩, .regular ⟨.polynomial 46,[423, 411, 21, 29, 421, 13, 359],⟨areaIndex (1,4,7),true,(8407/62500)⟩⟩,
   .regular ⟨.polynomial 16,[424, 33, 406, 30, 420, 15, 391],⟨areaIndex (1,3,8),true,(45273/250000)⟩⟩, .regular ⟨.polynomial 47,[423, 34, 26, 31, 0, 413, 361],⟨areaIndex (1,7,8),true,(54561/500000)⟩⟩,
   .regular ⟨.polynomial 17,[16, 439, 437, 28, 8, 408, 398],⟨areaIndex (3,5,8),true,(111071/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 404, 441, 30, 9, 27, 363],⟨areaIndex (0,8,9),true,(109749/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 441, 3],⟨areaIndex (0,1,3),true,(270693/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 9, 415],⟨areaIndex (0,2,8),true,(82689/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(82689/250000)⟩, ⟨areaIndex (0,1,3),true,(270693/500000)⟩, ⟨areaIndex (0,8,9),true,(109749/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(111071/1000000)⟩, ⟨areaIndex (1,7,8),true,(54561/500000)⟩, ⟨areaIndex (1,3,8),true,(45273/250000)⟩,
   ⟨areaIndex (1,4,7),true,(8407/62500)⟩, ⟨areaIndex (0,4,8),true,(62701/500000)⟩, ⟨areaIndex (0,1,8),true,(133647/500000)⟩,
   ⟨areaIndex (5,7,8),true,(79343/500000)⟩, ⟨areaIndex (0,7,8),true,(35431/250000)⟩, ⟨areaIndex (2,4,8),true,(171401/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 52,[15, 436, 415],⟨areaIndex (0,2,9),true,(17627/62500)⟩⟩, .regular ⟨.polynomial 55,[444, 11, 32],⟨areaIndex (0,3,7),true,(91497/250000)⟩⟩,
   .regular ⟨.polynomial 54,[445, 4, 32],⟨areaIndex (0,3,9),true,(92289/250000)⟩⟩, .regular ⟨.polynomial 22,[17, 431, 16],⟨areaIndex (1,2,3),true,(382217/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 8, 420],⟨areaIndex (1,2,8),true,(81041/250000)⟩⟩, .regular ⟨.polynomial 23,[423, 421, 14],⟨areaIndex (2,5,8),true,(172343/500000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 37, 15],⟨areaIndex (3,5,7),true,(401021/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 37, 414],⟨areaIndex (3,5,9),true,(185239/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(382217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[414, 14, 452, 17, 21, 0, 375],⟨areaIndex (2,5,8),false,(537223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[415, 15, 453, 18, 9, 441, 431],⟨areaIndex (2,8,9),true,(3363/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[415, 437, 18, 19, 33, 7, 434],⟨areaIndex (2,3,8),true,(29407/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(29407/125000)⟩, ⟨areaIndex (2,8,9),true,(3363/25000)⟩, ⟨areaIndex (2,5,8),false,(537223/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(382217/1000000)⟩, ⟨areaIndex (3,5,9),true,(185239/500000)⟩, ⟨areaIndex (3,5,7),true,(401021/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(172343/500000)⟩, ⟨areaIndex (1,2,8),true,(81041/250000)⟩, ⟨areaIndex (1,2,3),true,(382217/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(92289/250000)⟩, ⟨areaIndex (0,3,7),true,(91497/250000)⟩, ⟨areaIndex (0,2,9),true,(17627/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[416, 438, 19, 20, 10, 440, 40],⟨areaIndex (3,7,8),true,(131347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[417, 439, 20, 21, 10, 29, 424],⟨areaIndex (3,8,9),true,(166449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[417, 2, 457, 14, 455, 34, 428],⟨areaIndex (4,5,8),true,(19591/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[416, 28, 443, 29, 441, 26, 427],⟨areaIndex (4,7,8),true,(51753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[382, 9, 434, 29, 470, 17, 468],⟨areaIndex (0,1,7),true,(5559/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[383, 10, 435, 30, 39, 29],⟨areaIndex (0,2,7),true,(96059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[8, 27, 434, 436, 9, 13],⟨areaIndex (1,2,7),true,(122283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 28, 435, 437, 40, 7],⟨areaIndex (2,3,7),true,(16729/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 29, 436, 438, 40, 31],⟨areaIndex (2,4,7),true,(6057/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 30, 437, 439, 442, 13, 7],⟨areaIndex (3,7,9),true,(153749/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[438, 9],⟨areaIndex (0,2,3),true,(731197/1000000)⟩⟩, .regular ⟨.polynomial 32,[439, 10],⟨areaIndex (2,3,5),true,(731197/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(731197/1000000)⟩, ⟨areaIndex (0,2,3),true,(731197/1000000)⟩, ⟨areaIndex (3,7,9),true,(153749/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(6057/40000)⟩, ⟨areaIndex (2,3,7),true,(16729/100000)⟩, ⟨areaIndex (1,2,7),true,(122283/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(96059/1000000)⟩, ⟨areaIndex (0,1,7),true,(5559/40000)⟩, ⟨areaIndex (4,7,8),true,(51753/500000)⟩,
   ⟨areaIndex (4,5,8),true,(19591/125000)⟩, ⟨areaIndex (3,8,9),true,(166449/1000000)⟩, ⟨areaIndex (3,7,8),true,(131347/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 33,[440, 8],⟨areaIndex (2,4,5),true,(175839/250000)⟩⟩, .regular ⟨.polynomial 35,[8, 461, 449],⟨areaIndex (0,1,9),true,(12999/40000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 36, 442],⟨areaIndex (0,2,8),true,(330783/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 33, 6],⟨areaIndex (1,2,4),true,(20411/50000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 32, 444],⟨areaIndex (1,2,8),true,(64881/200000)⟩⟩, .regular ⟨.polynomial 40,[457, 453, 7],⟨areaIndex (1,3,9),true,(339749/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 448, 42, 10, 396],⟨areaIndex (0,2,7),true,(48041/500000)⟩⟩, .regular ⟨.polynomial 41,[22, 447, 2, 449, 21],⟨areaIndex (1,2,7),true,(4893/40000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 448, 20, 450, 22],⟨areaIndex (2,3,7),true,(33461/200000)⟩⟩, .regular ⟨.polynomial 42,[485, 8, 474, 24, 432],⟨areaIndex (0,2,5),true,(2863/25000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 477, 460, 11, 5, 479, 439],⟨areaIndex (2,4,8),true,(5361/31250)⟩⟩, .regular ⟨.polynomial 50,[4, 40, 451, 36, 8, 463, 436],⟨areaIndex (0,7,8),true,(141947/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(141947/1000000)⟩, ⟨areaIndex (2,4,8),true,(5361/31250)⟩, ⟨areaIndex (0,2,5),true,(2863/25000)⟩,
   ⟨areaIndex (2,3,7),true,(33461/200000)⟩, ⟨areaIndex (1,2,7),true,(4893/40000)⟩, ⟨areaIndex (0,2,7),true,(48041/500000)⟩,
   ⟨areaIndex (1,3,9),true,(339749/1000000)⟩, ⟨areaIndex (1,2,8),true,(64881/200000)⟩, ⟨areaIndex (1,2,4),true,(20411/50000)⟩,
   ⟨areaIndex (0,2,8),true,(330783/1000000)⟩, ⟨areaIndex (0,1,9),true,(12999/40000)⟩, ⟨areaIndex (2,4,5),true,(175839/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 10,[454, 41, 452, 465, 30, 464, 437],⟨areaIndex (5,7,8),true,(158713/1000000)⟩⟩, .regular ⟨.polynomial 45,[38, 31, 42, 3, 480, 28, 403],⟨areaIndex (0,1,8),true,(133899/500000)⟩⟩,
   .regular ⟨.polynomial 15,[483, 32, 450, 4, 481, 13, 404],⟨areaIndex (0,4,8),true,(125419/1000000)⟩⟩, .regular ⟨.polynomial 16,[469, 33, 451, 30, 465, 15, 436],⟨areaIndex (1,3,8),true,(90591/500000)⟩⟩,
   .regular ⟨.polynomial 47,[468, 34, 27, 31, 0, 458, 406],⟨areaIndex (1,7,8),true,(10927/100000)⟩⟩, .regular ⟨.polynomial 53,[18, 448, 485, 30, 7, 27, 407],⟨areaIndex (0,8,9),true,(109783/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 485, 2],⟨areaIndex (0,1,3),true,(27099/50000)⟩⟩, .regular ⟨.polynomial 55,[486, 7, 30],⟨areaIndex (0,3,7),true,(183147/500000)⟩⟩,
   .regular ⟨.polynomial 54,[487, 2, 30],⟨areaIndex (0,3,9),true,(23077/62500)⟩⟩, .regular ⟨.polynomial 22,[13, 473, 12],⟨areaIndex (1,2,3),true,(38263/100000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 5, 462],⟨areaIndex (1,2,8),true,(64919/200000)⟩⟩, .regular ⟨.polynomial 23,[465, 463, 10],⟨areaIndex (2,5,8),true,(344713/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(344713/1000000)⟩, ⟨areaIndex (1,2,8),true,(64919/200000)⟩, ⟨areaIndex (1,2,3),true,(38263/100000)⟩,
   ⟨areaIndex (0,3,9),true,(23077/62500)⟩, ⟨areaIndex (0,3,7),true,(183147/500000)⟩, ⟨areaIndex (0,1,3),true,(27099/50000)⟩,
   ⟨areaIndex (0,8,9),true,(109783/1000000)⟩, ⟨areaIndex (1,7,8),true,(10927/100000)⟩, ⟨areaIndex (1,3,8),true,(90591/500000)⟩,
   ⟨areaIndex (0,4,8),true,(125419/1000000)⟩, ⟨areaIndex (0,1,8),true,(133899/500000)⟩, ⟨areaIndex (5,7,8),true,(158713/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 56,[33, 32, 11],⟨areaIndex (4,5,7),true,(418947/1000000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (1,2,5),true,(38263/100000)⟩⟩,
   .regular ⟨.polynomial 57,[25],⟨areaIndex (2,3,4),false,(74161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[456, 11, 494, 13, 17, 1, 417],⟨areaIndex (2,5,8),false,(67131/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[456, 478, 13, 14, 29, 6, 475],⟨areaIndex (2,3,8),true,(235339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[454, 20, 481, 21, 479, 18, 465],⟨areaIndex (4,7,8),true,(51763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 17, 470, 472, 4, 7],⟨areaIndex (1,2,7),true,(122469/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(122469/1000000)⟩, ⟨areaIndex (4,7,8),true,(51763/500000)⟩, ⟨areaIndex (2,3,8),true,(235339/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(67131/125000)⟩, ⟨areaIndex (2,3,4),false,(74161/250000)⟩, ⟨areaIndex (1,2,5),true,(38263/100000)⟩,
   ⟨areaIndex (4,5,7),true,(418947/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(27099/50000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(12999/40000)⟩,
   ⟨areaIndex (0,2,3),true,(731197/1000000)⟩, ⟨areaIndex (0,3,7),true,(183147/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(23077/62500)⟩, ⟨areaIndex (1,2,7),true,(122469/1000000)⟩, ⟨areaIndex (1,2,8),true,(64919/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(339749/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(74161/250000)⟩, ⟨areaIndex (2,3,8),true,(235339/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(5361/31250)⟩, ⟨areaIndex (2,5,8),true,(344713/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(418947/1000000)⟩, ⟨areaIndex (4,7,8),true,(51763/500000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmpmmStage0
