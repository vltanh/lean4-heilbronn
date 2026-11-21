module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(66549/125000)), ((21139/200000),(74671/200000)), ((65171/100000),(881577/1000000)), ((606061/1000000),(907/1000)), ((65171/100000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((111199/200000),(788577/1000000)), ((313619/1000000),(117717/200000)), ((158659/1000000),(101317/200000)), ((76751/200000),(199053/250000)), ((800273/1000000),(1)), ((119863/1000000),(3961/8000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(10409074607/20000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(93939097/100000000)⟩,
   ⟨areaIndex (1,5,7),false,(29803699663/40000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,7),false,(101547147909/200000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(40245520439/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(46083479653/200000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(82843823/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(33740021931/200000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(8585137699/62500000000)⟩,
   ⟨areaIndex (0,2,4),true,(65171/100000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(34228399189/200000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (10409074607/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (93939097/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (29803699663/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (101547147909/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (40245520439/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (46083479653/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (82843823/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (33740021931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (8585137699/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (65171/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (34228399189/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 1 2 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 8 1 2 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 1 3 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 1 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 7 0 1 2 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 8 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 2 3 4 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 9 0 2 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (3,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,5,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,4,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,8,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 4 0 1 3 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 0 4 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 5 1 3 7 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,5,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,2,3,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,2,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,5,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,2,3) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 9 1 2 3 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,3,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 29, 28],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 28, 19],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 48, 53, 50, 15],⟨areaIndex (0,2,5),true,(67209/500000)⟩⟩, .regular ⟨.polynomial 3,[51, 31, 0, 32, 4],⟨areaIndex (0,2,7),true,(13777/62500)⟩⟩,
   .regular ⟨.polynomial 4,[45, 32, 44, 33, 5],⟨areaIndex (1,2,7),true,(53047/500000)⟩⟩, .regular ⟨.polynomial 5,[38, 33, 37, 34, 6],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 0, 42, 38, 12],⟨areaIndex (3,5,7),true,(5927/31250)⟩⟩, .regular ⟨.polynomial 7,[39, 23, 34, 0, 7],⟨areaIndex (3,5,8),true,(78951/500000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 24, 35, 27, 8],⟨areaIndex (4,5,8),true,(2581/15625)⟩⟩, .regular ⟨.polynomial 9,[3, 61, 45, 57, 4, 56, 15],⟨areaIndex (0,4,7),true,(33907/250000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 55, 26, 58, 37, 0, 18],⟨areaIndex (2,7,8),true,(12781/100000)⟩⟩, .regular ⟨.polynomial 11,[52, 54, 41, 60, 51, 56, 15],⟨areaIndex (0,2,8),true,(120441/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(120441/1000000)⟩, ⟨areaIndex (2,7,8),true,(12781/100000)⟩, ⟨areaIndex (0,4,7),true,(33907/250000)⟩,
   ⟨areaIndex (4,5,8),true,(2581/15625)⟩, ⟨areaIndex (3,5,8),true,(78951/500000)⟩, ⟨areaIndex (3,5,7),true,(5927/31250)⟩,
   ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (1,2,7),true,(53047/500000)⟩, ⟨areaIndex (0,2,7),true,(13777/62500)⟩,
   ⟨areaIndex (0,2,5),true,(67209/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 48, 41, 65, 8, 50, 18],⟨areaIndex (0,4,7),true,(40727/250000)⟩⟩, .regular ⟨.polynomial 13,[43, 49, 41, 51, 42, 50, 19],⟨areaIndex (4,5,7),true,(30103/125000)⟩⟩,
   .regular ⟨.polynomial 13,[44, 50, 42, 52, 43, 51, 13],⟨areaIndex (1,2,3),true,(163991/500000)⟩⟩, .regular ⟨.polynomial 14,[52, 44, 50, 48, 51, 45, 20],⟨areaIndex (3,5,7),true,(198413/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[63, 43, 39, 13, 61, 48, 17],⟨areaIndex (0,3,8),true,(50941/500000)⟩⟩, .regular ⟨.polynomial 16,[55, 45, 41, 57, 53, 47, 19],⟨areaIndex (1,4,7),true,(16827/125000)⟩⟩,
   .regular ⟨.polynomial 17,[72, 42, 66, 54, 70, 12, 23],⟨areaIndex (0,3,7),true,(113679/1000000)⟩⟩, .regular ⟨.polynomial 18,[72, 10, 56, 64, 70, 42, 29],⟨areaIndex (1,4,8),true,(106007/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[68, 36, 49, 63, 7, 47, 31],⟨areaIndex (4,5,8),true,(41561/250000)⟩⟩, .regular ⟨.polynomial 20,[54, 37, 46, 10, 51, 42, 23],⟨areaIndex (4,7,8),true,(93083/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[70, 36, 67, 48, 10, 39, 20],⟨areaIndex (0,7,9),true,(14459/125000)⟩⟩, .regular ⟨.polynomial 22,[4, 0, 43],⟨areaIndex (0,3,9),true,(322351/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(322351/1000000)⟩, ⟨areaIndex (0,7,9),true,(14459/125000)⟩, ⟨areaIndex (4,7,8),true,(93083/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(41561/250000)⟩, ⟨areaIndex (1,4,8),true,(106007/1000000)⟩, ⟨areaIndex (0,3,7),true,(113679/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(16827/125000)⟩, ⟨areaIndex (0,3,8),true,(50941/500000)⟩, ⟨areaIndex (3,5,7),true,(198413/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(163991/500000)⟩, ⟨areaIndex (4,5,7),true,(30103/125000)⟩, ⟨areaIndex (0,4,7),true,(40727/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[69, 67, 3],⟨areaIndex (0,4,5),true,(88061/250000)⟩⟩, .regular ⟨.polynomial 24,[19, 14, 46],⟨areaIndex (2,3,8),true,(663/2000)⟩⟩,
   .regular ⟨.polynomial 25,[55, 15, 4],⟨areaIndex (2,4,8),true,(313893/1000000)⟩⟩, .regular ⟨.polynomial 26,[54, 16, 43],⟨areaIndex (2,5,7),true,(31381/100000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 48, 43],⟨areaIndex (3,5,9),true,(384413/1000000)⟩⟩, .regular ⟨.polynomial 28,[54],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[15],⟨areaIndex (1,2,5),true,(163991/500000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (0,2,5),true,(88061/250000)⟩⟩,
   .regular ⟨.polynomial 31,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[45, 62, 20, 29, 9, 64, 55],⟨areaIndex (3,7,9),true,(58597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[43, 0, 11, 15, 88, 19, 73],⟨areaIndex (1,2,7),true,(127531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[43, 14, 78, 80, 88, 73, 72],⟨areaIndex (1,3,8),true,(109831/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(109831/500000)⟩, ⟨areaIndex (1,2,7),true,(127531/1000000)⟩, ⟨areaIndex (3,7,9),true,(58597/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(88061/250000)⟩, ⟨areaIndex (1,2,5),true,(163991/500000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(384413/1000000)⟩, ⟨areaIndex (2,5,7),true,(31381/100000)⟩,
   ⟨areaIndex (2,4,8),true,(313893/1000000)⟩, ⟨areaIndex (2,3,8),true,(663/2000)⟩, ⟨areaIndex (0,4,5),true,(88061/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[44, 15, 79, 81, 86, 18, 71],⟨areaIndex (1,7,8),true,(120281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 16, 80, 82, 18, 61, 21],⟨areaIndex (3,7,8),true,(22013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[45, 54, 80, 81, 85, 63, 62],⟨areaIndex (3,4,8),true,(1546/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[45, 33, 75, 4, 91, 87, 86],⟨areaIndex (0,4,7),true,(8467/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[46, 34, 76, 5, 89, 28, 23],⟨areaIndex (0,7,8),true,(98309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[47, 35, 77, 6, 21, 14, 2],⟨areaIndex (4,7,8),true,(64437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[45, 58, 5, 76, 80, 67, 66],⟨areaIndex (3,4,8),true,(12759/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[10, 35, 70, 17, 12, 80],⟨areaIndex (1,5,8),true,(59621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[45, 30, 16, 73, 98, 96, 95],⟨areaIndex (0,1,7),true,(24163/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[46, 31, 17, 74, 76, 67, 16],⟨areaIndex (3,7,9),true,(123741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[47, 25, 73, 19, 100, 98, 97],⟨areaIndex (0,1,8),true,(101243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[47, 63, 36, 74, 15, 91],⟨areaIndex (0,5,8),true,(112797/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(112797/1000000)⟩, ⟨areaIndex (0,1,8),true,(101243/1000000)⟩, ⟨areaIndex (3,7,9),true,(123741/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(24163/200000)⟩, ⟨areaIndex (1,5,8),true,(59621/500000)⟩, ⟨areaIndex (3,4,8),true,(12759/125000)⟩,
   ⟨areaIndex (4,7,8),true,(64437/500000)⟩, ⟨areaIndex (0,7,8),true,(98309/1000000)⟩, ⟨areaIndex (0,4,7),true,(8467/40000)⟩,
   ⟨areaIndex (3,4,8),true,(1546/15625)⟩, ⟨areaIndex (3,7,8),true,(22013/200000)⟩, ⟨areaIndex (1,7,8),true,(120281/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[48, 64, 37, 75, 80, 32],⟨areaIndex (3,5,8),true,(31893/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[19, 64, 3, 33, 34, 18, 88],⟨areaIndex (1,2,7),true,(157703/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 66],⟨areaIndex (2,3,5),true,(141983/200000)⟩⟩, .regular ⟨.polynomial 33,[9, 67],⟨areaIndex (2,4,5),true,(182181/250000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 11, 68],⟨areaIndex (0,5,7),true,(152053/500000)⟩⟩, .regular ⟨.polynomial 35,[3, 35, 82],⟨areaIndex (1,2,4),true,(385319/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 17, 70],⟨areaIndex (1,5,7),true,(332523/1000000)⟩⟩, .regular ⟨.polynomial 37,[84, 44, 13],⟨areaIndex (2,4,8),true,(87421/250000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 10, 70],⟨areaIndex (3,8,9),true,(163403/500000)⟩⟩, .regular ⟨.polynomial 39,[105, 84, 25, 1, 58],⟨areaIndex (0,2,8),true,(20847/100000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 30, 27, 87, 59],⟨areaIndex (1,2,7),true,(171759/1000000)⟩⟩, .regular ⟨.polynomial 5,[92, 31, 8, 88, 60],⟨areaIndex (2,3,7),true,(23409/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(23409/200000)⟩, ⟨areaIndex (1,2,7),true,(171759/1000000)⟩, ⟨areaIndex (0,2,8),true,(20847/100000)⟩,
   ⟨areaIndex (3,8,9),true,(163403/500000)⟩, ⟨areaIndex (2,4,8),true,(87421/250000)⟩, ⟨areaIndex (1,5,7),true,(332523/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(385319/1000000)⟩, ⟨areaIndex (0,5,7),true,(152053/500000)⟩, ⟨areaIndex (2,4,5),true,(182181/250000)⟩,
   ⟨areaIndex (2,3,5),true,(141983/200000)⟩, ⟨areaIndex (1,2,7),true,(157703/1000000)⟩, ⟨areaIndex (3,5,8),true,(31893/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[28, 76, 7, 87, 60],⟨areaIndex (0,5,8),true,(117283/1000000)⟩⟩, .regular ⟨.polynomial 41,[30, 12, 98, 88, 28],⟨areaIndex (1,5,8),true,(119807/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 78, 89, 46, 62],⟨areaIndex (3,5,8),true,(162309/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 79, 90, 49, 63],⟨areaIndex (4,5,8),true,(2707/15625)⟩⟩,
   .regular ⟨.polynomial 10,[36, 109, 80, 112, 91, 24, 72],⟨areaIndex (2,7,8),true,(141097/1000000)⟩⟩, .regular ⟨.polynomial 13,[13, 101, 37, 103, 94, 102, 71],⟨areaIndex (4,5,7),true,(63447/250000)⟩⟩,
   .regular ⟨.polynomial 42,[119, 95, 102, 114, 21, 99, 71],⟨areaIndex (0,3,7),true,(117083/1000000)⟩⟩, .regular ⟨.polynomial 14,[104, 96, 12, 100, 103, 15, 72],⟨areaIndex (3,5,7),true,(42149/200000)⟩⟩,
   .regular ⟨.polynomial 15,[115, 95, 25, 36, 113, 17, 69],⟨areaIndex (0,3,8),true,(26033/200000)⟩⟩, .regular ⟨.polynomial 43,[29, 96, 27, 37, 114, 41, 70],⟨areaIndex (0,7,8),true,(106927/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[108, 42, 94, 39, 106, 18, 37],⟨areaIndex (1,4,7),true,(6627/40000)⟩⟩, .regular ⟨.polynomial 44,[107, 98, 33, 40, 35, 43, 38],⟨areaIndex (1,7,8),true,(15667/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(15667/125000)⟩, ⟨areaIndex (1,4,7),true,(6627/40000)⟩, ⟨areaIndex (0,7,8),true,(106927/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(26033/200000)⟩, ⟨areaIndex (3,5,7),true,(42149/200000)⟩, ⟨areaIndex (0,3,7),true,(117083/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(63447/250000)⟩, ⟨areaIndex (2,7,8),true,(141097/1000000)⟩, ⟨areaIndex (4,5,8),true,(2707/15625)⟩,
   ⟨areaIndex (3,5,8),true,(162309/1000000)⟩, ⟨areaIndex (1,5,8),true,(119807/1000000)⟩, ⟨areaIndex (0,5,8),true,(117283/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[125, 8, 109, 117, 123, 29, 82],⟨areaIndex (1,4,8),true,(54267/500000)⟩⟩, .regular ⟨.polynomial 19,[121, 89, 102, 12, 33, 100, 84],⟨areaIndex (4,5,8),true,(1437/8000)⟩⟩,
   .regular ⟨.polynomial 23,[119, 13, 0],⟨areaIndex (0,4,5),true,(97477/250000)⟩⟩, .regular ⟨.polynomial 45,[14, 5, 91],⟨areaIndex (0,5,7),true,(31721/100000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 112, 16],⟨areaIndex (1,2,3),true,(95451/250000)⟩⟩, .regular ⟨.polynomial 47,[18, 6, 106],⟨areaIndex (1,2,4),true,(215217/500000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 6, 94],⟨areaIndex (1,5,7),true,(338143/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 14, 41],⟨areaIndex (2,3,8),true,(368207/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[81, 107, 6],⟨areaIndex (2,4,8),false,(76119/125000)⟩⟩, .regular ⟨.polynomial 25,[110, 16, 39],⟨areaIndex (2,4,8),true,(362971/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[109, 17, 98],⟨areaIndex (2,5,7),true,(327097/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(95451/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(95451/250000)⟩, ⟨areaIndex (2,5,7),true,(327097/1000000)⟩, ⟨areaIndex (2,4,8),true,(362971/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(76119/125000)⟩, ⟨areaIndex (2,3,8),true,(368207/1000000)⟩, ⟨areaIndex (1,5,7),true,(338143/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(215217/500000)⟩, ⟨areaIndex (1,2,3),true,(95451/250000)⟩, ⟨areaIndex (0,5,7),true,(31721/100000)⟩,
   ⟨areaIndex (0,4,5),true,(97477/250000)⟩, ⟨areaIndex (4,5,8),true,(1437/8000)⟩, ⟨areaIndex (1,4,8),true,(54267/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[9],⟨areaIndex (0,2,5),true,(97477/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[93, 11, 24, 130, 40, 14, 6],⟨areaIndex (1,7,8),true,(38411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[94, 12, 25, 131, 19, 110, 18],⟨areaIndex (3,7,8),true,(7043/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[93, 27, 123, 28, 139, 135, 134],⟨areaIndex (0,4,7),true,(13249/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[94, 28, 124, 29, 41, 30, 19],⟨areaIndex (0,7,8),true,(122769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[95, 29, 125, 30, 16, 7, 46],⟨areaIndex (4,7,8),true,(138123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[57, 27, 117, 10, 6, 127],⟨areaIndex (1,5,8),true,(130467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[92, 25, 8, 120, 145, 143, 142],⟨areaIndex (0,1,7),true,(121993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[93, 26, 9, 121, 14, 8],⟨areaIndex (1,2,7),true,(12499/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 3, 28, 122, 124, 115, 36],⟨areaIndex (3,7,9),true,(128707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[94, 110, 29, 121, 9, 18],⟨areaIndex (0,5,8),true,(25271/200000)⟩⟩, .regular ⟨.polynomial 32,[8, 111],⟨areaIndex (2,3,5),true,(356269/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(356269/500000)⟩, ⟨areaIndex (0,5,8),true,(25271/200000)⟩, ⟨areaIndex (3,7,9),true,(128707/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(12499/62500)⟩, ⟨areaIndex (0,1,7),true,(121993/1000000)⟩, ⟨areaIndex (1,5,8),true,(130467/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(138123/1000000)⟩, ⟨areaIndex (0,7,8),true,(122769/1000000)⟩, ⟨areaIndex (0,4,7),true,(13249/62500)⟩,
   ⟨areaIndex (3,7,8),true,(7043/62500)⟩, ⟨areaIndex (1,7,8),true,(38411/250000)⟩, ⟨areaIndex (0,2,5),true,(97477/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[6, 112],⟨areaIndex (2,4,5),true,(737973/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 8, 113],⟨areaIndex (0,5,7),true,(85531/250000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 27, 127],⟨areaIndex (1,2,4),true,(458659/1000000)⟩⟩, .regular ⟨.polynomial 36,[8, 13, 115],⟨areaIndex (1,5,7),true,(377111/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[129, 35, 10],⟨areaIndex (2,4,8),true,(18611/50000)⟩⟩, .regular ⟨.polynomial 38,[14, 7, 115],⟨areaIndex (3,8,9),true,(66879/200000)⟩⟩,
   .regular ⟨.polynomial 39,[150, 129, 17, 1, 103],⟨areaIndex (0,2,8),true,(233377/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 20, 19, 132, 104],⟨areaIndex (1,2,7),true,(26307/125000)⟩⟩,
   .regular ⟨.polynomial 5,[137, 21, 8, 133, 105],⟨areaIndex (2,3,7),true,(59553/500000)⟩⟩, .regular ⟨.polynomial 50,[157, 4, 150, 6, 117],⟨areaIndex (1,4,8),true,(30161/250000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 122, 8, 133, 106],⟨areaIndex (0,5,8),true,(65403/500000)⟩⟩, .regular ⟨.polynomial 51,[23, 123, 7, 134, 107],⟨areaIndex (1,5,8),true,(13561/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(13561/100000)⟩, ⟨areaIndex (0,5,8),true,(65403/500000)⟩, ⟨areaIndex (1,4,8),true,(30161/250000)⟩,
   ⟨areaIndex (2,3,7),true,(59553/500000)⟩, ⟨areaIndex (1,2,7),true,(26307/125000)⟩, ⟨areaIndex (0,2,8),true,(233377/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(66879/200000)⟩, ⟨areaIndex (2,4,8),true,(18611/50000)⟩, ⟨areaIndex (1,5,7),true,(377111/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(458659/1000000)⟩, ⟨areaIndex (0,5,7),true,(85531/250000)⟩, ⟨areaIndex (2,4,5),true,(737973/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[25, 153, 124, 156, 135, 20, 116],⟨areaIndex (2,7,8),true,(142727/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 145, 26, 147, 138, 146, 115],⟨areaIndex (4,5,7),true,(1291/5000)⟩⟩,
   .regular ⟨.polynomial 42,[163, 139, 146, 158, 18, 143, 115],⟨areaIndex (0,3,7),true,(58631/500000)⟩⟩, .regular ⟨.polynomial 14,[148, 140, 11, 144, 147, 14, 116],⟨areaIndex (3,5,7),true,(218659/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[159, 139, 69, 27, 157, 16, 113],⟨areaIndex (0,3,8),true,(134803/1000000)⟩⟩, .regular ⟨.polynomial 16,[151, 30, 137, 29, 149, 16, 80],⟨areaIndex (1,4,7),true,(17457/100000)⟩⟩,
   .regular ⟨.polynomial 19,[162, 130, 143, 7, 26, 141, 125],⟨areaIndex (4,5,8),true,(91079/500000)⟩⟩, .regular ⟨.polynomial 23,[160, 8, 0],⟨areaIndex (0,4,5),true,(101491/250000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 27, 132],⟨areaIndex (0,5,7),true,(13863/40000)⟩⟩, .regular ⟨.polynomial 46,[13, 153, 12],⟨areaIndex (1,2,3),true,(211281/500000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 4, 147],⟨areaIndex (1,2,4),true,(239013/500000)⟩⟩, .regular ⟨.polynomial 48,[11, 33, 135],⟨areaIndex (1,5,7),true,(191127/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(191127/500000)⟩, ⟨areaIndex (1,2,4),true,(239013/500000)⟩, ⟨areaIndex (1,2,3),true,(211281/500000)⟩,
   ⟨areaIndex (0,5,7),true,(13863/40000)⟩, ⟨areaIndex (0,4,5),true,(101491/250000)⟩, ⟨areaIndex (4,5,8),true,(91079/500000)⟩,
   ⟨areaIndex (1,4,7),true,(17457/100000)⟩, ⟨areaIndex (0,3,8),true,(134803/1000000)⟩, ⟨areaIndex (3,5,7),true,(218659/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(58631/500000)⟩, ⟨areaIndex (4,5,7),true,(1291/5000)⟩, ⟨areaIndex (2,7,8),true,(142727/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 49,[121, 147, 5],⟨areaIndex (2,4,8),false,(606419/1000000)⟩⟩, .regular ⟨.polynomial 25,[150, 12, 31],⟨areaIndex (2,4,8),true,(7477/20000)⟩⟩,
   .regular ⟨.polynomial 26,[149, 13, 138],⟨areaIndex (2,5,7),true,(328727/1000000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(211281/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (0,2,5),true,(101491/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[133, 10, 18, 170, 33, 11, 5],⟨areaIndex (1,7,8),true,(162051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[134, 11, 19, 171, 15, 150, 14],⟨areaIndex (3,7,8),true,(113757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[133, 22, 163, 23, 179, 175, 174],⟨areaIndex (0,4,7),true,(42417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[134, 23, 164, 24, 81, 25, 15],⟨areaIndex (0,7,8),true,(64563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[135, 24, 165, 25, 23, 7, 86],⟨areaIndex (4,7,8),true,(141679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[131, 20, 7, 159, 184, 182, 181],⟨areaIndex (0,1,7),true,(122137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[132, 21, 8, 160, 12, 7],⟨areaIndex (1,2,7),true,(111413/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(111413/500000)⟩, ⟨areaIndex (0,1,7),true,(122137/1000000)⟩, ⟨areaIndex (4,7,8),true,(141679/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(64563/500000)⟩, ⟨areaIndex (0,4,7),true,(42417/200000)⟩, ⟨areaIndex (3,7,8),true,(113757/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(162051/1000000)⟩, ⟨areaIndex (0,2,5),true,(101491/250000)⟩, ⟨areaIndex (1,2,5),true,(211281/500000)⟩,
   ⟨areaIndex (2,5,7),true,(328727/1000000)⟩, ⟨areaIndex (2,4,8),true,(7477/20000)⟩, ⟨areaIndex (2,4,8),false,(606419/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[11, 2, 23, 161, 163, 154, 30],⟨areaIndex (3,7,9),true,(6501/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[133, 149, 24, 160, 8, 16],⟨areaIndex (0,5,8),true,(134471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[134, 150, 25, 161, 10, 14],⟨areaIndex (1,5,8),true,(35953/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 151],⟨areaIndex (2,3,5),true,(713607/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 152],⟨areaIndex (2,4,5),true,(741529/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 8, 153],⟨areaIndex (0,5,7),true,(356597/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 24, 167],⟨areaIndex (1,2,4),true,(122599/250000)⟩⟩, .regular ⟨.polynomial 36,[4, 13, 155],⟨areaIndex (1,5,7),true,(398863/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[169, 31, 10],⟨areaIndex (2,4,8),true,(188703/500000)⟩⟩, .regular ⟨.polynomial 38,[14, 8, 155],⟨areaIndex (3,8,9),true,(336777/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[190, 169, 17, 1, 143],⟨areaIndex (0,2,8),true,(48509/200000)⟩⟩, .regular ⟨.polynomial 4,[4, 20, 19, 172, 144],⟨areaIndex (1,2,7),true,(113719/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(113719/500000)⟩, ⟨areaIndex (0,2,8),true,(48509/200000)⟩, ⟨areaIndex (3,8,9),true,(336777/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(188703/500000)⟩, ⟨areaIndex (1,5,7),true,(398863/1000000)⟩, ⟨areaIndex (1,2,4),true,(122599/250000)⟩,
   ⟨areaIndex (0,5,7),true,(356597/1000000)⟩, ⟨areaIndex (2,4,5),true,(741529/1000000)⟩, ⟨areaIndex (2,3,5),true,(713607/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(35953/250000)⟩, ⟨areaIndex (0,5,8),true,(134471/1000000)⟩, ⟨areaIndex (3,7,9),true,(6501/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[177, 21, 8, 173, 145],⟨areaIndex (2,3,7),true,(59719/500000)⟩⟩, .regular ⟨.polynomial 50,[197, 4, 190, 6, 157],⟨areaIndex (1,4,8),true,(124999/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 162, 8, 173, 146],⟨areaIndex (0,5,8),true,(68131/500000)⟩⟩, .regular ⟨.polynomial 51,[23, 163, 7, 174, 147],⟨areaIndex (1,5,8),true,(7339/50000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 193, 164, 196, 175, 20, 156],⟨areaIndex (2,7,8),true,(28587/200000)⟩⟩, .regular ⟨.polynomial 13,[12, 185, 26, 187, 178, 186, 155],⟨areaIndex (4,5,7),true,(129533/500000)⟩⟩,
   .regular ⟨.polynomial 42,[203, 179, 186, 198, 19, 183, 155],⟨areaIndex (0,3,7),true,(29321/250000)⟩⟩, .regular ⟨.polynomial 14,[188, 180, 11, 184, 187, 14, 156],⟨areaIndex (3,5,7),true,(44481/200000)⟩⟩,
   .regular ⟨.polynomial 15,[199, 179, 109, 27, 197, 16, 153],⟨areaIndex (0,3,8),true,(68387/500000)⟩⟩, .regular ⟨.polynomial 16,[191, 30, 177, 29, 189, 16, 120],⟨areaIndex (1,4,7),true,(179411/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[202, 170, 183, 7, 26, 181, 165],⟨areaIndex (4,5,8),true,(22897/125000)⟩⟩, .regular ⟨.polynomial 23,[200, 8, 0],⟨areaIndex (0,4,5),true,(206219/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(206219/500000)⟩, ⟨areaIndex (4,5,8),true,(22897/125000)⟩, ⟨areaIndex (1,4,7),true,(179411/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(68387/500000)⟩, ⟨areaIndex (3,5,7),true,(44481/200000)⟩, ⟨areaIndex (0,3,7),true,(29321/250000)⟩,
   ⟨areaIndex (4,5,7),true,(129533/500000)⟩, ⟨areaIndex (2,7,8),true,(28587/200000)⟩, ⟨areaIndex (1,5,8),true,(7339/50000)⟩,
   ⟨areaIndex (0,5,8),true,(68131/500000)⟩, ⟨areaIndex (1,4,8),true,(124999/1000000)⟩, ⟨areaIndex (2,3,7),true,(59719/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[9, 27, 172],⟨areaIndex (0,5,7),true,(89597/250000)⟩⟩, .regular ⟨.polynomial 46,[13, 193, 12],⟨areaIndex (1,2,3),true,(109969/250000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 4, 187],⟨areaIndex (1,2,4),true,(499849/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 33, 175],⟨areaIndex (1,5,7),true,(401831/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[161, 187, 5],⟨areaIndex (2,4,8),false,(605401/1000000)⟩⟩, .regular ⟨.polynomial 25,[190, 12, 31],⟨areaIndex (2,4,8),true,(188807/500000)⟩⟩,
   .regular ⟨.polynomial 26,[189, 13, 178],⟨areaIndex (2,5,7),true,(65787/200000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(109969/250000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (0,2,5),true,(206219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[173, 10, 18, 210, 34, 11, 5],⟨areaIndex (1,7,8),true,(165719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[174, 11, 19, 211, 15, 190, 14],⟨areaIndex (3,7,8),true,(114243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[173, 22, 203, 23, 219, 215, 214],⟨areaIndex (0,4,7),true,(212101/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(212101/1000000)⟩, ⟨areaIndex (3,7,8),true,(114243/1000000)⟩, ⟨areaIndex (1,7,8),true,(165719/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(206219/500000)⟩, ⟨areaIndex (1,2,5),true,(109969/250000)⟩, ⟨areaIndex (2,5,7),true,(65787/200000)⟩,
   ⟨areaIndex (2,4,8),true,(188807/500000)⟩, ⟨areaIndex (2,4,8),false,(605401/1000000)⟩, ⟨areaIndex (1,5,7),true,(401831/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(499849/1000000)⟩, ⟨areaIndex (1,2,3),true,(109969/250000)⟩, ⟨areaIndex (0,5,7),true,(89597/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[174, 23, 204, 24, 121, 25, 15],⟨areaIndex (0,7,8),true,(65911/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[175, 24, 205, 25, 23, 7, 126],⟨areaIndex (4,7,8),true,(142941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[175, 199, 16, 26, 6, 171],⟨areaIndex (2,5,7),false,(129833/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[172, 21, 8, 200, 225, 223, 222],⟨areaIndex (0,1,7),true,(30539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[173, 22, 9, 201, 13, 8],⟨areaIndex (1,2,7),true,(232907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 3, 24, 202, 204, 195, 31],⟨areaIndex (3,7,9),true,(8153/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 190, 25, 201, 9, 17],⟨areaIndex (0,5,8),true,(34509/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 191, 26, 202, 11, 15],⟨areaIndex (1,5,8),true,(150729/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 192],⟨areaIndex (2,3,5),true,(714093/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 193],⟨areaIndex (2,4,5),true,(742791/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 9, 194],⟨areaIndex (0,5,7),true,(181429/500000)⟩⟩, .regular ⟨.polynomial 35,[6, 25, 208],⟨areaIndex (1,2,4),true,(252659/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(252659/500000)⟩, ⟨areaIndex (0,5,7),true,(181429/500000)⟩, ⟨areaIndex (2,4,5),true,(742791/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(714093/1000000)⟩, ⟨areaIndex (1,5,8),true,(150729/1000000)⟩, ⟨areaIndex (0,5,8),true,(34509/250000)⟩,
   ⟨areaIndex (3,7,9),true,(8153/62500)⟩, ⟨areaIndex (1,2,7),true,(232907/1000000)⟩, ⟨areaIndex (0,1,7),true,(30539/250000)⟩,
   ⟨areaIndex (2,5,7),false,(129833/250000)⟩, ⟨areaIndex (4,7,8),true,(142941/1000000)⟩, ⟨areaIndex (0,7,8),true,(65911/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[4, 14, 196],⟨areaIndex (1,5,7),true,(51181/125000)⟩⟩, .regular ⟨.polynomial 37,[210, 32, 11],⟨areaIndex (2,4,8),true,(94719/250000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 8, 196],⟨areaIndex (3,8,9),true,(337691/1000000)⟩⟩, .regular ⟨.polynomial 39,[231, 210, 18, 1, 184],⟨areaIndex (0,2,8),true,(61501/250000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 21, 20, 213, 185],⟨areaIndex (1,2,7),true,(58737/250000)⟩⟩, .regular ⟨.polynomial 5,[218, 22, 8, 214, 186],⟨areaIndex (2,3,7),true,(119517/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[238, 4, 231, 6, 198],⟨areaIndex (1,4,8),true,(126859/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 203, 8, 214, 16],⟨areaIndex (0,5,8),true,(138837/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 204, 7, 215, 17],⟨areaIndex (1,5,8),true,(152093/1000000)⟩⟩, .regular ⟨.polynomial 10,[26, 234, 205, 237, 216, 21, 197],⟨areaIndex (2,7,8),true,(142961/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 226, 27, 228, 219, 227, 196],⟨areaIndex (4,5,7),true,(64821/250000)⟩⟩, .regular ⟨.polynomial 42,[244, 220, 227, 239, 19, 224, 196],⟨areaIndex (0,3,7),true,(117287/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(117287/1000000)⟩, ⟨areaIndex (4,5,7),true,(64821/250000)⟩, ⟨areaIndex (2,7,8),true,(142961/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(152093/1000000)⟩, ⟨areaIndex (0,5,8),true,(138837/1000000)⟩, ⟨areaIndex (1,4,8),true,(126859/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(119517/1000000)⟩, ⟨areaIndex (1,2,7),true,(58737/250000)⟩, ⟨areaIndex (0,2,8),true,(61501/250000)⟩,
   ⟨areaIndex (3,8,9),true,(337691/1000000)⟩, ⟨areaIndex (2,4,8),true,(94719/250000)⟩, ⟨areaIndex (1,5,7),true,(51181/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[229, 221, 11, 225, 228, 14, 197],⟨areaIndex (3,5,7),true,(56043/250000)⟩⟩, .regular ⟨.polynomial 15,[240, 220, 150, 28, 238, 16, 194],⟨areaIndex (0,3,8),true,(5503/40000)⟩⟩,
   .regular ⟨.polynomial 16,[232, 31, 218, 30, 230, 16, 161],⟨areaIndex (1,4,7),true,(90677/500000)⟩⟩, .regular ⟨.polynomial 19,[243, 211, 224, 7, 27, 222, 206],⟨areaIndex (4,5,8),true,(183651/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[241, 8, 0],⟨areaIndex (0,4,5),true,(6492/15625)⟩⟩, .regular ⟨.polynomial 45,[9, 28, 213],⟨areaIndex (0,5,7),true,(363659/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 234, 12],⟨areaIndex (1,2,3),true,(89493/200000)⟩⟩, .regular ⟨.polynomial 47,[14, 4, 228],⟨areaIndex (1,2,4),true,(254651/500000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 34, 216],⟨areaIndex (1,5,7),true,(102703/250000)⟩⟩, .regular ⟨.polynomial 49,[202, 228, 5],⟨areaIndex (2,4,8),false,(302463/500000)⟩⟩,
   .regular ⟨.polynomial 25,[231, 12, 32],⟨areaIndex (2,4,8),true,(189451/500000)⟩⟩, .regular ⟨.polynomial 26,[230, 13, 219],⟨areaIndex (2,5,7),true,(328961/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(328961/1000000)⟩, ⟨areaIndex (2,4,8),true,(189451/500000)⟩, ⟨areaIndex (2,4,8),false,(302463/500000)⟩,
   ⟨areaIndex (1,5,7),true,(102703/250000)⟩, ⟨areaIndex (1,2,4),true,(254651/500000)⟩, ⟨areaIndex (1,2,3),true,(89493/200000)⟩,
   ⟨areaIndex (0,5,7),true,(363659/1000000)⟩, ⟨areaIndex (0,4,5),true,(6492/15625)⟩, ⟨areaIndex (4,5,8),true,(183651/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(90677/500000)⟩, ⟨areaIndex (0,3,8),true,(5503/40000)⟩, ⟨areaIndex (3,5,7),true,(56043/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(89493/200000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (0,2,5),true,(6492/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[214, 10, 18, 251, 34, 11, 5],⟨areaIndex (1,7,8),true,(83673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[215, 11, 19, 252, 15, 231, 14],⟨areaIndex (3,7,8),true,(11447/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[214, 22, 244, 23, 260, 256, 255],⟨areaIndex (0,4,7),true,(42421/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[215, 23, 245, 24, 162, 25, 15],⟨areaIndex (0,7,8),true,(132941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[216, 24, 246, 25, 23, 7, 167],⟨areaIndex (4,7,8),true,(143437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[216, 240, 16, 26, 6, 212],⟨areaIndex (2,5,7),false,(103243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[213, 21, 8, 241, 266, 264, 263],⟨areaIndex (0,1,7),true,(61079/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[214, 22, 9, 242, 13, 8],⟨areaIndex (1,2,7),true,(949/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 3, 24, 243, 245, 236, 31],⟨areaIndex (3,7,9),true,(65309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 231, 25, 242, 9, 17],⟨areaIndex (0,5,8),true,(140369/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(140369/1000000)⟩, ⟨areaIndex (3,7,9),true,(65309/500000)⟩, ⟨areaIndex (1,2,7),true,(949/4000)⟩,
   ⟨areaIndex (0,1,7),true,(61079/500000)⟩, ⟨areaIndex (2,5,7),false,(103243/200000)⟩, ⟨areaIndex (4,7,8),true,(143437/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(132941/1000000)⟩, ⟨areaIndex (0,4,7),true,(42421/200000)⟩, ⟨areaIndex (3,7,8),true,(11447/100000)⟩,
   ⟨areaIndex (1,7,8),true,(83673/500000)⟩, ⟨areaIndex (0,2,5),true,(6492/15625)⟩, ⟨areaIndex (1,2,5),true,(89493/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 232, 26, 243, 11, 15],⟨areaIndex (1,5,8),true,(1237/8000)⟩⟩, .regular ⟨.polynomial 32,[9, 233],⟨areaIndex (2,3,5),true,(8929/12500)⟩⟩,
   .regular ⟨.polynomial 33,[7, 234],⟨areaIndex (2,4,5),true,(743287/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 9, 235],⟨areaIndex (0,5,7),true,(36631/100000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 25, 249],⟨areaIndex (1,2,4),true,(127901/250000)⟩⟩, .regular ⟨.polynomial 36,[4, 14, 237],⟨areaIndex (1,5,7),true,(414971/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[251, 32, 11],⟨areaIndex (2,4,8),true,(189699/500000)⟩⟩, .regular ⟨.polynomial 38,[15, 8, 237],⟨areaIndex (3,8,9),true,(42261/125000)⟩⟩,
   .regular ⟨.polynomial 39,[272, 251, 18, 1, 225],⟨areaIndex (0,2,8),true,(247561/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 21, 20, 254, 226],⟨areaIndex (1,2,7),true,(238109/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[259, 22, 8, 255, 227],⟨areaIndex (2,3,7),true,(23909/200000)⟩⟩, .regular ⟨.polynomial 50,[279, 4, 272, 6, 239],⟨areaIndex (1,4,8),true,(127623/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(127623/1000000)⟩, ⟨areaIndex (2,3,7),true,(23909/200000)⟩, ⟨areaIndex (1,2,7),true,(238109/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(247561/1000000)⟩, ⟨areaIndex (3,8,9),true,(42261/125000)⟩, ⟨areaIndex (2,4,8),true,(189699/500000)⟩,
   ⟨areaIndex (1,5,7),true,(414971/1000000)⟩, ⟨areaIndex (1,2,4),true,(127901/250000)⟩, ⟨areaIndex (0,5,7),true,(36631/100000)⟩,
   ⟨areaIndex (2,4,5),true,(743287/1000000)⟩, ⟨areaIndex (2,3,5),true,(8929/12500)⟩, ⟨areaIndex (1,5,8),true,(1237/8000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[22, 244, 8, 255, 16],⟨areaIndex (0,5,8),true,(70423/500000)⟩⟩, .regular ⟨.polynomial 51,[24, 245, 7, 256, 17],⟨areaIndex (1,5,8),true,(77687/500000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 275, 246, 278, 257, 21, 238],⟨areaIndex (2,7,8),true,(28593/200000)⟩⟩, .regular ⟨.polynomial 13,[12, 267, 27, 269, 260, 268, 237],⟨areaIndex (4,5,7),true,(259357/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[285, 261, 268, 280, 19, 265, 237],⟨areaIndex (0,3,7),true,(14661/125000)⟩⟩, .regular ⟨.polynomial 14,[270, 262, 11, 266, 269, 14, 238],⟨areaIndex (3,5,7),true,(112537/500000)⟩⟩,
   .regular ⟨.polynomial 15,[281, 261, 191, 28, 279, 16, 235],⟨areaIndex (0,3,8),true,(4311/31250)⟩⟩, .regular ⟨.polynomial 16,[273, 31, 259, 30, 271, 16, 202],⟨areaIndex (1,4,7),true,(45547/250000)⟩⟩,
   .regular ⟨.polynomial 19,[284, 252, 265, 7, 27, 263, 247],⟨areaIndex (4,5,8),true,(184019/1000000)⟩⟩, .regular ⟨.polynomial 23,[282, 8, 0],⟨areaIndex (0,4,5),true,(83573/200000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 28, 254],⟨areaIndex (0,5,7),true,(366787/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 275, 12],⟨areaIndex (1,2,3),true,(225327/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(225327/500000)⟩, ⟨areaIndex (0,5,7),true,(366787/1000000)⟩, ⟨areaIndex (0,4,5),true,(83573/200000)⟩,
   ⟨areaIndex (4,5,8),true,(184019/1000000)⟩, ⟨areaIndex (1,4,7),true,(45547/250000)⟩, ⟨areaIndex (0,3,8),true,(4311/31250)⟩,
   ⟨areaIndex (3,5,7),true,(112537/500000)⟩, ⟨areaIndex (0,3,7),true,(14661/125000)⟩, ⟨areaIndex (4,5,7),true,(259357/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(28593/200000)⟩, ⟨areaIndex (1,5,8),true,(77687/500000)⟩, ⟨areaIndex (0,5,8),true,(70423/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[14, 4, 269],⟨areaIndex (1,2,4),true,(513297/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 34, 257],⟨areaIndex (1,5,7),true,(10393/25000)⟩⟩,
   .regular ⟨.polynomial 49,[243, 269, 5],⟨areaIndex (2,4,8),false,(302279/500000)⟩⟩, .regular ⟨.polynomial 25,[272, 12, 32],⟨areaIndex (2,4,8),true,(189701/500000)⟩⟩,
   .regular ⟨.polynomial 26,[271, 13, 260],⟨areaIndex (2,5,7),true,(65793/200000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(225327/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (0,2,5),true,(83573/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[255, 10, 18, 292, 34, 11, 5],⟨areaIndex (1,7,8),true,(168241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[256, 11, 19, 293, 15, 272, 14],⟨areaIndex (3,7,8),true,(11459/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[255, 22, 285, 23, 301, 297, 296],⟨areaIndex (0,4,7),true,(106053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[256, 23, 286, 24, 203, 25, 15],⟨areaIndex (0,7,8),true,(26689/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[257, 24, 287, 25, 23, 7, 208],⟨areaIndex (4,7,8),true,(143637/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(143637/1000000)⟩, ⟨areaIndex (0,7,8),true,(26689/200000)⟩, ⟨areaIndex (0,4,7),true,(106053/500000)⟩,
   ⟨areaIndex (3,7,8),true,(11459/100000)⟩, ⟨areaIndex (1,7,8),true,(168241/1000000)⟩, ⟨areaIndex (0,2,5),true,(83573/200000)⟩,
   ⟨areaIndex (1,2,5),true,(225327/500000)⟩, ⟨areaIndex (2,5,7),true,(65793/200000)⟩, ⟨areaIndex (2,4,8),true,(189701/500000)⟩,
   ⟨areaIndex (2,4,8),false,(302279/500000)⟩, ⟨areaIndex (1,5,7),true,(10393/25000)⟩, ⟨areaIndex (1,2,4),true,(513297/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[257, 281, 16, 26, 6, 253],⟨areaIndex (2,5,7),false,(102977/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[254, 21, 8, 282, 307, 305, 304],⟨areaIndex (0,1,7),true,(122159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[255, 22, 9, 283, 13, 8],⟨areaIndex (1,2,7),true,(5977/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 3, 24, 284, 286, 277, 31],⟨areaIndex (3,7,9),true,(65351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 272, 25, 283, 9, 17],⟨areaIndex (0,5,8),true,(70863/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 273, 26, 284, 11, 15],⟨areaIndex (1,5,8),true,(78243/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 274],⟨areaIndex (2,3,5),true,(17861/25000)⟩⟩, .regular ⟨.polynomial 33,[7, 275],⟨areaIndex (2,4,5),true,(743487/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 9, 276],⟨areaIndex (0,5,7),true,(368171/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 25, 290],⟨areaIndex (1,2,4),true,(128567/250000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 14, 278],⟨areaIndex (1,5,7),true,(417727/1000000)⟩⟩, .regular ⟨.polynomial 37,[292, 32, 11],⟨areaIndex (2,4,8),true,(189801/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(189801/500000)⟩, ⟨areaIndex (1,5,7),true,(417727/1000000)⟩, ⟨areaIndex (1,2,4),true,(128567/250000)⟩,
   ⟨areaIndex (0,5,7),true,(368171/1000000)⟩, ⟨areaIndex (2,4,5),true,(743487/1000000)⟩, ⟨areaIndex (2,3,5),true,(17861/25000)⟩,
   ⟨areaIndex (1,5,8),true,(78243/500000)⟩, ⟨areaIndex (0,5,8),true,(70863/500000)⟩, ⟨areaIndex (3,7,9),true,(65351/500000)⟩,
   ⟨areaIndex (1,2,7),true,(5977/25000)⟩, ⟨areaIndex (0,1,7),true,(122159/1000000)⟩, ⟨areaIndex (2,5,7),false,(102977/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[15, 8, 278],⟨areaIndex (3,8,9),true,(84573/250000)⟩⟩, .regular ⟨.polynomial 39,[313, 292, 18, 1, 266],⟨areaIndex (0,2,8),true,(6217/25000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 21, 20, 295, 267],⟨areaIndex (1,2,7),true,(119721/500000)⟩⟩, .regular ⟨.polynomial 5,[300, 22, 8, 296, 268],⟨areaIndex (2,3,7),true,(59779/500000)⟩⟩,
   .regular ⟨.polynomial 50,[320, 4, 313, 6, 280],⟨areaIndex (1,4,8),true,(15993/125000)⟩⟩, .regular ⟨.polynomial 40,[22, 285, 8, 296, 16],⟨areaIndex (0,5,8),true,(17747/125000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 286, 7, 297, 17],⟨areaIndex (1,5,8),true,(156849/1000000)⟩⟩, .regular ⟨.polynomial 10,[26, 316, 287, 319, 298, 21, 279],⟨areaIndex (2,7,8),true,(71483/500000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 308, 27, 310, 301, 309, 278],⟨areaIndex (4,5,7),true,(51877/200000)⟩⟩, .regular ⟨.polynomial 14,[310, 302, 10, 306, 309, 13, 278],⟨areaIndex (3,5,7),true,(225519/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[321, 301, 231, 27, 319, 15, 275],⟨areaIndex (0,3,8),true,(432/3125)⟩⟩, .regular ⟨.polynomial 16,[313, 30, 299, 29, 311, 15, 242],⟨areaIndex (1,4,7),true,(22817/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(22817/125000)⟩, ⟨areaIndex (0,3,8),true,(432/3125)⟩, ⟨areaIndex (3,5,7),true,(225519/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(51877/200000)⟩, ⟨areaIndex (2,7,8),true,(71483/500000)⟩, ⟨areaIndex (1,5,8),true,(156849/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(17747/125000)⟩, ⟨areaIndex (1,4,8),true,(15993/125000)⟩, ⟨areaIndex (2,3,7),true,(59779/500000)⟩,
   ⟨areaIndex (1,2,7),true,(119721/500000)⟩, ⟨areaIndex (0,2,8),true,(6217/25000)⟩, ⟨areaIndex (3,8,9),true,(84573/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[324, 292, 305, 6, 26, 303, 287],⟨areaIndex (4,5,8),true,(184227/1000000)⟩⟩, .regular ⟨.polynomial 23,[322, 7, 0],⟨areaIndex (0,4,5),true,(419203/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 27, 294],⟨areaIndex (0,5,7),true,(368421/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 315, 11],⟨areaIndex (1,2,3),true,(113/250)⟩⟩,
   .regular ⟨.polynomial 47,[13, 4, 309],⟨areaIndex (1,2,4),true,(257489/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 33, 297],⟨areaIndex (1,5,7),true,(41809/100000)⟩⟩,
   .regular ⟨.polynomial 49,[283, 309, 5],⟨areaIndex (2,4,8),false,(12087/20000)⟩⟩, .regular ⟨.polynomial 25,[312, 11, 31],⟨areaIndex (2,4,8),true,(379603/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[311, 12, 300],⟨areaIndex (2,5,7),true,(164483/500000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(113/250)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (0,2,5),true,(419203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[295, 10, 17, 332, 33, 11, 5],⟨areaIndex (1,7,8),true,(42169/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(42169/250000)⟩, ⟨areaIndex (0,2,5),true,(419203/1000000)⟩, ⟨areaIndex (1,2,5),true,(113/250)⟩,
   ⟨areaIndex (2,5,7),true,(164483/500000)⟩, ⟨areaIndex (2,4,8),true,(379603/1000000)⟩, ⟨areaIndex (2,4,8),false,(12087/20000)⟩,
   ⟨areaIndex (1,5,7),true,(41809/100000)⟩, ⟨areaIndex (1,2,4),true,(257489/500000)⟩, ⟨areaIndex (1,2,3),true,(113/250)⟩,
   ⟨areaIndex (0,5,7),true,(368421/1000000)⟩, ⟨areaIndex (0,4,5),true,(419203/1000000)⟩, ⟨areaIndex (4,5,8),true,(184227/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[296, 11, 18, 333, 55, 312, 14],⟨areaIndex (3,7,8),true,(2293/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[295, 21, 325, 22, 341, 337, 336],⟨areaIndex (0,4,7),true,(212107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[296, 22, 326, 23, 243, 24, 15],⟨areaIndex (0,7,8),true,(26753/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[297, 23, 327, 24, 22, 7, 248],⟨areaIndex (4,7,8),true,(143719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[297, 321, 16, 25, 6, 293],⟨areaIndex (2,5,7),false,(64291/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[294, 20, 8, 322, 12, 7],⟨areaIndex (1,2,7),true,(4797/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[11, 2, 22, 323, 325, 316, 29],⟨areaIndex (3,7,9),true,(65373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 311, 23, 322, 8, 16],⟨areaIndex (0,5,8),true,(8901/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 312, 24, 323, 10, 14],⟨areaIndex (1,5,8),true,(9833/62500)⟩⟩, .regular ⟨.polynomial 32,[8, 313],⟨areaIndex (2,3,5),true,(1429/2000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 314],⟨areaIndex (2,4,5),true,(743569/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 8, 315],⟨areaIndex (0,5,7),true,(369181/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(369181/1000000)⟩, ⟨areaIndex (2,4,5),true,(743569/1000000)⟩, ⟨areaIndex (2,3,5),true,(1429/2000)⟩,
   ⟨areaIndex (1,5,8),true,(9833/62500)⟩, ⟨areaIndex (0,5,8),true,(8901/62500)⟩, ⟨areaIndex (3,7,9),true,(65373/500000)⟩,
   ⟨areaIndex (1,2,7),true,(4797/20000)⟩, ⟨areaIndex (2,5,7),false,(64291/125000)⟩, ⟨areaIndex (4,7,8),true,(143719/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(26753/200000)⟩, ⟨areaIndex (0,4,7),true,(212107/1000000)⟩, ⟨areaIndex (3,7,8),true,(2293/20000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[6, 24, 329],⟨areaIndex (1,2,4),true,(257693/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 13, 317],⟨areaIndex (1,5,7),true,(104751/250000)⟩⟩,
   .regular ⟨.polynomial 37,[331, 30, 10],⟨areaIndex (2,4,8),true,(75937/200000)⟩⟩, .regular ⟨.polynomial 38,[14, 8, 317],⟨areaIndex (3,8,9),true,(84599/250000)⟩⟩,
   .regular ⟨.polynomial 39,[352, 331, 17, 1, 305],⟨areaIndex (0,2,8),true,(15581/62500)⟩⟩, .regular ⟨.polynomial 4,[4, 20, 19, 334, 306],⟨areaIndex (1,2,7),true,(120001/500000)⟩⟩,
   .regular ⟨.polynomial 5,[339, 21, 8, 335, 307],⟨areaIndex (2,3,7),true,(29891/250000)⟩⟩, .regular ⟨.polynomial 50,[359, 4, 352, 6, 319],⟨areaIndex (1,4,8),true,(64039/500000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 324, 8, 335, 15],⟨areaIndex (0,5,8),true,(71277/500000)⟩⟩, .regular ⟨.polynomial 51,[23, 325, 7, 336, 16],⟨areaIndex (1,5,8),true,(157493/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 346, 25, 348, 339, 347, 316],⟨areaIndex (4,5,7),true,(64849/250000)⟩⟩, .regular ⟨.polynomial 14,[348, 340, 9, 344, 347, 12, 316],⟨areaIndex (3,5,7),true,(56431/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(56431/250000)⟩, ⟨areaIndex (4,5,7),true,(64849/250000)⟩, ⟨areaIndex (1,5,8),true,(157493/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(71277/500000)⟩, ⟨areaIndex (1,4,8),true,(64039/500000)⟩, ⟨areaIndex (2,3,7),true,(29891/250000)⟩,
   ⟨areaIndex (1,2,7),true,(120001/500000)⟩, ⟨areaIndex (0,2,8),true,(15581/62500)⟩, ⟨areaIndex (3,8,9),true,(84599/250000)⟩,
   ⟨areaIndex (2,4,8),true,(75937/200000)⟩, ⟨areaIndex (1,5,7),true,(104751/250000)⟩, ⟨areaIndex (1,2,4),true,(257693/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 15,[359, 339, 269, 25, 357, 14, 313],⟨areaIndex (0,3,8),true,(69201/500000)⟩⟩, .regular ⟨.polynomial 16,[351, 28, 337, 27, 349, 14, 280],⟨areaIndex (1,4,7),true,(182683/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[362, 330, 343, 5, 24, 341, 325],⟨areaIndex (4,5,8),true,(184333/1000000)⟩⟩, .regular ⟨.polynomial 23,[360, 6, 0],⟨areaIndex (0,4,5),true,(419887/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 25, 332],⟨areaIndex (0,5,7),true,(369319/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 353, 10],⟨areaIndex (1,2,3),true,(226283/500000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 4, 347],⟨areaIndex (1,2,4),true,(103137/200000)⟩⟩, .regular ⟨.polynomial 48,[9, 31, 335],⟨areaIndex (1,5,7),true,(419169/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[321, 347, 5],⟨areaIndex (2,4,8),false,(151061/250000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(226283/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (0,2,5),true,(419887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[331, 8, 14, 368, 69, 9, 3],⟨areaIndex (1,7,8),true,(84439/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(84439/500000)⟩, ⟨areaIndex (0,2,5),true,(419887/1000000)⟩, ⟨areaIndex (1,2,5),true,(226283/500000)⟩,
   ⟨areaIndex (2,4,8),false,(151061/250000)⟩, ⟨areaIndex (1,5,7),true,(419169/1000000)⟩, ⟨areaIndex (1,2,4),true,(103137/200000)⟩,
   ⟨areaIndex (1,2,3),true,(226283/500000)⟩, ⟨areaIndex (0,5,7),true,(369319/1000000)⟩, ⟨areaIndex (0,4,5),true,(419887/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(184333/1000000)⟩, ⟨areaIndex (1,4,7),true,(182683/1000000)⟩, ⟨areaIndex (0,3,8),true,(69201/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[332, 9, 15, 369, 91, 348, 12],⟨areaIndex (3,7,8),true,(57339/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[331, 18, 361, 19, 278, 20, 12],⟨areaIndex (0,7,8),true,(133933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[332, 19, 362, 20, 18, 23, 283],⟨areaIndex (4,7,8),true,(71877/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[332, 356, 13, 21, 5, 328],⟨areaIndex (2,5,7),false,(514093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[329, 17, 43, 357, 9, 6],⟨areaIndex (1,2,7),true,(240173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 2, 57, 358, 360, 351, 25],⟨areaIndex (3,7,9),true,(130769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 346, 58, 357, 7, 13],⟨areaIndex (0,5,8),true,(8923/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 347, 59, 358, 9, 11],⟨areaIndex (1,5,8),true,(157697/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 348],⟨areaIndex (2,3,5),true,(22329/31250)⟩⟩, .regular ⟨.polynomial 33,[6, 349],⟨areaIndex (2,4,5),true,(185901/250000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 8, 350],⟨areaIndex (0,5,7),true,(369701/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 21, 364],⟨areaIndex (1,2,4),true,(32241/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(32241/62500)⟩, ⟨areaIndex (0,5,7),true,(369701/1000000)⟩, ⟨areaIndex (2,4,5),true,(185901/250000)⟩,
   ⟨areaIndex (2,3,5),true,(22329/31250)⟩, ⟨areaIndex (1,5,8),true,(157697/1000000)⟩, ⟨areaIndex (0,5,8),true,(8923/62500)⟩,
   ⟨areaIndex (3,7,9),true,(130769/1000000)⟩, ⟨areaIndex (1,2,7),true,(240173/1000000)⟩, ⟨areaIndex (2,5,7),false,(514093/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(71877/500000)⟩, ⟨areaIndex (0,7,8),true,(133933/1000000)⟩, ⟨areaIndex (3,7,8),true,(57339/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[4, 12, 352],⟨areaIndex (1,5,7),true,(16783/40000)⟩⟩, .regular ⟨.polynomial 37,[366, 65, 10],⟨areaIndex (2,4,8),true,(9493/25000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 8, 352],⟨areaIndex (3,8,9),true,(338447/1000000)⟩⟩, .regular ⟨.polynomial 39,[387, 366, 16, 1, 340],⟨areaIndex (0,2,8),true,(249607/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 55, 18, 369, 341],⟨areaIndex (1,2,7),true,(240237/1000000)⟩⟩, .regular ⟨.polynomial 5,[374, 56, 8, 370, 342],⟨areaIndex (2,3,7),true,(119567/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[394, 4, 387, 6, 354],⟨areaIndex (1,4,8),true,(64067/500000)⟩⟩, .regular ⟨.polynomial 40,[20, 359, 8, 370, 15],⟨areaIndex (0,5,8),true,(142837/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 380, 59, 382, 373, 381, 350],⟨areaIndex (4,5,7),true,(259401/1000000)⟩⟩, .regular ⟨.polynomial 14,[382, 374, 8, 378, 381, 11, 350],⟨areaIndex (3,5,7),true,(45163/200000)⟩⟩,
   .regular ⟨.polynomial 15,[393, 373, 303, 23, 391, 13, 347],⟨areaIndex (0,3,8),true,(34621/250000)⟩⟩, .regular ⟨.polynomial 16,[385, 62, 371, 25, 383, 13, 314],⟨areaIndex (1,4,7),true,(22843/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(22843/125000)⟩, ⟨areaIndex (0,3,8),true,(34621/250000)⟩, ⟨areaIndex (3,5,7),true,(45163/200000)⟩,
   ⟨areaIndex (4,5,7),true,(259401/1000000)⟩, ⟨areaIndex (0,5,8),true,(142837/1000000)⟩, ⟨areaIndex (1,4,8),true,(64067/500000)⟩,
   ⟨areaIndex (2,3,7),true,(119567/1000000)⟩, ⟨areaIndex (1,2,7),true,(240237/1000000)⟩, ⟨areaIndex (0,2,8),true,(249607/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(338447/1000000)⟩, ⟨areaIndex (2,4,8),true,(9493/25000)⟩, ⟨areaIndex (1,5,7),true,(16783/40000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[396, 364, 377, 4, 58, 375, 359],⟨areaIndex (4,5,8),true,(2881/15625)⟩⟩, .regular ⟨.polynomial 23,[394, 5, 0],⟨areaIndex (0,4,5),true,(420221/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 24, 366],⟨areaIndex (0,5,7),true,(36977/100000)⟩⟩, .regular ⟨.polynomial 46,[10, 387, 9],⟨areaIndex (1,2,3),true,(113201/250000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 4, 381],⟨areaIndex (1,2,4),true,(515981/1000000)⟩⟩, .regular ⟨.polynomial 49,[354, 380, 4],⟨areaIndex (2,4,8),false,(604193/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(113201/250000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (0,2,5),true,(420221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[364, 7, 12, 401, 123, 380, 10],⟨areaIndex (3,7,8),true,(11469/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[363, 15, 393, 16, 310, 17, 10],⟨areaIndex (0,7,8),true,(2094/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[364, 16, 394, 17, 15, 20, 315],⟨areaIndex (4,7,8),true,(17971/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[364, 388, 11, 18, 4, 360],⟨areaIndex (2,5,7),false,(102799/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(102799/200000)⟩, ⟨areaIndex (4,7,8),true,(17971/125000)⟩, ⟨areaIndex (0,7,8),true,(2094/15625)⟩,
   ⟨areaIndex (3,7,8),true,(11469/100000)⟩, ⟨areaIndex (0,2,5),true,(420221/1000000)⟩, ⟨areaIndex (1,2,5),true,(113201/250000)⟩,
   ⟨areaIndex (2,4,8),false,(604193/1000000)⟩, ⟨areaIndex (1,2,4),true,(515981/1000000)⟩, ⟨areaIndex (1,2,3),true,(113201/250000)⟩,
   ⟨areaIndex (0,5,7),true,(36977/100000)⟩, ⟨areaIndex (0,4,5),true,(420221/1000000)⟩, ⟨areaIndex (4,5,8),true,(2881/15625)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[361, 15, 75, 389, 7, 5],⟨areaIndex (1,2,7),true,(240309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[7, 2, 89, 390, 392, 383, 22],⟨areaIndex (3,7,9),true,(6539/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 378, 90, 389, 6, 11],⟨areaIndex (0,5,8),true,(142937/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 379],⟨areaIndex (2,3,5),true,(35727/50000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 380],⟨areaIndex (2,4,5),true,(371809/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 7, 381],⟨areaIndex (0,5,7),true,(369953/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 402, 24],⟨areaIndex (1,2,3),true,(113219/250000)⟩⟩, .regular ⟨.polynomial 35,[6, 19, 396],⟨areaIndex (1,2,4),true,(516053/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[397, 96, 9],⟨areaIndex (2,4,8),true,(189867/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 84, 14, 398, 370],⟨areaIndex (1,2,7),true,(48067/200000)⟩⟩,
   .regular ⟨.polynomial 5,[403, 85, 6, 399, 371],⟨areaIndex (2,3,7),true,(119569/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 387, 5, 398, 11],⟨areaIndex (0,5,8),true,(14297/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(14297/100000)⟩, ⟨areaIndex (2,3,7),true,(119569/1000000)⟩, ⟨areaIndex (1,2,7),true,(48067/200000)⟩,
   ⟨areaIndex (2,4,8),true,(189867/500000)⟩, ⟨areaIndex (1,2,4),true,(516053/1000000)⟩, ⟨areaIndex (1,2,3),true,(113219/250000)⟩,
   ⟨areaIndex (0,5,7),true,(369953/1000000)⟩, ⟨areaIndex (2,4,5),true,(371809/500000)⟩, ⟨areaIndex (2,3,5),true,(35727/50000)⟩,
   ⟨areaIndex (0,5,8),true,(142937/1000000)⟩, ⟨areaIndex (3,7,9),true,(6539/50000)⟩, ⟨areaIndex (1,2,7),true,(240309/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 13,[7, 408, 87, 410, 401, 409, 378],⟨areaIndex (4,5,7),true,(259403/1000000)⟩⟩, .regular ⟨.polynomial 16,[411, 88, 397, 18, 409, 8, 340],⟨areaIndex (1,4,7),true,(18277/100000)⟩⟩,
   .regular ⟨.polynomial 19,[422, 390, 403, 2, 84, 401, 385],⟨areaIndex (4,5,8),true,(184409/1000000)⟩⟩, .regular ⟨.polynomial 53,[8, 390, 412, 401, 20, 13, 342],⟨areaIndex (1,7,9),true,(43467/250000)⟩⟩,
   .regular ⟨.polynomial 23,[421, 4, 1],⟨areaIndex (0,4,5),true,(420379/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 19, 393],⟨areaIndex (0,5,7),true,(184993/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 414, 7],⟨areaIndex (1,2,3),true,(56613/125000)⟩⟩, .regular ⟨.polynomial 47,[9, 5, 408],⟨areaIndex (1,2,4),true,(103221/200000)⟩⟩,
   .regular ⟨.polynomial 54,[416, 4, 18],⟨areaIndex (1,3,9),true,(24853/62500)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(56613/125000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (0,2,5),true,(420379/1000000)⟩⟩, .regular ⟨.polynomial 55,[18],⟨areaIndex (2,3,4),false,(128191/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(128191/500000)⟩, ⟨areaIndex (0,2,5),true,(420379/1000000)⟩, ⟨areaIndex (1,2,5),true,(56613/125000)⟩,
   ⟨areaIndex (1,3,9),true,(24853/62500)⟩, ⟨areaIndex (1,2,4),true,(103221/200000)⟩, ⟨areaIndex (1,2,3),true,(56613/125000)⟩,
   ⟨areaIndex (0,5,7),true,(184993/500000)⟩, ⟨areaIndex (0,4,5),true,(420379/1000000)⟩, ⟨areaIndex (1,7,9),true,(43467/250000)⟩,
   ⟨areaIndex (4,5,8),true,(184409/1000000)⟩, ⟨areaIndex (1,4,7),true,(18277/100000)⟩, ⟨areaIndex (4,5,7),true,(259403/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[389, 413, 10, 14, 2, 385],⟨areaIndex (2,5,7),false,(256977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[386, 12, 100, 414, 433, 2],⟨areaIndex (0,2,7),true,(17971/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 402, 114, 413, 3, 8],⟨areaIndex (0,5,8),true,(17877/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17877/125000)⟩, ⟨areaIndex (0,2,7),true,(17971/62500)⟩, ⟨areaIndex (2,5,7),false,(256977/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(420379/1000000)⟩, ⟨areaIndex (0,2,7),true,(17971/62500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(17877/125000)⟩, ⟨areaIndex (1,2,4),true,(103221/200000)⟩, ⟨areaIndex (1,3,9),true,(24853/62500)⟩,
   ⟨areaIndex (2,3,4),false,(128191/500000)⟩, ⟨areaIndex (2,4,8),true,(189867/500000)⟩, ⟨areaIndex (2,5,7),true,(164483/500000)⟩,
   ⟨areaIndex (4,5,8),true,(184409/1000000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpmStage0
