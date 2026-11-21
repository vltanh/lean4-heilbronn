module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,9),false,(230839248817/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (422535856427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (230839248817/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 4 2 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 4 5 7 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 7 0 3 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 7 0 4 5 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 0 7 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 1 3 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 5 7 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 7 0 2 4 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 7 0 4 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 4 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 2 4 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 8 9 0 2 4 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 8 9 2 4 5 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,5,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,5,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (4,7,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[(1,2,5),(1,2,9)]), ((-136161/62500),[(1,2,5)]), ((-136161/62500),[(1,5,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 5) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (1,3,5) true true
          [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((161/250) : ℝ)^2 ≤ sarea (W 3) (W 5) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (161/250)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,4,7) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,8,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,8,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 4 2 5 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 4 0 1 3 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,2,3,4)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,2,4,5)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,3,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 1 5 0 2 4 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 7 0 3 4 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,2,3,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (4,5,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 0 3 4 7 8 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 3 7 1 2 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 7 9 1 2 3 5

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,3,5,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,2,3) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (1,3,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨0,2,3,5,8⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 7 8 1 3 5 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,3,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,3,4,7)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,3,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hbox hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 55, 50],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 45, 17],⟨areaIndex (0,4,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 52, 17],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 19, 16],⟨areaIndex (4,5,7),false,(10298/15625)⟩⟩,
   .regular ⟨.polynomial 4,[4, 23, 16],⟨areaIndex (4,8,9),false,(10298/15625)⟩⟩, .regular ⟨.polynomial 5,[68, 37, 61, 47, 14],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 35, 63, 46, 11],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 7,[1, 36, 47, 39, 12],⟨areaIndex (2,5,9),true,(1492/15625)⟩⟩,
   .regular ⟨.polynomial 8,[59, 37, 57, 39, 17],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 9,[61, 24, 59, 27, 16],⟨areaIndex (4,5,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 23, 28, 24, 6],⟨areaIndex (5,8,9),true,(28109/250000)⟩⟩, .regular ⟨.polynomial 11,[64, 26, 61, 32, 8],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (5,8,9),true,(28109/250000)⟩, ⟨areaIndex (4,5,8),true,(25703/250000)⟩,
   ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (2,5,9),true,(1492/15625)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (4,8,9),false,(10298/15625)⟩, ⟨areaIndex (4,5,7),false,(10298/15625)⟩,
   ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(694137/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 36, 61, 45, 20],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 13,[31, 24, 4, 2, 8],⟨areaIndex (5,7,9),true,(115439/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 71, 42, 66, 6, 65, 21],⟨areaIndex (2,5,7),true,(131121/1000000)⟩⟩, .regular ⟨.polynomial 15,[29, 64, 26, 67, 1, 65, 13],⟨areaIndex (5,8,9),true,(30227/250000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 52, 40, 75, 65, 54, 24],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩, .regular ⟨.polynomial 17,[69, 53, 35, 76, 63, 0, 24],⟨areaIndex (1,5,7),true,(48233/500000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 5, 2, 75, 64, 48, 20],⟨areaIndex (0,8,9),true,(3361/25000)⟩⟩, .regular ⟨.polynomial 19,[64, 6, 30, 76, 0, 50, 18],⟨areaIndex (0,7,9),true,(123217/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 51, 2, 55, 58, 52, 25],⟨areaIndex (3,5,7),true,(18471/125000)⟩⟩, .regular ⟨.polynomial 21,[35, 8, 32, 53, 5, 52, 20],⟨areaIndex (5,7,9),true,(121407/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[79, 36, 52, 70, 72, 7, 18],⟨areaIndex (0,2,8),true,(155799/1000000)⟩⟩, .regular ⟨.polynomial 23,[73, 1, 38, 71, 72, 37, 19],⟨areaIndex (0,8,9),true,(154429/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(154429/1000000)⟩, ⟨areaIndex (0,2,8),true,(155799/1000000)⟩, ⟨areaIndex (5,7,9),true,(121407/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(18471/125000)⟩, ⟨areaIndex (0,7,9),true,(123217/1000000)⟩, ⟨areaIndex (0,8,9),true,(3361/25000)⟩,
   ⟨areaIndex (1,5,7),true,(48233/500000)⟩, ⟨areaIndex (1,4,7),true,(125947/1000000)⟩, ⟨areaIndex (5,8,9),true,(30227/250000)⟩,
   ⟨areaIndex (2,5,7),true,(131121/1000000)⟩, ⟨areaIndex (5,7,9),true,(115439/1000000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[76, 35, 70, 41, 73, 38, 24],⟨areaIndex (0,7,8),true,(96843/1000000)⟩⟩, .regular ⟨.polynomial 25,[57, 36, 17, 42, 12, 39, 25],⟨areaIndex (2,7,8),true,(97133/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[83, 37, 57, 2, 77, 53, 21],⟨areaIndex (0,2,7),true,(9943/62500)⟩⟩, .regular ⟨.polynomial 27,[59, 38, 47, 54, 58, 11, 22],⟨areaIndex (2,5,7),true,(77179/500000)⟩⟩,
   .regular ⟨.polynomial 28,[81, 78, 16],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 29,[79, 4, 46],⟨areaIndex (0,4,7),true,(282843/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[71, 13, 61],⟨areaIndex (1,2,4),true,(311947/1000000)⟩⟩, .regular ⟨.polynomial 31,[62, 5, 48],⟨areaIndex (2,4,8),true,(283133/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 54, 10],⟨areaIndex (3,5,9),true,(14487/40000)⟩⟩, .regular ⟨.polynomial 33,[23, 50, 47],⟨areaIndex (4,5,7),true,(72203/250000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 25, 12],⟨areaIndex (4,5,7),false,(621021/1000000)⟩⟩, .regular ⟨.polynomial 35,[52, 26, 46],⟨areaIndex (4,8,9),true,(72161/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(72161/250000)⟩, ⟨areaIndex (4,5,7),false,(621021/1000000)⟩, ⟨areaIndex (4,5,7),true,(72203/250000)⟩,
   ⟨areaIndex (3,5,9),true,(14487/40000)⟩, ⟨areaIndex (2,4,8),true,(283133/1000000)⟩, ⟨areaIndex (1,2,4),true,(311947/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(282843/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (2,5,7),true,(77179/500000)⟩,
   ⟨areaIndex (0,2,7),true,(9943/62500)⟩, ⟨areaIndex (2,7,8),true,(97133/1000000)⟩, ⟨areaIndex (0,7,8),true,(96843/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[79],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 37,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[70],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[48, 70, 9, 12, 88, 26],⟨areaIndex (4,7,9),true,(20619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[49, 8, 90, 17, 33, 47],⟨areaIndex (0,8,9),false,(123667/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[50, 9, 91, 18, 12, 76],⟨areaIndex (3,4,8),true,(105029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[49, 2, 22, 12, 105, 11, 82],⟨areaIndex (1,2,7),true,(30913/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[50, 7, 19, 93, 53, 4, 76],⟨areaIndex (2,3,8),false,(690379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[51, 8, 20, 94, 96, 62],⟨areaIndex (4,5,8),true,(103831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[51, 79, 83, 2, 103, 22, 98],⟨areaIndex (0,7,8),true,(20283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 25, 18, 80, 109, 108, 106],⟨areaIndex (0,1,7),true,(102897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[3, 70, 21, 81, 10, 86, 84],⟨areaIndex (1,5,7),true,(32699/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(32699/200000)⟩, ⟨areaIndex (0,1,7),true,(102897/1000000)⟩, ⟨areaIndex (0,7,8),true,(20283/200000)⟩,
   ⟨areaIndex (4,5,8),true,(103831/1000000)⟩, ⟨areaIndex (2,3,8),false,(690379/1000000)⟩, ⟨areaIndex (1,2,7),true,(30913/250000)⟩,
   ⟨areaIndex (3,4,8),true,(105029/1000000)⟩, ⟨areaIndex (0,8,9),false,(123667/250000)⟩, ⟨areaIndex (4,7,9),true,(20619/200000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[50, 14, 20, 79, 81, 72, 15],⟨areaIndex (3,7,9),true,(30349/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[51, 15, 21, 80, 36, 67],⟨areaIndex (4,7,9),true,(4149/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[51, 28, 1, 29, 93, 13, 90],⟨areaIndex (1,2,7),true,(148473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[16, 65, 68, 6, 112, 111, 4],⟨areaIndex (0,1,8),true,(19311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[17, 66, 69, 7, 109, 108, 25],⟨areaIndex (0,2,8),true,(194051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[18, 67, 70, 8, 102, 99, 33],⟨areaIndex (0,8,9),true,(188053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[19, 68, 71, 9, 86, 26],⟨areaIndex (2,5,8),true,(16217/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[20, 69, 72, 10, 73, 33],⟨areaIndex (5,8,9),true,(124227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[56, 0, 20, 11, 56],⟨areaIndex (4,8,9),false,(308507/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 68, 7, 74, 114, 4, 50],⟨areaIndex (0,2,7),true,(201481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 69, 8, 75, 90, 3, 50],⟨areaIndex (2,5,7),true,(5983/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[2, 70, 9, 76, 77, 3],⟨areaIndex (5,7,9),true,(125487/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(125487/1000000)⟩, ⟨areaIndex (2,5,7),true,(5983/31250)⟩, ⟨areaIndex (0,2,7),true,(201481/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(308507/500000)⟩, ⟨areaIndex (5,8,9),true,(124227/1000000)⟩, ⟨areaIndex (2,5,8),true,(16217/125000)⟩,
   ⟨areaIndex (0,8,9),true,(188053/1000000)⟩, ⟨areaIndex (0,2,8),true,(194051/1000000)⟩, ⟨areaIndex (0,1,8),true,(19311/200000)⟩,
   ⟨areaIndex (1,2,7),true,(148473/1000000)⟩, ⟨areaIndex (4,7,9),true,(4149/40000)⟩, ⟨areaIndex (3,7,9),true,(30349/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 39 ⟨areaIndex (1,2,5), areaIndex (1,2,9), areaIndex (1,5,9), (136161/62500)⟩ [23, 64] ⟨areaIndex (1,5,9),true,(1759/8000)⟩, .regular ⟨.polynomial 40,[15, 35],⟨areaIndex (0,2,4),true,(352699/500000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 73],⟨areaIndex (0,4,9),true,(140253/200000)⟩⟩, .regular ⟨.polynomial 42,[37, 77],⟨areaIndex (2,4,5),true,(696983/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[73, 6, 95],⟨areaIndex (0,4,7),false,(73387/125000)⟩⟩, .regular ⟨.polynomial 0,[74, 12, 115],⟨areaIndex (2,4,8),false,(297263/500000)⟩⟩,
   .regular ⟨.polynomial 44,[119, 116, 24],⟨areaIndex (0,3,4),true,(291029/1000000)⟩⟩, .regular ⟨.polynomial 45,[117, 21, 84],⟨areaIndex (0,4,7),true,(57483/200000)⟩⟩,
   .regular ⟨.polynomial 2,[75, 118, 14],⟨areaIndex (4,8,9),false,(149771/250000)⟩⟩, .regular ⟨.polynomial 46,[18, 107, 103],⟨areaIndex (1,2,3),true,(334473/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[72, 101, 11],⟨areaIndex (4,5,7),false,(597121/1000000)⟩⟩, .regular ⟨.polynomial 48,[94, 22, 82],⟨areaIndex (3,8,9),true,(76849/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(76849/250000)⟩, ⟨areaIndex (4,5,7),false,(597121/1000000)⟩, ⟨areaIndex (1,2,3),true,(334473/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(149771/250000)⟩, ⟨areaIndex (0,4,7),true,(57483/200000)⟩, ⟨areaIndex (0,3,4),true,(291029/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(297263/500000)⟩, ⟨areaIndex (0,4,7),false,(73387/125000)⟩, ⟨areaIndex (2,4,5),true,(696983/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(140253/200000)⟩, ⟨areaIndex (0,2,4),true,(352699/500000)⟩, ⟨areaIndex (1,5,9),true,(1759/8000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[89, 22, 83],⟨areaIndex (4,8,9),true,(11589/40000)⟩⟩, .regular ⟨.polynomial 6,[136, 60, 11, 113, 78],⟨areaIndex (0,2,9),true,(19143/200000)⟩⟩,
   .regular ⟨.polynomial 7,[37, 61, 114, 10, 79],⟨areaIndex (2,5,9),true,(23407/200000)⟩⟩, .regular ⟨.polynomial 8,[7, 62, 12, 106, 84],⟨areaIndex (4,7,9),true,(13043/125000)⟩⟩,
   .regular ⟨.polynomial 9,[128, 3, 126, 94, 83],⟨areaIndex (4,5,8),true,(20789/200000)⟩⟩, .regular ⟨.polynomial 50,[137, 13, 129, 40, 80],⟨areaIndex (0,2,5),true,(102959/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[138, 96, 130, 17, 81],⟨areaIndex (0,5,9),true,(96407/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 19, 97, 93, 8],⟨areaIndex (5,8,9),true,(129933/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[133, 7, 130, 8, 39],⟨areaIndex (3,4,8),true,(112261/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 105, 18, 114, 89],⟨areaIndex (2,4,9),true,(47081/500000)⟩⟩,
   .regular ⟨.polynomial 13,[100, 93, 6, 2, 13],⟨areaIndex (5,7,9),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 52,[24, 133, 97, 21, 57, 135, 18],⟨areaIndex (2,5,8),true,(78727/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(78727/500000)⟩, ⟨areaIndex (5,7,9),true,(26073/200000)⟩, ⟨areaIndex (2,4,9),true,(47081/500000)⟩,
   ⟨areaIndex (3,4,8),true,(112261/1000000)⟩, ⟨areaIndex (5,8,9),true,(129933/1000000)⟩, ⟨areaIndex (0,5,9),true,(96407/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(102959/1000000)⟩, ⟨areaIndex (4,5,8),true,(20789/200000)⟩, ⟨areaIndex (4,7,9),true,(13043/125000)⟩,
   ⟨areaIndex (2,5,9),true,(23407/200000)⟩, ⟨areaIndex (0,2,9),true,(19143/200000)⟩, ⟨areaIndex (4,8,9),true,(11589/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[98, 21, 95, 136, 1, 134, 19],⟨areaIndex (5,8,9),true,(146467/1000000)⟩⟩, .regular ⟨.polynomial 53,[147, 116, 123, 23, 38, 120, 90],⟨areaIndex (0,3,7),true,(947/8000)⟩⟩,
   .regular ⟨.polynomial 19,[40, 4, 97, 24, 32, 117, 20],⟨areaIndex (0,7,9),true,(77911/500000)⟩⟩, .regular ⟨.polynomial 20,[126, 118, 39, 122, 125, 23, 92],⟨areaIndex (3,5,7),true,(39589/250000)⟩⟩,
   .regular ⟨.polynomial 21,[102, 6, 99, 24, 3, 119, 22],⟨areaIndex (5,7,9),true,(146667/1000000)⟩⟩, .regular ⟨.polynomial 25,[25, 100, 14, 106, 7, 103, 89],⟨areaIndex (2,7,8),true,(19989/200000)⟩⟩,
   .regular ⟨.polynomial 54,[99, 23, 51],⟨areaIndex (0,2,3),false,(224137/250000)⟩⟩, .regular ⟨.polynomial 28,[144, 141, 10],⟨areaIndex (0,3,4),true,(298261/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[97, 55, 28],⟨areaIndex (1,4,5),true,(200101/1000000)⟩⟩, .regular ⟨.polynomial 31,[124, 3, 110],⟨areaIndex (2,4,8),true,(57189/200000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 45, 5],⟨areaIndex (3,5,9),true,(426419/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 112, 109],⟨areaIndex (4,5,7),true,(57989/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(57989/200000)⟩, ⟨areaIndex (3,5,9),true,(426419/1000000)⟩, ⟨areaIndex (2,4,8),true,(57189/200000)⟩,
   ⟨areaIndex (1,4,5),true,(200101/1000000)⟩, ⟨areaIndex (0,3,4),true,(298261/1000000)⟩, ⟨areaIndex (0,2,3),false,(224137/250000)⟩,
   ⟨areaIndex (2,7,8),true,(19989/200000)⟩, ⟨areaIndex (5,7,9),true,(146667/1000000)⟩, ⟨areaIndex (3,5,7),true,(39589/250000)⟩,
   ⟨areaIndex (0,7,9),true,(77911/500000)⟩, ⟨areaIndex (0,3,7),true,(947/8000)⟩, ⟨areaIndex (5,8,9),true,(146467/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[96, 20, 7],⟨areaIndex (4,5,7),false,(594061/1000000)⟩⟩, .regular ⟨.polynomial 35,[114, 21, 108],⟨areaIndex (4,8,9),true,(36293/125000)⟩⟩,
   .regular ⟨.polynomial 36,[28],⟨areaIndex (1,2,5),true,(334473/1000000)⟩⟩, .regular ⟨.polynomial 38,[35],⟨areaIndex (2,3,4),false,(303017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[109, 131, 32, 42, 37, 18],⟨areaIndex (4,7,9),true,(104677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[110, 7, 151, 48, 27, 108],⟨areaIndex (0,8,9),false,(245857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[109, 4, 48, 152, 11, 2, 135],⟨areaIndex (2,3,8),false,(166293/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[110, 5, 49, 153, 155, 121],⟨areaIndex (4,5,8),true,(104011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[110, 138, 142, 53, 52, 51, 157],⟨areaIndex (0,7,8),true,(107017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[67, 17, 46, 139, 168, 167, 165],⟨areaIndex (0,1,7),true,(26319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[3, 129, 16, 140, 7, 145, 143],⟨areaIndex (1,5,7),true,(21911/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[109, 11, 48, 138, 140, 131, 12],⟨areaIndex (3,7,9),true,(128173/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(128173/1000000)⟩, ⟨areaIndex (1,5,7),true,(21911/125000)⟩, ⟨areaIndex (0,1,7),true,(26319/250000)⟩,
   ⟨areaIndex (0,7,8),true,(107017/1000000)⟩, ⟨areaIndex (4,5,8),true,(104011/1000000)⟩, ⟨areaIndex (2,3,8),false,(166293/250000)⟩,
   ⟨areaIndex (0,8,9),false,(245857/500000)⟩, ⟨areaIndex (4,7,9),true,(104677/1000000)⟩, ⟨areaIndex (2,3,4),false,(303017/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(334473/1000000)⟩, ⟨areaIndex (4,8,9),true,(36293/125000)⟩, ⟨areaIndex (4,5,7),false,(594061/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[109, 19, 0, 20, 38, 9, 148],⟨areaIndex (1,2,7),true,(4363/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[12, 123, 126, 5, 170, 169, 3],⟨areaIndex (0,1,8),true,(6071/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 124, 127, 6, 48, 32, 52],⟨areaIndex (0,2,8),true,(5363/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[14, 125, 128, 7, 48, 32, 24],⟨areaIndex (0,8,9),true,(201499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[112, 27, 14, 8, 112],⟨areaIndex (4,8,9),false,(297297/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[0, 124, 12, 130, 51, 2, 39],⟨areaIndex (0,2,7),true,(21199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[1, 125, 13, 131, 50, 30, 39],⟨areaIndex (2,5,7),true,(214859/1000000)⟩⟩, .support 39 ⟨areaIndex (1,2,5), areaIndex (1,2,9), areaIndex (1,5,9), (136161/62500)⟩ [16, 119] ⟨areaIndex (1,5,9),true,(32949/125000)⟩,
   .regular ⟨.polynomial 40,[11, 26],⟨areaIndex (0,2,4),true,(178453/250000)⟩⟩, .regular ⟨.polynomial 41,[12, 128],⟨areaIndex (0,4,9),true,(706867/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[28, 132],⟨areaIndex (2,4,5),true,(139959/200000)⟩⟩, .regular ⟨.polynomial 43,[128, 5, 150],⟨areaIndex (0,4,7),false,(576587/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(576587/1000000)⟩, ⟨areaIndex (2,4,5),true,(139959/200000)⟩, ⟨areaIndex (0,4,9),true,(706867/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(178453/250000)⟩, ⟨areaIndex (1,5,9),true,(32949/125000)⟩, ⟨areaIndex (2,5,7),true,(214859/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(21199/100000)⟩, ⟨areaIndex (4,8,9),false,(297297/500000)⟩, ⟨areaIndex (0,8,9),true,(201499/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(5363/25000)⟩, ⟨areaIndex (0,1,8),true,(6071/62500)⟩, ⟨areaIndex (1,2,7),true,(4363/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 0,[129, 9, 170],⟨areaIndex (2,4,8),false,(574057/1000000)⟩⟩, .regular ⟨.polynomial 56,[35, 34, 13],⟨areaIndex (0,3,9),true,(40237/100000)⟩⟩,
   .regular ⟨.polynomial 45,[172, 17, 139],⟨areaIndex (0,4,7),true,(293017/1000000)⟩⟩, .regular ⟨.polynomial 2,[130, 173, 11],⟨areaIndex (4,8,9),false,(292819/500000)⟩⟩,
   .regular ⟨.polynomial 47,[126, 155, 9],⟨areaIndex (4,5,7),false,(286859/500000)⟩⟩, .regular ⟨.polynomial 48,[148, 17, 136],⟨areaIndex (3,8,9),true,(314173/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[143, 25, 137],⟨areaIndex (4,8,9),true,(290677/1000000)⟩⟩, .regular ⟨.polynomial 6,[190, 45, 10, 167, 132],⟨areaIndex (0,2,9),true,(48423/500000)⟩⟩,
   .regular ⟨.polynomial 7,[29, 46, 168, 9, 133],⟨areaIndex (2,5,9),true,(124471/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 47, 11, 160, 138],⟨areaIndex (4,7,9),true,(52933/500000)⟩⟩,
   .regular ⟨.polynomial 9,[182, 3, 180, 148, 137],⟨areaIndex (4,5,8),true,(52023/500000)⟩⟩, .regular ⟨.polynomial 50,[191, 12, 183, 32, 134],⟨areaIndex (0,2,5),true,(109107/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(109107/1000000)⟩, ⟨areaIndex (4,5,8),true,(52023/500000)⟩, ⟨areaIndex (4,7,9),true,(52933/500000)⟩,
   ⟨areaIndex (2,5,9),true,(124471/1000000)⟩, ⟨areaIndex (0,2,9),true,(48423/500000)⟩, ⟨areaIndex (4,8,9),true,(290677/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(314173/1000000)⟩, ⟨areaIndex (4,5,7),false,(286859/500000)⟩, ⟨areaIndex (4,8,9),false,(292819/500000)⟩,
   ⟨areaIndex (0,4,7),true,(293017/1000000)⟩, ⟨areaIndex (0,3,9),true,(40237/100000)⟩, ⟨areaIndex (2,4,8),false,(574057/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 51,[192, 150, 184, 16, 135],⟨areaIndex (0,5,9),true,(101019/1000000)⟩⟩, .regular ⟨.polynomial 11,[186, 6, 183, 7, 31],⟨areaIndex (3,4,8),true,(114397/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 158, 16, 167, 142],⟨areaIndex (2,4,9),true,(47479/500000)⟩⟩, .regular ⟨.polynomial 52,[20, 185, 149, 18, 45, 187, 15],⟨areaIndex (2,5,8),true,(165909/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[150, 18, 147, 188, 47, 186, 16],⟨areaIndex (5,8,9),true,(15267/100000)⟩⟩, .regular ⟨.polynomial 57,[2, 197, 19, 38, 9, 44, 146],⟨areaIndex (1,5,9),true,(300187/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[200, 169, 176, 21, 32, 173, 143],⟨areaIndex (0,3,7),true,(59873/500000)⟩⟩, .regular ⟨.polynomial 19,[34, 4, 150, 22, 27, 170, 18],⟨areaIndex (0,7,9),true,(165987/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[179, 171, 33, 175, 178, 21, 145],⟨areaIndex (3,5,7),true,(160493/1000000)⟩⟩, .regular ⟨.polynomial 21,[155, 6, 152, 22, 4, 172, 20],⟨areaIndex (5,7,9),true,(153487/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[50, 170, 166, 28, 20, 173, 149],⟨areaIndex (2,3,7),true,(6027/62500)⟩⟩, .regular ⟨.polynomial 25,[24, 154, 14, 160, 8, 157, 143],⟨areaIndex (2,7,8),true,(2529/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(2529/25000)⟩, ⟨areaIndex (2,3,7),true,(6027/62500)⟩, ⟨areaIndex (5,7,9),true,(153487/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(160493/1000000)⟩, ⟨areaIndex (0,7,9),true,(165987/1000000)⟩, ⟨areaIndex (0,3,7),true,(59873/500000)⟩,
   ⟨areaIndex (1,5,9),true,(300187/1000000)⟩, ⟨areaIndex (5,8,9),true,(15267/100000)⟩, ⟨areaIndex (2,5,8),true,(165909/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(47479/500000)⟩, ⟨areaIndex (3,4,8),true,(114397/1000000)⟩, ⟨areaIndex (0,5,9),true,(101019/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[197, 194, 10],⟨areaIndex (0,3,4),true,(300397/1000000)⟩⟩, .regular ⟨.polynomial 59,[36, 183, 2],⟨areaIndex (1,2,3),true,(22747/62500)⟩⟩,
   .regular ⟨.polynomial 55,[151, 47, 27],⟨areaIndex (1,4,5),true,(129193/500000)⟩⟩, .regular ⟨.polynomial 31,[178, 3, 164],⟨areaIndex (2,4,8),true,(7179/25000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 40, 6],⟨areaIndex (3,5,9),true,(442153/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 166, 163],⟨areaIndex (4,5,7),true,(145023/500000)⟩⟩,
   .regular ⟨.polynomial 35,[167, 20, 161],⟨areaIndex (4,8,9),true,(145933/500000)⟩⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(22747/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[161, 183, 29, 38, 34, 17],⟨areaIndex (4,7,9),true,(106131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[162, 5, 203, 42, 25, 160],⟨areaIndex (0,8,9),false,(245191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[161, 3, 42, 204, 206, 172],⟨areaIndex (4,5,8),true,(104171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[161, 12, 193, 46, 45, 44, 208],⟨areaIndex (0,7,8),true,(109859/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(109859/1000000)⟩, ⟨areaIndex (4,5,8),true,(104171/1000000)⟩, ⟨areaIndex (0,8,9),false,(245191/500000)⟩,
   ⟨areaIndex (4,7,9),true,(106131/1000000)⟩, ⟨areaIndex (1,2,5),true,(22747/62500)⟩, ⟨areaIndex (4,8,9),true,(145933/500000)⟩,
   ⟨areaIndex (4,5,7),true,(145023/500000)⟩, ⟨areaIndex (3,5,9),true,(442153/1000000)⟩, ⟨areaIndex (2,4,8),true,(7179/25000)⟩,
   ⟨areaIndex (1,4,5),true,(129193/500000)⟩, ⟨areaIndex (1,2,3),true,(22747/62500)⟩, ⟨areaIndex (0,3,4),true,(300397/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[118, 15, 41, 13, 219, 218, 216],⟨areaIndex (0,1,7),true,(106777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[159, 7, 42, 188, 166, 209],⟨areaIndex (0,4,7),false,(140977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[160, 8, 43, 189, 191, 182, 9],⟨areaIndex (3,7,9),true,(129833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[160, 17, 0, 18, 13, 7, 199],⟨areaIndex (1,2,7),true,(93647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[35, 174, 177, 5, 221, 220, 3],⟨areaIndex (0,1,8),true,(97559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[36, 175, 178, 6, 44, 29, 47],⟨areaIndex (0,2,8),true,(22581/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[37, 176, 179, 7, 44, 29, 22],⟨areaIndex (0,8,9),true,(211023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[39, 174, 10, 180, 46, 1, 35],⟨areaIndex (0,2,7),true,(13637/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[40, 175, 11, 181, 45, 28, 35],⟨areaIndex (2,5,7),true,(111671/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 21],⟨areaIndex (0,2,4),true,(717869/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 177],⟨areaIndex (0,4,9),true,(709709/1000000)⟩⟩, .regular ⟨.polynomial 42,[23, 181],⟨areaIndex (2,4,5),true,(70101/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(70101/100000)⟩, ⟨areaIndex (0,4,9),true,(709709/1000000)⟩, ⟨areaIndex (0,2,4),true,(717869/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(111671/500000)⟩, ⟨areaIndex (0,2,7),true,(13637/62500)⟩, ⟨areaIndex (0,8,9),true,(211023/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(22581/100000)⟩, ⟨areaIndex (0,1,8),true,(97559/1000000)⟩, ⟨areaIndex (1,2,7),true,(93647/500000)⟩,
   ⟨areaIndex (3,7,9),true,(129833/1000000)⟩, ⟨areaIndex (0,4,7),false,(140977/250000)⟩, ⟨areaIndex (0,1,7),true,(106777/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[177, 6, 218],⟨areaIndex (2,4,8),false,(562767/1000000)⟩⟩, .regular ⟨.polynomial 56,[30, 29, 10],⟨areaIndex (0,3,9),true,(207783/500000)⟩⟩,
   .regular ⟨.polynomial 45,[220, 14, 187],⟨areaIndex (0,4,7),true,(295859/1000000)⟩⟩, .regular ⟨.polynomial 2,[178, 221, 8],⟨areaIndex (4,8,9),false,(288057/500000)⟩⟩,
   .regular ⟨.polynomial 47,[174, 203, 7],⟨areaIndex (4,5,7),false,(113047/200000)⟩⟩, .regular ⟨.polynomial 48,[196, 14, 184],⟨areaIndex (3,8,9),true,(315833/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 191, 188],⟨areaIndex (4,5,7),true,(290171/1000000)⟩⟩, .regular ⟨.polynomial 49,[192, 22, 186],⟨areaIndex (4,8,9),true,(292131/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[239, 41, 10, 216, 181],⟨areaIndex (0,2,9),true,(24357/250000)⟩⟩, .regular ⟨.polynomial 7,[25, 42, 217, 9, 182],⟨areaIndex (2,5,9),true,(16071/125000)⟩⟩,
   .regular ⟨.polynomial 61,[230, 30, 228, 10, 187],⟨areaIndex (4,5,8),true,(26061/250000)⟩⟩, .regular ⟨.polynomial 50,[239, 11, 231, 27, 182],⟨areaIndex (0,2,5),true,(22469/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(22469/200000)⟩, ⟨areaIndex (4,5,8),true,(26061/250000)⟩, ⟨areaIndex (2,5,9),true,(16071/125000)⟩,
   ⟨areaIndex (0,2,9),true,(24357/250000)⟩, ⟨areaIndex (4,8,9),true,(292131/1000000)⟩, ⟨areaIndex (4,5,7),true,(290171/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(315833/1000000)⟩, ⟨areaIndex (4,5,7),false,(113047/200000)⟩, ⟨areaIndex (4,8,9),false,(288057/500000)⟩,
   ⟨areaIndex (0,4,7),true,(295859/1000000)⟩, ⟨areaIndex (0,3,9),true,(207783/500000)⟩, ⟨areaIndex (2,4,8),false,(562767/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 51,[240, 198, 232, 42, 183],⟨areaIndex (0,5,9),true,(104879/1000000)⟩⟩, .regular ⟨.polynomial 62,[29, 6, 34, 16, 183],⟨areaIndex (1,5,7),true,(37051/200000)⟩⟩,
   .regular ⟨.polynomial 11,[235, 6, 232, 8, 28],⟨areaIndex (3,4,8),true,(115299/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 207, 16, 216, 191],⟨areaIndex (2,4,9),true,(47681/500000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 234, 198, 18, 40, 236, 26],⟨areaIndex (2,5,8),true,(42977/250000)⟩⟩, .regular ⟨.polynomial 15,[199, 18, 196, 237, 43, 235, 27],⟨areaIndex (5,8,9),true,(2464/15625)⟩⟩,
   .regular ⟨.polynomial 57,[2, 246, 19, 34, 9, 39, 195],⟨areaIndex (1,5,9),true,(331613/1000000)⟩⟩, .regular ⟨.polynomial 53,[249, 218, 225, 21, 30, 222, 192],⟨areaIndex (0,3,7),true,(60231/500000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 4, 199, 22, 25, 219, 19],⟨areaIndex (0,7,9),true,(172119/1000000)⟩⟩, .regular ⟨.polynomial 20,[228, 220, 7, 224, 227, 21, 194],⟨areaIndex (3,5,7),true,(2027/12500)⟩⟩,
   .regular ⟨.polynomial 21,[204, 6, 201, 22, 4, 221, 21],⟨areaIndex (5,7,9),true,(4927/31250)⟩⟩, .regular ⟨.polynomial 58,[46, 219, 215, 27, 21, 222, 198],⟨areaIndex (2,3,7),true,(98707/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(98707/1000000)⟩, ⟨areaIndex (5,7,9),true,(4927/31250)⟩, ⟨areaIndex (3,5,7),true,(2027/12500)⟩,
   ⟨areaIndex (0,7,9),true,(172119/1000000)⟩, ⟨areaIndex (0,3,7),true,(60231/500000)⟩, ⟨areaIndex (1,5,9),true,(331613/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(2464/15625)⟩, ⟨areaIndex (2,5,8),true,(42977/250000)⟩, ⟨areaIndex (2,4,9),true,(47681/500000)⟩,
   ⟨areaIndex (3,4,8),true,(115299/1000000)⟩, ⟨areaIndex (1,5,7),true,(37051/200000)⟩, ⟨areaIndex (0,5,9),true,(104879/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[24, 203, 14, 209, 8, 206, 192],⟨areaIndex (2,7,8),true,(101789/1000000)⟩⟩, .regular ⟨.polynomial 28,[246, 243, 10],⟨areaIndex (0,3,4),true,(301299/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[34, 232, 2],⟨areaIndex (1,2,3),true,(379001/1000000)⟩⟩, .regular ⟨.polynomial 55,[200, 43, 27],⟨areaIndex (1,4,5),true,(7227/25000)⟩⟩,
   .regular ⟨.polynomial 31,[227, 3, 213],⟨areaIndex (2,4,8),true,(287789/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 38, 6],⟨areaIndex (3,5,9),true,(449657/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 215, 212],⟨areaIndex (4,5,7),true,(72561/250000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (1,2,5),true,(379001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[209, 231, 29, 36, 33, 16],⟨areaIndex (4,7,9),true,(13359/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[210, 4, 251, 39, 24, 208],⟨areaIndex (0,8,9),false,(489693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[211, 5, 252, 40, 254, 34],⟨areaIndex (4,5,8),true,(104311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[209, 11, 241, 43, 42, 41, 256],⟨areaIndex (0,7,8),true,(22289/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(22289/200000)⟩, ⟨areaIndex (4,5,8),true,(104311/1000000)⟩, ⟨areaIndex (0,8,9),false,(489693/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(13359/125000)⟩, ⟨areaIndex (1,2,5),true,(379001/1000000)⟩, ⟨areaIndex (4,5,7),true,(72561/250000)⟩,
   ⟨areaIndex (3,5,9),true,(449657/1000000)⟩, ⟨areaIndex (2,4,8),true,(287789/1000000)⟩, ⟨areaIndex (1,4,5),true,(7227/25000)⟩,
   ⟨areaIndex (1,2,3),true,(379001/1000000)⟩, ⟨areaIndex (0,3,4),true,(301299/1000000)⟩, ⟨areaIndex (2,7,8),true,(101789/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[166, 14, 39, 12, 267, 266, 264],⟨areaIndex (0,1,7),true,(107321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[207, 6, 40, 236, 214, 257],⟨areaIndex (0,4,7),false,(22217/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[208, 7, 41, 237, 239, 230, 8],⟨areaIndex (3,7,9),true,(2041/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[208, 16, 0, 17, 12, 7, 247],⟨areaIndex (1,2,7),true,(194277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[35, 222, 225, 5, 269, 268, 3],⟨areaIndex (0,1,8),true,(97731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[36, 223, 226, 6, 43, 29, 45],⟨areaIndex (0,2,8),true,(231507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[37, 224, 227, 7, 43, 29, 21],⟨areaIndex (0,8,9),true,(108401/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[39, 222, 10, 228, 45, 1, 34],⟨areaIndex (0,2,7),true,(44491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[40, 223, 11, 229, 44, 27, 34],⟨areaIndex (2,5,7),true,(45803/200000)⟩⟩, .regular ⟨.polynomial 40,[9, 20],⟨areaIndex (0,2,4),true,(180021/250000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 225],⟨areaIndex (0,4,9),true,(142259/200000)⟩⟩, .regular ⟨.polynomial 42,[22, 229],⟨areaIndex (2,4,5),true,(701639/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(701639/1000000)⟩, ⟨areaIndex (0,4,9),true,(142259/200000)⟩, ⟨areaIndex (0,2,4),true,(180021/250000)⟩,
   ⟨areaIndex (2,5,7),true,(45803/200000)⟩, ⟨areaIndex (0,2,7),true,(44491/200000)⟩, ⟨areaIndex (0,8,9),true,(108401/500000)⟩,
   ⟨areaIndex (0,2,8),true,(231507/1000000)⟩, ⟨areaIndex (0,1,8),true,(97731/1000000)⟩, ⟨areaIndex (1,2,7),true,(194277/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2041/15625)⟩, ⟨areaIndex (0,4,7),false,(22217/40000)⟩, ⟨areaIndex (0,1,7),true,(107321/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[225, 6, 266],⟨areaIndex (2,4,8),false,(55707/100000)⟩⟩, .regular ⟨.polynomial 56,[29, 28, 10],⟨areaIndex (0,3,9),true,(84641/200000)⟩⟩,
   .regular ⟨.polynomial 45,[268, 14, 235],⟨areaIndex (0,4,7),true,(59489/200000)⟩⟩, .regular ⟨.polynomial 2,[226, 269, 8],⟨areaIndex (4,8,9),false,(114067/200000)⟩⟩,
   .regular ⟨.polynomial 47,[222, 251, 7],⟨areaIndex (4,5,7),false,(279781/500000)⟩⟩, .regular ⟨.polynomial 48,[244, 14, 232],⟨areaIndex (3,8,9),true,(19789/62500)⟩⟩,
   .regular ⟨.polynomial 49,[239, 21, 233],⟨areaIndex (4,8,9),true,(36609/125000)⟩⟩, .regular ⟨.polynomial 6,[286, 39, 9, 263, 228],⟨areaIndex (0,2,9),true,(48871/500000)⟩⟩,
   .regular ⟨.polynomial 7,[24, 40, 264, 8, 229],⟨areaIndex (2,5,9),true,(130683/1000000)⟩⟩, .regular ⟨.polynomial 61,[277, 28, 275, 9, 234],⟨areaIndex (4,5,8),true,(104377/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 42, 11, 257, 235],⟨areaIndex (4,7,9),true,(107211/1000000)⟩⟩, .regular ⟨.polynomial 50,[287, 11, 279, 27, 230],⟨areaIndex (0,2,5),true,(113999/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(113999/1000000)⟩, ⟨areaIndex (4,7,9),true,(107211/1000000)⟩, ⟨areaIndex (4,5,8),true,(104377/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(130683/1000000)⟩, ⟨areaIndex (0,2,9),true,(48871/500000)⟩, ⟨areaIndex (4,8,9),true,(36609/125000)⟩,
   ⟨areaIndex (3,8,9),true,(19789/62500)⟩, ⟨areaIndex (4,5,7),false,(279781/500000)⟩, ⟨areaIndex (4,8,9),false,(114067/200000)⟩,
   ⟨areaIndex (0,4,7),true,(59489/200000)⟩, ⟨areaIndex (0,3,9),true,(84641/200000)⟩, ⟨areaIndex (2,4,8),false,(55707/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 51,[288, 246, 280, 41, 231],⟨areaIndex (0,5,9),true,(54097/500000)⟩⟩, .regular ⟨.polynomial 11,[282, 6, 279, 7, 27],⟨areaIndex (3,4,8),true,(14469/125000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 254, 15, 263, 238],⟨areaIndex (2,4,9),true,(95587/1000000)⟩⟩, .regular ⟨.polynomial 63,[242, 37, 8, 43, 4, 284, 239],⟨areaIndex (4,7,8),true,(18617/200000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 282, 246, 18, 39, 284, 26],⟨areaIndex (2,5,8),true,(4399/25000)⟩⟩, .regular ⟨.polynomial 15,[247, 18, 244, 285, 42, 283, 27],⟨areaIndex (5,8,9),true,(161069/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 294, 19, 34, 10, 38, 243],⟨areaIndex (1,5,9),true,(347929/1000000)⟩⟩, .regular ⟨.polynomial 53,[297, 266, 273, 21, 30, 270, 240],⟨areaIndex (0,3,7),true,(12081/100000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 5, 247, 22, 25, 267, 19],⟨areaIndex (0,7,9),true,(175531/1000000)⟩⟩, .regular ⟨.polynomial 21,[251, 6, 248, 21, 3, 268, 20],⟨areaIndex (5,7,9),true,(79991/500000)⟩⟩,
   .regular ⟨.polynomial 58,[44, 266, 262, 26, 20, 269, 245],⟨areaIndex (2,3,7),true,(5003/50000)⟩⟩, .regular ⟨.polynomial 64,[23, 277, 43, 0, 39, 264, 244],⟨areaIndex (3,5,7),true,(166809/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(166809/1000000)⟩, ⟨areaIndex (2,3,7),true,(5003/50000)⟩, ⟨areaIndex (5,7,9),true,(79991/500000)⟩,
   ⟨areaIndex (0,7,9),true,(175531/1000000)⟩, ⟨areaIndex (0,3,7),true,(12081/100000)⟩, ⟨areaIndex (1,5,9),true,(347929/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(161069/1000000)⟩, ⟨areaIndex (2,5,8),true,(4399/25000)⟩, ⟨areaIndex (4,7,8),true,(18617/200000)⟩,
   ⟨areaIndex (2,4,9),true,(95587/1000000)⟩, ⟨areaIndex (3,4,8),true,(14469/125000)⟩, ⟨areaIndex (0,5,9),true,(54097/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[24, 251, 15, 8, 9, 254, 240],⟨areaIndex (2,7,8),true,(102129/1000000)⟩⟩, .regular ⟨.polynomial 28,[294, 291, 11],⟨areaIndex (0,3,4),true,(37719/125000)⟩⟩,
   .regular ⟨.polynomial 29,[292, 38, 10],⟨areaIndex (0,4,7),true,(29753/100000)⟩⟩, .regular ⟨.polynomial 59,[35, 281, 4],⟨areaIndex (1,2,3),true,(387337/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[249, 44, 28],⟨areaIndex (1,4,5),true,(152379/500000)⟩⟩, .regular ⟨.polynomial 31,[276, 4, 13],⟨areaIndex (2,4,8),true,(144107/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 39, 8],⟨areaIndex (3,5,9),true,(91483/200000)⟩⟩, .regular ⟨.polynomial 33,[21, 15, 261],⟨areaIndex (4,5,7),true,(145231/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (1,2,5),true,(387337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[258, 280, 6, 37, 34, 18],⟨areaIndex (4,7,9),true,(3353/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[259, 4, 300, 40, 26, 257],⟨areaIndex (0,8,9),false,(97847/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[260, 5, 301, 41, 303, 35],⟨areaIndex (4,5,8),true,(52211/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(52211/500000)⟩, ⟨areaIndex (0,8,9),false,(97847/200000)⟩, ⟨areaIndex (4,7,9),true,(3353/31250)⟩,
   ⟨areaIndex (1,2,5),true,(387337/1000000)⟩, ⟨areaIndex (4,5,7),true,(145231/500000)⟩, ⟨areaIndex (3,5,9),true,(91483/200000)⟩,
   ⟨areaIndex (2,4,8),true,(144107/500000)⟩, ⟨areaIndex (1,4,5),true,(152379/500000)⟩, ⟨areaIndex (1,2,3),true,(387337/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(29753/100000)⟩, ⟨areaIndex (0,3,4),true,(37719/125000)⟩, ⟨areaIndex (2,7,8),true,(102129/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[258, 13, 290, 44, 43, 42, 305],⟨areaIndex (0,7,8),true,(56121/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[215, 13, 40, 14, 316, 315, 313],⟨areaIndex (0,1,7),true,(21537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[256, 6, 41, 285, 263, 306],⟨areaIndex (0,4,7),false,(68719/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[257, 7, 42, 286, 288, 279, 8],⟨areaIndex (3,7,9),true,(131443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[257, 18, 0, 16, 12, 7, 296],⟨areaIndex (1,2,7),true,(198363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[36, 271, 25, 5, 318, 317, 3],⟨areaIndex (0,1,8),true,(1957/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[37, 272, 26, 6, 44, 30, 46],⟨areaIndex (0,2,8),true,(23497/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[38, 273, 27, 7, 44, 30, 22],⟨areaIndex (0,8,9),true,(55249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[40, 271, 10, 28, 46, 1, 36],⟨areaIndex (0,2,7),true,(112519/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[41, 272, 11, 29, 45, 28, 36],⟨areaIndex (2,5,7),true,(116151/500000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 21],⟨areaIndex (0,2,4),true,(721221/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 274],⟨areaIndex (0,4,9),true,(178023/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(178023/250000)⟩, ⟨areaIndex (0,2,4),true,(721221/1000000)⟩, ⟨areaIndex (2,5,7),true,(116151/500000)⟩,
   ⟨areaIndex (0,2,7),true,(112519/500000)⟩, ⟨areaIndex (0,8,9),true,(55249/250000)⟩, ⟨areaIndex (0,2,8),true,(23497/100000)⟩,
   ⟨areaIndex (0,1,8),true,(1957/20000)⟩, ⟨areaIndex (1,2,7),true,(198363/1000000)⟩, ⟨areaIndex (3,7,9),true,(131443/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(68719/125000)⟩, ⟨areaIndex (0,1,7),true,(21537/200000)⟩, ⟨areaIndex (0,7,8),true,(56121/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[23, 278],⟨areaIndex (2,4,5),true,(701979/1000000)⟩⟩, .regular ⟨.polynomial 0,[274, 6, 315],⟨areaIndex (2,4,8),false,(553607/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 29, 10],⟨areaIndex (0,3,9),true,(53473/125000)⟩⟩, .regular ⟨.polynomial 45,[317, 14, 35],⟨areaIndex (0,4,7),true,(298327/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[275, 318, 8],⟨areaIndex (4,8,9),false,(566141/1000000)⟩⟩, .regular ⟨.polynomial 47,[271, 300, 7],⟨areaIndex (4,5,7),false,(22251/40000)⟩⟩,
   .regular ⟨.polynomial 48,[293, 14, 281],⟨areaIndex (3,8,9),true,(317443/1000000)⟩⟩, .regular ⟨.polynomial 49,[39, 21, 282],⟨areaIndex (4,8,9),true,(293381/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[335, 41, 9, 312, 277],⟨areaIndex (0,2,9),true,(19581/200000)⟩⟩, .regular ⟨.polynomial 7,[24, 42, 313, 8, 278],⟨areaIndex (2,5,9),true,(6593/50000)⟩⟩,
   .regular ⟨.polynomial 61,[326, 28, 324, 9, 283],⟨areaIndex (4,5,8),true,(52229/500000)⟩⟩, .regular ⟨.polynomial 8,[7, 44, 11, 306, 284],⟨areaIndex (4,7,9),true,(107467/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(107467/1000000)⟩, ⟨areaIndex (4,5,8),true,(52229/500000)⟩, ⟨areaIndex (2,5,9),true,(6593/50000)⟩,
   ⟨areaIndex (0,2,9),true,(19581/200000)⟩, ⟨areaIndex (4,8,9),true,(293381/1000000)⟩, ⟨areaIndex (3,8,9),true,(317443/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(22251/40000)⟩, ⟨areaIndex (4,8,9),false,(566141/1000000)⟩, ⟨areaIndex (0,4,7),true,(298327/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(53473/125000)⟩, ⟨areaIndex (2,4,8),false,(553607/1000000)⟩, ⟨areaIndex (2,4,5),true,(701979/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 50,[336, 11, 328, 27, 279],⟨areaIndex (0,2,5),true,(57457/500000)⟩⟩, .regular ⟨.polynomial 51,[337, 295, 329, 42, 280],⟨areaIndex (0,5,9),true,(21983/200000)⟩⟩,
   .regular ⟨.polynomial 11,[331, 6, 328, 7, 27],⟨areaIndex (3,4,8),true,(116113/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 303, 15, 312, 287],⟨areaIndex (2,4,9),true,(957/10000)⟩⟩,
   .regular ⟨.polynomial 63,[291, 38, 8, 44, 4, 333, 288],⟨areaIndex (4,7,8),true,(93377/1000000)⟩⟩, .regular ⟨.polynomial 52,[19, 331, 295, 18, 40, 333, 26],⟨areaIndex (2,5,8),true,(178581/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[296, 18, 293, 334, 44, 332, 27],⟨areaIndex (5,8,9),true,(81629/500000)⟩⟩, .regular ⟨.polynomial 57,[3, 343, 19, 34, 10, 38, 292],⟨areaIndex (1,5,9),true,(356811/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[346, 315, 322, 21, 30, 319, 289],⟨areaIndex (0,3,7),true,(60501/500000)⟩⟩, .regular ⟨.polynomial 19,[32, 5, 296, 22, 25, 316, 19],⟨areaIndex (0,7,9),true,(35537/200000)⟩⟩,
   .regular ⟨.polynomial 21,[300, 6, 297, 21, 3, 317, 20],⟨areaIndex (5,7,9),true,(161427/1000000)⟩⟩, .regular ⟨.polynomial 58,[45, 315, 311, 26, 20, 318, 294],⟨areaIndex (2,3,7),true,(20173/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(20173/200000)⟩, ⟨areaIndex (5,7,9),true,(161427/1000000)⟩, ⟨areaIndex (0,7,9),true,(35537/200000)⟩,
   ⟨areaIndex (0,3,7),true,(60501/500000)⟩, ⟨areaIndex (1,5,9),true,(356811/1000000)⟩, ⟨areaIndex (5,8,9),true,(81629/500000)⟩,
   ⟨areaIndex (2,5,8),true,(178581/1000000)⟩, ⟨areaIndex (4,7,8),true,(93377/1000000)⟩, ⟨areaIndex (2,4,9),true,(957/10000)⟩,
   ⟨areaIndex (3,4,8),true,(116113/1000000)⟩, ⟨areaIndex (0,5,9),true,(21983/200000)⟩, ⟨areaIndex (0,2,5),true,(57457/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 64,[23, 326, 43, 0, 39, 313, 293],⟨areaIndex (3,5,7),true,(170187/1000000)⟩⟩, .regular ⟨.polynomial 25,[24, 300, 15, 8, 9, 303, 289],⟨areaIndex (2,7,8),true,(51177/500000)⟩⟩,
   .regular ⟨.polynomial 28,[343, 340, 11],⟨areaIndex (0,3,4),true,(302113/1000000)⟩⟩, .regular ⟨.polynomial 29,[341, 38, 10],⟨areaIndex (0,4,7),true,(298619/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[35, 330, 4],⟨areaIndex (1,2,3),true,(98057/250000)⟩⟩, .regular ⟨.polynomial 55,[298, 44, 28],⟨areaIndex (1,4,5),true,(156717/500000)⟩⟩,
   .regular ⟨.polynomial 31,[325, 4, 13],⟨areaIndex (2,4,8),true,(288731/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 39, 8],⟨areaIndex (3,5,9),true,(463057/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 15, 310],⟨areaIndex (4,5,7),true,(58167/200000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (1,2,5),true,(98057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[307, 329, 6, 37, 34, 18],⟨areaIndex (4,7,9),true,(107537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[308, 4, 349, 40, 26, 306],⟨areaIndex (0,8,9),false,(244351/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(244351/500000)⟩, ⟨areaIndex (4,7,9),true,(107537/1000000)⟩, ⟨areaIndex (1,2,5),true,(98057/250000)⟩,
   ⟨areaIndex (4,5,7),true,(58167/200000)⟩, ⟨areaIndex (3,5,9),true,(463057/1000000)⟩, ⟨areaIndex (2,4,8),true,(288731/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(156717/500000)⟩, ⟨areaIndex (1,2,3),true,(98057/250000)⟩, ⟨areaIndex (0,4,7),true,(298619/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(302113/1000000)⟩, ⟨areaIndex (2,7,8),true,(51177/500000)⟩, ⟨areaIndex (3,5,7),true,(170187/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[309, 5, 350, 41, 352, 35],⟨areaIndex (4,5,8),true,(1633/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[307, 13, 339, 44, 43, 42, 354],⟨areaIndex (0,7,8),true,(112729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[264, 13, 40, 14, 365, 364, 362],⟨areaIndex (0,1,7),true,(21579/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[305, 6, 41, 334, 312, 355],⟨areaIndex (0,4,7),false,(109293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[306, 7, 42, 335, 337, 328, 8],⟨areaIndex (3,7,9),true,(66019/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[306, 18, 0, 16, 12, 7, 345],⟨areaIndex (1,2,7),true,(6277/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[36, 320, 25, 5, 367, 366, 3],⟨areaIndex (0,1,8),true,(306/3125)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[37, 321, 26, 6, 44, 30, 46],⟨areaIndex (0,2,8),true,(29621/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[38, 322, 27, 7, 44, 30, 22],⟨areaIndex (0,8,9),true,(223321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[40, 320, 10, 28, 46, 1, 36],⟨areaIndex (0,2,7),true,(226711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[41, 321, 11, 29, 45, 28, 36],⟨areaIndex (2,5,7),true,(234387/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 21],⟨areaIndex (0,2,4),true,(721933/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(721933/1000000)⟩, ⟨areaIndex (2,5,7),true,(234387/1000000)⟩, ⟨areaIndex (0,2,7),true,(226711/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(223321/1000000)⟩, ⟨areaIndex (0,2,8),true,(29621/125000)⟩, ⟨areaIndex (0,1,8),true,(306/3125)⟩,
   ⟨areaIndex (1,2,7),true,(6277/31250)⟩, ⟨areaIndex (3,7,9),true,(66019/500000)⟩, ⟨areaIndex (0,4,7),false,(109293/200000)⟩,
   ⟨areaIndex (0,1,7),true,(21579/200000)⟩, ⟨areaIndex (0,7,8),true,(112729/1000000)⟩, ⟨areaIndex (4,5,8),true,(1633/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 41,[10, 323],⟨areaIndex (0,4,9),true,(712579/1000000)⟩⟩, .regular ⟨.polynomial 42,[23, 327],⟨areaIndex (2,4,5),true,(175551/250000)⟩⟩,
   .regular ⟨.polynomial 0,[323, 6, 364],⟨areaIndex (2,4,8),false,(551609/1000000)⟩⟩, .regular ⟨.polynomial 56,[30, 29, 10],⟨areaIndex (0,3,9),true,(17229/40000)⟩⟩,
   .regular ⟨.polynomial 45,[366, 14, 35],⟨areaIndex (0,4,7),true,(149553/500000)⟩⟩, .regular ⟨.polynomial 2,[324, 367, 8],⟨areaIndex (4,8,9),false,(70477/125000)⟩⟩,
   .regular ⟨.polynomial 47,[320, 349, 7],⟨areaIndex (4,5,7),false,(55419/100000)⟩⟩, .regular ⟨.polynomial 48,[342, 14, 330],⟨areaIndex (3,8,9),true,(159019/500000)⟩⟩,
   .regular ⟨.polynomial 49,[39, 21, 331],⟨areaIndex (4,8,9),true,(146957/500000)⟩⟩, .regular ⟨.polynomial 6,[384, 41, 9, 361, 326],⟨areaIndex (0,2,9),true,(24501/250000)⟩⟩,
   .regular ⟨.polynomial 7,[24, 42, 362, 8, 327],⟨areaIndex (2,5,9),true,(132547/1000000)⟩⟩, .regular ⟨.polynomial 61,[375, 28, 373, 9, 332],⟨areaIndex (4,5,8),true,(13067/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(13067/125000)⟩, ⟨areaIndex (2,5,9),true,(132547/1000000)⟩, ⟨areaIndex (0,2,9),true,(24501/250000)⟩,
   ⟨areaIndex (4,8,9),true,(146957/500000)⟩, ⟨areaIndex (3,8,9),true,(159019/500000)⟩, ⟨areaIndex (4,5,7),false,(55419/100000)⟩,
   ⟨areaIndex (4,8,9),false,(70477/125000)⟩, ⟨areaIndex (0,4,7),true,(149553/500000)⟩, ⟨areaIndex (0,3,9),true,(17229/40000)⟩,
   ⟨areaIndex (2,4,8),false,(551609/1000000)⟩, ⟨areaIndex (2,4,5),true,(175551/250000)⟩, ⟨areaIndex (0,4,9),true,(712579/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 8,[7, 44, 11, 355, 333],⟨areaIndex (4,7,9),true,(107641/1000000)⟩⟩, .regular ⟨.polynomial 50,[385, 11, 377, 27, 328],⟨areaIndex (0,2,5),true,(57727/500000)⟩⟩,
   .regular ⟨.polynomial 51,[386, 344, 378, 42, 329],⟨areaIndex (0,5,9),true,(27713/250000)⟩⟩, .regular ⟨.polynomial 11,[380, 6, 377, 7, 27],⟨areaIndex (3,4,8),true,(58227/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 352, 15, 361, 336],⟨areaIndex (2,4,9),true,(9577/100000)⟩⟩, .regular ⟨.polynomial 63,[340, 38, 8, 44, 4, 382, 337],⟨areaIndex (4,7,8),true,(46797/500000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 380, 344, 18, 40, 382, 26],⟨areaIndex (2,5,8),true,(18017/100000)⟩⟩, .regular ⟨.polynomial 15,[345, 18, 342, 383, 44, 381, 27],⟨areaIndex (5,8,9),true,(164569/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 392, 19, 34, 10, 38, 341],⟨areaIndex (1,5,9),true,(72397/200000)⟩⟩, .regular ⟨.polynomial 53,[395, 364, 371, 21, 30, 368, 338],⟨areaIndex (0,3,7),true,(757/6250)⟩⟩,
   .regular ⟨.polynomial 19,[32, 5, 345, 22, 25, 365, 19],⟨areaIndex (0,7,9),true,(178939/1000000)⟩⟩, .regular ⟨.polynomial 21,[349, 6, 346, 21, 3, 366, 20],⟨areaIndex (5,7,9),true,(81141/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(81141/500000)⟩, ⟨areaIndex (0,7,9),true,(178939/1000000)⟩, ⟨areaIndex (0,3,7),true,(757/6250)⟩,
   ⟨areaIndex (1,5,9),true,(72397/200000)⟩, ⟨areaIndex (5,8,9),true,(164569/1000000)⟩, ⟨areaIndex (2,5,8),true,(18017/100000)⟩,
   ⟨areaIndex (4,7,8),true,(46797/500000)⟩, ⟨areaIndex (2,4,9),true,(9577/100000)⟩, ⟨areaIndex (3,4,8),true,(58227/500000)⟩,
   ⟨areaIndex (0,5,9),true,(27713/250000)⟩, ⟨areaIndex (0,2,5),true,(57727/500000)⟩, ⟨areaIndex (4,7,9),true,(107641/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 58,[45, 364, 360, 26, 20, 367, 343],⟨areaIndex (2,3,7),true,(101391/1000000)⟩⟩, .regular ⟨.polynomial 64,[23, 375, 43, 0, 39, 362, 342],⟨areaIndex (3,5,7),true,(172141/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 349, 15, 8, 9, 352, 338],⟨areaIndex (2,7,8),true,(3203/31250)⟩⟩, .regular ⟨.polynomial 28,[392, 389, 11],⟨areaIndex (0,3,4),true,(151227/500000)⟩⟩,
   .regular ⟨.polynomial 29,[390, 38, 10],⟨areaIndex (0,4,7),true,(299323/1000000)⟩⟩, .regular ⟨.polynomial 59,[35, 379, 4],⟨areaIndex (1,2,3),true,(79051/200000)⟩⟩,
   .regular ⟨.polynomial 55,[347, 44, 28],⟨areaIndex (1,4,5),true,(6371/20000)⟩⟩, .regular ⟨.polynomial 31,[374, 4, 13],⟨areaIndex (2,4,8),true,(28909/100000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 39, 8],⟨areaIndex (3,5,9),true,(466461/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 15, 359],⟨areaIndex (4,5,7),true,(29113/100000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (1,2,5),true,(79051/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[356, 378, 6, 37, 34, 18],⟨areaIndex (4,7,9),true,(13461/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(13461/125000)⟩, ⟨areaIndex (1,2,5),true,(79051/200000)⟩, ⟨areaIndex (4,5,7),true,(29113/100000)⟩,
   ⟨areaIndex (3,5,9),true,(466461/1000000)⟩, ⟨areaIndex (2,4,8),true,(28909/100000)⟩, ⟨areaIndex (1,4,5),true,(6371/20000)⟩,
   ⟨areaIndex (1,2,3),true,(79051/200000)⟩, ⟨areaIndex (0,4,7),true,(299323/1000000)⟩, ⟨areaIndex (0,3,4),true,(151227/500000)⟩,
   ⟨areaIndex (2,7,8),true,(3203/31250)⟩, ⟨areaIndex (3,5,7),true,(172141/1000000)⟩, ⟨areaIndex (2,3,7),true,(101391/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[357, 4, 398, 40, 26, 355],⟨areaIndex (0,8,9),false,(488333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[358, 5, 399, 41, 401, 35],⟨areaIndex (4,5,8),true,(52287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[356, 13, 388, 44, 43, 42, 403],⟨areaIndex (0,7,8),true,(113011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[313, 13, 40, 14, 414, 413, 411],⟨areaIndex (0,1,7),true,(108029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[354, 6, 41, 383, 361, 404],⟨areaIndex (0,4,7),false,(27219/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[355, 7, 42, 384, 386, 377, 8],⟨areaIndex (3,7,9),true,(132397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[355, 18, 0, 16, 12, 7, 394],⟨areaIndex (1,2,7),true,(101203/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[36, 369, 25, 5, 416, 415, 3],⟨areaIndex (0,1,8),true,(48983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[37, 370, 26, 6, 44, 30, 46],⟨areaIndex (0,2,8),true,(119111/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[38, 371, 27, 7, 44, 30, 22],⟨areaIndex (0,8,9),true,(224677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[40, 369, 10, 28, 46, 1, 36],⟨areaIndex (0,2,7),true,(2277/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[41, 370, 11, 29, 45, 28, 36],⟨areaIndex (2,5,7),true,(117803/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(117803/500000)⟩, ⟨areaIndex (0,2,7),true,(2277/10000)⟩, ⟨areaIndex (0,8,9),true,(224677/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(119111/500000)⟩, ⟨areaIndex (0,1,8),true,(48983/500000)⟩, ⟨areaIndex (1,2,7),true,(101203/500000)⟩,
   ⟨areaIndex (3,7,9),true,(132397/1000000)⟩, ⟨areaIndex (0,4,7),false,(27219/50000)⟩, ⟨areaIndex (0,1,7),true,(108029/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(113011/1000000)⟩, ⟨areaIndex (4,5,8),true,(52287/500000)⟩, ⟨areaIndex (0,8,9),false,(488333/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[9, 21],⟨areaIndex (0,2,4),true,(722357/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 372],⟨areaIndex (0,4,9),true,(712861/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 376],⟨areaIndex (2,4,5),true,(351173/500000)⟩⟩, .regular ⟨.polynomial 0,[372, 6, 413],⟨areaIndex (2,4,8),false,(110071/200000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 29, 10],⟨areaIndex (0,3,9),true,(54057/125000)⟩⟩, .regular ⟨.polynomial 45,[415, 14, 35],⟨areaIndex (0,4,7),true,(59921/200000)⟩⟩,
   .regular ⟨.polynomial 2,[373, 416, 8],⟨areaIndex (4,8,9),false,(28123/50000)⟩⟩, .regular ⟨.polynomial 47,[369, 398, 7],⟨areaIndex (4,5,7),false,(552971/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[391, 14, 379],⟨areaIndex (3,8,9),true,(318397/1000000)⟩⟩, .regular ⟨.polynomial 49,[39, 21, 380],⟨areaIndex (4,8,9),true,(147141/500000)⟩⟩,
   .regular ⟨.polynomial 6,[433, 41, 9, 410, 375],⟨areaIndex (0,2,9),true,(98063/1000000)⟩⟩, .regular ⟨.polynomial 7,[24, 42, 411, 8, 376],⟨areaIndex (2,5,9),true,(132973/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(132973/1000000)⟩, ⟨areaIndex (0,2,9),true,(98063/1000000)⟩, ⟨areaIndex (4,8,9),true,(147141/500000)⟩,
   ⟨areaIndex (3,8,9),true,(318397/1000000)⟩, ⟨areaIndex (4,5,7),false,(552971/1000000)⟩, ⟨areaIndex (4,8,9),false,(28123/50000)⟩,
   ⟨areaIndex (0,4,7),true,(59921/200000)⟩, ⟨areaIndex (0,3,9),true,(54057/125000)⟩, ⟨areaIndex (2,4,8),false,(110071/200000)⟩,
   ⟨areaIndex (2,4,5),true,(351173/500000)⟩, ⟨areaIndex (0,4,9),true,(712861/1000000)⟩, ⟨areaIndex (0,2,4),true,(722357/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 61,[424, 28, 422, 9, 381],⟨areaIndex (4,5,8),true,(104589/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 44, 11, 404, 382],⟨areaIndex (4,7,9),true,(107749/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[434, 11, 426, 27, 377],⟨areaIndex (0,2,5),true,(28947/250000)⟩⟩, .regular ⟨.polynomial 51,[435, 393, 427, 42, 378],⟨areaIndex (0,5,9),true,(55699/500000)⟩⟩,
   .regular ⟨.polynomial 11,[429, 6, 426, 7, 27],⟨areaIndex (3,4,8),true,(2917/25000)⟩⟩, .regular ⟨.polynomial 12,[6, 401, 15, 410, 385],⟨areaIndex (2,4,9),true,(9581/100000)⟩⟩,
   .regular ⟨.polynomial 63,[389, 38, 8, 44, 4, 431, 386],⟨areaIndex (4,7,8),true,(93747/1000000)⟩⟩, .regular ⟨.polynomial 52,[19, 429, 393, 18, 40, 431, 26],⟨areaIndex (2,5,8),true,(36233/200000)⟩⟩,
   .regular ⟨.polynomial 15,[394, 18, 391, 432, 44, 430, 27],⟨areaIndex (5,8,9),true,(82697/500000)⟩⟩, .regular ⟨.polynomial 57,[3, 441, 19, 34, 10, 38, 390],⟨areaIndex (1,5,9),true,(11411/31250)⟩⟩,
   .regular ⟨.polynomial 53,[444, 413, 420, 21, 30, 417, 387],⟨areaIndex (0,3,7),true,(121191/1000000)⟩⟩, .regular ⟨.polynomial 19,[32, 5, 394, 22, 25, 414, 19],⟨areaIndex (0,7,9),true,(35941/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(35941/200000)⟩, ⟨areaIndex (0,3,7),true,(121191/1000000)⟩, ⟨areaIndex (1,5,9),true,(11411/31250)⟩,
   ⟨areaIndex (5,8,9),true,(82697/500000)⟩, ⟨areaIndex (2,5,8),true,(36233/200000)⟩, ⟨areaIndex (4,7,8),true,(93747/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(9581/100000)⟩, ⟨areaIndex (3,4,8),true,(2917/25000)⟩, ⟨areaIndex (0,5,9),true,(55699/500000)⟩,
   ⟨areaIndex (0,2,5),true,(28947/250000)⟩, ⟨areaIndex (4,7,9),true,(107749/1000000)⟩, ⟨areaIndex (4,5,8),true,(104589/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 21,[398, 6, 395, 21, 3, 415, 20],⟨areaIndex (5,7,9),true,(81411/500000)⟩⟩, .regular ⟨.polynomial 58,[45, 413, 409, 26, 20, 416, 392],⟨areaIndex (2,3,7),true,(50857/500000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 424, 43, 0, 39, 411, 391],⟨areaIndex (3,5,7),true,(86661/500000)⟩⟩, .regular ⟨.polynomial 25,[24, 398, 15, 8, 9, 401, 387],⟨areaIndex (2,7,8),true,(25647/250000)⟩⟩,
   .regular ⟨.polynomial 28,[441, 438, 11],⟨areaIndex (0,3,4),true,(7567/25000)⟩⟩, .regular ⟨.polynomial 29,[439, 38, 10],⟨areaIndex (0,4,7),true,(149879/500000)⟩⟩,
   .regular ⟨.polynomial 59,[35, 428, 4],⟨areaIndex (1,2,3),true,(1241/3125)⟩⟩, .regular ⟨.polynomial 55,[396, 44, 28],⟨areaIndex (1,4,5),true,(321719/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[423, 4, 13],⟨areaIndex (2,4,8),true,(57867/200000)⟩⟩, .regular ⟨.polynomial 32,[6, 39, 8],⟨areaIndex (3,5,9),true,(468541/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 15, 408],⟨areaIndex (4,5,7),true,(36417/125000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (1,2,5),true,(1241/3125)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(1241/3125)⟩, ⟨areaIndex (4,5,7),true,(36417/125000)⟩, ⟨areaIndex (3,5,9),true,(468541/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(57867/200000)⟩, ⟨areaIndex (1,4,5),true,(321719/1000000)⟩, ⟨areaIndex (1,2,3),true,(1241/3125)⟩,
   ⟨areaIndex (0,4,7),true,(149879/500000)⟩, ⟨areaIndex (0,3,4),true,(7567/25000)⟩, ⟨areaIndex (2,7,8),true,(25647/250000)⟩,
   ⟨areaIndex (3,5,7),true,(86661/500000)⟩, ⟨areaIndex (2,3,7),true,(50857/500000)⟩, ⟨areaIndex (5,7,9),true,(81411/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[405, 427, 6, 37, 34, 18],⟨areaIndex (4,7,9),true,(107779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[406, 4, 447, 40, 26, 404],⟨areaIndex (0,8,9),false,(244041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[407, 5, 448, 41, 450, 35],⟨areaIndex (4,5,8),true,(20923/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[405, 13, 437, 44, 43, 42, 452],⟨areaIndex (0,7,8),true,(28297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[362, 13, 40, 14, 463, 462, 460],⟨areaIndex (0,1,7),true,(108107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[403, 6, 41, 432, 410, 453],⟨areaIndex (0,4,7),false,(543161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[404, 7, 42, 433, 435, 426, 8],⟨areaIndex (3,7,9),true,(16577/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[404, 18, 0, 16, 12, 7, 443],⟨areaIndex (1,2,7),true,(50841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[36, 418, 25, 5, 465, 464, 3],⟨areaIndex (0,1,8),true,(97993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[37, 419, 26, 6, 44, 30, 46],⟨areaIndex (0,2,8),true,(119487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[38, 420, 27, 7, 44, 30, 22],⟨areaIndex (0,8,9),true,(56369/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[40, 418, 10, 28, 46, 1, 36],⟨areaIndex (0,2,7),true,(3567/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3567/15625)⟩, ⟨areaIndex (0,8,9),true,(56369/250000)⟩, ⟨areaIndex (0,2,8),true,(119487/500000)⟩,
   ⟨areaIndex (0,1,8),true,(97993/1000000)⟩, ⟨areaIndex (1,2,7),true,(50841/250000)⟩, ⟨areaIndex (3,7,9),true,(16577/125000)⟩,
   ⟨areaIndex (0,4,7),false,(543161/1000000)⟩, ⟨areaIndex (0,1,7),true,(108107/1000000)⟩, ⟨areaIndex (0,7,8),true,(28297/250000)⟩,
   ⟨areaIndex (4,5,8),true,(20923/200000)⟩, ⟨areaIndex (0,8,9),false,(244041/500000)⟩, ⟨areaIndex (4,7,9),true,(107779/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[41, 419, 11, 29, 45, 28, 36],⟨areaIndex (2,5,7),true,(4727/20000)⟩⟩, .regular ⟨.polynomial 40,[9, 21],⟨areaIndex (0,2,4),true,(361313/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 421],⟨areaIndex (0,4,9),true,(356519/500000)⟩⟩, .regular ⟨.polynomial 42,[23, 425],⟨areaIndex (2,4,5),true,(351219/500000)⟩⟩,
   .regular ⟨.polynomial 0,[421, 6, 462],⟨areaIndex (2,4,8),false,(549603/1000000)⟩⟩, .regular ⟨.polynomial 56,[30, 29, 10],⟨areaIndex (0,3,9),true,(54189/125000)⟩⟩,
   .regular ⟨.polynomial 45,[464, 14, 35],⟨areaIndex (0,4,7),true,(59987/200000)⟩⟩, .regular ⟨.polynomial 2,[422, 465, 8],⟨areaIndex (4,8,9),false,(561661/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 454, 30],⟨areaIndex (1,2,3),true,(199039/500000)⟩⟩, .regular ⟨.polynomial 47,[419, 448, 8],⟨areaIndex (4,5,7),false,(552227/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[441, 15, 429],⟨areaIndex (3,8,9),true,(39827/125000)⟩⟩, .regular ⟨.polynomial 49,[40, 22, 430],⟨areaIndex (4,8,9),true,(147263/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(147263/500000)⟩, ⟨areaIndex (3,8,9),true,(39827/125000)⟩, ⟨areaIndex (4,5,7),false,(552227/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(199039/500000)⟩, ⟨areaIndex (4,8,9),false,(561661/1000000)⟩, ⟨areaIndex (0,4,7),true,(59987/200000)⟩,
   ⟨areaIndex (0,3,9),true,(54189/125000)⟩, ⟨areaIndex (2,4,8),false,(549603/1000000)⟩, ⟨areaIndex (2,4,5),true,(351219/500000)⟩,
   ⟨areaIndex (0,4,9),true,(356519/500000)⟩, ⟨areaIndex (0,2,4),true,(361313/500000)⟩, ⟨areaIndex (2,5,7),true,(4727/20000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 6,[483, 42, 10, 460, 425],⟨areaIndex (0,2,9),true,(981/10000)⟩⟩, .regular ⟨.polynomial 7,[25, 43, 461, 9, 426],⟨areaIndex (2,5,9),true,(26647/200000)⟩⟩,
   .regular ⟨.polynomial 61,[474, 29, 472, 10, 431],⟨areaIndex (4,5,8),true,(6539/62500)⟩⟩, .regular ⟨.polynomial 8,[8, 45, 12, 454, 432],⟨areaIndex (4,7,9),true,(107817/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[484, 12, 476, 28, 427],⟨areaIndex (0,2,5),true,(23199/200000)⟩⟩, .regular ⟨.polynomial 51,[485, 443, 477, 43, 428],⟨areaIndex (0,5,9),true,(27933/250000)⟩⟩,
   .regular ⟨.polynomial 11,[479, 6, 476, 7, 28],⟨areaIndex (3,4,8),true,(116829/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 451, 16, 460, 435],⟨areaIndex (2,4,9),true,(19167/200000)⟩⟩,
   .regular ⟨.polynomial 63,[439, 39, 8, 45, 4, 481, 436],⟨areaIndex (4,7,8),true,(46923/500000)⟩⟩, .regular ⟨.polynomial 52,[20, 479, 443, 19, 41, 481, 27],⟨areaIndex (2,5,8),true,(568/3125)⟩⟩,
   .regular ⟨.polynomial 15,[444, 19, 441, 482, 45, 480, 28],⟨areaIndex (5,8,9),true,(2592/15625)⟩⟩, .regular ⟨.polynomial 53,[493, 462, 469, 21, 30, 466, 436],⟨areaIndex (0,3,7),true,(24247/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(24247/200000)⟩, ⟨areaIndex (5,8,9),true,(2592/15625)⟩, ⟨areaIndex (2,5,8),true,(568/3125)⟩,
   ⟨areaIndex (4,7,8),true,(46923/500000)⟩, ⟨areaIndex (2,4,9),true,(19167/200000)⟩, ⟨areaIndex (3,4,8),true,(116829/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(27933/250000)⟩, ⟨areaIndex (0,2,5),true,(23199/200000)⟩, ⟨areaIndex (4,7,9),true,(107817/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(6539/62500)⟩, ⟨areaIndex (2,5,9),true,(26647/200000)⟩, ⟨areaIndex (0,2,9),true,(981/10000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 19,[32, 4, 443, 22, 25, 463, 19],⟨areaIndex (0,7,9),true,(180167/1000000)⟩⟩, .regular ⟨.polynomial 21,[447, 5, 444, 21, 2, 464, 20],⟨areaIndex (5,7,9),true,(40787/250000)⟩⟩,
   .regular ⟨.polynomial 58,[45, 462, 458, 26, 20, 465, 441],⟨areaIndex (2,3,7),true,(12739/125000)⟩⟩, .regular ⟨.polynomial 64,[23, 473, 43, 0, 39, 460, 440],⟨areaIndex (3,5,7),true,(87027/500000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 447, 14, 7, 8, 450, 436],⟨areaIndex (2,7,8),true,(20529/200000)⟩⟩, .regular ⟨.polynomial 65,[20, 3, 476, 465, 41, 34, 399],⟨areaIndex (1,7,9),true,(1077/6250)⟩⟩,
   .regular ⟨.polynomial 28,[491, 488, 11],⟨areaIndex (0,3,4),true,(302829/1000000)⟩⟩, .regular ⟨.polynomial 29,[489, 39, 10],⟨areaIndex (0,4,7),true,(150017/500000)⟩⟩,
   .regular ⟨.polynomial 59,[36, 478, 5],⟨areaIndex (1,2,3),true,(99569/250000)⟩⟩, .regular ⟨.polynomial 55,[446, 45, 29],⟨areaIndex (1,4,5),true,(80919/250000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 33, 6],⟨areaIndex (2,3,5),true,(128079/250000)⟩⟩, .regular ⟨.polynomial 31,[474, 6, 14],⟨areaIndex (2,4,8),true,(289491/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(289491/1000000)⟩, ⟨areaIndex (2,3,5),true,(128079/250000)⟩, ⟨areaIndex (1,4,5),true,(80919/250000)⟩,
   ⟨areaIndex (1,2,3),true,(99569/250000)⟩, ⟨areaIndex (0,4,7),true,(150017/500000)⟩, ⟨areaIndex (0,3,4),true,(302829/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(1077/6250)⟩, ⟨areaIndex (2,7,8),true,(20529/200000)⟩, ⟨areaIndex (3,5,7),true,(87027/500000)⟩,
   ⟨areaIndex (2,3,7),true,(12739/125000)⟩, ⟨areaIndex (5,7,9),true,(40787/250000)⟩, ⟨areaIndex (0,7,9),true,(180167/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 32,[8, 41, 10],⟨areaIndex (3,5,9),true,(234909/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 16, 459],⟨areaIndex (4,5,7),true,(29147/100000)⟩⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(99569/250000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (3,4,5),false,(121921/250000)⟩⟩,
   .regular ⟨.polynomial 38,[36],⟨areaIndex (2,3,4),false,(148781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[458, 480, 9, 41, 38, 21],⟨areaIndex (4,7,9),true,(26959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[459, 6, 500, 44, 459],⟨areaIndex (0,2,8),false,(249543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[460, 7, 501, 45, 503, 39],⟨areaIndex (4,5,8),true,(104641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[458, 17, 490, 48, 47, 46, 505],⟨areaIndex (0,7,8),true,(56647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[415, 17, 44, 18, 516, 515, 513],⟨areaIndex (0,1,7),true,(21631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[456, 8, 45, 485, 463, 506],⟨areaIndex (0,4,7),false,(542417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[457, 9, 46, 486, 460, 13],⟨areaIndex (1,4,7),false,(225937/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(225937/500000)⟩, ⟨areaIndex (0,4,7),false,(542417/1000000)⟩, ⟨areaIndex (0,1,7),true,(21631/200000)⟩,
   ⟨areaIndex (0,7,8),true,(56647/500000)⟩, ⟨areaIndex (4,5,8),true,(104641/1000000)⟩, ⟨areaIndex (0,2,8),false,(249543/500000)⟩,
   ⟨areaIndex (4,7,9),true,(26959/250000)⟩, ⟨areaIndex (2,3,4),false,(148781/500000)⟩, ⟨areaIndex (3,4,5),false,(121921/250000)⟩,
   ⟨areaIndex (1,2,5),true,(99569/250000)⟩, ⟨areaIndex (4,5,7),true,(29147/100000)⟩, ⟨areaIndex (3,5,9),true,(234909/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[458, 10, 47, 487, 489, 480, 11],⟨areaIndex (3,7,9),true,(132751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[459, 5, 27, 13, 8, 9],⟨areaIndex (3,4,8),false,(364569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[45, 29, 21, 489, 9, 0],⟨areaIndex (3,4,7),false,(3563/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[460, 25, 2, 23, 18, 12, 499],⟨areaIndex (1,2,7),true,(50989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[42, 474, 31, 8, 50, 35, 52],⟨areaIndex (0,2,8),true,(47887/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[43, 475, 32, 9, 50, 35, 28],⟨areaIndex (0,8,9),true,(45193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[46, 473, 12, 33, 52, 1, 41],⟨areaIndex (0,2,7),true,(57161/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[47, 474, 13, 34, 51, 33, 41],⟨areaIndex (2,5,7),true,(148/625)⟩⟩,
   .regular ⟨.polynomial 40,[11, 27],⟨areaIndex (0,2,4),true,(722789/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 476],⟨areaIndex (0,4,9),true,(89143/125000)⟩⟩,
   .regular ⟨.polynomial 42,[29, 480],⟨areaIndex (2,4,5),true,(140499/200000)⟩⟩, .regular ⟨.polynomial 67,[4, 35, 32],⟨areaIndex (0,2,3),true,(451791/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(451791/1000000)⟩, ⟨areaIndex (2,4,5),true,(140499/200000)⟩, ⟨areaIndex (0,4,9),true,(89143/125000)⟩,
   ⟨areaIndex (0,2,4),true,(722789/1000000)⟩, ⟨areaIndex (2,5,7),true,(148/625)⟩, ⟨areaIndex (0,2,7),true,(57161/250000)⟩,
   ⟨areaIndex (0,8,9),true,(45193/200000)⟩, ⟨areaIndex (0,2,8),true,(47887/200000)⟩, ⟨areaIndex (1,2,7),true,(50989/250000)⟩,
   ⟨areaIndex (3,4,7),false,(3563/12500)⟩, ⟨areaIndex (3,4,8),false,(364569/1000000)⟩, ⟨areaIndex (3,7,9),true,(132751/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 0,[477, 7, 518],⟨areaIndex (2,4,8),false,(274571/500000)⟩⟩, .regular ⟨.polynomial 56,[37, 36, 12],⟨areaIndex (0,3,9),true,(434153/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[520, 17, 41],⟨areaIndex (0,4,7),true,(15007/50000)⟩⟩, .regular ⟨.polynomial 46,[11, 509, 36],⟨areaIndex (1,2,3),true,(99717/250000)⟩⟩,
   .regular ⟨.polynomial 68,[510, 34, 15],⟨areaIndex (1,3,9),true,(398071/1000000)⟩⟩, .regular ⟨.polynomial 47,[475, 504, 9],⟨areaIndex (4,5,7),false,(551777/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[497, 17, 485],⟨areaIndex (3,8,9),true,(318751/1000000)⟩⟩, .regular ⟨.polynomial 49,[46, 25, 486],⟨areaIndex (4,8,9),true,(147341/500000)⟩⟩,
   .regular ⟨.polynomial 69,[8, 523, 51, 529, 25],⟨areaIndex (0,3,5),true,(105801/1000000)⟩⟩, .regular ⟨.polynomial 6,[540, 49, 12, 517, 482],⟨areaIndex (0,2,9),true,(98123/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[31, 50, 518, 11, 483],⟨areaIndex (2,5,9),true,(133397/1000000)⟩⟩, .regular ⟨.polynomial 61,[531, 35, 529, 12, 488],⟨areaIndex (4,5,8),true,(104647/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(104647/1000000)⟩, ⟨areaIndex (2,5,9),true,(133397/1000000)⟩, ⟨areaIndex (0,2,9),true,(98123/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(105801/1000000)⟩, ⟨areaIndex (4,8,9),true,(147341/500000)⟩, ⟨areaIndex (3,8,9),true,(318751/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(551777/1000000)⟩, ⟨areaIndex (1,3,9),true,(398071/1000000)⟩, ⟨areaIndex (1,2,3),true,(99717/250000)⟩,
   ⟨areaIndex (0,4,7),true,(15007/50000)⟩, ⟨areaIndex (0,3,9),true,(434153/1000000)⟩, ⟨areaIndex (2,4,8),false,(274571/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 8,[9, 52, 14, 511, 489],⟨areaIndex (4,7,9),true,(107859/1000000)⟩⟩, .regular ⟨.polynomial 50,[541, 14, 533, 34, 484],⟨areaIndex (0,2,5),true,(116123/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 506, 16, 515, 490],⟨areaIndex (2,4,9),true,(1917/20000)⟩⟩, .regular ⟨.polynomial 63,[494, 44, 7, 51, 2, 536, 491],⟨areaIndex (4,7,8),true,(93909/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[498, 18, 495, 536, 50, 534, 29],⟨areaIndex (5,8,9),true,(166189/1000000)⟩⟩, .regular ⟨.polynomial 57,[2, 545, 19, 38, 7, 43, 494],⟨areaIndex (1,5,9),true,(368319/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 48, 510, 32, 20, 524, 494],⟨areaIndex (1,4,7),true,(163331/1000000)⟩⟩, .regular ⟨.polynomial 53,[549, 518, 525, 22, 33, 522, 492],⟨areaIndex (0,3,7),true,(60631/500000)⟩⟩,
   .regular ⟨.polynomial 19,[35, 5, 499, 23, 26, 519, 19],⟨areaIndex (0,7,9),true,(180451/1000000)⟩⟩, .regular ⟨.polynomial 21,[503, 6, 500, 22, 4, 520, 20],⟨areaIndex (5,7,9),true,(40837/250000)⟩⟩,
   .regular ⟨.polynomial 58,[51, 518, 514, 27, 20, 521, 497],⟨areaIndex (2,3,7),true,(102033/1000000)⟩⟩, .regular ⟨.polynomial 64,[24, 529, 49, 0, 44, 516, 496],⟨areaIndex (3,5,7),true,(174507/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(174507/1000000)⟩, ⟨areaIndex (2,3,7),true,(102033/1000000)⟩, ⟨areaIndex (5,7,9),true,(40837/250000)⟩,
   ⟨areaIndex (0,7,9),true,(180451/1000000)⟩, ⟨areaIndex (0,3,7),true,(60631/500000)⟩, ⟨areaIndex (1,4,7),true,(163331/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(368319/1000000)⟩, ⟨areaIndex (5,8,9),true,(166189/1000000)⟩, ⟨areaIndex (4,7,8),true,(93909/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(1917/20000)⟩, ⟨areaIndex (0,2,5),true,(116123/1000000)⟩, ⟨areaIndex (4,7,9),true,(107859/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 70,[531, 503, 6, 515, 19, 506, 493],⟨areaIndex (1,7,8),true,(135067/1000000)⟩⟩, .regular ⟨.polynomial 25,[26, 504, 14, 9, 10, 507, 493],⟨areaIndex (2,7,8),true,(102681/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 4, 533, 522, 47, 37, 456],⟨areaIndex (1,7,9),true,(172779/1000000)⟩⟩, .regular ⟨.polynomial 71,[7, 6, 38],⟨areaIndex (0,3,9),true,(13577/31250)⟩⟩,
   .regular ⟨.polynomial 59,[36, 534, 5],⟨areaIndex (1,2,3),true,(398989/1000000)⟩⟩, .regular ⟨.polynomial 55,[502, 50, 30],⟨areaIndex (1,4,5),true,(324889/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[38, 11, 529],⟨areaIndex (1,2,4),true,(460287/1000000)⟩⟩, .regular ⟨.polynomial 72,[537, 43, 40],⟨areaIndex (1,3,4),false,(321957/500000)⟩⟩,
   .regular ⟨.polynomial 73,[538, 5, 43],⟨areaIndex (1,3,9),true,(39853/100000)⟩⟩, .regular ⟨.polynomial 31,[532, 7, 17],⟨areaIndex (2,4,8),true,(28959/100000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 45, 12],⟨areaIndex (3,5,9),true,(235303/500000)⟩⟩, .regular ⟨.polynomial 33,[23, 19, 517],⟨areaIndex (4,5,7),true,(72889/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(72889/250000)⟩, ⟨areaIndex (3,5,9),true,(235303/500000)⟩, ⟨areaIndex (2,4,8),true,(28959/100000)⟩,
   ⟨areaIndex (1,3,9),true,(39853/100000)⟩, ⟨areaIndex (1,3,4),false,(321957/500000)⟩, ⟨areaIndex (1,2,4),true,(460287/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(324889/1000000)⟩, ⟨areaIndex (1,2,3),true,(398989/1000000)⟩, ⟨areaIndex (0,3,9),true,(13577/31250)⟩,
   ⟨areaIndex (1,7,9),true,(172779/1000000)⟩, ⟨areaIndex (2,7,8),true,(102681/1000000)⟩, ⟨areaIndex (1,7,8),true,(135067/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 36,[7],⟨areaIndex (1,2,5),true,(398989/1000000)⟩⟩, .regular ⟨.polynomial 38,[38],⟨areaIndex (2,3,4),false,(59501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[515, 4, 556, 45, 558, 39],⟨areaIndex (4,5,8),true,(104657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[513, 16, 545, 47, 567, 25, 30],⟨areaIndex (0,5,7),true,(4993/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[510, 4, 44, 539, 3, 10],⟨areaIndex (1,5,7),true,(109611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[511, 5, 45, 540, 542, 533, 6],⟨areaIndex (3,7,9),true,(66417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[511, 20, 0, 18, 13, 5, 550],⟨areaIndex (1,2,7),true,(102161/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[37, 525, 27, 4, 12, 6, 0],⟨areaIndex (1,2,8),true,(56119/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(56119/200000)⟩, ⟨areaIndex (1,2,7),true,(102161/500000)⟩, ⟨areaIndex (3,7,9),true,(66417/500000)⟩,
   ⟨areaIndex (1,5,7),true,(109611/500000)⟩, ⟨areaIndex (0,5,7),true,(4993/50000)⟩, ⟨areaIndex (4,5,8),true,(104657/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(59501/200000)⟩, ⟨areaIndex (1,2,5),true,(398989/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(13577/31250)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(4993/50000)⟩, ⟨areaIndex (0,7,9),true,(180451/1000000)⟩, ⟨areaIndex (1,2,3),true,(398989/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(460287/1000000)⟩, ⟨areaIndex (1,2,5),true,(398989/1000000)⟩, ⟨areaIndex (1,2,7),true,(102161/500000)⟩,
   ⟨areaIndex (1,2,8),true,(56119/200000)⟩, ⟨areaIndex (1,3,4),false,(321957/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(39853/100000)⟩, ⟨areaIndex (1,5,7),true,(109611/500000)⟩, ⟨areaIndex (1,7,8),true,(135067/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(59501/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(28959/100000)⟩, ⟨areaIndex (3,7,9),true,(66417/500000)⟩, ⟨areaIndex (3,8,9),true,(318751/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72889/250000)⟩, ⟨areaIndex (4,5,8),true,(104657/1000000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (5,7,9),true,(40837/250000)⟩, ⟨areaIndex (5,8,9),true,(166189/1000000)⟩]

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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmpStage0
