module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(12926/15625)), ((21139/200000),(538391/1000000)), ((448881/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((49603/200000),(181481/250000)), ((212863/1000000),(661329/1000000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(580327/1000000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,4),false,(431194351/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (431194351/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 7 1 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 7 1 3 4 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,4,8,9)

def clause12 : Clause := [(relation12.index facts false).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-105741/100000),[(1,3,4)]), ((-105741/100000),[(1,4,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 4 1 2 9 3 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(1,3,4),(0,1,3)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(0,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation25 : Relation := .fan (0,1,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,4,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,4,9) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,5,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (4,5,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (5,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,3,5,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 7 0 1 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 4 7 1 2 3 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 2 3 5 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 5 9 0 3 4 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 9 2 3 4 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 9 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,4,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,3,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (3,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (3,5,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((1),[(1,3,4),(3,4,5)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(1,3,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 5)
        (c := 0) (d := 1) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .fan (0,2,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,4,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,4,5,8,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨9,2,3,4,7⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 7 3 4 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 3 8 0 4 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 4 8 0 3 5 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 7 9 0 2 5 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,3,4,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,4,7,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,7,8,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def terms66 : SignedPoly := [((1),[(3,4,5),(3,4,7)]), ((-1023/1000),[(3,4,5)]), ((1023/1000),[(4,5,7)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms67 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms68 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .fan (0,3,4) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 3 7 0 1 2 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 4 8 2 3 7 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 7 9 1 2 5 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (2,3,5,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (2,4,5,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,4,9) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (2,3,5) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (3,4,7) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨3,4,5,7,8⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 1 7 3 4 8 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 7 9 1 2 3 5

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (1,3,7,8)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (1,4,7,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,7,8,9)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (3,4,7,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def terms87 : SignedPoly := [((-1),[(1,4,9),(4,5,9)]), ((1023/1000),[(1,4,9)]), ((-1023/1000),[(1,5,9)])]

def clause87 : Clause := [(terms87.index facts).getD []]

theorem clause87_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause87).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms87 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms87,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation88 : Relation := .six 3 5 2 4 7 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 3 8 2 4 7 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (4,5,7,9)

def clause90 : Clause := [(relation90.index facts false).getD []]

def terms91 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause91 : Clause := [(terms91.index facts).getD []]

theorem clause91_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause91).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms91 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms91,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation92 : Relation := .fan (1,3,8) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨4,1,3,5,7⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   clause66_holds S hs,
   clause67_holds S hs,
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   clause87_holds S hs,
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   clause91_holds S hs,
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 38, 20],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[46, 38, 43, 42, 4],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 21, 43, 32, 4],⟨areaIndex (1,3,9),true,(4303/40000)⟩⟩, .regular ⟨.polynomial 3,[35, 21, 34, 23, 4],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 26, 54, 45, 12],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 5,[46, 17, 41, 25, 5],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 28, 56, 46, 10],⟨areaIndex (0,3,5),true,(5503/50000)⟩⟩, .regular ⟨.polynomial 7,[45, 19, 40, 27, 6],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 56, 30, 67, 3, 60, 13],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩, .regular ⟨.polynomial 9,[50, 33, 28, 53, 6, 37, 12],⟨areaIndex (2,3,7),true,(11237/100000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 4, 30],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩, .regular ⟨.polynomial 11,[7, 38, 31],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (1,3,8),false,(335459/500000)⟩, ⟨areaIndex (2,3,7),true,(11237/100000)⟩,
   ⟨areaIndex (0,4,7),true,(101791/1000000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (0,3,5),true,(5503/50000)⟩,
   ⟨areaIndex (1,4,8),true,(130387/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (1,3,9),true,(4303/40000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 4, 24],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 13,[66],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 13,[76],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 14,[56],⟨areaIndex (0,1,4),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 15,[30],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (4,5,9),false,(297391/500000)⟩⟩,
   .regular ⟨.polynomial 16,[40],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩, .support 17 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (105741/100000)⟩ [60, 2] ⟨areaIndex (1,4,9),true,(299461/1000000)⟩,
   .support 18 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [41, 21] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, .support 19 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [42, 4] ⟨areaIndex (4,7,9),true,(115053/1000000)⟩,
   .regular ⟨.polynomial 20,[20],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 21,[45],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (4,7,9),true,(115053/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (1,4,9),true,(299461/1000000)⟩, ⟨areaIndex (3,5,9),false,(601137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(297391/500000)⟩, ⟨areaIndex (3,4,9),false,(601137/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[12],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 22,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[35, 54, 17, 82, 77, 56, 13],⟨areaIndex (3,7,9),true,(134577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[34, 0, 73, 79, 77, 49, 41],⟨areaIndex (4,5,7),true,(136951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[35, 1, 74, 80, 75, 46, 38],⟨areaIndex (5,7,8),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[35, 49, 23, 67, 89, 22, 79],⟨areaIndex (0,5,8),true,(95487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[36, 50, 24, 68, 27, 17],⟨areaIndex (3,8,9),true,(10021/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[20, 47, 66, 70, 92, 84, 80],⟨areaIndex (0,4,7),true,(60271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[21, 48, 67, 71, 92, 25, 2],⟨areaIndex (0,5,7),true,(95709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[22, 49, 68, 72, 74, 27],⟨areaIndex (1,4,7),true,(114273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[10, 13, 60, 24, 8, 35],⟨areaIndex (3,4,7),false,(303327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 7, 61, 63, 65, 22, 52],⟨areaIndex (3,7,9),true,(35757/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(35757/250000)⟩, ⟨areaIndex (3,4,7),false,(303327/500000)⟩, ⟨areaIndex (1,4,7),true,(114273/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(95709/1000000)⟩, ⟨areaIndex (0,4,7),true,(60271/500000)⟩, ⟨areaIndex (3,8,9),true,(10021/100000)⟩,
   ⟨areaIndex (0,5,8),true,(95487/1000000)⟩, ⟨areaIndex (5,7,8),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(136951/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(134577/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[11, 8, 62, 64, 59, 48, 46],⟨areaIndex (7,8,9),true,(58797/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[38, 52, 55, 57, 25, 68],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[39, 53, 56, 58, 19, 20],⟨areaIndex (5,8,9),false,(252201/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 52, 55, 59, 32, 89, 6],⟨areaIndex (0,5,8),true,(9603/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[23, 52, 9, 60, 46, 37],⟨areaIndex (1,3,8),false,(600953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[24, 53, 10, 61, 82, 21],⟨areaIndex (1,4,8),true,(30739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[25, 54, 11, 62, 32, 70, 66],⟨areaIndex (2,7,8),true,(23999/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[24, 54, 7, 22, 105, 103, 101],⟨areaIndex (0,1,7),true,(4871/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[5, 7, 55, 15, 101, 99, 98],⟨areaIndex (0,2,7),true,(63647/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[6, 8, 56, 16, 22, 88, 87],⟨areaIndex (1,2,7),true,(129201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,5, true⟩,[7, 9, 57, 17, 64, 27],⟨areaIndex (3,5,7),false,(20813/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,9, false⟩,[8, 10, 58, 18, 29, 59],⟨areaIndex (4,7,9),false,(66479/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(66479/200000)⟩, ⟨areaIndex (3,5,7),false,(20813/62500)⟩, ⟨areaIndex (1,2,7),true,(129201/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(63647/500000)⟩, ⟨areaIndex (0,1,7),true,(4871/40000)⟩, ⟨areaIndex (2,7,8),true,(23999/250000)⟩,
   ⟨areaIndex (1,4,8),true,(30739/200000)⟩, ⟨areaIndex (1,3,8),false,(600953/1000000)⟩, ⟨areaIndex (0,5,8),true,(9603/100000)⟩,
   ⟨areaIndex (5,8,9),false,(252201/500000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (7,8,9),true,(58797/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 23 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [89, 34] ⟨areaIndex (0,3,4),true,(153131/500000)⟩, .support 24 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [90, 32] ⟨areaIndex (1,4,9),true,(370721/1000000)⟩,
   .regular ⟨.polynomial 25,[6, 102, 89],⟨areaIndex (0,1,3),true,(12311/40000)⟩⟩, .regular ⟨.polynomial 26,[6, 103, 41],⟨areaIndex (0,2,3),true,(41583/125000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 20, 80],⟨areaIndex (0,2,4),true,(85209/250000)⟩⟩, .regular ⟨.polynomial 28,[21, 99, 31],⟨areaIndex (0,4,9),true,(65719/200000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 20, 82],⟨areaIndex (1,2,4),true,(168237/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 90, 12],⟨areaIndex (1,2,8),true,(318197/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[91, 90, 19],⟨areaIndex (1,8,9),true,(151797/500000)⟩⟩, .regular ⟨.polynomial 32,[19, 84, 77],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 33,[86, 84, 30],⟨areaIndex (2,4,5),true,(322951/1000000)⟩⟩, .regular ⟨.polynomial 34,[79, 28, 71],⟨areaIndex (3,4,9),true,(28621/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(28621/100000)⟩, ⟨areaIndex (2,4,5),true,(322951/1000000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩,
   ⟨areaIndex (1,8,9),true,(151797/500000)⟩, ⟨areaIndex (1,2,8),true,(318197/1000000)⟩, ⟨areaIndex (1,2,4),true,(168237/500000)⟩,
   ⟨areaIndex (0,4,9),true,(65719/200000)⟩, ⟨areaIndex (0,2,4),true,(85209/250000)⟩, ⟨areaIndex (0,2,3),true,(41583/125000)⟩,
   ⟨areaIndex (0,1,3),true,(12311/40000)⟩, ⟨areaIndex (1,4,9),true,(370721/1000000)⟩, ⟨areaIndex (0,3,4),true,(153131/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[39, 24, 71],⟨areaIndex (3,5,9),true,(71149/200000)⟩⟩, .regular ⟨.polynomial 36,[33, 39, 72],⟨areaIndex (4,5,9),true,(86251/250000)⟩⟩,
   .regular ⟨.polynomial 37,[33, 73, 25],⟨areaIndex (5,8,9),true,(325569/1000000)⟩⟩, .regular ⟨.polynomial 38,[126, 113, 123, 10, 47],⟨areaIndex (0,2,5),true,(32963/250000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 114, 124, 15, 48],⟨areaIndex (0,3,5),true,(186619/1000000)⟩⟩, .regular ⟨.polynomial 40,[125, 11, 123, 115, 49],⟨areaIndex (0,5,9),true,(128131/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 63, 108, 107, 69],⟨areaIndex (1,2,3),true,(28161/250000)⟩⟩, .regular ⟨.polynomial 41,[108, 102, 106, 25, 26],⟨areaIndex (1,4,7),true,(8199/62500)⟩⟩,
   .regular ⟨.polynomial 2,[1, 8, 109, 98, 42],⟨areaIndex (1,3,9),true,(16779/125000)⟩⟩, .regular ⟨.polynomial 3,[11, 87, 100, 89, 70],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩,
   .regular ⟨.polynomial 4,[131, 92, 120, 111, 55],⟨areaIndex (1,4,5),true,(130417/1000000)⟩⟩, .regular ⟨.polynomial 5,[112, 83, 21, 91, 54],⟨areaIndex (1,4,8),true,(164719/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(164719/1000000)⟩, ⟨areaIndex (1,4,5),true,(130417/1000000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩,
   ⟨areaIndex (1,3,9),true,(16779/125000)⟩, ⟨areaIndex (1,4,7),true,(8199/62500)⟩, ⟨areaIndex (1,2,3),true,(28161/250000)⟩,
   ⟨areaIndex (0,5,9),true,(128131/1000000)⟩, ⟨areaIndex (0,3,5),true,(186619/1000000)⟩, ⟨areaIndex (0,2,5),true,(32963/250000)⟩,
   ⟨areaIndex (5,8,9),true,(325569/1000000)⟩, ⟨areaIndex (4,5,9),true,(86251/250000)⟩, ⟨areaIndex (3,5,9),true,(71149/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[94, 84, 92, 10, 55],⟨areaIndex (4,5,8),true,(96537/1000000)⟩⟩, .regular ⟨.polynomial 7,[111, 85, 16, 93, 72],⟨areaIndex (3,8,9),true,(51867/500000)⟩⟩,
   .regular ⟨.polynomial 43,[104, 12, 99, 14, 55],⟨areaIndex (2,4,9),true,(97653/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 127, 125, 114, 135, 96, 28],⟨areaIndex (0,1,4),true,(140311/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 128, 126, 115, 136, 97, 60],⟨areaIndex (3,5,7),true,(30539/200000)⟩⟩, .regular ⟨.polynomial 45,[107, 9, 8, 105, 119, 98, 29],⟨areaIndex (1,2,3),true,(476/3125)⟩⟩,
   .regular ⟨.polynomial 46,[109, 90, 103, 98, 108, 5, 59],⟨areaIndex (2,4,8),true,(3747/40000)⟩⟩, .regular ⟨.polynomial 47,[30, 90, 100, 13, 131, 17, 60],⟨areaIndex (0,4,7),true,(160223/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 91, 101, 105, 108, 19, 62],⟨areaIndex (2,3,7),true,(73037/500000)⟩⟩, .regular ⟨.polynomial 49,[29, 92, 16, 105, 17, 45, 57],⟨areaIndex (0,7,9),true,(93137/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[37, 2, 110],⟨areaIndex (0,2,4),true,(380517/1000000)⟩⟩, .regular ⟨.polynomial 51,[135, 1, 47],⟨areaIndex (0,3,9),true,(65833/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(65833/200000)⟩, ⟨areaIndex (0,2,4),true,(380517/1000000)⟩, ⟨areaIndex (0,7,9),true,(93137/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(73037/500000)⟩, ⟨areaIndex (0,4,7),true,(160223/1000000)⟩, ⟨areaIndex (2,4,8),true,(3747/40000)⟩,
   ⟨areaIndex (1,2,3),true,(476/3125)⟩, ⟨areaIndex (3,5,7),true,(30539/200000)⟩, ⟨areaIndex (0,1,4),true,(140311/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(97653/1000000)⟩, ⟨areaIndex (3,8,9),true,(51867/500000)⟩, ⟨areaIndex (4,5,8),true,(96537/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[14, 5, 104],⟨areaIndex (2,3,4),true,(300599/1000000)⟩⟩, .regular ⟨.polynomial 52,[105, 103, 12],⟨areaIndex (3,4,5),true,(282537/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[106, 12, 98],⟨areaIndex (3,4,9),true,(144867/500000)⟩⟩, .regular ⟨.polynomial 53,[10, 51, 98],⟨areaIndex (3,5,9),true,(388723/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[39],⟨areaIndex (0,1,3),false,(346869/500000)⟩⟩, .regular ⟨.polynomial 13,[38],⟨areaIndex (0,3,4),false,(27689/40000)⟩⟩,
   .regular ⟨.polynomial 14,[14],⟨areaIndex (1,3,4),false,(859689/1000000)⟩⟩, .regular ⟨.polynomial 15,[29],⟨areaIndex (3,4,9),false,(535133/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (4,5,9),false,(590403/1000000)⟩⟩, .regular ⟨.polynomial 16,[7],⟨areaIndex (3,5,9),false,(747/1250)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (3,4,5),false,(245707/500000)⟩⟩, .support 19 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [116, 3] ⟨areaIndex (4,7,9),true,(66527/500000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(66527/500000)⟩, ⟨areaIndex (3,4,5),false,(245707/500000)⟩, ⟨areaIndex (3,5,9),false,(747/1250)⟩,
   ⟨areaIndex (4,5,9),false,(590403/1000000)⟩, ⟨areaIndex (3,4,9),false,(535133/1000000)⟩, ⟨areaIndex (1,3,4),false,(859689/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(27689/40000)⟩, ⟨areaIndex (0,1,3),false,(346869/500000)⟩, ⟨areaIndex (3,5,9),true,(388723/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(144867/500000)⟩, ⟨areaIndex (3,4,5),true,(282537/1000000)⟩, ⟨areaIndex (2,3,4),true,(300599/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[18],⟨areaIndex (1,2,5),true,(476/3125)⟩⟩, .regular ⟨.polynomial 21,[11],⟨areaIndex (2,3,5),false,(717463/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13],⟨areaIndex (2,4,5),false,(699401/1000000)⟩⟩, .regular ⟨.polynomial 22,[40],⟨areaIndex (2,3,4),false,(677049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[109, 128, 20, 55, 16, 130, 13],⟨areaIndex (3,7,9),true,(148543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[108, 0, 19, 153, 151, 15, 39],⟨areaIndex (4,5,7),true,(363/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[109, 1, 20, 154, 62, 120, 39],⟨areaIndex (5,7,8),true,(121049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[12, 124, 35, 142, 145, 133, 28],⟨areaIndex (2,7,9),true,(93503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[13, 124, 32, 142, 164, 39, 154],⟨areaIndex (0,5,8),true,(110937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[14, 125, 33, 143, 147, 135, 30],⟨areaIndex (2,8,9),true,(9451/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[65, 122, 141, 145, 166, 41, 1],⟨areaIndex (0,5,7),true,(110263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 5, 133, 135, 137, 20, 19],⟨areaIndex (3,7,9),true,(79241/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(79241/500000)⟩, ⟨areaIndex (0,5,7),true,(110263/1000000)⟩, ⟨areaIndex (2,8,9),true,(9451/100000)⟩,
   ⟨areaIndex (0,5,8),true,(110937/1000000)⟩, ⟨areaIndex (2,7,9),true,(93503/1000000)⟩, ⟨areaIndex (5,7,8),true,(121049/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(363/2500)⟩, ⟨areaIndex (3,7,9),true,(148543/1000000)⟩, ⟨areaIndex (2,3,4),false,(677049/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(699401/1000000)⟩, ⟨areaIndex (2,3,5),false,(717463/1000000)⟩, ⟨areaIndex (1,2,5),true,(476/3125)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[9, 6, 134, 136, 2, 120, 45],⟨areaIndex (7,8,9),true,(62119/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[14, 36, 127, 129, 161, 29, 2],⟨areaIndex (0,7,8),true,(27247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[15, 37, 128, 130, 25, 141],⟨areaIndex (2,3,8),true,(135609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[16, 38, 129, 131, 13, 12],⟨areaIndex (2,5,8),false,(289133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[17, 39, 130, 132, 25, 24],⟨areaIndex (3,8,9),true,(128397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[18, 40, 131, 133, 19, 20],⟨areaIndex (5,8,9),false,(483143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[22, 126, 1, 134, 49, 164, 48],⟨areaIndex (0,5,8),true,(923/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[23, 127, 2, 135, 24, 46],⟨areaIndex (1,3,8),false,(537553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[24, 128, 3, 136, 157, 66],⟨areaIndex (1,4,8),true,(46259/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[25, 129, 4, 137, 36, 145, 13],⟨areaIndex (2,7,8),true,(102311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,4,5, false⟩,[26, 130, 5, 138, 32, 56],⟨areaIndex (4,5,8),true,(109059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[25, 130, 11, 42, 68, 179, 177],⟨areaIndex (0,1,7),true,(126423/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(126423/1000000)⟩, ⟨areaIndex (4,5,8),true,(109059/1000000)⟩, ⟨areaIndex (2,7,8),true,(102311/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(46259/250000)⟩, ⟨areaIndex (1,3,8),false,(537553/1000000)⟩, ⟨areaIndex (0,5,8),true,(923/8000)⟩,
   ⟨areaIndex (5,8,9),false,(483143/1000000)⟩, ⟨areaIndex (3,8,9),true,(128397/1000000)⟩, ⟨areaIndex (2,5,8),false,(289133/500000)⟩,
   ⟨areaIndex (2,3,8),true,(135609/1000000)⟩, ⟨areaIndex (0,7,8),true,(27247/250000)⟩, ⟨areaIndex (7,8,9),true,(62119/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[26, 131, 12, 43, 25, 28],⟨areaIndex (3,4,7),false,(440261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[27, 132, 13, 44, 27],⟨areaIndex (3,7,9),false,(70381/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[28, 133, 14, 45, 35, 29],⟨areaIndex (4,7,9),false,(151289/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[30, 134, 27, 21, 40, 59, 177],⟨areaIndex (0,2,7),true,(29409/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[10, 15, 135, 21, 27, 68, 166],⟨areaIndex (1,2,7),true,(151601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,5, true⟩,[11, 16, 136, 22, 143, 31],⟨areaIndex (3,5,7),false,(310997/1000000)⟩⟩,
   .support 23 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [167, 37] ⟨areaIndex (0,3,4),true,(320923/1000000)⟩, .support 54 ⟨areaIndex (1,3,4), areaIndex (3,4,5), areaIndex (1,3,5), (20164/15625)⟩ [168, 32] ⟨areaIndex (1,3,5),true,(13429/31250)⟩,
   .support 24 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [169, 36] ⟨areaIndex (1,4,9),true,(406217/1000000)⟩, .regular ⟨.polynomial 25,[9, 181, 168],⟨areaIndex (0,1,3),true,(312423/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 50, 158],⟨areaIndex (0,2,4),true,(100067/250000)⟩⟩, .regular ⟨.polynomial 55,[7, 21, 13],⟨areaIndex (0,2,8),true,(44793/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(44793/125000)⟩, ⟨areaIndex (0,2,4),true,(100067/250000)⟩, ⟨areaIndex (0,1,3),true,(312423/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(406217/1000000)⟩, ⟨areaIndex (1,3,5),true,(13429/31250)⟩, ⟨areaIndex (0,3,4),true,(320923/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(310997/1000000)⟩, ⟨areaIndex (1,2,7),true,(151601/1000000)⟩, ⟨areaIndex (0,2,7),true,(29409/200000)⟩,
   ⟨areaIndex (4,7,9),false,(151289/500000)⟩, ⟨areaIndex (3,7,9),false,(70381/200000)⟩, ⟨areaIndex (3,4,7),false,(440261/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[52, 50, 36],⟨areaIndex (0,4,9),true,(193207/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 168, 15],⟨areaIndex (1,2,8),true,(10841/31250)⟩⟩,
   .regular ⟨.polynomial 32,[23, 55, 154],⟨areaIndex (2,3,4),true,(80571/250000)⟩⟩, .regular ⟨.polynomial 33,[163, 161, 33],⟨areaIndex (2,4,5),true,(207/625)⟩⟩,
   .regular ⟨.polynomial 56,[156, 154, 17],⟨areaIndex (3,4,5),true,(295059/1000000)⟩⟩, .regular ⟨.polynomial 34,[157, 24, 149],⟨areaIndex (3,4,9),true,(314397/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[61, 30, 149],⟨areaIndex (3,5,9),true,(404177/1000000)⟩⟩, .regular ⟨.polynomial 36,[37, 43, 150],⟨areaIndex (4,5,9),true,(185627/500000)⟩⟩,
   .regular ⟨.polynomial 37,[37, 151, 31],⟨areaIndex (5,8,9),true,(338287/1000000)⟩⟩, .regular ⟨.polynomial 38,[204, 191, 201, 10, 125],⟨areaIndex (0,2,5),true,(74957/500000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 192, 202, 15, 126],⟨areaIndex (0,3,5),true,(192487/1000000)⟩⟩, .regular ⟨.polynomial 40,[203, 10, 201, 193, 127],⟨areaIndex (0,5,9),true,(18213/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(18213/125000)⟩, ⟨areaIndex (0,3,5),true,(192487/1000000)⟩, ⟨areaIndex (0,2,5),true,(74957/500000)⟩,
   ⟨areaIndex (5,8,9),true,(338287/1000000)⟩, ⟨areaIndex (4,5,9),true,(185627/500000)⟩, ⟨areaIndex (3,5,9),true,(404177/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(314397/1000000)⟩, ⟨areaIndex (3,4,5),true,(295059/1000000)⟩, ⟨areaIndex (2,4,5),true,(207/625)⟩,
   ⟨areaIndex (2,3,4),true,(80571/250000)⟩, ⟨areaIndex (1,2,8),true,(10841/31250)⟩, ⟨areaIndex (0,4,9),true,(193207/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[185, 179, 183, 27, 28],⟨areaIndex (1,4,7),true,(76039/500000)⟩⟩, .regular ⟨.polynomial 2,[67, 7, 186, 175, 45],⟨areaIndex (1,3,9),true,(8303/50000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 164, 177, 166, 51],⟨areaIndex (2,3,8),true,(139713/1000000)⟩⟩, .regular ⟨.polynomial 57,[167, 8, 9, 165, 52],⟨areaIndex (3,8,9),true,(135989/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 11, 198, 189, 58],⟨areaIndex (1,4,5),true,(30609/200000)⟩⟩, .regular ⟨.polynomial 5,[190, 161, 20, 169, 57],⟨areaIndex (1,4,8),true,(38241/200000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 162, 170, 10, 58],⟨areaIndex (4,5,8),true,(115797/1000000)⟩⟩, .regular ⟨.polynomial 58,[181, 55, 47, 13, 29],⟨areaIndex (2,4,9),true,(118699/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 48, 13, 180, 14, 178, 59],⟨areaIndex (2,3,7),true,(79959/500000)⟩⟩, .regular ⟨.polynomial 44,[4, 205, 203, 192, 213, 174, 27],⟨areaIndex (0,1,4),true,(9813/62500)⟩⟩,
   .regular ⟨.polynomial 44,[5, 206, 204, 193, 214, 175, 138],⟨areaIndex (3,5,7),true,(39893/250000)⟩⟩, .regular ⟨.polynomial 60,[205, 7, 11, 175, 22, 173, 62],⟨areaIndex (0,3,8),true,(105239/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(105239/1000000)⟩, ⟨areaIndex (3,5,7),true,(39893/250000)⟩, ⟨areaIndex (0,1,4),true,(9813/62500)⟩,
   ⟨areaIndex (2,3,7),true,(79959/500000)⟩, ⟨areaIndex (2,4,9),true,(118699/1000000)⟩, ⟨areaIndex (4,5,8),true,(115797/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(38241/200000)⟩, ⟨areaIndex (1,4,5),true,(30609/200000)⟩, ⟨areaIndex (3,8,9),true,(135989/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(139713/1000000)⟩, ⟨areaIndex (1,3,9),true,(8303/50000)⟩, ⟨areaIndex (1,4,7),true,(76039/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[186, 11, 10, 184, 198, 177, 33],⟨areaIndex (1,2,3),true,(36707/200000)⟩⟩, .regular ⟨.polynomial 61,[14, 170, 50, 177, 209, 6, 31],⟨areaIndex (0,4,8),true,(125161/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[189, 170, 183, 178, 188, 7, 64],⟨areaIndex (2,4,8),true,(97227/1000000)⟩⟩, .regular ⟨.polynomial 47,[32, 170, 180, 15, 211, 19, 65],⟨areaIndex (0,4,7),true,(87871/500000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 51, 45, 56, 28, 171, 48],⟨areaIndex (0,7,9),true,(54247/500000)⟩⟩, .regular ⟨.polynomial 63,[5, 3, 181],⟨areaIndex (0,3,4),true,(1617/5000)⟩⟩,
   .regular ⟨.polynomial 64,[2, 1, 66],⟨areaIndex (0,4,9),true,(41729/100000)⟩⟩, .regular ⟨.polynomial 65,[53, 2, 54],⟨areaIndex (0,8,9),true,(8543/25000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 5, 184],⟨areaIndex (2,3,4),true,(16497/50000)⟩⟩, .regular ⟨.polynomial 52,[185, 183, 14],⟨areaIndex (3,4,5),true,(301797/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[186, 18, 178],⟨areaIndex (3,4,9),true,(321989/1000000)⟩⟩, .regular ⟨.polynomial 53,[12, 59, 178],⟨areaIndex (3,5,9),true,(205527/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(205527/500000)⟩, ⟨areaIndex (3,4,9),true,(321989/1000000)⟩, ⟨areaIndex (3,4,5),true,(301797/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(16497/50000)⟩, ⟨areaIndex (0,8,9),true,(8543/25000)⟩, ⟨areaIndex (0,4,9),true,(41729/100000)⟩,
   ⟨areaIndex (0,3,4),true,(1617/5000)⟩, ⟨areaIndex (0,7,9),true,(54247/500000)⟩, ⟨areaIndex (0,4,7),true,(87871/500000)⟩,
   ⟨areaIndex (2,4,8),true,(97227/1000000)⟩, ⟨areaIndex (0,4,8),true,(125161/1000000)⟩, ⟨areaIndex (1,2,3),true,(36707/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[38],⟨areaIndex (0,3,4),false,(687577/1000000)⟩⟩, .regular ⟨.polynomial 14,[15],⟨areaIndex (1,3,4),false,(52687/62500)⟩⟩,
   .regular ⟨.polynomial 15,[30],⟨areaIndex (3,4,9),false,(508883/1000000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (4,5,9),false,(139537/250000)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (3,5,9),false,(28917/50000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (3,4,5),false,(469083/1000000)⟩⟩,
   .support 66 ⟨areaIndex (3,4,5), areaIndex (3,4,7), areaIndex (4,5,7), (1023/1000)⟩ [8, 53] ⟨areaIndex (4,5,7),true,(85957/500000)⟩, .support 67 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [47, 2] ⟨areaIndex (1,5,9),true,(93393/500000)⟩,
   .support 19 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [197, 5] ⟨areaIndex (4,7,9),true,(140213/1000000)⟩, .support 68 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [10, 56] ⟨areaIndex (3,7,9),true,(22927/125000)⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (1,2,5),true,(36707/200000)⟩⟩, .regular ⟨.polynomial 21,[13],⟨areaIndex (2,3,5),false,(698203/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(698203/1000000)⟩, ⟨areaIndex (1,2,5),true,(36707/200000)⟩, ⟨areaIndex (3,7,9),true,(22927/125000)⟩,
   ⟨areaIndex (4,7,9),true,(140213/1000000)⟩, ⟨areaIndex (1,5,9),true,(93393/500000)⟩, ⟨areaIndex (4,5,7),true,(85957/500000)⟩,
   ⟨areaIndex (3,4,5),false,(469083/1000000)⟩, ⟨areaIndex (3,5,9),false,(28917/50000)⟩, ⟨areaIndex (4,5,9),false,(139537/250000)⟩,
   ⟨areaIndex (3,4,9),false,(508883/1000000)⟩, ⟨areaIndex (1,3,4),false,(52687/62500)⟩, ⟨areaIndex (0,3,4),false,(687577/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[15],⟨areaIndex (2,4,5),false,(33503/50000)⟩⟩, .regular ⟨.polynomial 22,[45],⟨areaIndex (2,3,4),false,(418/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[189, 4, 21, 234, 67, 200, 41],⟨areaIndex (5,7,8),true,(63597/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[13, 204, 38, 222, 225, 213, 31],⟨areaIndex (2,7,9),true,(19167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[14, 204, 34, 222, 244, 41, 234],⟨areaIndex (0,5,8),true,(23113/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[15, 205, 35, 223, 227, 215, 33],⟨areaIndex (2,8,9),true,(20301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[70, 202, 221, 225, 246, 43, 1],⟨areaIndex (0,5,7),true,(22823/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[6, 12, 213, 215, 1, 199, 46],⟨areaIndex (7,8,9),true,(64613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[14, 37, 206, 208, 240, 28, 1],⟨areaIndex (0,7,8),true,(11359/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[15, 38, 207, 209, 24, 220],⟨areaIndex (2,3,8),true,(73941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[16, 39, 208, 210, 10, 9],⟨areaIndex (2,5,8),false,(554199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[17, 40, 209, 211, 24, 23],⟨areaIndex (3,8,9),true,(36333/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(36333/250000)⟩, ⟨areaIndex (2,5,8),false,(554199/1000000)⟩, ⟨areaIndex (2,3,8),true,(73941/500000)⟩,
   ⟨areaIndex (0,7,8),true,(11359/100000)⟩, ⟨areaIndex (7,8,9),true,(64613/500000)⟩, ⟨areaIndex (0,5,7),true,(22823/200000)⟩,
   ⟨areaIndex (2,8,9),true,(20301/200000)⟩, ⟨areaIndex (0,5,8),true,(23113/200000)⟩, ⟨areaIndex (2,7,9),true,(19167/200000)⟩,
   ⟨areaIndex (5,7,8),true,(63597/500000)⟩, ⟨areaIndex (2,3,4),false,(418/625)⟩, ⟨areaIndex (2,4,5),false,(33503/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[18, 41, 210, 212, 19, 20],⟨areaIndex (5,8,9),false,(114919/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[22, 205, 1, 213, 31, 30],⟨areaIndex (0,4,8),true,(135363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[23, 206, 2, 214, 51, 244, 50],⟨areaIndex (0,5,8),true,(120813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[24, 207, 3, 215, 25, 49],⟨areaIndex (1,3,8),false,(252263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[25, 208, 4, 216, 237, 67],⟨areaIndex (1,4,8),true,(50267/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[26, 209, 5, 217, 69, 48, 21],⟨areaIndex (1,5,8),true,(8391/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[27, 210, 6, 218, 45, 226, 14],⟨areaIndex (2,7,8),true,(105747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,4,5, false⟩,[28, 211, 7, 219, 33, 59],⟨areaIndex (4,5,8),true,(61501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[27, 211, 22, 45, 70, 260, 258],⟨areaIndex (0,1,7),true,(32071/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[28, 212, 23, 46, 21, 231],⟨areaIndex (2,3,7),false,(2941/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[29, 213, 24, 47, 29],⟨areaIndex (3,7,9),false,(40721/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[30, 214, 25, 48, 36, 31],⟨areaIndex (4,7,9),false,(262617/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(262617/1000000)⟩, ⟨areaIndex (3,7,9),false,(40721/125000)⟩, ⟨areaIndex (2,3,7),false,(2941/8000)⟩,
   ⟨areaIndex (0,1,7),true,(32071/250000)⟩, ⟨areaIndex (4,5,8),true,(61501/500000)⟩, ⟨areaIndex (2,7,8),true,(105747/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(8391/40000)⟩, ⟨areaIndex (1,4,8),true,(50267/250000)⟩, ⟨areaIndex (1,3,8),false,(252263/500000)⟩,
   ⟨areaIndex (0,5,8),true,(120813/1000000)⟩, ⟨areaIndex (0,4,8),true,(135363/1000000)⟩, ⟨areaIndex (5,8,9),false,(114919/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[32, 215, 27, 29, 30, 33],⟨areaIndex (3,4,7),false,(207047/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[12, 17, 216, 22, 63, 73, 259],⟨areaIndex (0,2,7),true,(162683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,9, false⟩,[13, 18, 217, 23, 62, 42],⟨areaIndex (0,7,9),true,(6881/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[14, 19, 218, 24, 28, 73, 249],⟨areaIndex (1,2,7),true,(84911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,5, true⟩,[15, 20, 219, 25, 226, 35],⟨areaIndex (3,5,7),false,(69983/250000)⟩⟩, .support 24 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [250, 38] ⟨areaIndex (1,4,9),true,(210167/500000)⟩,
   .regular ⟨.polynomial 25,[9, 262, 249],⟨areaIndex (0,1,3),true,(78571/250000)⟩⟩, .regular ⟨.polynomial 26,[5, 263, 58],⟨areaIndex (0,2,3),true,(415601/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 52, 240],⟨areaIndex (0,2,4),true,(17257/40000)⟩⟩, .regular ⟨.polynomial 55,[7, 24, 14],⟨areaIndex (0,2,8),true,(19101/50000)⟩⟩,
   .regular ⟨.polynomial 69,[58, 20, 234],⟨areaIndex (0,3,4),true,(166801/500000)⟩⟩, .regular ⟨.polynomial 28,[55, 8, 38],⟨areaIndex (0,4,9),true,(426051/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(426051/1000000)⟩, ⟨areaIndex (0,3,4),true,(166801/500000)⟩, ⟨areaIndex (0,2,8),true,(19101/50000)⟩,
   ⟨areaIndex (0,2,4),true,(17257/40000)⟩, ⟨areaIndex (0,2,3),true,(415601/1000000)⟩, ⟨areaIndex (0,1,3),true,(78571/250000)⟩,
   ⟨areaIndex (1,4,9),true,(210167/500000)⟩, ⟨areaIndex (3,5,7),false,(69983/250000)⟩, ⟨areaIndex (1,2,7),true,(84911/500000)⟩,
   ⟨areaIndex (0,7,9),true,(6881/62500)⟩, ⟨areaIndex (0,2,7),true,(162683/1000000)⟩, ⟨areaIndex (3,4,7),false,(207047/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[8, 251, 17],⟨areaIndex (1,2,8),true,(368569/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 58, 237],⟨areaIndex (2,3,4),true,(338109/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[238, 236, 18],⟨areaIndex (3,4,5),true,(154501/500000)⟩⟩, .regular ⟨.polynomial 34,[239, 27, 231],⟨areaIndex (3,4,9),true,(82833/250000)⟩⟩,
   .regular ⟨.polynomial 35,[65, 42, 231],⟨areaIndex (3,5,9),true,(108997/250000)⟩⟩, .regular ⟨.polynomial 36,[46, 44, 232],⟨areaIndex (4,5,9),true,(405127/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[39, 233, 34],⟨areaIndex (5,8,9),true,(17471/50000)⟩⟩, .regular ⟨.polynomial 38,[286, 273, 283, 10, 207],⟨areaIndex (0,2,5),true,(19923/125000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 274, 284, 9, 208],⟨areaIndex (0,3,5),true,(98453/500000)⟩⟩, .regular ⟨.polynomial 40,[285, 9, 283, 275, 209],⟨areaIndex (0,5,9),true,(631/4000)⟩⟩,
   .regular ⟨.polynomial 41,[267, 261, 265, 29, 30],⟨areaIndex (1,4,7),true,(164989/1000000)⟩⟩, .regular ⟨.polynomial 2,[70, 7, 268, 257, 45],⟨areaIndex (1,3,9),true,(187429/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(187429/1000000)⟩, ⟨areaIndex (1,4,7),true,(164989/1000000)⟩, ⟨areaIndex (0,5,9),true,(631/4000)⟩,
   ⟨areaIndex (0,3,5),true,(98453/500000)⟩, ⟨areaIndex (0,2,5),true,(19923/125000)⟩, ⟨areaIndex (5,8,9),true,(17471/50000)⟩,
   ⟨areaIndex (4,5,9),true,(405127/1000000)⟩, ⟨areaIndex (3,5,9),true,(108997/250000)⟩, ⟨areaIndex (3,4,9),true,(82833/250000)⟩,
   ⟨areaIndex (3,4,5),true,(154501/500000)⟩, ⟨areaIndex (2,3,4),true,(338109/1000000)⟩, ⟨areaIndex (1,2,8),true,(368569/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 3,[10, 246, 259, 248, 54],⟨areaIndex (2,3,8),true,(74751/500000)⟩⟩, .regular ⟨.polynomial 57,[249, 8, 9, 247, 55],⟨areaIndex (3,8,9),true,(2377/15625)⟩⟩,
   .regular ⟨.polynomial 4,[76, 11, 280, 271, 61],⟨areaIndex (1,4,5),true,(164429/1000000)⟩⟩, .regular ⟨.polynomial 5,[272, 243, 21, 251, 60],⟨areaIndex (1,4,8),true,(3182/15625)⟩⟩,
   .regular ⟨.polynomial 42,[13, 244, 252, 10, 61],⟨areaIndex (4,5,8),true,(130509/1000000)⟩⟩, .regular ⟨.polynomial 70,[261, 244, 49, 58, 29],⟨areaIndex (2,5,7),true,(95669/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[264, 57, 50, 14, 31],⟨areaIndex (2,4,9),true,(137499/1000000)⟩⟩, .regular ⟨.polynomial 59,[16, 51, 14, 263, 15, 1, 63],⟨areaIndex (2,3,7),true,(182493/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[299, 58, 278, 288, 290, 275, 34],⟨areaIndex (0,1,9),true,(93453/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 289, 287, 276, 297, 258, 28],⟨areaIndex (0,1,4),true,(89107/500000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 290, 288, 277, 298, 259, 222],⟨areaIndex (3,5,7),true,(20379/125000)⟩⟩, .regular ⟨.polynomial 60,[289, 9, 13, 259, 23, 257, 67],⟨areaIndex (0,3,8),true,(61311/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(61311/500000)⟩, ⟨areaIndex (3,5,7),true,(20379/125000)⟩, ⟨areaIndex (0,1,4),true,(89107/500000)⟩,
   ⟨areaIndex (0,1,9),true,(93453/1000000)⟩, ⟨areaIndex (2,3,7),true,(182493/1000000)⟩, ⟨areaIndex (2,4,9),true,(137499/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(95669/1000000)⟩, ⟨areaIndex (4,5,8),true,(130509/1000000)⟩, ⟨areaIndex (1,4,8),true,(3182/15625)⟩,
   ⟨areaIndex (1,4,5),true,(164429/1000000)⟩, ⟨areaIndex (3,8,9),true,(2377/15625)⟩, ⟨areaIndex (2,3,8),true,(74751/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[270, 13, 12, 268, 282, 261, 36],⟨areaIndex (1,2,3),true,(111801/500000)⟩⟩, .regular ⟨.polynomial 61,[16, 254, 54, 261, 293, 8, 32],⟨areaIndex (0,4,8),true,(73343/500000)⟩⟩,
   .regular ⟨.polynomial 72,[6, 254, 58, 262, 272, 255, 39],⟨areaIndex (2,4,8),true,(53003/500000)⟩⟩, .regular ⟨.polynomial 47,[28, 254, 264, 17, 295, 21, 70],⟨areaIndex (0,4,7),true,(48723/250000)⟩⟩,
   .regular ⟨.polynomial 49,[32, 255, 19, 60, 20, 66, 64],⟨areaIndex (0,7,9),true,(62127/500000)⟩⟩, .regular ⟨.polynomial 73,[66, 57, 47, 61, 28, 256, 54],⟨areaIndex (1,7,9),true,(3523/25000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 4, 266],⟨areaIndex (0,3,4),true,(90577/250000)⟩⟩, .regular ⟨.polynomial 64,[3, 2, 70],⟨areaIndex (0,4,9),true,(459359/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 5, 268],⟨areaIndex (2,3,4),true,(87127/250000)⟩⟩, .regular ⟨.polynomial 74,[13, 15, 10],⟨areaIndex (2,3,5),true,(220597/500000)⟩⟩,
   .regular ⟨.polynomial 75,[278, 16, 75],⟨areaIndex (2,4,5),true,(360583/1000000)⟩⟩, .regular ⟨.polynomial 52,[271, 269, 18],⟨areaIndex (3,4,5),true,(316509/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(316509/1000000)⟩, ⟨areaIndex (2,4,5),true,(360583/1000000)⟩, ⟨areaIndex (2,3,5),true,(220597/500000)⟩,
   ⟨areaIndex (2,3,4),true,(87127/250000)⟩, ⟨areaIndex (0,4,9),true,(459359/1000000)⟩, ⟨areaIndex (0,3,4),true,(90577/250000)⟩,
   ⟨areaIndex (1,7,9),true,(3523/25000)⟩, ⟨areaIndex (0,7,9),true,(62127/500000)⟩, ⟨areaIndex (0,4,7),true,(48723/250000)⟩,
   ⟨areaIndex (2,4,8),true,(53003/500000)⟩, ⟨areaIndex (0,4,8),true,(73343/500000)⟩, ⟨areaIndex (1,2,3),true,(111801/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[272, 22, 264],⟨areaIndex (3,4,9),true,(21133/62500)⟩⟩, .regular ⟨.polynomial 53,[14, 75, 264],⟨areaIndex (3,5,9),true,(54931/125000)⟩⟩,
   .regular ⟨.polynomial 13,[43],⟨areaIndex (0,3,4),false,(171429/250000)⟩⟩, .regular ⟨.polynomial 14,[17],⟨areaIndex (1,3,4),false,(410893/500000)⟩⟩,
   .regular ⟨.polynomial 15,[34],⟨areaIndex (3,4,9),false,(47501/100000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (4,5,9),false,(542009/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (3,5,9),false,(140907/250000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (3,4,5),false,(440689/1000000)⟩⟩,
   .support 66 ⟨areaIndex (3,4,5), areaIndex (3,4,7), areaIndex (4,5,7), (1023/1000)⟩ [8, 55] ⟨areaIndex (4,5,7),true,(188391/1000000)⟩, .support 19 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [282, 4] ⟨areaIndex (4,7,9),true,(149451/1000000)⟩,
   .support 68 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [9, 57] ⟨areaIndex (3,7,9),true,(201259/1000000)⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (1,2,5),true,(111801/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(111801/500000)⟩, ⟨areaIndex (3,7,9),true,(201259/1000000)⟩, ⟨areaIndex (4,7,9),true,(149451/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(188391/1000000)⟩, ⟨areaIndex (3,4,5),false,(440689/1000000)⟩, ⟨areaIndex (3,5,9),false,(140907/250000)⟩,
   ⟨areaIndex (4,5,9),false,(542009/1000000)⟩, ⟨areaIndex (3,4,9),false,(47501/100000)⟩, ⟨areaIndex (1,3,4),false,(410893/500000)⟩,
   ⟨areaIndex (0,3,4),false,(171429/250000)⟩, ⟨areaIndex (3,5,9),true,(54931/125000)⟩, ⟨areaIndex (3,4,9),true,(21133/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[12],⟨areaIndex (2,3,5),false,(683491/1000000)⟩⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (2,4,5),false,(162873/250000)⟩⟩,
   .regular ⟨.polynomial 22,[15],⟨areaIndex (2,3,4),false,(639417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[274, 4, 22, 319, 72, 285, 44],⟨areaIndex (5,7,8),true,(130407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[12, 289, 41, 307, 310, 298, 33],⟨areaIndex (2,7,9),true,(19607/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[13, 289, 37, 307, 311, 299, 34],⟨areaIndex (2,8,9),true,(108107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[74, 286, 305, 309, 311, 38],⟨areaIndex (1,4,7),true,(20683/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[5, 10, 37, 299, 1, 283, 48],⟨areaIndex (7,8,9),true,(33493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[12, 39, 290, 292, 23, 22],⟨areaIndex (2,3,8),true,(166653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[13, 40, 291, 293, 294, 34],⟨areaIndex (3,7,8),true,(93283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[14, 41, 292, 294, 21, 20],⟨areaIndex (3,8,9),true,(82047/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[15, 42, 293, 295, 16, 17],⟨areaIndex (5,8,9),false,(220061/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(220061/500000)⟩, ⟨areaIndex (3,8,9),true,(82047/500000)⟩, ⟨areaIndex (3,7,8),true,(93283/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(166653/1000000)⟩, ⟨areaIndex (7,8,9),true,(33493/250000)⟩, ⟨areaIndex (1,4,7),true,(20683/125000)⟩,
   ⟨areaIndex (2,8,9),true,(108107/1000000)⟩, ⟨areaIndex (2,7,9),true,(19607/200000)⟩, ⟨areaIndex (5,7,8),true,(130407/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(639417/1000000)⟩, ⟨areaIndex (2,4,5),false,(162873/250000)⟩, ⟨areaIndex (2,3,5),false,(683491/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[19, 288, 1, 296, 29, 28],⟨areaIndex (0,4,8),true,(16087/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[20, 289, 2, 297, 52, 327, 51],⟨areaIndex (0,5,8),true,(6301/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,3,5, false⟩,[21, 290, 3, 298, 18, 24],⟨areaIndex (3,5,8),false,(182091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,3,9, false⟩,[22, 291, 4, 299, 22],⟨areaIndex (3,8,9),false,(28901/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,4,5, false⟩,[23, 292, 5, 300, 28, 58],⟨areaIndex (4,5,8),true,(28257/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[22, 292, 18, 42, 70, 341, 44],⟨areaIndex (0,1,7),true,(129643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[23, 293, 19, 43, 17, 312],⟨areaIndex (2,3,7),false,(34611/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[24, 294, 20, 44, 33, 308],⟨areaIndex (2,5,7),true,(49849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[25, 295, 21, 45, 25],⟨areaIndex (3,7,9),false,(76899/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[26, 296, 22, 46, 32, 27],⟨areaIndex (4,7,9),false,(120003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[28, 297, 24, 25, 26, 29],⟨areaIndex (3,4,7),false,(384043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,8, true⟩,[29, 298, 25, 26, 307, 8, 7],⟨areaIndex (3,7,8),false,(96991/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(96991/500000)⟩, ⟨areaIndex (3,4,7),false,(384043/1000000)⟩, ⟨areaIndex (4,7,9),false,(120003/500000)⟩,
   ⟨areaIndex (3,7,9),false,(76899/250000)⟩, ⟨areaIndex (2,5,7),true,(49849/500000)⟩, ⟨areaIndex (2,3,7),false,(34611/100000)⟩,
   ⟨areaIndex (0,1,7),true,(129643/1000000)⟩, ⟨areaIndex (4,5,8),true,(28257/200000)⟩, ⟨areaIndex (3,8,9),false,(28901/100000)⟩,
   ⟨areaIndex (3,5,8),false,(182091/1000000)⟩, ⟨areaIndex (0,5,8),true,(6301/50000)⟩, ⟨areaIndex (0,4,8),true,(16087/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[12, 16, 299, 20, 64, 74, 342],⟨areaIndex (0,2,7),true,(87139/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,5, true⟩,[13, 17, 300, 21, 307, 30],⟨areaIndex (3,5,7),false,(253313/1000000)⟩⟩,
   .support 54 ⟨areaIndex (1,3,4), areaIndex (3,4,5), areaIndex (1,3,5), (20164/15625)⟩ [331, 30] ⟨areaIndex (1,3,5),true,(457007/1000000)⟩, .regular ⟨.polynomial 25,[9, 343, 330],⟨areaIndex (0,1,3),true,(315643/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 344, 56],⟨areaIndex (0,2,3),true,(449771/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 49, 321],⟨areaIndex (0,2,4),true,(46217/100000)⟩⟩,
   .regular ⟨.polynomial 69,[54, 17, 314],⟨areaIndex (0,3,4),true,(94123/250000)⟩⟩, .regular ⟨.polynomial 76,[24, 49, 33],⟨areaIndex (1,4,9),true,(91167/200000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 53, 316],⟨areaIndex (2,3,4),true,(365659/1000000)⟩⟩, .regular ⟨.polynomial 77,[61, 13, 58],⟨areaIndex (2,3,5),true,(445223/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[318, 316, 17],⟨areaIndex (3,4,5),true,(65457/200000)⟩⟩, .regular ⟨.polynomial 78,[319, 25, 312],⟨areaIndex (3,4,7),true,(279283/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(279283/1000000)⟩, ⟨areaIndex (3,4,5),true,(65457/200000)⟩, ⟨areaIndex (2,3,5),true,(445223/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(365659/1000000)⟩, ⟨areaIndex (1,4,9),true,(91167/200000)⟩, ⟨areaIndex (0,3,4),true,(94123/250000)⟩,
   ⟨areaIndex (0,2,4),true,(46217/100000)⟩, ⟨areaIndex (0,2,3),true,(449771/1000000)⟩, ⟨areaIndex (0,1,3),true,(315643/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(457007/1000000)⟩, ⟨areaIndex (3,5,7),false,(253313/1000000)⟩, ⟨areaIndex (0,2,7),true,(87139/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 34,[320, 25, 312],⟨areaIndex (3,4,9),true,(175047/500000)⟩⟩, .regular ⟨.polynomial 35,[62, 38, 312],⟨areaIndex (3,5,9),true,(457291/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 40, 313],⟨areaIndex (4,5,9),true,(215421/500000)⟩⟩, .regular ⟨.polynomial 37,[35, 314, 31],⟨areaIndex (5,8,9),true,(357379/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[367, 354, 364, 10, 288],⟨areaIndex (0,2,5),true,(21091/125000)⟩⟩, .regular ⟨.polynomial 39,[13, 355, 365, 10, 289],⟨areaIndex (0,3,5),true,(105177/500000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 5, 347, 336, 39],⟨areaIndex (1,3,9),true,(44673/200000)⟩⟩, .regular ⟨.polynomial 3,[10, 325, 9, 327, 47],⟨areaIndex (2,3,8),true,(171123/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[8, 326, 328, 69, 48],⟨areaIndex (3,7,8),true,(93343/1000000)⟩⟩, .regular ⟨.polynomial 57,[329, 7, 8, 327, 49],⟨areaIndex (3,8,9),true,(34077/200000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 11, 360, 351, 55],⟨areaIndex (1,4,5),true,(179183/1000000)⟩⟩, .regular ⟨.polynomial 5,[352, 323, 15, 331, 54],⟨areaIndex (1,4,8),true,(1407/6250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(1407/6250)⟩, ⟨areaIndex (1,4,5),true,(179183/1000000)⟩, ⟨areaIndex (3,8,9),true,(34077/200000)⟩,
   ⟨areaIndex (3,7,8),true,(93343/1000000)⟩, ⟨areaIndex (2,3,8),true,(171123/1000000)⟩, ⟨areaIndex (1,3,9),true,(44673/200000)⟩,
   ⟨areaIndex (0,3,5),true,(105177/500000)⟩, ⟨areaIndex (0,2,5),true,(21091/125000)⟩, ⟨areaIndex (5,8,9),true,(357379/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(215421/500000)⟩, ⟨areaIndex (3,5,9),true,(457291/1000000)⟩, ⟨areaIndex (3,4,9),true,(175047/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 42,[13, 324, 332, 9, 55],⟨areaIndex (4,5,8),true,(14843/100000)⟩⟩, .regular ⟨.polynomial 80,[352, 41, 348, 50, 25],⟨areaIndex (1,7,9),true,(80359/500000)⟩⟩,
   .regular ⟨.polynomial 70,[342, 325, 45, 53, 28],⟨areaIndex (2,5,7),true,(28247/250000)⟩⟩, .regular ⟨.polynomial 58,[345, 53, 46, 14, 30],⟨areaIndex (2,4,9),true,(31353/200000)⟩⟩,
   .regular ⟨.polynomial 81,[336, 2, 328, 355, 15, 351, 36],⟨areaIndex (1,4,7),true,(194299/1000000)⟩⟩, .regular ⟨.polynomial 59,[18, 48, 15, 345, 16, 2, 59],⟨areaIndex (2,3,7),true,(105321/500000)⟩⟩,
   .regular ⟨.polynomial 71,[381, 55, 360, 370, 372, 357, 35],⟨areaIndex (0,1,9),true,(13007/125000)⟩⟩, .regular ⟨.polynomial 44,[8, 371, 369, 358, 379, 19, 29],⟨areaIndex (0,1,4),true,(101231/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 372, 370, 359, 380, 20, 304],⟨areaIndex (3,5,7),true,(83801/500000)⟩⟩, .regular ⟨.polynomial 45,[351, 4, 14, 349, 363, 21, 35],⟨areaIndex (1,2,3),true,(13503/50000)⟩⟩,
   .regular ⟨.polynomial 72,[4, 334, 53, 342, 352, 335, 37],⟨areaIndex (2,4,8),true,(30361/250000)⟩⟩, .regular ⟨.polynomial 49,[30, 334, 17, 54, 18, 60, 58],⟨areaIndex (0,7,9),true,(141053/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(141053/1000000)⟩, ⟨areaIndex (2,4,8),true,(30361/250000)⟩, ⟨areaIndex (1,2,3),true,(13503/50000)⟩,
   ⟨areaIndex (3,5,7),true,(83801/500000)⟩, ⟨areaIndex (0,1,4),true,(101231/500000)⟩, ⟨areaIndex (0,1,9),true,(13007/125000)⟩,
   ⟨areaIndex (2,3,7),true,(105321/500000)⟩, ⟨areaIndex (1,4,7),true,(194299/1000000)⟩, ⟨areaIndex (2,4,9),true,(31353/200000)⟩,
   ⟨areaIndex (2,5,7),true,(28247/250000)⟩, ⟨areaIndex (1,7,9),true,(80359/500000)⟩, ⟨areaIndex (4,5,8),true,(14843/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 82,[2, 335, 33, 55, 60, 61, 59],⟨areaIndex (1,7,9),true,(168137/1000000)⟩⟩, .regular ⟨.polynomial 83,[364, 360, 16],⟨areaIndex (1,3,8),true,(279343/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[9, 1, 64],⟨areaIndex (1,4,9),true,(511887/1000000)⟩⟩, .regular ⟨.polynomial 85,[362, 2, 55],⟨areaIndex (1,8,9),true,(395109/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 5, 348],⟨areaIndex (2,3,4),true,(385567/1000000)⟩⟩, .regular ⟨.polynomial 75,[357, 14, 68],⟨areaIndex (2,4,5),true,(394379/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[350, 348, 17],⟨areaIndex (3,4,5),true,(33443/100000)⟩⟩, .regular ⟨.polynomial 86,[351, 22, 344],⟨areaIndex (3,4,7),true,(279343/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[352, 22, 344],⟨areaIndex (3,4,9),true,(71277/200000)⟩⟩, .regular ⟨.polynomial 53,[12, 70, 344],⟨areaIndex (3,5,9),true,(461861/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[42],⟨areaIndex (0,3,4),false,(684357/1000000)⟩⟩, .regular ⟨.polynomial 14,[15],⟨areaIndex (1,3,4),false,(398769/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(398769/500000)⟩, ⟨areaIndex (0,3,4),false,(684357/1000000)⟩, ⟨areaIndex (3,5,9),true,(461861/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(71277/200000)⟩, ⟨areaIndex (3,4,7),true,(279343/1000000)⟩, ⟨areaIndex (3,4,5),true,(33443/100000)⟩,
   ⟨areaIndex (2,4,5),true,(394379/1000000)⟩, ⟨areaIndex (2,3,4),true,(385567/1000000)⟩, ⟨areaIndex (1,8,9),true,(395109/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(511887/1000000)⟩, ⟨areaIndex (1,3,8),true,(279343/1000000)⟩, ⟨areaIndex (1,7,9),true,(168137/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 15,[33],⟨areaIndex (3,4,9),false,(89859/200000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (4,5,9),false,(65469/125000)⟩⟩,
   .regular ⟨.polynomial 16,[7],⟨areaIndex (3,5,9),false,(545707/1000000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (3,4,5),false,(104569/250000)⟩⟩,
   .support 87 ⟨areaIndex (1,4,9), areaIndex (4,5,9), areaIndex (1,5,9), (1023/1000)⟩ [13, 2] ⟨areaIndex (1,5,9),true,(62453/250000)⟩, .support 66 ⟨areaIndex (3,4,5), areaIndex (3,4,7), areaIndex (4,5,7), (1023/1000)⟩ [10, 54] ⟨areaIndex (4,5,7),true,(104441/500000)⟩,
   .support 19 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [10, 5] ⟨areaIndex (4,7,9),true,(156657/1000000)⟩, .support 68 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [10, 56] ⟨areaIndex (3,7,9),true,(44519/200000)⟩,
   .regular ⟨.polynomial 20,[22],⟨areaIndex (1,2,5),true,(13503/50000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (2,3,5),false,(66557/100000)⟩⟩,
   .regular ⟨.polynomial 22,[17],⟨areaIndex (2,4,5),false,(614433/1000000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (2,3,4),false,(605621/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(605621/1000000)⟩, ⟨areaIndex (2,4,5),false,(614433/1000000)⟩, ⟨areaIndex (2,3,5),false,(66557/100000)⟩,
   ⟨areaIndex (1,2,5),true,(13503/50000)⟩, ⟨areaIndex (3,7,9),true,(44519/200000)⟩, ⟨areaIndex (4,7,9),true,(156657/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(104441/500000)⟩, ⟨areaIndex (1,5,9),true,(62453/250000)⟩, ⟨areaIndex (3,4,5),false,(104569/250000)⟩,
   ⟨areaIndex (3,5,9),false,(545707/1000000)⟩, ⟨areaIndex (4,5,9),false,(65469/125000)⟩, ⟨areaIndex (3,4,9),false,(89859/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[355, 4, 24, 400, 70, 366, 44],⟨areaIndex (5,7,8),true,(66787/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[13, 17, 32, 388, 391, 379, 33],⟨areaIndex (2,7,9),true,(20087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[14, 370, 38, 24, 392, 380, 34],⟨areaIndex (2,8,9),true,(57667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[4, 9, 36, 379, 0, 363, 47],⟨areaIndex (7,8,9),true,(2197/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,7, true⟩,[12, 39, 370, 372, 20, 31],⟨areaIndex (3,7,8),true,(49687/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[13, 40, 371, 373, 20, 19],⟨areaIndex (3,8,9),true,(181929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[14, 41, 372, 374, 15, 16],⟨areaIndex (5,8,9),false,(419493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,3,5, false⟩,[18, 367, 1, 375, 15, 21],⟨areaIndex (3,5,8),false,(149517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,3,9, false⟩,[19, 368, 2, 376, 19],⟨areaIndex (3,8,9),false,(52659/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,4,5, false⟩,[20, 369, 3, 377, 26, 54],⟨areaIndex (4,5,8),true,(39601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[19, 369, 14, 37, 66, 418, 39],⟨areaIndex (0,1,7),true,(67169/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[20, 370, 15, 38, 19, 22],⟨areaIndex (3,4,7),false,(360073/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(360073/1000000)⟩, ⟨areaIndex (0,1,7),true,(67169/500000)⟩, ⟨areaIndex (4,5,8),true,(39601/250000)⟩,
   ⟨areaIndex (3,8,9),false,(52659/200000)⟩, ⟨areaIndex (3,5,8),false,(149517/1000000)⟩, ⟨areaIndex (5,8,9),false,(419493/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(181929/1000000)⟩, ⟨areaIndex (3,7,8),true,(49687/500000)⟩, ⟨areaIndex (7,8,9),true,(2197/15625)⟩,
   ⟨areaIndex (2,8,9),true,(57667/500000)⟩, ⟨areaIndex (2,7,9),true,(20087/200000)⟩, ⟨areaIndex (5,7,8),true,(66787/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[21, 371, 16, 39, 21],⟨areaIndex (3,7,9),false,(57021/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,9, false⟩,[22, 372, 17, 40, 28, 23],⟨areaIndex (4,7,9),false,(2129/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,8, true⟩,[24, 373, 19, 20, 382, 6, 5],⟨areaIndex (3,7,8),false,(82999/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,9, false⟩,[8, 11, 374, 14, 22, 35],⟨areaIndex (1,7,9),true,(171327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,5, true⟩,[9, 12, 375, 15, 382, 25],⟨areaIndex (3,5,7),false,(44239/200000)⟩⟩, .support 54 ⟨areaIndex (1,3,4), areaIndex (3,4,5), areaIndex (1,3,5), (20164/15625)⟩ [406, 25] ⟨areaIndex (1,3,5),true,(23453/50000)⟩,
   .regular ⟨.polynomial 25,[7, 418, 405],⟨areaIndex (0,1,3),true,(160169/500000)⟩⟩, .regular ⟨.polynomial 76,[50, 3, 24],⟨areaIndex (1,4,9),true,(522283/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[388, 386, 10],⟨areaIndex (3,4,5),true,(86101/250000)⟩⟩, .regular ⟨.polynomial 78,[389, 16, 382],⟨areaIndex (3,4,7),true,(142687/500000)⟩⟩,
   .regular ⟨.polynomial 34,[390, 16, 382],⟨areaIndex (3,4,9),true,(367929/1000000)⟩⟩, .regular ⟨.polynomial 35,[50, 27, 382],⟨areaIndex (3,5,9),true,(483197/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(483197/1000000)⟩, ⟨areaIndex (3,4,9),true,(367929/1000000)⟩, ⟨areaIndex (3,4,7),true,(142687/500000)⟩,
   ⟨areaIndex (3,4,5),true,(86101/250000)⟩, ⟨areaIndex (1,4,9),true,(522283/1000000)⟩, ⟨areaIndex (0,1,3),true,(160169/500000)⟩,
   ⟨areaIndex (1,3,5),true,(23453/50000)⟩, ⟨areaIndex (3,5,7),false,(44239/200000)⟩, ⟨areaIndex (1,7,9),true,(171327/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(82999/500000)⟩, ⟨areaIndex (4,7,9),false,(2129/10000)⟩, ⟨areaIndex (3,7,9),false,(57021/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[30, 29, 383],⟨areaIndex (4,5,9),true,(458539/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 384, 21],⟨areaIndex (5,8,9),true,(183591/500000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 3, 415, 404, 26],⟨areaIndex (1,3,9),true,(270639/1000000)⟩⟩, .regular ⟨.polynomial 79,[5, 393, 395, 54, 35],⟨areaIndex (3,7,8),true,(20143/200000)⟩⟩,
   .regular ⟨.polynomial 57,[396, 4, 5, 394, 36],⟨areaIndex (3,8,9),true,(4731/25000)⟩⟩, .regular ⟨.polynomial 4,[57, 8, 427, 418, 42],⟨areaIndex (1,4,5),true,(196199/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[419, 390, 10, 398, 41],⟨areaIndex (1,4,8),true,(251759/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 391, 399, 6, 42],⟨areaIndex (4,5,8),true,(166201/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[419, 28, 415, 36, 17],⟨areaIndex (1,7,9),true,(203483/1000000)⟩⟩, .regular ⟨.polynomial 70,[409, 392, 31, 39, 19],⟨areaIndex (2,5,7),true,(34791/250000)⟩⟩,
   .regular ⟨.polynomial 58,[412, 39, 32, 11, 21],⟨areaIndex (2,4,9),true,(22589/125000)⟩⟩, .regular ⟨.polynomial 81,[403, 2, 395, 422, 12, 418, 26],⟨areaIndex (1,4,7),true,(5867/25000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(5867/25000)⟩, ⟨areaIndex (2,4,9),true,(22589/125000)⟩, ⟨areaIndex (2,5,7),true,(34791/250000)⟩,
   ⟨areaIndex (1,7,9),true,(203483/1000000)⟩, ⟨areaIndex (4,5,8),true,(166201/1000000)⟩, ⟨areaIndex (1,4,8),true,(251759/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(196199/1000000)⟩, ⟨areaIndex (3,8,9),true,(4731/25000)⟩, ⟨areaIndex (3,7,8),true,(20143/200000)⟩,
   ⟨areaIndex (1,3,9),true,(270639/1000000)⟩, ⟨areaIndex (5,8,9),true,(183591/500000)⟩, ⟨areaIndex (4,5,9),true,(458539/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 59,[15, 34, 12, 412, 13, 2, 46],⟨areaIndex (2,3,7),true,(124801/500000)⟩⟩, .regular ⟨.polynomial 88,[413, 13, 35, 16, 2, 64, 39],⟨areaIndex (4,7,9),true,(82497/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 438, 436, 425, 446, 16, 21],⟨areaIndex (0,1,4),true,(9663/40000)⟩⟩, .regular ⟨.polynomial 44,[9, 439, 437, 426, 447, 17, 371],⟨areaIndex (3,5,7),true,(1397/8000)⟩⟩,
   .regular ⟨.polynomial 89,[416, 11, 38, 408, 5, 12, 26],⟨areaIndex (2,3,8),true,(8481/40000)⟩⟩, .regular ⟨.polynomial 45,[419, 5, 14, 417, 431, 19, 27],⟨areaIndex (1,2,3),true,(172697/500000)⟩⟩,
   .regular ⟨.polynomial 72,[5, 402, 40, 410, 420, 403, 29],⟨areaIndex (2,4,8),true,(36129/250000)⟩⟩, .regular ⟨.polynomial 82,[1, 402, 25, 41, 46, 47, 45],⟨areaIndex (1,7,9),true,(104681/500000)⟩⟩,
   .regular ⟨.polynomial 83,[431, 427, 16],⟨areaIndex (1,3,8),true,(57343/200000)⟩⟩, .regular ⟨.polynomial 84,[9, 1, 7],⟨areaIndex (1,4,9),true,(152259/250000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 3, 414],⟨areaIndex (2,3,4),true,(449541/1000000)⟩⟩, .regular ⟨.polynomial 52,[415, 413, 15],⟨areaIndex (3,4,5),true,(352201/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(352201/1000000)⟩, ⟨areaIndex (2,3,4),true,(449541/1000000)⟩, ⟨areaIndex (1,4,9),true,(152259/250000)⟩,
   ⟨areaIndex (1,3,8),true,(57343/200000)⟩, ⟨areaIndex (1,7,9),true,(104681/500000)⟩, ⟨areaIndex (2,4,8),true,(36129/250000)⟩,
   ⟨areaIndex (1,2,3),true,(172697/500000)⟩, ⟨areaIndex (2,3,8),true,(8481/40000)⟩, ⟨areaIndex (3,5,7),true,(1397/8000)⟩,
   ⟨areaIndex (0,1,4),true,(9663/40000)⟩, ⟨areaIndex (4,7,9),true,(82497/500000)⟩, ⟨areaIndex (2,3,7),true,(124801/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 86,[416, 20, 409],⟨areaIndex (3,4,7),true,(57343/200000)⟩⟩, .regular ⟨.polynomial 12,[417, 20, 409],⟨areaIndex (3,4,9),true,(9381/25000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 54, 409],⟨areaIndex (3,5,9),true,(24511/50000)⟩⟩, .regular ⟨.polynomial 90,[57, 13, 410],⟨areaIndex (4,5,9),true,(116719/250000)⟩⟩,
   .regular ⟨.polynomial 13,[33],⟨areaIndex (0,3,4),false,(339831/500000)⟩⟩, .regular ⟨.polynomial 14,[14],⟨areaIndex (1,3,4),false,(30337/40000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (3,4,9),false,(413261/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (4,5,9),false,(504897/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8],⟨areaIndex (3,5,9),false,(8249/15625)⟩⟩, .regular ⟨.polynomial 16,[6],⟨areaIndex (3,4,5),false,(389917/1000000)⟩⟩,
   .support 66 ⟨areaIndex (3,4,5), areaIndex (3,4,7), areaIndex (4,5,7), (1023/1000)⟩ [10, 46] ⟨areaIndex (4,5,7),true,(114117/500000)⟩, .support 18 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [10, 1] ⟨areaIndex (3,5,7),true,(177433/1000000)⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(177433/1000000)⟩, ⟨areaIndex (4,5,7),true,(114117/500000)⟩, ⟨areaIndex (3,4,5),false,(389917/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(8249/15625)⟩, ⟨areaIndex (4,5,9),false,(504897/1000000)⟩, ⟨areaIndex (3,4,9),false,(413261/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(30337/40000)⟩, ⟨areaIndex (0,3,4),false,(339831/500000)⟩, ⟨areaIndex (4,5,9),true,(116719/250000)⟩,
   ⟨areaIndex (3,5,9),true,(24511/50000)⟩, ⟨areaIndex (3,4,9),true,(9381/25000)⟩, ⟨areaIndex (3,4,7),true,(57343/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.support 19 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [11, 5] ⟨areaIndex (4,7,9),true,(17089/100000)⟩, .support 19 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [47, 6] ⟨areaIndex (3,4,7),false,(357197/1000000)⟩,
   .support 68 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [12, 0] ⟨areaIndex (3,7,9),true,(122109/500000)⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (2,4,5),false,(550459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[10, 432, 33, 19, 454, 442, 29],⟨areaIndex (2,8,9),true,(63079/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[1, 6, 31, 441, 0, 425, 39],⟨areaIndex (7,8,9),true,(153071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[8, 34, 432, 434, 16, 15],⟨areaIndex (3,8,9),true,(103211/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,5, true⟩,[9, 35, 433, 435, 9],⟨areaIndex (4,5,8),false,(203917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[10, 36, 434, 436, 11, 12],⟨areaIndex (5,8,9),false,(198261/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[14, 429, 2, 437, 15, 42],⟨areaIndex (1,3,8),false,(35617/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[15, 430, 3, 438, 459, 24],⟨areaIndex (1,4,8),true,(146617/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,3,5, false⟩,[16, 431, 4, 439, 13, 20],⟨areaIndex (3,5,8),false,(20821/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(20821/200000)⟩, ⟨areaIndex (1,4,8),true,(146617/500000)⟩, ⟨areaIndex (1,3,8),false,(35617/100000)⟩,
   ⟨areaIndex (5,8,9),false,(198261/500000)⟩, ⟨areaIndex (4,5,8),false,(203917/1000000)⟩, ⟨areaIndex (3,8,9),true,(103211/500000)⟩,
   ⟨areaIndex (7,8,9),true,(153071/1000000)⟩, ⟨areaIndex (2,8,9),true,(63079/500000)⟩, ⟨areaIndex (2,4,5),false,(550459/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(122109/500000)⟩, ⟨areaIndex (3,4,7),false,(357197/1000000)⟩, ⟨areaIndex (4,7,9),true,(17089/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,3,9, false⟩,[17, 432, 5, 440, 17],⟨areaIndex (3,8,9),false,(227261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,4,5, false⟩,[18, 433, 6, 441, 25, 21],⟨areaIndex (4,5,8),true,(46081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,8, false⟩,[17, 433, 11, 14, 440, 7],⟨areaIndex (3,7,8),true,(28099/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,8, true⟩,[18, 434, 12, 15, 441, 49],⟨areaIndex (5,7,8),true,(34947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,8, true⟩,[20, 435, 15, 17, 2, 436],⟨areaIndex (4,7,8),true,(104427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,5, true⟩,[8, 11, 436, 1, 443, 20],⟨areaIndex (3,5,7),false,(178501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,8, true⟩,[9, 12, 437, 2, 6, 5],⟨areaIndex (3,7,8),false,(126417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,4,5, true⟩,[10, 13, 438, 3, 11, 23],⟨areaIndex (4,5,7),false,(119699/500000)⟩⟩,
   .regular ⟨.polynomial 91,[463, 3],⟨areaIndex (1,3,4),true,(704277/1000000)⟩⟩, .regular ⟨.polynomial 92,[468, 464, 6],⟨areaIndex (1,3,8),true,(74599/250000)⟩⟩,
   .regular ⟨.polynomial 56,[450, 448, 8],⟨areaIndex (3,4,5),true,(92581/250000)⟩⟩, .regular ⟨.polynomial 78,[451, 8, 6],⟨areaIndex (3,4,7),true,(309823/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(309823/1000000)⟩, ⟨areaIndex (3,4,5),true,(92581/250000)⟩, ⟨areaIndex (1,3,8),true,(74599/250000)⟩,
   ⟨areaIndex (1,3,4),true,(704277/1000000)⟩, ⟨areaIndex (4,5,7),false,(119699/500000)⟩, ⟨areaIndex (3,7,8),false,(126417/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(178501/1000000)⟩, ⟨areaIndex (4,7,8),true,(104427/1000000)⟩, ⟨areaIndex (5,7,8),true,(34947/250000)⟩,
   ⟨areaIndex (3,7,8),true,(28099/250000)⟩, ⟨areaIndex (4,5,8),true,(46081/250000)⟩, ⟨areaIndex (3,8,9),false,(227261/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[452, 17, 444],⟨areaIndex (3,4,9),true,(196211/500000)⟩⟩, .regular ⟨.polynomial 35,[25, 22, 444],⟨areaIndex (3,5,9),true,(514651/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 469, 473, 15, 16],⟨areaIndex (1,4,7),true,(260461/1000000)⟩⟩, .regular ⟨.polynomial 93,[34, 9, 487, 4, 3],⟨areaIndex (0,3,5),false,(280419/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[475, 454, 6, 28, 9],⟨areaIndex (1,3,5),true,(487231/1000000)⟩⟩, .regular ⟨.polynomial 57,[457, 3, 4, 455, 16],⟨areaIndex (3,4,5),true,(371193/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[36, 10, 3, 0, 6],⟨areaIndex (1,4,5),false,(273977/1000000)⟩⟩, .regular ⟨.polynomial 6,[499, 1, 489, 2, 0],⟨areaIndex (0,3,5),true,(291387/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(291387/1000000)⟩, ⟨areaIndex (1,4,5),false,(273977/1000000)⟩, ⟨areaIndex (3,4,5),true,(371193/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(487231/1000000)⟩, ⟨areaIndex (0,3,5),false,(280419/1000000)⟩, ⟨areaIndex (1,4,7),true,(260461/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(514651/1000000)⟩, ⟨areaIndex (3,4,9),true,(196211/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (0,3,5)) (low := (291387/1000000))
    (high := (280419/1000000)) hb37
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmmmStage0
