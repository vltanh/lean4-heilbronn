module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(668647/1000000)), ((21139/200000),(276337/500000)), ((217299/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((29327/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((124299/500000),(7533/10000)), ((119863/1000000),(631293/1000000)), ((25813/100000),(907/1000)), ((35959/100000),(441497/500000)), ((159939/200000),(1)), ((119863/1000000),(185629/250000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(111012246071/125000000000)⟩, ⟨areaIndex (2,4,9),false,(202404434987/250000000000)⟩, ⟨areaIndex (2,3,5),false,(479791193/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,8),false,(795426214219/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(354736237853/500000000000)⟩, ⟨areaIndex (0,1,3),false,(400189252961/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (111012246071/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (202404434987/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (479791193/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (795426214219/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (354736237853/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (400189252961/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 7 2 3 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 8 2 3 5 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 9 1 3 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 1 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 9 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,8,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,2,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,5,8) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (4,7,9) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 7 2 4 5 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 4 1 3 5 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 3 5 0 2 4 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 3 5 1 4 7 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 0 1 4 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,2,4,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,3,4,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,2,4,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (3,5,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def terms52 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .fan (3,5,9) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,1,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (3,4,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (0,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 7 2 3 5 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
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
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[47, 38, 43, 42, 3],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 1,[61, 20, 56, 34, 3],⟨areaIndex (0,3,9),true,(108159/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 22, 41, 36, 6],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 18, 56, 40, 9],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩,
   .regular ⟨.polynomial 4,[51, 16, 41, 34, 5],⟨areaIndex (1,4,8),true,(111767/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 25, 46, 32, 7],⟨areaIndex (1,5,8),true,(105397/500000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 54, 25, 65, 39, 57, 6],⟨areaIndex (0,3,7),true,(111629/1000000)⟩⟩, .regular ⟨.polynomial 7,[26, 65, 33, 61, 40, 57, 9],⟨areaIndex (0,8,9),true,(29293/250000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 51, 3, 41, 47, 37, 13],⟨areaIndex (2,8,9),true,(54167/500000)⟩⟩, .regular ⟨.polynomial 9,[56, 29, 39, 50, 53, 32, 11],⟨areaIndex (1,4,8),true,(6067/50000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 58, 65, 45, 73, 28, 20],⟨areaIndex (5,7,9),true,(123863/1000000)⟩⟩, .regular ⟨.polynomial 11,[73, 4, 51],⟨areaIndex (0,1,3),true,(297629/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(297629/1000000)⟩, ⟨areaIndex (5,7,9),true,(123863/1000000)⟩, ⟨areaIndex (1,4,8),true,(6067/50000)⟩,
   ⟨areaIndex (2,8,9),true,(54167/500000)⟩, ⟨areaIndex (0,8,9),true,(29293/250000)⟩, ⟨areaIndex (0,3,7),true,(111629/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(105397/500000)⟩, ⟨areaIndex (1,4,8),true,(111767/1000000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩,
   ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (0,3,9),true,(108159/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 4, 24],⟨areaIndex (0,4,9),true,(75793/250000)⟩⟩, .regular ⟨.polynomial 13,[18, 3, 35],⟨areaIndex (1,3,8),false,(135993/200000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 17, 26],⟨areaIndex (1,8,9),false,(135993/200000)⟩⟩, .regular ⟨.polynomial 15,[12, 45, 37],⟨areaIndex (2,3,4),true,(391051/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 7, 28],⟨areaIndex (2,4,9),true,(147167/500000)⟩⟩, .regular ⟨.polynomial 17,[45, 41, 6],⟨areaIndex (2,5,9),true,(309863/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[74],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (0,3,4),false,(702371/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[62],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 20,[36],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (4,5,9),false,(690137/1000000)⟩⟩, .regular ⟨.polynomial 21,[22],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (4,5,9),false,(690137/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩,
   ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(702371/1000000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (2,5,9),true,(309863/1000000)⟩, ⟨areaIndex (2,4,9),true,(147167/500000)⟩, ⟨areaIndex (2,3,4),true,(391051/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(135993/200000)⟩, ⟨areaIndex (1,3,8),false,(135993/200000)⟩, ⟨areaIndex (0,4,9),true,(75793/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(608949/1000000)⟩⟩, .regular ⟨.polynomial 23,[59],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 68, 21, 90, 85, 71, 61],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[38, 64, 77, 91, 83, 68, 46],⟨areaIndex (3,7,8),true,(117381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[38, 55, 79, 89, 28, 63, 47],⟨areaIndex (3,7,9),true,(23693/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[38, 2, 79, 90, 84, 63, 46],⟨areaIndex (4,5,7),true,(2857/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[39, 3, 80, 91, 82, 59, 43],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[13, 55, 85, 87, 81, 2, 46],⟨areaIndex (7,8,9),true,(58931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[39, 56, 24, 73, 97, 89, 87],⟨areaIndex (0,5,8),true,(29559/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[40, 57, 25, 74, 78, 68, 18],⟨areaIndex (2,8,9),true,(15581/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(15581/100000)⟩, ⟨areaIndex (0,5,8),true,(29559/250000)⟩, ⟨areaIndex (7,8,9),true,(58931/500000)⟩,
   ⟨areaIndex (5,7,8),true,(4717/40000)⟩, ⟨areaIndex (4,5,7),true,(2857/20000)⟩, ⟨areaIndex (3,7,9),true,(23693/250000)⟩,
   ⟨areaIndex (3,7,8),true,(117381/1000000)⟩, ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(608949/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[40, 56, 30, 75, 12, 11],⟨areaIndex (2,5,8),false,(69593/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[23, 7, 73, 77, 100, 92, 2],⟨areaIndex (0,5,7),true,(121891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[24, 8, 74, 78, 80, 28],⟨areaIndex (1,4,7),true,(22303/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[24, 5, 74, 75, 103, 91, 26],⟨areaIndex (0,4,7),true,(61973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[15, 60, 67, 37, 39, 44],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 9, 69, 72, 13, 15],⟨areaIndex (3,4,7),false,(136877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 10, 70, 73, 17, 65],⟨areaIndex (3,5,7),false,(615759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 10, 68, 71, 76, 62, 60],⟨areaIndex (3,7,9),true,(124069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[22, 33, 15, 72, 109, 107, 105],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 59, 15, 67, 100, 98, 7],⟨areaIndex (0,5,8),true,(129501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 60, 16, 68, 88, 7],⟨areaIndex (1,4,8),true,(5473/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 58, 59, 63, 7, 9, 95],⟨areaIndex (0,7,8),true,(101063/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(101063/1000000)⟩, ⟨areaIndex (1,4,8),true,(5473/40000)⟩, ⟨areaIndex (0,5,8),true,(129501/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (3,7,9),true,(124069/1000000)⟩, ⟨areaIndex (3,5,7),false,(615759/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(136877/250000)⟩, ⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (0,4,7),true,(61973/500000)⟩,
   ⟨areaIndex (1,4,7),true,(22303/200000)⟩, ⟨areaIndex (0,5,7),true,(121891/1000000)⟩, ⟨areaIndex (2,5,8),false,(69593/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[84, 15],⟨areaIndex (1,3,5),true,(28711/40000)⟩⟩, .regular ⟨.polynomial 25,[74, 19],⟨areaIndex (2,3,5),true,(717231/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 98, 85],⟨areaIndex (0,1,9),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 27,[110, 11, 82],⟨areaIndex (0,2,4),true,(154973/500000)⟩⟩,
   .regular ⟨.polynomial 28,[111, 4, 77],⟨areaIndex (0,2,8),true,(287063/1000000)⟩⟩, .regular ⟨.polynomial 29,[112, 101, 24],⟨areaIndex (0,2,9),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[108, 8, 74],⟨areaIndex (0,3,5),true,(315501/1000000)⟩⟩, .regular ⟨.polynomial 31,[100, 16, 86],⟨areaIndex (1,2,4),true,(59503/200000)⟩⟩,
   .regular ⟨.polynomial 32,[96, 92, 26],⟨areaIndex (1,3,8),true,(303381/1000000)⟩⟩, .regular ⟨.polynomial 33,[88, 85, 25],⟨areaIndex (2,4,5),true,(6577/20000)⟩⟩,
   .regular ⟨.polynomial 34,[88, 22, 70],⟨areaIndex (2,4,9),true,(34181/100000)⟩⟩, .regular ⟨.polynomial 35,[87, 84, 26],⟨areaIndex (2,5,8),true,(12157/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12157/40000)⟩, ⟨areaIndex (2,4,9),true,(34181/100000)⟩, ⟨areaIndex (2,4,5),true,(6577/20000)⟩,
   ⟨areaIndex (1,3,8),true,(303381/1000000)⟩, ⟨areaIndex (1,2,4),true,(59503/200000)⟩, ⟨areaIndex (0,3,5),true,(315501/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(302991/1000000)⟩, ⟨areaIndex (0,2,8),true,(287063/1000000)⟩, ⟨areaIndex (0,2,4),true,(154973/500000)⟩,
   ⟨areaIndex (0,1,9),true,(302991/1000000)⟩, ⟨areaIndex (2,3,5),true,(717231/1000000)⟩, ⟨areaIndex (1,3,5),true,(28711/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[74, 72, 26],⟨areaIndex (4,7,9),true,(151931/500000)⟩⟩, .regular ⟨.polynomial 37,[126, 57, 124, 5, 40],⟨areaIndex (1,2,5),true,(12289/100000)⟩⟩,
   .regular ⟨.polynomial 38,[104, 98, 102, 15, 21],⟨areaIndex (1,4,7),true,(26937/200000)⟩⟩, .regular ⟨.polynomial 39,[1, 96, 106, 13, 41],⟨areaIndex (1,2,3),true,(21673/200000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 84, 7, 14, 68],⟨areaIndex (2,3,8),true,(57483/250000)⟩⟩, .regular ⟨.polynomial 40,[1, 84, 16, 98, 40],⟨areaIndex (1,3,9),true,(106931/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[108, 86, 9, 89, 70],⟨areaIndex (3,4,8),true,(93677/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 86, 1, 87, 71],⟨areaIndex (3,8,9),true,(47763/500000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 116, 87, 127, 101, 30, 46],⟨areaIndex (0,3,7),true,(144223/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 117, 84, 128, 10, 31, 47],⟨areaIndex (0,4,7),true,(13619/100000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 100, 90, 14, 13, 12, 42],⟨areaIndex (1,5,8),true,(67333/250000)⟩⟩, .regular ⟨.polynomial 45,[19, 91, 101, 16, 18, 94, 46],⟨areaIndex (0,4,8),true,(23391/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(23391/250000)⟩, ⟨areaIndex (1,5,8),true,(67333/250000)⟩, ⟨areaIndex (0,4,7),true,(13619/100000)⟩,
   ⟨areaIndex (0,3,7),true,(144223/1000000)⟩, ⟨areaIndex (3,8,9),true,(47763/500000)⟩, ⟨areaIndex (3,4,8),true,(93677/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(106931/1000000)⟩, ⟨areaIndex (2,3,8),true,(57483/250000)⟩, ⟨areaIndex (1,2,3),true,(21673/200000)⟩,
   ⟨areaIndex (1,4,7),true,(26937/200000)⟩, ⟨areaIndex (1,2,5),true,(12289/100000)⟩, ⟨areaIndex (4,7,9),true,(151931/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[9, 92, 86, 23, 108, 95, 29],⟨areaIndex (1,4,8),true,(28559/200000)⟩⟩, .regular ⟨.polynomial 47,[69, 121, 126, 108, 136, 12, 52],⟨areaIndex (5,7,9),true,(38271/250000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 5, 114],⟨areaIndex (0,1,3),true,(177107/500000)⟩⟩, .regular ⟨.polynomial 48,[134, 5, 106],⟨areaIndex (0,2,4),true,(32219/100000)⟩⟩,
   .regular ⟨.polynomial 49,[130, 4, 9],⟨areaIndex (0,3,4),true,(280241/1000000)⟩⟩, .regular ⟨.polynomial 50,[122, 14, 108],⟨areaIndex (1,2,4),true,(64137/200000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 108, 11],⟨areaIndex (2,3,4),true,(416609/1000000)⟩⟩, .regular ⟨.polynomial 17,[107, 50, 5],⟨areaIndex (2,5,9),true,(14523/40000)⟩⟩,
   .regular ⟨.polynomial 51,[100, 12, 91],⟨areaIndex (3,5,9),true,(140763/500000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (0,1,3),false,(719759/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (0,3,4),false,(322893/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (4,5,9),false,(25477/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(25477/40000)⟩, ⟨areaIndex (0,3,4),false,(322893/500000)⟩, ⟨areaIndex (0,1,3),false,(719759/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(140763/500000)⟩, ⟨areaIndex (2,5,9),true,(14523/40000)⟩, ⟨areaIndex (2,3,4),true,(416609/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(64137/200000)⟩, ⟨areaIndex (0,3,4),true,(280241/1000000)⟩, ⟨areaIndex (0,2,4),true,(32219/100000)⟩,
   ⟨areaIndex (0,1,3),true,(177107/500000)⟩, ⟨areaIndex (5,7,9),true,(38271/250000)⟩, ⟨areaIndex (1,4,8),true,(28559/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 52 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 57] ⟨areaIndex (1,2,5),true,(64897/500000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [129, 44] ⟨areaIndex (1,2,3),true,(6127/50000)⟩,
   .regular ⟨.polynomial 22,[36],⟨areaIndex (3,4,5),false,(282769/1000000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (2,4,5),false,(583391/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[30],⟨areaIndex (2,3,4),false,(13423/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 129, 20, 44, 35, 132, 122],⟨areaIndex (2,7,9),true,(30033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[99, 125, 138, 45, 144, 33, 22],⟨areaIndex (3,7,8),true,(120993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[98, 1, 139, 150, 144, 33, 106],⟨areaIndex (4,5,7),true,(14953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[99, 2, 140, 151, 46, 32, 103],⟨areaIndex (5,7,8),true,(127583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 26, 21, 147, 141, 49, 32],⟨areaIndex (7,8,9),true,(127867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[99, 27, 21, 37, 137, 127, 35],⟨areaIndex (2,8,9),true,(35481/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[99, 115, 24, 38, 9, 45],⟨areaIndex (2,3,8),true,(231263/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(231263/1000000)⟩, ⟨areaIndex (2,8,9),true,(35481/200000)⟩, ⟨areaIndex (7,8,9),true,(127867/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(127583/1000000)⟩, ⟨areaIndex (4,5,7),true,(14953/100000)⟩, ⟨areaIndex (3,7,8),true,(120993/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(30033/250000)⟩, ⟨areaIndex (2,3,4),false,(13423/20000)⟩, ⟨areaIndex (2,4,5),false,(583391/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(282769/1000000)⟩, ⟨areaIndex (1,2,3),true,(6127/50000)⟩, ⟨areaIndex (1,2,5),true,(64897/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[100, 116, 25, 39, 11, 71],⟨areaIndex (2,5,8),false,(531723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[101, 117, 26, 40, 31, 16],⟨areaIndex (3,8,9),true,(963/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 7, 134, 138, 161, 43, 52],⟨areaIndex (0,5,7),true,(67493/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[58, 8, 135, 139, 141, 26],⟨areaIndex (1,4,7),true,(33913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[75, 120, 40, 4, 14, 104],⟨areaIndex (1,3,8),false,(136071/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 129, 132, 12, 14],⟨areaIndex (3,4,7),false,(62781/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 10, 130, 133, 80, 117],⟨areaIndex (5,7,9),false,(446651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 10, 128, 131, 136, 22, 5],⟨areaIndex (3,7,9),true,(2531/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[82, 30, 14, 132, 169, 167, 53],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 119, 14, 38, 50, 158, 6],⟨areaIndex (0,5,8),true,(14203/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 120, 15, 39, 148, 6],⟨areaIndex (1,4,8),true,(153807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 118, 119, 123, 37, 8, 155],⟨areaIndex (0,7,8),true,(26359/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(26359/250000)⟩, ⟨areaIndex (1,4,8),true,(153807/1000000)⟩, ⟨areaIndex (0,5,8),true,(14203/100000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (3,7,9),true,(2531/20000)⟩, ⟨areaIndex (5,7,9),false,(446651/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(62781/125000)⟩, ⟨areaIndex (1,3,8),false,(136071/250000)⟩, ⟨areaIndex (1,4,7),true,(33913/250000)⟩,
   ⟨areaIndex (0,5,7),true,(67493/500000)⟩, ⟨areaIndex (3,8,9),true,(963/10000)⟩, ⟨areaIndex (2,5,8),false,(531723/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[144, 15],⟨areaIndex (1,3,5),true,(727433/1000000)⟩⟩, .regular ⟨.polynomial 25,[134, 18],⟨areaIndex (2,3,5),true,(720843/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[169, 2, 135],⟨areaIndex (0,2,8),true,(72859/250000)⟩⟩, .regular ⟨.polynomial 29,[170, 159, 21],⟨areaIndex (0,2,9),true,(76533/250000)⟩⟩,
   .regular ⟨.polynomial 30,[166, 6, 132],⟨areaIndex (0,3,5),true,(32803/100000)⟩⟩, .regular ⟨.polynomial 31,[158, 13, 144],⟨areaIndex (1,2,4),true,(80413/250000)⟩⟩,
   .regular ⟨.polynomial 32,[154, 150, 23],⟨areaIndex (1,3,8),true,(306993/1000000)⟩⟩, .regular ⟨.polynomial 33,[146, 143, 23],⟨areaIndex (2,4,5),true,(33553/100000)⟩⟩,
   .regular ⟨.polynomial 34,[146, 21, 128],⟨areaIndex (2,4,9),true,(72681/200000)⟩⟩, .regular ⟨.polynomial 35,[145, 142, 24],⟨areaIndex (2,5,8),true,(313583/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[138, 20, 129],⟨areaIndex (3,5,9),true,(2823/10000)⟩⟩, .regular ⟨.polynomial 36,[133, 131, 25],⟨areaIndex (4,7,9),true,(313867/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(313867/1000000)⟩, ⟨areaIndex (3,5,9),true,(2823/10000)⟩, ⟨areaIndex (2,5,8),true,(313583/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(72681/200000)⟩, ⟨areaIndex (2,4,5),true,(33553/100000)⟩, ⟨areaIndex (1,3,8),true,(306993/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(80413/250000)⟩, ⟨areaIndex (0,3,5),true,(32803/100000)⟩, ⟨areaIndex (0,2,9),true,(76533/250000)⟩,
   ⟨areaIndex (0,2,8),true,(72859/250000)⟩, ⟨areaIndex (2,3,5),true,(720843/1000000)⟩, ⟨areaIndex (1,3,5),true,(727433/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[162, 156, 160, 13, 19],⟨areaIndex (1,4,7),true,(144861/1000000)⟩⟩, .regular ⟨.polynomial 55,[35, 142, 163, 154, 32],⟨areaIndex (1,3,9),true,(56573/500000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 142, 7, 12, 126],⟨areaIndex (2,3,8),true,(234999/1000000)⟩⟩, .regular ⟨.polynomial 41,[165, 143, 8, 146, 127],⟨areaIndex (3,4,8),true,(1469/15625)⟩⟩,
   .regular ⟨.polynomial 42,[9, 5, 2, 144, 128],⟨areaIndex (3,8,9),true,(98151/1000000)⟩⟩, .regular ⟨.polynomial 56,[189, 148, 178, 167, 42],⟨areaIndex (1,4,5),true,(28791/250000)⟩⟩,
   .regular ⟨.polynomial 57,[168, 140, 5, 2, 24],⟨areaIndex (1,4,8),true,(77811/500000)⟩⟩, .regular ⟨.polynomial 58,[167, 7, 6, 23, 25],⟨areaIndex (1,7,9),true,(47309/500000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 176, 9, 187, 161, 29, 106],⟨areaIndex (0,3,7),true,(36701/250000)⟩⟩, .regular ⟨.polynomial 43,[13, 177, 144, 188, 12, 30, 107],⟨areaIndex (0,4,7),true,(147303/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 160, 150, 16, 15, 14, 41],⟨areaIndex (1,5,8),true,(59769/200000)⟩⟩, .regular ⟨.polynomial 45,[55, 151, 161, 18, 20, 154, 106],⟨areaIndex (0,4,8),true,(96553/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(96553/1000000)⟩, ⟨areaIndex (1,5,8),true,(59769/200000)⟩, ⟨areaIndex (0,4,7),true,(147303/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(36701/250000)⟩, ⟨areaIndex (1,7,9),true,(47309/500000)⟩, ⟨areaIndex (1,4,8),true,(77811/500000)⟩,
   ⟨areaIndex (1,4,5),true,(28791/250000)⟩, ⟨areaIndex (3,8,9),true,(98151/1000000)⟩, ⟨areaIndex (3,4,8),true,(1469/15625)⟩,
   ⟨areaIndex (2,3,8),true,(234999/1000000)⟩, ⟨areaIndex (1,3,9),true,(56573/500000)⟩, ⟨areaIndex (1,4,7),true,(144861/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[6, 180, 185, 4, 195, 12, 29],⟨areaIndex (0,1,4),true,(13629/125000)⟩⟩, .regular ⟨.polynomial 47,[7, 181, 186, 5, 196, 13, 112],⟨areaIndex (5,7,9),true,(39787/250000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 5, 174],⟨areaIndex (0,1,3),true,(35989/100000)⟩⟩, .regular ⟨.polynomial 59,[30, 183, 7],⟨areaIndex (0,1,9),true,(38463/125000)⟩⟩,
   .regular ⟨.polynomial 48,[195, 6, 167],⟨areaIndex (0,2,4),true,(333303/1000000)⟩⟩, .regular ⟨.polynomial 49,[191, 5, 13],⟨areaIndex (0,3,4),true,(283569/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[183, 17, 169],⟨areaIndex (1,2,4),true,(330861/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 169, 15],⟨areaIndex (2,3,4),true,(84403/200000)⟩⟩,
   .regular ⟨.polynomial 17,[168, 50, 6],⟨areaIndex (2,5,9),true,(9307/25000)⟩⟩, .regular ⟨.polynomial 60,[17, 50, 155],⟨areaIndex (3,4,7),true,(308009/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[162, 17, 153],⟨areaIndex (3,5,9),true,(284151/1000000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (0,1,3),false,(716431/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(716431/1000000)⟩, ⟨areaIndex (3,5,9),true,(284151/1000000)⟩, ⟨areaIndex (3,4,7),true,(308009/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(9307/25000)⟩, ⟨areaIndex (2,3,4),true,(84403/200000)⟩, ⟨areaIndex (1,2,4),true,(330861/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(283569/1000000)⟩, ⟨areaIndex (0,2,4),true,(333303/1000000)⟩, ⟨areaIndex (0,1,9),true,(38463/125000)⟩,
   ⟨areaIndex (0,1,3),true,(35989/100000)⟩, ⟨areaIndex (5,7,9),true,(39787/250000)⟩, ⟨areaIndex (0,1,4),true,(13629/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[9],⟨areaIndex (0,3,4),false,(64011/100000)⟩⟩, .regular ⟨.polynomial 19,[12],⟨areaIndex (1,3,4),false,(111371/125000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (4,5,9),false,(15693/25000)⟩⟩, .support 52 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 59] ⟨areaIndex (1,2,5),true,(142179/1000000)⟩,
   .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [192, 47] ⟨areaIndex (1,2,3),true,(65279/500000)⟩, .regular ⟨.polynomial 22,[39],⟨areaIndex (3,4,5),false,(279157/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(115597/200000)⟩⟩, .regular ⟨.polynomial 23,[35],⟨areaIndex (2,3,4),false,(66447/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 192, 23, 47, 40, 195, 185],⟨areaIndex (2,7,9),true,(60333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[162, 25, 201, 48, 207, 38, 28],⟨areaIndex (3,7,8),true,(60961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[161, 1, 202, 213, 207, 38, 169],⟨areaIndex (4,5,7),true,(6017/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[162, 2, 203, 214, 49, 37, 166],⟨areaIndex (5,7,8),true,(32771/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(32771/250000)⟩, ⟨areaIndex (4,5,7),true,(6017/40000)⟩, ⟨areaIndex (3,7,8),true,(60961/500000)⟩,
   ⟨areaIndex (2,7,9),true,(60333/500000)⟩, ⟨areaIndex (2,3,4),false,(66447/100000)⟩, ⟨areaIndex (2,4,5),false,(115597/200000)⟩,
   ⟨areaIndex (3,4,5),false,(279157/1000000)⟩, ⟨areaIndex (1,2,3),true,(65279/500000)⟩, ⟨areaIndex (1,2,5),true,(142179/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(15693/25000)⟩, ⟨areaIndex (1,3,4),false,(111371/125000)⟩, ⟨areaIndex (0,3,4),false,(64011/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 32, 24, 210, 204, 52, 36],⟨areaIndex (7,8,9),true,(130149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 15, 36, 197, 200, 190, 40],⟨areaIndex (2,7,9),true,(4849/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[12, 34, 31, 43, 201, 191, 41],⟨areaIndex (2,8,9),true,(186171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[163, 179, 28, 44, 10, 49],⟨areaIndex (2,3,8),true,(235753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[164, 180, 29, 45, 12, 135],⟨areaIndex (2,5,8),false,(527251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[165, 181, 30, 46, 39, 18],⟨areaIndex (3,8,9),true,(3949/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[61, 8, 198, 202, 225, 49, 56],⟨areaIndex (0,5,7),true,(4423/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[62, 9, 199, 203, 205, 36],⟨areaIndex (1,4,7),true,(36293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[139, 184, 46, 4, 15, 168],⟨areaIndex (1,3,8),false,(266459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 193, 196, 13, 15],⟨areaIndex (3,4,7),false,(123889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[15, 11, 194, 197, 144, 181],⟨areaIndex (5,7,9),false,(88817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 11, 192, 195, 200, 24, 5],⟨areaIndex (3,7,9),true,(63863/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(63863/500000)⟩, ⟨areaIndex (5,7,9),false,(88817/200000)⟩, ⟨areaIndex (3,4,7),false,(123889/250000)⟩,
   ⟨areaIndex (1,3,8),false,(266459/500000)⟩, ⟨areaIndex (1,4,7),true,(36293/250000)⟩, ⟨areaIndex (0,5,7),true,(4423/31250)⟩,
   ⟨areaIndex (3,8,9),true,(3949/40000)⟩, ⟨areaIndex (2,5,8),false,(527251/1000000)⟩, ⟨areaIndex (2,3,8),true,(235753/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(186171/1000000)⟩, ⟨areaIndex (2,7,9),true,(4849/40000)⟩, ⟨areaIndex (7,8,9),true,(130149/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[146, 34, 10, 196, 233, 231, 32],⟨areaIndex (0,1,7),true,(60347/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 183, 15, 45, 56, 222, 6],⟨areaIndex (0,5,8),true,(29263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 184, 16, 46, 212, 6],⟨areaIndex (1,4,8),true,(157783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 182, 183, 187, 41, 8, 219],⟨areaIndex (0,7,8),true,(27059/250000)⟩⟩,
   .regular ⟨.polynomial 24,[208, 16],⟨areaIndex (1,3,5),true,(365467/500000)⟩⟩, .regular ⟨.polynomial 25,[198, 19],⟨areaIndex (2,3,5),true,(180443/250000)⟩⟩,
   .regular ⟨.polynomial 28,[233, 2, 199],⟨areaIndex (0,2,8),true,(73559/250000)⟩⟩, .regular ⟨.polynomial 30,[229, 5, 195],⟨areaIndex (0,3,5),true,(66463/200000)⟩⟩,
   .regular ⟨.polynomial 31,[221, 12, 207],⟨areaIndex (1,2,4),true,(82793/250000)⟩⟩, .regular ⟨.polynomial 32,[217, 213, 23],⟨areaIndex (1,3,8),true,(153961/500000)⟩⟩,
   .regular ⟨.polynomial 33,[209, 206, 23],⟨areaIndex (2,4,5),true,(13457/40000)⟩⟩, .regular ⟨.polynomial 34,[209, 20, 191],⟨areaIndex (2,4,9),true,(372171/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(372171/1000000)⟩, ⟨areaIndex (2,4,5),true,(13457/40000)⟩, ⟨areaIndex (1,3,8),true,(153961/500000)⟩,
   ⟨areaIndex (1,2,4),true,(82793/250000)⟩, ⟨areaIndex (0,3,5),true,(66463/200000)⟩, ⟨areaIndex (0,2,8),true,(73559/250000)⟩,
   ⟨areaIndex (2,3,5),true,(180443/250000)⟩, ⟨areaIndex (1,3,5),true,(365467/500000)⟩, ⟨areaIndex (0,7,8),true,(27059/250000)⟩,
   ⟨areaIndex (1,4,8),true,(157783/1000000)⟩, ⟨areaIndex (0,5,8),true,(29263/200000)⟩, ⟨areaIndex (0,1,7),true,(60347/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[208, 205, 24],⟨areaIndex (2,5,8),true,(79271/250000)⟩⟩, .regular ⟨.polynomial 54,[201, 19, 192],⟨areaIndex (3,5,9),true,(11389/40000)⟩⟩,
   .regular ⟨.polynomial 36,[196, 194, 25],⟨areaIndex (4,7,9),true,(316149/1000000)⟩⟩, .regular ⟨.polynomial 38,[225, 219, 223, 12, 18],⟨areaIndex (1,4,7),true,(29729/200000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 204, 6, 10, 188],⟨areaIndex (2,3,8),true,(118359/500000)⟩⟩, .regular ⟨.polynomial 40,[36, 3, 12, 218, 160],⟨areaIndex (1,3,9),true,(115931/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[228, 206, 8, 209, 190],⟨areaIndex (3,4,8),true,(94103/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 1, 207, 191],⟨areaIndex (3,8,9),true,(12429/125000)⟩⟩,
   .regular ⟨.polynomial 56,[55, 211, 241, 230, 43],⟨areaIndex (1,4,5),true,(11667/100000)⟩⟩, .regular ⟨.polynomial 57,[231, 203, 5, 2, 23],⟨areaIndex (1,4,8),true,(39617/250000)⟩⟩,
   .regular ⟨.polynomial 58,[230, 7, 6, 22, 24],⟨areaIndex (1,7,9),true,(97643/1000000)⟩⟩, .regular ⟨.polynomial 6,[17, 239, 9, 250, 224, 28, 169],⟨areaIndex (0,3,7),true,(148081/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(148081/1000000)⟩, ⟨areaIndex (1,7,9),true,(97643/1000000)⟩, ⟨areaIndex (1,4,8),true,(39617/250000)⟩,
   ⟨areaIndex (1,4,5),true,(11667/100000)⟩, ⟨areaIndex (3,8,9),true,(12429/125000)⟩, ⟨areaIndex (3,4,8),true,(94103/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(115931/1000000)⟩, ⟨areaIndex (2,3,8),true,(118359/500000)⟩, ⟨areaIndex (1,4,7),true,(29729/200000)⟩,
   ⟨areaIndex (4,7,9),true,(316149/1000000)⟩, ⟨areaIndex (3,5,9),true,(11389/40000)⟩, ⟨areaIndex (2,5,8),true,(79271/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[13, 240, 207, 251, 12, 29, 170],⟨areaIndex (0,4,7),true,(152441/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 223, 213, 16, 15, 14, 41],⟨areaIndex (1,5,8),true,(76139/250000)⟩⟩,
   .regular ⟨.polynomial 45,[57, 214, 224, 18, 19, 217, 169],⟨areaIndex (0,4,8),true,(98419/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 243, 248, 4, 258, 12, 28],⟨areaIndex (0,1,4),true,(111089/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 244, 249, 5, 259, 13, 175],⟨areaIndex (5,7,9),true,(80609/500000)⟩⟩, .regular ⟨.polynomial 11,[28, 5, 237],⟨areaIndex (0,1,3),true,(14471/40000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 246, 7],⟨areaIndex (0,1,9),true,(311337/1000000)⟩⟩, .regular ⟨.polynomial 48,[258, 6, 230],⟨areaIndex (0,2,4),true,(338441/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[245, 16, 231],⟨areaIndex (1,2,4),true,(66929/200000)⟩⟩, .regular ⟨.polynomial 15,[16, 231, 14],⟨areaIndex (2,3,4),true,(423821/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[230, 44, 5],⟨areaIndex (2,5,9),true,(375443/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 49, 217],⟨areaIndex (3,4,7),true,(12361/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(12361/40000)⟩, ⟨areaIndex (2,5,9),true,(375443/1000000)⟩, ⟨areaIndex (2,3,4),true,(423821/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(66929/200000)⟩, ⟨areaIndex (0,2,4),true,(338441/1000000)⟩, ⟨areaIndex (0,1,9),true,(311337/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(14471/40000)⟩, ⟨areaIndex (5,7,9),true,(80609/500000)⟩, ⟨areaIndex (0,1,4),true,(111089/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(98419/1000000)⟩, ⟨areaIndex (1,5,8),true,(76139/250000)⟩, ⟨areaIndex (0,4,7),true,(152441/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[224, 16, 215],⟨areaIndex (3,5,9),true,(35679/125000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (0,3,4),false,(25529/40000)⟩⟩,
   .regular ⟨.polynomial 19,[10],⟨areaIndex (1,3,4),false,(888911/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (4,5,9),false,(624557/1000000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 57] ⟨areaIndex (1,2,5),true,(145573/1000000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [253, 44] ⟨areaIndex (1,2,3),true,(66829/500000)⟩,
   .regular ⟨.polynomial 22,[36],⟨areaIndex (3,4,5),false,(69557/250000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (2,4,5),false,(576179/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33],⟨areaIndex (2,3,4),false,(26543/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[222, 22, 261, 44, 267, 35, 25],⟨areaIndex (3,7,8),true,(61133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[221, 56, 262, 273, 267, 35, 229],⟨areaIndex (4,5,7),true,(30109/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[222, 57, 263, 274, 45, 34, 226],⟨areaIndex (5,7,8),true,(132341/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(132341/1000000)⟩, ⟨areaIndex (4,5,7),true,(30109/200000)⟩, ⟨areaIndex (3,7,8),true,(61133/500000)⟩,
   ⟨areaIndex (2,3,4),false,(26543/40000)⟩, ⟨areaIndex (2,4,5),false,(576179/1000000)⟩, ⟨areaIndex (3,4,5),false,(69557/250000)⟩,
   ⟨areaIndex (1,2,3),true,(66829/500000)⟩, ⟨areaIndex (1,2,5),true,(145573/1000000)⟩, ⟨areaIndex (4,5,9),false,(624557/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(888911/1000000)⟩, ⟨areaIndex (0,3,4),false,(25529/40000)⟩, ⟨areaIndex (3,5,9),true,(35679/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 29, 21, 270, 264, 48, 33],⟨areaIndex (7,8,9),true,(130871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 13, 33, 257, 260, 250, 37],⟨areaIndex (2,7,9),true,(122207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[11, 31, 28, 40, 261, 251, 38],⟨areaIndex (2,8,9),true,(37941/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[223, 239, 25, 41, 9, 45],⟨areaIndex (2,3,8),true,(237009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[224, 240, 26, 42, 11, 195],⟨areaIndex (2,5,8),false,(263041/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[225, 241, 27, 43, 35, 16],⟨areaIndex (3,8,9),true,(99651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 8, 258, 262, 285, 46, 52],⟨areaIndex (0,5,7),true,(144067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[58, 9, 259, 263, 265, 33],⟨areaIndex (1,4,7),true,(37191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[199, 244, 43, 4, 14, 228],⟨areaIndex (1,3,8),false,(264389/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 253, 256, 12, 14],⟨areaIndex (3,4,7),false,(494271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 11, 254, 257, 204, 241],⟨areaIndex (5,7,9),false,(443217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 11, 252, 255, 260, 22, 5],⟨areaIndex (3,7,9),true,(128193/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(128193/1000000)⟩, ⟨areaIndex (5,7,9),false,(443217/1000000)⟩, ⟨areaIndex (3,4,7),false,(494271/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(264389/500000)⟩, ⟨areaIndex (1,4,7),true,(37191/250000)⟩, ⟨areaIndex (0,5,7),true,(144067/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(99651/1000000)⟩, ⟨areaIndex (2,5,8),false,(263041/500000)⟩, ⟨areaIndex (2,3,8),true,(237009/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(37941/200000)⟩, ⟨areaIndex (2,7,9),true,(122207/1000000)⟩, ⟨areaIndex (7,8,9),true,(130871/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[206, 31, 10, 256, 293, 291, 29],⟨areaIndex (0,1,7),true,(60581/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 243, 15, 42, 53, 282, 6],⟨areaIndex (0,5,8),true,(147751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 244, 16, 43, 272, 6],⟨areaIndex (1,4,8),true,(79451/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 242, 243, 247, 38, 8, 279],⟨areaIndex (0,7,8),true,(21891/200000)⟩⟩,
   .regular ⟨.polynomial 24,[268, 16],⟨areaIndex (1,3,5),true,(732191/1000000)⟩⟩, .regular ⟨.polynomial 25,[258, 19],⟨areaIndex (2,3,5),true,(180529/250000)⟩⟩,
   .regular ⟨.polynomial 28,[293, 2, 259],⟨areaIndex (0,2,8),true,(59091/200000)⟩⟩, .regular ⟨.polynomial 30,[289, 5, 255],⟨areaIndex (0,3,5),true,(333751/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[281, 12, 267],⟨areaIndex (1,2,4),true,(83691/250000)⟩⟩, .regular ⟨.polynomial 32,[277, 273, 23],⟨areaIndex (1,3,8),true,(154133/500000)⟩⟩,
   .regular ⟨.polynomial 33,[269, 266, 23],⟨areaIndex (2,4,5),true,(67309/200000)⟩⟩, .regular ⟨.polynomial 34,[269, 20, 251],⟨areaIndex (2,4,9),true,(75141/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(75141/200000)⟩, ⟨areaIndex (2,4,5),true,(67309/200000)⟩, ⟨areaIndex (1,3,8),true,(154133/500000)⟩,
   ⟨areaIndex (1,2,4),true,(83691/250000)⟩, ⟨areaIndex (0,3,5),true,(333751/1000000)⟩, ⟨areaIndex (0,2,8),true,(59091/200000)⟩,
   ⟨areaIndex (2,3,5),true,(180529/250000)⟩, ⟨areaIndex (1,3,5),true,(732191/1000000)⟩, ⟨areaIndex (0,7,8),true,(21891/200000)⟩,
   ⟨areaIndex (1,4,8),true,(79451/500000)⟩, ⟨areaIndex (0,5,8),true,(147751/1000000)⟩, ⟨areaIndex (0,1,7),true,(60581/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[268, 265, 24],⟨areaIndex (2,5,8),true,(318341/1000000)⟩⟩, .regular ⟨.polynomial 54,[261, 19, 252],⟨areaIndex (3,5,9),true,(285651/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[256, 254, 25],⟨areaIndex (4,7,9),true,(316871/1000000)⟩⟩, .regular ⟨.polynomial 38,[285, 279, 283, 12, 18],⟨areaIndex (1,4,7),true,(75003/500000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 264, 6, 10, 248],⟨areaIndex (2,3,8),true,(237367/1000000)⟩⟩, .regular ⟨.polynomial 40,[35, 3, 12, 278, 220],⟨areaIndex (1,3,9),true,(11717/100000)⟩⟩,
   .regular ⟨.polynomial 41,[288, 266, 8, 269, 250],⟨areaIndex (3,4,8),true,(11767/125000)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 1, 267, 251],⟨areaIndex (3,8,9),true,(19987/200000)⟩⟩,
   .regular ⟨.polynomial 56,[52, 271, 301, 290, 42],⟨areaIndex (1,4,5),true,(58657/500000)⟩⟩, .regular ⟨.polynomial 57,[291, 263, 5, 2, 23],⟨areaIndex (1,4,8),true,(159149/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[290, 7, 6, 22, 24],⟨areaIndex (1,7,9),true,(49263/500000)⟩⟩, .regular ⟨.polynomial 6,[17, 299, 9, 310, 284, 28, 229],⟨areaIndex (0,3,7),true,(37143/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(37143/250000)⟩, ⟨areaIndex (1,7,9),true,(49263/500000)⟩, ⟨areaIndex (1,4,8),true,(159149/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(58657/500000)⟩, ⟨areaIndex (3,8,9),true,(19987/200000)⟩, ⟨areaIndex (3,4,8),true,(11767/125000)⟩,
   ⟨areaIndex (1,3,9),true,(11717/100000)⟩, ⟨areaIndex (2,3,8),true,(237367/1000000)⟩, ⟨areaIndex (1,4,7),true,(75003/500000)⟩,
   ⟨areaIndex (4,7,9),true,(316871/1000000)⟩, ⟨areaIndex (3,5,9),true,(285651/1000000)⟩, ⟨areaIndex (2,5,8),true,(318341/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[13, 300, 267, 311, 12, 29, 230],⟨areaIndex (0,4,7),true,(154469/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 283, 273, 16, 15, 14, 40],⟨areaIndex (1,5,8),true,(76469/250000)⟩⟩,
   .regular ⟨.polynomial 45,[54, 274, 284, 18, 19, 277, 229],⟨areaIndex (0,4,8),true,(49609/500000)⟩⟩, .regular ⟨.polynomial 47,[6, 303, 308, 4, 318, 12, 28],⟨areaIndex (0,1,4),true,(55889/500000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 304, 309, 5, 319, 13, 235],⟨areaIndex (5,7,9),true,(80951/500000)⟩⟩, .regular ⟨.polynomial 11,[28, 5, 297],⟨areaIndex (0,1,3),true,(181367/500000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 306, 7],⟨areaIndex (0,1,9),true,(19543/62500)⟩⟩, .regular ⟨.polynomial 48,[318, 6, 290],⟨areaIndex (0,2,4),true,(340469/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[305, 16, 291],⟨areaIndex (1,2,4),true,(168003/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 291, 14],⟨areaIndex (2,3,4),true,(424503/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[290, 44, 5],⟨areaIndex (2,5,9),true,(377109/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 49, 277],⟨areaIndex (3,4,7),true,(154701/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(154701/500000)⟩, ⟨areaIndex (2,5,9),true,(377109/1000000)⟩, ⟨areaIndex (2,3,4),true,(424503/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(168003/500000)⟩, ⟨areaIndex (0,2,4),true,(340469/1000000)⟩, ⟨areaIndex (0,1,9),true,(19543/62500)⟩,
   ⟨areaIndex (0,1,3),true,(181367/500000)⟩, ⟨areaIndex (5,7,9),true,(80951/500000)⟩, ⟨areaIndex (0,1,4),true,(55889/500000)⟩,
   ⟨areaIndex (0,4,8),true,(49609/500000)⟩, ⟨areaIndex (1,5,8),true,(76469/250000)⟩, ⟨areaIndex (0,4,7),true,(154469/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 51,[284, 16, 275],⟨areaIndex (3,5,9),true,(57187/200000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (0,3,4),false,(318633/500000)⟩⟩,
   .regular ⟨.polynomial 19,[10],⟨areaIndex (1,3,4),false,(444111/500000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (4,5,9),false,(622891/1000000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 56] ⟨areaIndex (1,2,5),true,(146759/1000000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [313, 44] ⟨areaIndex (1,2,3),true,(134787/1000000)⟩,
   .regular ⟨.polynomial 22,[36],⟨areaIndex (3,4,5),false,(69471/250000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (2,4,5),false,(575497/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33],⟨areaIndex (2,3,4),false,(132691/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[282, 22, 321, 44, 327, 35, 25],⟨areaIndex (3,7,8),true,(61201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[281, 56, 322, 333, 327, 35, 289],⟨areaIndex (4,5,7),true,(150561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[282, 57, 323, 334, 45, 34, 286],⟨areaIndex (5,7,8),true,(66419/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(66419/500000)⟩, ⟨areaIndex (4,5,7),true,(150561/1000000)⟩, ⟨areaIndex (3,7,8),true,(61201/500000)⟩,
   ⟨areaIndex (2,3,4),false,(132691/200000)⟩, ⟨areaIndex (2,4,5),false,(575497/1000000)⟩, ⟨areaIndex (3,4,5),false,(69471/250000)⟩,
   ⟨areaIndex (1,2,3),true,(134787/1000000)⟩, ⟨areaIndex (1,2,5),true,(146759/1000000)⟩, ⟨areaIndex (4,5,9),false,(622891/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(444111/500000)⟩, ⟨areaIndex (0,3,4),false,(318633/500000)⟩, ⟨areaIndex (3,5,9),true,(57187/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 29, 21, 330, 324, 48, 33],⟨areaIndex (7,8,9),true,(2623/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 13, 33, 317, 320, 310, 37],⟨areaIndex (2,7,9),true,(613/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[11, 31, 28, 40, 321, 311, 38],⟨areaIndex (2,8,9),true,(38223/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[283, 299, 25, 41, 9, 45],⟨areaIndex (2,3,8),true,(237473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[284, 300, 26, 42, 11, 255],⟨areaIndex (2,5,8),false,(105131/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[285, 301, 27, 43, 35, 16],⟨areaIndex (3,8,9),true,(12503/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 8, 318, 322, 345, 46, 52],⟨areaIndex (0,5,7),true,(36243/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[58, 9, 319, 323, 325, 33],⟨areaIndex (1,4,7),true,(150049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[259, 304, 43, 4, 14, 288],⟨areaIndex (1,3,8),false,(52729/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 313, 316, 12, 14],⟨areaIndex (3,4,7),false,(493933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 11, 314, 317, 264, 301],⟨areaIndex (5,7,9),false,(55361/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 11, 312, 315, 320, 22, 5],⟨areaIndex (3,7,9),true,(128377/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(128377/1000000)⟩, ⟨areaIndex (5,7,9),false,(55361/125000)⟩, ⟨areaIndex (3,4,7),false,(493933/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(52729/100000)⟩, ⟨areaIndex (1,4,7),true,(150049/1000000)⟩, ⟨areaIndex (0,5,7),true,(36243/250000)⟩,
   ⟨areaIndex (3,8,9),true,(12503/125000)⟩, ⟨areaIndex (2,5,8),false,(105131/200000)⟩, ⟨areaIndex (2,3,8),true,(237473/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(38223/200000)⟩, ⟨areaIndex (2,7,9),true,(613/5000)⟩, ⟨areaIndex (7,8,9),true,(2623/20000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[266, 31, 10, 316, 353, 351, 29],⟨areaIndex (0,1,7),true,(121337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 303, 15, 42, 53, 342, 6],⟨areaIndex (0,5,8),true,(74117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 304, 16, 43, 332, 6],⟨areaIndex (1,4,8),true,(79633/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 302, 303, 307, 38, 8, 339],⟨areaIndex (0,7,8),true,(109937/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[328, 16],⟨areaIndex (1,3,5),true,(45793/62500)⟩⟩, .regular ⟨.polynomial 25,[318, 19],⟨areaIndex (2,3,5),true,(180563/250000)⟩⟩,
   .regular ⟨.polynomial 28,[353, 2, 319],⟨areaIndex (0,2,8),true,(295937/1000000)⟩⟩, .regular ⟨.polynomial 30,[349, 5, 315],⟨areaIndex (0,3,5),true,(167117/500000)⟩⟩,
   .regular ⟨.polynomial 31,[341, 12, 327],⟨areaIndex (1,2,4),true,(336049/1000000)⟩⟩, .regular ⟨.polynomial 32,[337, 333, 23],⟨areaIndex (1,3,8),true,(154201/500000)⟩⟩,
   .regular ⟨.polynomial 33,[329, 326, 23],⟨areaIndex (2,4,5),true,(336561/1000000)⟩⟩, .regular ⟨.polynomial 34,[329, 20, 311],⟨areaIndex (2,4,9),true,(75423/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(75423/200000)⟩, ⟨areaIndex (2,4,5),true,(336561/1000000)⟩, ⟨areaIndex (1,3,8),true,(154201/500000)⟩,
   ⟨areaIndex (1,2,4),true,(336049/1000000)⟩, ⟨areaIndex (0,3,5),true,(167117/500000)⟩, ⟨areaIndex (0,2,8),true,(295937/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(180563/250000)⟩, ⟨areaIndex (1,3,5),true,(45793/62500)⟩, ⟨areaIndex (0,7,8),true,(109937/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(79633/500000)⟩, ⟨areaIndex (0,5,8),true,(74117/500000)⟩, ⟨areaIndex (0,1,7),true,(121337/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[328, 325, 24],⟨areaIndex (2,5,8),true,(159419/500000)⟩⟩, .regular ⟨.polynomial 54,[321, 19, 312],⟨areaIndex (3,5,9),true,(35753/125000)⟩⟩,
   .regular ⟨.polynomial 36,[316, 314, 25],⟨areaIndex (4,7,9),true,(6343/20000)⟩⟩, .regular ⟨.polynomial 38,[345, 339, 343, 12, 18],⟨areaIndex (1,4,7),true,(150493/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 324, 6, 10, 308],⟨areaIndex (2,3,8),true,(118807/500000)⟩⟩, .regular ⟨.polynomial 40,[35, 3, 12, 338, 280],⟨areaIndex (1,3,9),true,(1838/15625)⟩⟩,
   .regular ⟨.polynomial 41,[348, 326, 8, 329, 310],⟨areaIndex (3,4,8),true,(23537/250000)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 1, 327, 311],⟨areaIndex (3,8,9),true,(50067/500000)⟩⟩,
   .regular ⟨.polynomial 56,[52, 331, 361, 350, 42],⟨areaIndex (1,4,5),true,(117591/1000000)⟩⟩, .regular ⟨.polynomial 57,[351, 323, 5, 2, 23],⟨areaIndex (1,4,8),true,(79677/500000)⟩⟩,
   .regular ⟨.polynomial 58,[350, 7, 6, 22, 24],⟨areaIndex (1,7,9),true,(24707/250000)⟩⟩, .regular ⟨.polynomial 6,[17, 359, 9, 370, 344, 28, 289],⟨areaIndex (0,3,7),true,(74377/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(74377/500000)⟩, ⟨areaIndex (1,7,9),true,(24707/250000)⟩, ⟨areaIndex (1,4,8),true,(79677/500000)⟩,
   ⟨areaIndex (1,4,5),true,(117591/1000000)⟩, ⟨areaIndex (3,8,9),true,(50067/500000)⟩, ⟨areaIndex (3,4,8),true,(23537/250000)⟩,
   ⟨areaIndex (1,3,9),true,(1838/15625)⟩, ⟨areaIndex (2,3,8),true,(118807/500000)⟩, ⟨areaIndex (1,4,7),true,(150493/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(6343/20000)⟩, ⟨areaIndex (3,5,9),true,(35753/125000)⟩, ⟨areaIndex (2,5,8),true,(159419/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[13, 360, 327, 371, 12, 29, 290],⟨areaIndex (0,4,7),true,(77613/500000)⟩⟩, .regular ⟨.polynomial 44,[20, 343, 333, 16, 15, 14, 40],⟨areaIndex (1,5,8),true,(153129/500000)⟩⟩,
   .regular ⟨.polynomial 45,[54, 334, 344, 18, 19, 337, 289],⟨areaIndex (0,4,8),true,(3981/40000)⟩⟩, .regular ⟨.polynomial 47,[6, 363, 368, 4, 378, 12, 28],⟨areaIndex (0,1,4),true,(112041/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 364, 369, 5, 379, 13, 295],⟨areaIndex (5,7,9),true,(162163/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 5, 357],⟨areaIndex (0,1,3),true,(363091/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 366, 7],⟨areaIndex (0,1,9),true,(62633/200000)⟩⟩, .regular ⟨.polynomial 48,[378, 6, 350],⟨areaIndex (0,2,4),true,(170613/500000)⟩⟩,
   .regular ⟨.polynomial 50,[365, 16, 351],⟨areaIndex (1,2,4),true,(336493/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 351, 14],⟨areaIndex (2,3,4),true,(212381/500000)⟩⟩,
   .regular ⟨.polynomial 17,[350, 44, 5],⟨areaIndex (2,5,9),true,(377763/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 49, 337],⟨areaIndex (3,4,7),true,(6191/20000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(6191/20000)⟩, ⟨areaIndex (2,5,9),true,(377763/1000000)⟩, ⟨areaIndex (2,3,4),true,(212381/500000)⟩,
   ⟨areaIndex (1,2,4),true,(336493/1000000)⟩, ⟨areaIndex (0,2,4),true,(170613/500000)⟩, ⟨areaIndex (0,1,9),true,(62633/200000)⟩,
   ⟨areaIndex (0,1,3),true,(363091/1000000)⟩, ⟨areaIndex (5,7,9),true,(162163/1000000)⟩, ⟨areaIndex (0,1,4),true,(112041/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3981/40000)⟩, ⟨areaIndex (1,5,8),true,(153129/500000)⟩, ⟨areaIndex (0,4,7),true,(77613/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[344, 16, 335],⟨areaIndex (3,5,9),true,(143067/500000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (0,3,4),false,(636909/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10],⟨areaIndex (1,3,4),false,(887959/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (4,5,9),false,(622237/1000000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 56] ⟨areaIndex (1,2,5),true,(36799/250000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [373, 44] ⟨areaIndex (1,2,3),true,(135193/1000000)⟩,
   .regular ⟨.polynomial 22,[36],⟨areaIndex (3,4,5),false,(69437/250000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (2,4,5),false,(287619/500000)⟩⟩,
   .regular ⟨.polynomial 23,[33],⟨areaIndex (2,3,4),false,(663439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[342, 22, 381, 44, 387, 35, 25],⟨areaIndex (3,7,8),true,(24491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[341, 56, 382, 393, 387, 35, 349],⟨areaIndex (4,5,7),true,(150563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[342, 57, 383, 394, 45, 34, 346],⟨areaIndex (5,7,8),true,(133021/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(133021/1000000)⟩, ⟨areaIndex (4,5,7),true,(150563/1000000)⟩, ⟨areaIndex (3,7,8),true,(24491/200000)⟩,
   ⟨areaIndex (2,3,4),false,(663439/1000000)⟩, ⟨areaIndex (2,4,5),false,(287619/500000)⟩, ⟨areaIndex (3,4,5),false,(69437/250000)⟩,
   ⟨areaIndex (1,2,3),true,(135193/1000000)⟩, ⟨areaIndex (1,2,5),true,(36799/250000)⟩, ⟨areaIndex (4,5,9),false,(622237/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(887959/1000000)⟩, ⟨areaIndex (0,3,4),false,(636909/1000000)⟩, ⟨areaIndex (3,5,9),true,(143067/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 29, 21, 390, 384, 48, 33],⟨areaIndex (7,8,9),true,(131257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 13, 33, 377, 380, 370, 37],⟨areaIndex (2,7,9),true,(30689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[11, 31, 28, 40, 381, 371, 38],⟨areaIndex (2,8,9),true,(191677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[343, 359, 25, 41, 9, 45],⟨areaIndex (2,3,8),true,(59413/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[344, 360, 26, 42, 11, 315],⟨areaIndex (2,5,8),false,(52549/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[345, 361, 27, 43, 35, 16],⟨areaIndex (3,8,9),true,(12521/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 8, 378, 382, 405, 46, 52],⟨areaIndex (0,5,7),true,(145289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[58, 9, 379, 383, 385, 33],⟨areaIndex (1,4,7),true,(150509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[319, 364, 43, 4, 14, 348],⟨areaIndex (1,3,8),false,(263353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 373, 376, 12, 14],⟨areaIndex (3,4,7),false,(7716/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 11, 374, 377, 324, 361],⟨areaIndex (5,7,9),false,(442763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 11, 372, 375, 380, 22, 5],⟨areaIndex (3,7,9),true,(2007/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(2007/15625)⟩, ⟨areaIndex (5,7,9),false,(442763/1000000)⟩, ⟨areaIndex (3,4,7),false,(7716/15625)⟩,
   ⟨areaIndex (1,3,8),false,(263353/500000)⟩, ⟨areaIndex (1,4,7),true,(150509/1000000)⟩, ⟨areaIndex (0,5,7),true,(145289/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(12521/125000)⟩, ⟨areaIndex (2,5,8),false,(52549/100000)⟩, ⟨areaIndex (2,3,8),true,(59413/250000)⟩,
   ⟨areaIndex (2,8,9),true,(191677/1000000)⟩, ⟨areaIndex (2,7,9),true,(30689/250000)⟩, ⟨areaIndex (7,8,9),true,(131257/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[326, 31, 10, 376, 413, 411, 29],⟨areaIndex (0,1,7),true,(60699/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 363, 15, 42, 53, 402, 6],⟨areaIndex (0,5,8),true,(148399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 364, 16, 43, 392, 6],⟨areaIndex (1,4,8),true,(159393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 362, 363, 367, 38, 8, 399],⟨areaIndex (0,7,8),true,(22023/200000)⟩⟩,
   .regular ⟨.polynomial 24,[388, 16],⟨areaIndex (1,3,5),true,(732871/1000000)⟩⟩, .regular ⟨.polynomial 25,[378, 19],⟨areaIndex (2,3,5),true,(144461/200000)⟩⟩,
   .regular ⟨.polynomial 28,[413, 2, 379],⟨areaIndex (0,2,8),true,(59223/200000)⟩⟩, .regular ⟨.polynomial 30,[409, 5, 375],⟨areaIndex (0,3,5),true,(334399/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[401, 12, 387],⟨areaIndex (1,2,4),true,(336509/1000000)⟩⟩, .regular ⟨.polynomial 32,[397, 393, 23],⟨areaIndex (1,3,8),true,(61691/200000)⟩⟩,
   .regular ⟨.polynomial 33,[389, 386, 23],⟨areaIndex (2,4,5),true,(336563/1000000)⟩⟩, .regular ⟨.polynomial 34,[389, 20, 371],⟨areaIndex (2,4,9),true,(377677/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(377677/1000000)⟩, ⟨areaIndex (2,4,5),true,(336563/1000000)⟩, ⟨areaIndex (1,3,8),true,(61691/200000)⟩,
   ⟨areaIndex (1,2,4),true,(336509/1000000)⟩, ⟨areaIndex (0,3,5),true,(334399/1000000)⟩, ⟨areaIndex (0,2,8),true,(59223/200000)⟩,
   ⟨areaIndex (2,3,5),true,(144461/200000)⟩, ⟨areaIndex (1,3,5),true,(732871/1000000)⟩, ⟨areaIndex (0,7,8),true,(22023/200000)⟩,
   ⟨areaIndex (1,4,8),true,(159393/1000000)⟩, ⟨areaIndex (0,5,8),true,(148399/1000000)⟩, ⟨areaIndex (0,1,7),true,(60699/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 35,[388, 385, 24],⟨areaIndex (2,5,8),true,(319021/1000000)⟩⟩, .regular ⟨.polynomial 54,[381, 19, 372],⟨areaIndex (3,5,9),true,(35771/125000)⟩⟩,
   .regular ⟨.polynomial 36,[376, 374, 25],⟨areaIndex (4,7,9),true,(317257/1000000)⟩⟩, .regular ⟨.polynomial 38,[405, 399, 403, 12, 18],⟨areaIndex (1,4,7),true,(75341/500000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 384, 6, 10, 368],⟨areaIndex (2,3,8),true,(59427/250000)⟩⟩, .regular ⟨.polynomial 40,[35, 3, 12, 398, 340],⟨areaIndex (1,3,9),true,(589/5000)⟩⟩,
   .regular ⟨.polynomial 41,[408, 386, 8, 389, 370],⟨areaIndex (3,4,8),true,(94153/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 1, 387, 371],⟨areaIndex (3,8,9),true,(10021/100000)⟩⟩,
   .regular ⟨.polynomial 56,[52, 391, 421, 410, 42],⟨areaIndex (1,4,5),true,(1839/15625)⟩⟩, .regular ⟨.polynomial 57,[411, 383, 5, 2, 23],⟨areaIndex (1,4,8),true,(159427/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[410, 7, 6, 22, 24],⟨areaIndex (1,7,9),true,(98941/1000000)⟩⟩, .regular ⟨.polynomial 6,[17, 419, 9, 430, 404, 28, 349],⟨areaIndex (0,3,7),true,(7441/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(7441/50000)⟩, ⟨areaIndex (1,7,9),true,(98941/1000000)⟩, ⟨areaIndex (1,4,8),true,(159427/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(1839/15625)⟩, ⟨areaIndex (3,8,9),true,(10021/100000)⟩, ⟨areaIndex (3,4,8),true,(94153/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(589/5000)⟩, ⟨areaIndex (2,3,8),true,(59427/250000)⟩, ⟨areaIndex (1,4,7),true,(75341/500000)⟩,
   ⟨areaIndex (4,7,9),true,(317257/1000000)⟩, ⟨areaIndex (3,5,9),true,(35771/125000)⟩, ⟨areaIndex (2,5,8),true,(319021/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 43,[13, 420, 387, 431, 12, 29, 350],⟨areaIndex (0,4,7),true,(31101/200000)⟩⟩, .regular ⟨.polynomial 44,[20, 403, 393, 16, 15, 14, 40],⟨areaIndex (1,5,8),true,(306383/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[54, 394, 404, 18, 19, 397, 349],⟨areaIndex (0,4,8),true,(49819/500000)⟩⟩, .regular ⟨.polynomial 47,[6, 423, 428, 4, 438, 12, 28],⟨areaIndex (0,1,4),true,(112141/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 424, 429, 5, 439, 13, 355],⟨areaIndex (5,7,9),true,(162261/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 5, 417],⟨areaIndex (0,1,3),true,(181609/500000)⟩⟩,
   .regular ⟨.polynomial 59,[29, 426, 7],⟨areaIndex (0,1,9),true,(313339/1000000)⟩⟩, .regular ⟨.polynomial 48,[438, 6, 410],⟨areaIndex (0,2,4),true,(68301/200000)⟩⟩,
   .regular ⟨.polynomial 50,[425, 16, 411],⟨areaIndex (1,2,4),true,(168341/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 411, 14],⟨areaIndex (2,3,4),true,(424861/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[410, 44, 5],⟨areaIndex (2,5,9),true,(378017/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 49, 397],⟨areaIndex (3,4,7),true,(38701/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(38701/125000)⟩, ⟨areaIndex (2,5,9),true,(378017/1000000)⟩, ⟨areaIndex (2,3,4),true,(424861/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(168341/500000)⟩, ⟨areaIndex (0,2,4),true,(68301/200000)⟩, ⟨areaIndex (0,1,9),true,(313339/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(181609/500000)⟩, ⟨areaIndex (5,7,9),true,(162261/1000000)⟩, ⟨areaIndex (0,1,4),true,(112141/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(49819/500000)⟩, ⟨areaIndex (1,5,8),true,(306383/1000000)⟩, ⟨areaIndex (0,4,7),true,(31101/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 51,[404, 16, 395],⟨areaIndex (3,5,9),true,(28621/100000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (0,3,4),false,(318391/500000)⟩⟩,
   .regular ⟨.polynomial 19,[10],⟨areaIndex (1,3,4),false,(887859/1000000)⟩⟩, .regular ⟨.polynomial 61,[28],⟨areaIndex (2,4,9),false,(663437/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (4,5,9),false,(621983/1000000)⟩⟩, .support 52 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 57] ⟨areaIndex (1,2,5),true,(36841/250000)⟩,
   .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [434, 45] ⟨areaIndex (1,2,3),true,(16919/125000)⟩, .regular ⟨.polynomial 22,[37],⟨areaIndex (3,4,5),false,(55539/200000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(575139/1000000)⟩⟩, .regular ⟨.polynomial 23,[34],⟨areaIndex (2,3,4),false,(663437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[403, 23, 442, 45, 448, 36, 26],⟨areaIndex (3,7,8),true,(30619/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[402, 57, 443, 454, 45, 34, 406],⟨areaIndex (5,7,8),true,(133087/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(133087/1000000)⟩, ⟨areaIndex (3,7,8),true,(30619/250000)⟩, ⟨areaIndex (2,3,4),false,(663437/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(575139/1000000)⟩, ⟨areaIndex (3,4,5),false,(55539/200000)⟩, ⟨areaIndex (1,2,3),true,(16919/125000)⟩,
   ⟨areaIndex (1,2,5),true,(36841/250000)⟩, ⟨areaIndex (4,5,9),false,(621983/1000000)⟩, ⟨areaIndex (2,4,9),false,(663437/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(887859/1000000)⟩, ⟨areaIndex (0,3,4),false,(318391/500000)⟩, ⟨areaIndex (3,5,9),true,(28621/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 29, 21, 450, 444, 48, 33],⟨areaIndex (7,8,9),true,(65649/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 13, 33, 437, 440, 430, 37],⟨areaIndex (2,7,9),true,(61409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[11, 31, 28, 40, 441, 431, 38],⟨areaIndex (2,8,9),true,(1919/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[403, 419, 25, 41, 8, 45],⟨areaIndex (2,3,8),true,(237723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[404, 420, 26, 42, 10, 375],⟨areaIndex (2,5,8),false,(21017/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[405, 421, 27, 43, 35, 16],⟨areaIndex (3,8,9),true,(100223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[57, 7, 438, 442, 465, 46, 52],⟨areaIndex (0,5,7),true,(29081/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[58, 8, 439, 443, 445, 33],⟨areaIndex (1,4,7),true,(4709/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[379, 424, 43, 4, 13, 408],⟨areaIndex (1,3,8),false,(52649/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 70, 433, 436, 11, 13],⟨areaIndex (3,4,7),false,(98757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[13, 71, 434, 437, 384, 421],⟨areaIndex (5,7,9),false,(88543/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[19, 419, 8, 437, 13, 440],⟨areaIndex (2,3,8),false,(464401/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(464401/1000000)⟩, ⟨areaIndex (5,7,9),false,(88543/200000)⟩, ⟨areaIndex (3,4,7),false,(98757/200000)⟩,
   ⟨areaIndex (1,3,8),false,(52649/100000)⟩, ⟨areaIndex (1,4,7),true,(4709/31250)⟩, ⟨areaIndex (0,5,7),true,(29081/200000)⟩,
   ⟨areaIndex (3,8,9),true,(100223/1000000)⟩, ⟨areaIndex (2,5,8),false,(21017/40000)⟩, ⟨areaIndex (2,3,8),true,(237723/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(1919/10000)⟩, ⟨areaIndex (2,7,9),true,(61409/500000)⟩, ⟨areaIndex (7,8,9),true,(65649/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 12, 433, 436, 441, 23, 6],⟨areaIndex (3,7,9),true,(32119/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[387, 32, 11, 437, 474, 472, 30],⟨areaIndex (0,1,7),true,(6071/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 424, 15, 43, 54, 463, 7],⟨areaIndex (0,5,8),true,(148457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 425, 16, 44, 453, 7],⟨areaIndex (1,4,8),true,(159441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 423, 424, 428, 39, 9, 460],⟨areaIndex (0,7,8),true,(110181/1000000)⟩⟩, .regular ⟨.polynomial 24,[449, 17],⟨areaIndex (1,3,5),true,(732937/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[439, 19],⟨areaIndex (2,3,5),true,(361163/500000)⟩⟩, .regular ⟨.polynomial 28,[474, 2, 440],⟨areaIndex (0,2,8),true,(296181/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[470, 5, 436],⟨areaIndex (0,3,5),true,(334457/1000000)⟩⟩, .regular ⟨.polynomial 31,[462, 13, 448],⟨areaIndex (1,2,4),true,(21043/62500)⟩⟩,
   .regular ⟨.polynomial 32,[458, 454, 23],⟨areaIndex (1,3,8),true,(77119/250000)⟩⟩, .regular ⟨.polynomial 34,[449, 20, 431],⟨areaIndex (2,4,9),true,(3779/10000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(3779/10000)⟩, ⟨areaIndex (1,3,8),true,(77119/250000)⟩, ⟨areaIndex (1,2,4),true,(21043/62500)⟩,
   ⟨areaIndex (0,3,5),true,(334457/1000000)⟩, ⟨areaIndex (0,2,8),true,(296181/1000000)⟩, ⟨areaIndex (2,3,5),true,(361163/500000)⟩,
   ⟨areaIndex (1,3,5),true,(732937/1000000)⟩, ⟨areaIndex (0,7,8),true,(110181/1000000)⟩, ⟨areaIndex (1,4,8),true,(159441/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(148457/1000000)⟩, ⟨areaIndex (0,1,7),true,(6071/50000)⟩, ⟨areaIndex (3,7,9),true,(32119/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 35,[448, 445, 24],⟨areaIndex (2,5,8),true,(319087/1000000)⟩⟩, .regular ⟨.polynomial 54,[441, 19, 432],⟨areaIndex (3,5,9),true,(286223/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[436, 434, 25],⟨areaIndex (4,7,9),true,(158649/500000)⟩⟩, .regular ⟨.polynomial 38,[465, 459, 463, 11, 18],⟨areaIndex (1,4,7),true,(150753/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 444, 5, 9, 428],⟨areaIndex (2,3,8),true,(14859/62500)⟩⟩, .regular ⟨.polynomial 40,[34, 3, 11, 458, 400],⟨areaIndex (1,3,9),true,(23573/200000)⟩⟩,
   .regular ⟨.polynomial 41,[468, 446, 7, 449, 430],⟨areaIndex (3,4,8),true,(18831/200000)⟩⟩, .regular ⟨.polynomial 42,[8, 5, 1, 447, 431],⟨areaIndex (3,8,9),true,(100239/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[52, 451, 481, 470, 42],⟨areaIndex (1,4,5),true,(58867/500000)⟩⟩, .regular ⟨.polynomial 57,[471, 443, 5, 2, 23],⟨areaIndex (1,4,8),true,(79727/500000)⟩⟩,
   .regular ⟨.polynomial 58,[470, 7, 6, 21, 24],⟨areaIndex (1,7,9),true,(12373/125000)⟩⟩, .regular ⟨.polynomial 6,[16, 479, 9, 490, 464, 28, 409],⟨areaIndex (0,3,7),true,(29769/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(29769/200000)⟩, ⟨areaIndex (1,7,9),true,(12373/125000)⟩, ⟨areaIndex (1,4,8),true,(79727/500000)⟩,
   ⟨areaIndex (1,4,5),true,(58867/500000)⟩, ⟨areaIndex (3,8,9),true,(100239/1000000)⟩, ⟨areaIndex (3,4,8),true,(18831/200000)⟩,
   ⟨areaIndex (1,3,9),true,(23573/200000)⟩, ⟨areaIndex (2,3,8),true,(14859/62500)⟩, ⟨areaIndex (1,4,7),true,(150753/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(158649/500000)⟩, ⟨areaIndex (3,5,9),true,(286223/1000000)⟩, ⟨areaIndex (2,5,8),true,(319087/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 43,[73, 480, 447, 491, 12, 29, 410],⟨areaIndex (0,4,7),true,(155611/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 463, 453, 15, 14, 74, 39],⟨areaIndex (1,5,8),true,(306429/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[54, 454, 464, 17, 18, 457, 409],⟨areaIndex (0,4,8),true,(99679/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 483, 488, 4, 498, 12, 28],⟨areaIndex (0,1,4),true,(112179/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 484, 489, 5, 499, 13, 415],⟨areaIndex (5,7,9),true,(81149/500000)⟩⟩, .regular ⟨.polynomial 11,[27, 5, 477],⟨areaIndex (0,1,3),true,(72653/200000)⟩⟩,
   .regular ⟨.polynomial 59,[28, 486, 7],⟨areaIndex (0,1,9),true,(78351/250000)⟩⟩, .regular ⟨.polynomial 48,[498, 6, 470],⟨areaIndex (0,2,4),true,(341611/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[485, 16, 471],⟨areaIndex (1,2,4),true,(336753/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 471, 14],⟨areaIndex (2,3,4),true,(424899/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[470, 44, 5],⟨areaIndex (2,5,9),true,(94529/250000)⟩⟩, .regular ⟨.polynomial 60,[16, 48, 457],⟨areaIndex (3,4,7),true,(309631/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(309631/1000000)⟩, ⟨areaIndex (2,5,9),true,(94529/250000)⟩, ⟨areaIndex (2,3,4),true,(424899/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(336753/1000000)⟩, ⟨areaIndex (0,2,4),true,(341611/1000000)⟩, ⟨areaIndex (0,1,9),true,(78351/250000)⟩,
   ⟨areaIndex (0,1,3),true,(72653/200000)⟩, ⟨areaIndex (5,7,9),true,(81149/500000)⟩, ⟨areaIndex (0,1,4),true,(112179/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(99679/1000000)⟩, ⟨areaIndex (1,5,8),true,(306429/1000000)⟩, ⟨areaIndex (0,4,7),true,(155611/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 51,[464, 16, 455],⟨areaIndex (3,5,9),true,(286239/1000000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (0,3,4),false,(127347/200000)⟩⟩,
   .regular ⟨.polynomial 19,[10],⟨areaIndex (1,3,4),false,(887821/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (4,5,9),false,(155471/250000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 55] ⟨areaIndex (1,2,5),true,(147427/1000000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [493, 44] ⟨areaIndex (1,2,3),true,(135411/1000000)⟩,
   .regular ⟨.polynomial 22,[35],⟨areaIndex (3,4,5),false,(138837/500000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (2,4,5),false,(575101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[461, 21, 500, 42, 506, 33, 24],⟨areaIndex (3,7,8),true,(30621/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[460, 55, 501, 512, 42, 32, 464],⟨areaIndex (5,7,8),true,(133111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[8, 27, 19, 508, 502, 45, 31],⟨areaIndex (7,8,9),true,(65657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 11, 31, 495, 498, 488, 35],⟨areaIndex (2,7,9),true,(122843/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(122843/1000000)⟩, ⟨areaIndex (7,8,9),true,(65657/500000)⟩, ⟨areaIndex (5,7,8),true,(133111/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(30621/250000)⟩, ⟨areaIndex (2,4,5),false,(575101/1000000)⟩, ⟨areaIndex (3,4,5),false,(138837/500000)⟩,
   ⟨areaIndex (1,2,3),true,(135411/1000000)⟩, ⟨areaIndex (1,2,5),true,(147427/1000000)⟩, ⟨areaIndex (4,5,9),false,(155471/250000)⟩,
   ⟨areaIndex (1,3,4),false,(887821/1000000)⟩, ⟨areaIndex (0,3,4),false,(127347/200000)⟩, ⟨areaIndex (3,5,9),true,(286239/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[9, 29, 26, 37, 499, 489, 36],⟨areaIndex (2,8,9),true,(191989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[461, 477, 23, 38, 7, 42],⟨areaIndex (2,3,8),true,(951/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[462, 478, 24, 39, 9, 433],⟨areaIndex (2,5,8),false,(2627/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[463, 479, 25, 40, 33, 14],⟨areaIndex (3,8,9),true,(25061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[55, 7, 496, 500, 523, 43, 49],⟨areaIndex (0,5,7),true,(145447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[56, 8, 497, 501, 503, 31],⟨areaIndex (1,4,7),true,(30151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[437, 482, 41, 4, 12, 466],⟨areaIndex (1,3,8),false,(131603/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 128, 491, 494, 69, 12],⟨areaIndex (3,4,7),false,(493771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[12, 129, 492, 495, 442, 479],⟨areaIndex (5,7,9),false,(55337/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 11, 490, 493, 498, 20, 5],⟨areaIndex (3,7,9),true,(128487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[444, 29, 10, 494, 531, 529, 27],⟨areaIndex (0,1,7),true,(121429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 481, 14, 40, 50, 520, 6],⟨areaIndex (0,5,8),true,(74239/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(74239/500000)⟩, ⟨areaIndex (0,1,7),true,(121429/1000000)⟩, ⟨areaIndex (3,7,9),true,(128487/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(55337/125000)⟩, ⟨areaIndex (3,4,7),false,(493771/1000000)⟩, ⟨areaIndex (1,3,8),false,(131603/250000)⟩,
   ⟨areaIndex (1,4,7),true,(30151/200000)⟩, ⟨areaIndex (0,5,7),true,(145447/1000000)⟩, ⟨areaIndex (3,8,9),true,(25061/250000)⟩,
   ⟨areaIndex (2,5,8),false,(2627/5000)⟩, ⟨areaIndex (2,3,8),true,(951/4000)⟩, ⟨areaIndex (2,8,9),true,(191989/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 482, 15, 41, 510, 6],⟨areaIndex (1,4,8),true,(159459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 480, 481, 485, 36, 8, 517],⟨areaIndex (0,7,8),true,(55103/500000)⟩⟩,
   .regular ⟨.polynomial 24,[506, 16],⟨areaIndex (1,3,5),true,(732961/1000000)⟩⟩, .regular ⟨.polynomial 25,[496, 18],⟨areaIndex (2,3,5),true,(361167/500000)⟩⟩,
   .regular ⟨.polynomial 28,[531, 2, 497],⟨areaIndex (0,2,8),true,(148103/500000)⟩⟩, .regular ⟨.polynomial 30,[527, 5, 493],⟨areaIndex (0,3,5),true,(167239/500000)⟩⟩,
   .regular ⟨.polynomial 31,[519, 12, 505],⟨areaIndex (1,2,4),true,(67351/200000)⟩⟩, .regular ⟨.polynomial 32,[515, 511, 22],⟨areaIndex (1,3,8),true,(77121/250000)⟩⟩,
   .regular ⟨.polynomial 34,[506, 19, 488],⟨areaIndex (2,4,9),true,(377989/1000000)⟩⟩, .regular ⟨.polynomial 35,[505, 502, 23],⟨areaIndex (2,5,8),true,(319111/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[498, 18, 489],⟨areaIndex (3,5,9),true,(71561/250000)⟩⟩, .regular ⟨.polynomial 36,[493, 491, 24],⟨areaIndex (4,7,9),true,(158657/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(158657/500000)⟩, ⟨areaIndex (3,5,9),true,(71561/250000)⟩, ⟨areaIndex (2,5,8),true,(319111/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(377989/1000000)⟩, ⟨areaIndex (1,3,8),true,(77121/250000)⟩, ⟨areaIndex (1,2,4),true,(67351/200000)⟩,
   ⟨areaIndex (0,3,5),true,(167239/500000)⟩, ⟨areaIndex (0,2,8),true,(148103/500000)⟩, ⟨areaIndex (2,3,5),true,(361167/500000)⟩,
   ⟨areaIndex (1,3,5),true,(732961/1000000)⟩, ⟨areaIndex (0,7,8),true,(55103/500000)⟩, ⟨areaIndex (1,4,8),true,(159459/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 38,[522, 516, 520, 11, 17],⟨areaIndex (1,4,7),true,(75389/500000)⟩⟩, .regular ⟨.polynomial 2,[31, 501, 5, 9, 485],⟨areaIndex (2,3,8),true,(118879/500000)⟩⟩,
   .regular ⟨.polynomial 40,[32, 3, 11, 515, 457],⟨areaIndex (1,3,9),true,(117889/1000000)⟩⟩, .regular ⟨.polynomial 41,[525, 503, 7, 506, 487],⟨areaIndex (3,4,8),true,(23539/250000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 5, 1, 504, 488],⟨areaIndex (3,8,9),true,(401/4000)⟩⟩, .regular ⟨.polynomial 56,[49, 508, 538, 527, 39],⟨areaIndex (1,4,5),true,(29437/250000)⟩⟩,
   .regular ⟨.polynomial 57,[528, 500, 5, 2, 22],⟨areaIndex (1,4,8),true,(159463/1000000)⟩⟩, .regular ⟨.polynomial 58,[527, 7, 6, 21, 23],⟨areaIndex (1,7,9),true,(98999/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 536, 9, 547, 521, 27, 466],⟨areaIndex (0,3,7),true,(74427/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 519, 509, 14, 13, 130, 95],⟨areaIndex (1,5,8),true,(153223/500000)⟩⟩,
   .regular ⟨.polynomial 45,[50, 510, 520, 16, 17, 513, 465],⟨areaIndex (0,4,8),true,(19939/200000)⟩⟩, .regular ⟨.polynomial 47,[5, 539, 544, 3, 554, 11, 26],⟨areaIndex (0,1,4),true,(112193/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(112193/1000000)⟩, ⟨areaIndex (0,4,8),true,(19939/200000)⟩, ⟨areaIndex (1,5,8),true,(153223/500000)⟩,
   ⟨areaIndex (0,3,7),true,(74427/500000)⟩, ⟨areaIndex (1,7,9),true,(98999/1000000)⟩, ⟨areaIndex (1,4,8),true,(159463/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(29437/250000)⟩, ⟨areaIndex (3,8,9),true,(401/4000)⟩, ⟨areaIndex (3,4,8),true,(23539/250000)⟩,
   ⟨areaIndex (1,3,9),true,(117889/1000000)⟩, ⟨areaIndex (2,3,8),true,(118879/500000)⟩, ⟨areaIndex (1,4,7),true,(75389/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 47,[6, 540, 545, 4, 555, 12, 471],⟨areaIndex (5,7,9),true,(20289/125000)⟩⟩, .regular ⟨.polynomial 11,[26, 4, 533],⟨areaIndex (0,1,3),true,(363283/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[27, 542, 6],⟨areaIndex (0,1,9),true,(78357/250000)⟩⟩, .regular ⟨.polynomial 50,[540, 14, 526],⟨areaIndex (1,2,4),true,(168389/500000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 526, 12],⟨areaIndex (2,3,4),true,(212457/500000)⟩⟩, .regular ⟨.polynomial 60,[13, 44, 511],⟨areaIndex (3,4,7),true,(7741/25000)⟩⟩,
   .regular ⟨.polynomial 51,[518, 13, 509],⟨areaIndex (3,5,9),true,(229/800)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (0,3,4),false,(636717/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8],⟨areaIndex (1,3,4),false,(887807/1000000)⟩⟩, .support 52 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,5),true,(147451/1000000)⟩,
   .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [546, 39] ⟨areaIndex (1,2,3),true,(135433/1000000)⟩, .regular ⟨.polynomial 22,[31],⟨areaIndex (3,4,5),false,(138833/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(138833/500000)⟩, ⟨areaIndex (1,2,3),true,(135433/1000000)⟩, ⟨areaIndex (1,2,5),true,(147451/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(887807/1000000)⟩, ⟨areaIndex (0,3,4),false,(636717/1000000)⟩, ⟨areaIndex (3,5,9),true,(229/800)⟩,
   ⟨areaIndex (3,4,7),true,(7741/25000)⟩, ⟨areaIndex (2,3,4),true,(212457/500000)⟩, ⟨areaIndex (1,2,4),true,(168389/500000)⟩,
   ⟨areaIndex (0,1,9),true,(78357/250000)⟩, ⟨areaIndex (0,1,3),true,(363283/1000000)⟩, ⟨areaIndex (5,7,9),true,(20289/125000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(287543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[514, 17, 553, 38, 559, 29, 20],⟨areaIndex (3,7,8),true,(122487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[513, 50, 554, 565, 38, 28, 517],⟨areaIndex (5,7,8),true,(416/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[7, 23, 16, 561, 555, 41, 27],⟨areaIndex (7,8,9),true,(3283/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[7, 10, 27, 548, 551, 541, 31],⟨areaIndex (2,7,9),true,(122853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[513, 529, 19, 33, 6, 37],⟨areaIndex (2,3,8),true,(743/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[514, 530, 20, 34, 8, 485],⟨areaIndex (2,5,8),false,(52539/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[515, 531, 21, 35, 28, 12],⟨areaIndex (3,8,9),true,(25063/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[49, 6, 548, 552, 575, 38, 44],⟨areaIndex (0,5,7),true,(72731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[50, 7, 549, 553, 555, 26],⟨areaIndex (1,4,7),true,(150779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[489, 534, 36, 4, 11, 518],⟨areaIndex (1,3,8),false,(526383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 180, 543, 546, 18, 43],⟨areaIndex (2,3,7),true,(185527/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(185527/1000000)⟩, ⟨areaIndex (1,3,8),false,(526383/1000000)⟩, ⟨areaIndex (1,4,7),true,(150779/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(72731/500000)⟩, ⟨areaIndex (3,8,9),true,(25063/250000)⟩, ⟨areaIndex (2,5,8),false,(52539/100000)⟩,
   ⟨areaIndex (2,3,8),true,(743/3125)⟩, ⟨areaIndex (2,7,9),true,(122853/1000000)⟩, ⟨areaIndex (7,8,9),true,(3283/25000)⟩,
   ⟨areaIndex (5,7,8),true,(416/3125)⟩, ⟨areaIndex (3,7,8),true,(122487/1000000)⟩, ⟨areaIndex (2,4,5),false,(287543/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 181, 544, 547, 122, 12],⟨areaIndex (3,4,7),false,(98753/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 10, 542, 545, 550, 18, 5],⟨areaIndex (3,7,9),true,(128491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[496, 25, 9, 546, 583, 581, 23],⟨areaIndex (0,1,7),true,(15179/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 533, 13, 35, 45, 572, 6],⟨areaIndex (0,5,8),true,(74243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 534, 14, 36, 562, 6],⟨areaIndex (1,4,8),true,(79733/500000)⟩⟩, .regular ⟨.polynomial 24,[557, 14],⟨areaIndex (1,3,5),true,(73297/100000)⟩⟩,
   .regular ⟨.polynomial 25,[547, 16],⟨areaIndex (2,3,5),true,(722337/1000000)⟩⟩, .regular ⟨.polynomial 62,[582, 34, 7],⟨areaIndex (0,2,3),true,(427381/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[578, 4, 544],⟨areaIndex (0,3,5),true,(167243/500000)⟩⟩, .regular ⟨.polynomial 32,[565, 561, 19],⟨areaIndex (1,3,8),true,(308487/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[554, 551, 19],⟨areaIndex (2,5,8),true,(3989/12500)⟩⟩, .regular ⟨.polynomial 54,[547, 15, 538],⟨areaIndex (3,5,9),true,(71563/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(71563/250000)⟩, ⟨areaIndex (2,5,8),true,(3989/12500)⟩, ⟨areaIndex (1,3,8),true,(308487/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(167243/500000)⟩, ⟨areaIndex (0,2,3),true,(427381/1000000)⟩, ⟨areaIndex (2,3,5),true,(722337/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(73297/100000)⟩, ⟨areaIndex (1,4,8),true,(79733/500000)⟩, ⟨areaIndex (0,5,8),true,(74243/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15179/125000)⟩, ⟨areaIndex (3,7,9),true,(128491/1000000)⟩, ⟨areaIndex (3,4,7),false,(98753/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 36,[542, 540, 20],⟨areaIndex (4,7,9),true,(7933/25000)⟩⟩, .regular ⟨.polynomial 38,[571, 565, 569, 8, 14],⟨areaIndex (1,4,7),true,(37697/250000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 2, 5, 563, 505],⟨areaIndex (0,3,9),true,(169179/1000000)⟩⟩, .regular ⟨.polynomial 2,[28, 551, 5, 8, 535],⟨areaIndex (2,3,8),true,(237763/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 4, 10, 565, 507],⟨areaIndex (1,3,9),true,(58949/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 5, 0, 553, 537],⟨areaIndex (3,8,9),true,(20051/200000)⟩⟩,
   .regular ⟨.polynomial 58,[574, 5, 4, 16, 17],⟨areaIndex (1,7,9),true,(19801/200000)⟩⟩, .regular ⟨.polynomial 63,[12, 571, 555, 580, 8, 575, 127],⟨areaIndex (1,5,7),true,(14199/62500)⟩⟩,
   .regular ⟨.polynomial 50,[581, 6, 567],⟨areaIndex (1,2,4),true,(84197/250000)⟩⟩, .regular ⟨.polynomial 15,[5, 567, 53],⟨areaIndex (2,3,4),true,(424919/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[558, 4, 549],⟨areaIndex (3,5,9),true,(57251/200000)⟩⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (3,4,5),false,(277663/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(277663/1000000)⟩, ⟨areaIndex (3,5,9),true,(57251/200000)⟩, ⟨areaIndex (2,3,4),true,(424919/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(84197/250000)⟩, ⟨areaIndex (1,5,7),true,(14199/62500)⟩, ⟨areaIndex (1,7,9),true,(19801/200000)⟩,
   ⟨areaIndex (3,8,9),true,(20051/200000)⟩, ⟨areaIndex (1,3,9),true,(58949/500000)⟩, ⟨areaIndex (2,3,8),true,(237763/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(169179/1000000)⟩, ⟨areaIndex (1,4,7),true,(37697/250000)⟩, ⟨areaIndex (4,7,9),true,(7933/25000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 23,[2],⟨areaIndex (2,4,5),false,(575081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[550, 6, 589, 22, 595, 15, 7],⟨areaIndex (3,7,8),true,(15311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[1, 207, 570, 573, 148, 2],⟨areaIndex (3,4,7),false,(493763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 557, 1, 59, 585, 13],⟨areaIndex (1,4,8),true,(39867/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(39867/250000)⟩, ⟨areaIndex (3,4,7),false,(493763/1000000)⟩, ⟨areaIndex (3,7,8),true,(15311/125000)⟩,
   ⟨areaIndex (2,4,5),false,(575081/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(167243/500000)⟩, ⟨areaIndex (0,3,9),true,(169179/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(84197/250000)⟩, ⟨areaIndex (1,3,5),true,(73297/100000)⟩, ⟨areaIndex (1,4,7),true,(37697/250000)⟩,
   ⟨areaIndex (1,4,8),true,(39867/250000)⟩, ⟨areaIndex (1,5,7),true,(14199/62500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(57251/200000)⟩]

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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpppmStage0
