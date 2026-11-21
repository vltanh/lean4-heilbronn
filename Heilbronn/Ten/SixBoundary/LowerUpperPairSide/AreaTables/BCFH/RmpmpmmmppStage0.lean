module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(205603/250000)), ((21139/200000),(261841/500000)), ((46359/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((133931/500000),(371077/500000)), ((212863/1000000),(667273/1000000)), ((21133/200000),(738827/1000000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(269887/500000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(95688613/100000000)⟩, ⟨areaIndex (1,4,9),false,(855357076369/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(26766480933/40000000000)⟩, ⟨areaIndex (0,3,4),false,(47039125221/62500000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(224245708819/250000000000)⟩, ⟨areaIndex (0,1,9),false,(79253857659/100000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95688613/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (855357076369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (26766480933/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47039125221/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (224245708819/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (79253857659/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 4 1 2 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 9 2 4 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 8 0 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 5 0 1 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 8 0 4 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 7 0 3 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 8 0 3 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 2 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (4,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,4,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,5,8) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,5,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (4,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 7 0 2 4 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 7 2 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 7 0 3 4 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 5 7 2 3 4 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 8 2 3 4 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,2,3,4)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (4,5,9) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 7 3 5 8 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 51, 30],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 53, 47],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 53, 17],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 53, 65, 60, 14],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 50, 61, 56, 12],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[61, 53, 59, 58, 13],⟨areaIndex (0,3,5),true,(58961/500000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 37, 64, 51, 17],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 7,[71, 36, 66, 49, 13],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 33, 3, 38, 7],⟨areaIndex (2,4,7),true,(21307/200000)⟩⟩, .regular ⟨.polynomial 9,[43, 35, 41, 40, 12],⟨areaIndex (2,4,9),true,(50989/500000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 26, 61, 1, 19],⟨areaIndex (2,4,8),true,(55629/500000)⟩⟩, .regular ⟨.polynomial 11,[63, 1, 61, 2, 22],⟨areaIndex (4,7,9),true,(5807/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(5807/50000)⟩, ⟨areaIndex (2,4,8),true,(55629/500000)⟩, ⟨areaIndex (2,4,9),true,(50989/500000)⟩,
   ⟨areaIndex (2,4,7),true,(21307/200000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩,
   ⟨areaIndex (0,3,5),true,(58961/500000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (4,7,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[63, 0, 62, 28, 21],⟨areaIndex (4,8,9),true,(112593/1000000)⟩⟩, .regular ⟨.polynomial 13,[65, 27, 59, 31, 11],⟨areaIndex (0,5,7),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 65, 41, 76, 57, 67, 25],⟨areaIndex (1,5,8),true,(64279/500000)⟩⟩, .regular ⟨.polynomial 15,[31, 7, 40, 65, 4, 61, 12],⟨areaIndex (2,4,7),true,(60263/500000)⟩⟩,
   .regular ⟨.polynomial 16,[68, 40, 62, 5, 66, 41, 15],⟨areaIndex (4,7,9),true,(144967/1000000)⟩⟩, .regular ⟨.polynomial 17,[79, 37, 54, 11, 68, 57, 18],⟨areaIndex (0,1,8),true,(129441/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 37, 66, 40, 68, 38, 18],⟨areaIndex (0,3,8),true,(117313/1000000)⟩⟩, .regular ⟨.polynomial 19,[75, 33, 40, 5, 73, 37, 27],⟨areaIndex (3,5,7),true,(128713/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[41, 69, 70, 40, 74, 37, 30],⟨areaIndex (5,8,9),true,(65861/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 68, 71, 46, 13, 37, 32],⟨areaIndex (7,8,9),true,(93921/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 73, 59],⟨areaIndex (0,1,4),true,(315441/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 70, 48],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(315441/1000000)⟩, ⟨areaIndex (7,8,9),true,(93921/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(65861/500000)⟩, ⟨areaIndex (3,5,7),true,(128713/1000000)⟩, ⟨areaIndex (0,3,8),true,(117313/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(129441/1000000)⟩, ⟨areaIndex (4,7,9),true,(144967/1000000)⟩, ⟨areaIndex (2,4,7),true,(60263/500000)⟩,
   ⟨areaIndex (1,5,8),true,(64279/500000)⟩, ⟨areaIndex (0,5,7),true,(51063/500000)⟩, ⟨areaIndex (4,8,9),true,(112593/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[5, 75, 46],⟨areaIndex (0,3,4),true,(303313/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 71, 39],⟨areaIndex (0,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 26,[70, 64, 10],⟨areaIndex (1,2,4),true,(153263/500000)⟩⟩, .regular ⟨.polynomial 27,[64, 12, 44],⟨areaIndex (1,4,5),true,(157279/500000)⟩⟩,
   .regular ⟨.polynomial 28,[66, 63, 11],⟨areaIndex (1,4,9),true,(330967/1000000)⟩⟩, .regular ⟨.polynomial 29,[46, 16, 8],⟨areaIndex (4,5,9),true,(67463/200000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (0,1,3),false,(696687/1000000)⟩⟩, .regular ⟨.polynomial 30,[94],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 31,[73],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (1,3,4),false,(684559/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[65],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (2,5,9),false,(132537/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(132537/200000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,3,4),false,(684559/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(696687/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(67463/200000)⟩, ⟨areaIndex (1,4,9),true,(330967/1000000)⟩, ⟨areaIndex (1,4,5),true,(157279/500000)⟩,
   ⟨areaIndex (1,2,4),true,(153263/500000)⟩, ⟨areaIndex (0,5,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,4),true,(303313/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[62],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩, .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [11, 1] ⟨areaIndex (0,2,5),true,(50741/500000)⟩,
   .regular ⟨.polynomial 35,[61],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 36,[70],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[9, 79, 95, 100, 7, 8],⟨areaIndex (0,4,7),false,(124951/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[8, 78, 92, 23, 105, 52],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[9, 79, 93, 24, 38, 50],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[10, 80, 94, 25, 56, 47],⟨areaIndex (1,8,9),false,(184231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[11, 81, 95, 26, 103, 17],⟨areaIndex (2,4,8),true,(25811/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[12, 82, 96, 27, 7, 38, 47],⟨areaIndex (2,5,8),false,(627823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[13, 83, 97, 28, 96, 17],⟨areaIndex (4,8,9),true,(132207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[59, 80, 102, 42, 96, 74, 67],⟨areaIndex (5,7,8),true,(28071/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(28071/250000)⟩, ⟨areaIndex (4,8,9),true,(132207/1000000)⟩, ⟨areaIndex (2,5,8),false,(627823/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(25811/200000)⟩, ⟨areaIndex (1,8,9),false,(184231/250000)⟩, ⟨areaIndex (0,8,9),false,(159961/250000)⟩,
   ⟨areaIndex (0,2,8),false,(642157/1000000)⟩, ⟨areaIndex (0,4,7),false,(124951/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(50741/500000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[59, 3, 99, 24, 102, 80, 69],⟨areaIndex (3,8,9),true,(30057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 74, 96, 44, 103, 81, 0],⟨areaIndex (3,7,9),true,(15537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 75, 97, 45, 100, 40, 3],⟨areaIndex (4,7,9),true,(192557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[10, 67, 98, 102, 105, 72, 1],⟨areaIndex (3,8,9),true,(62673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[60, 1, 98, 104, 60],⟨areaIndex (0,4,7),false,(29729/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[60, 67, 99, 39, 28, 76, 74],⟨areaIndex (3,4,7),true,(33719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[11, 32, 100, 101, 118, 97, 96],⟨areaIndex (1,2,7),true,(60017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[21, 1, 93, 94, 95, 27],⟨areaIndex (1,5,7),true,(24811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[61, 36, 0, 95, 98, 88, 82],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[13, 35, 92, 93, 118, 106, 31],⟨areaIndex (0,5,7),true,(14703/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 86, 91, 122, 121, 119],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[61, 76, 86, 14, 123, 36, 120],⟨areaIndex (0,1,8),true,(163397/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(163397/1000000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (0,5,7),true,(14703/125000)⟩,
   ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (1,5,7),true,(24811/250000)⟩, ⟨areaIndex (1,2,7),true,(60017/500000)⟩,
   ⟨areaIndex (3,4,7),true,(33719/250000)⟩, ⟨areaIndex (0,4,7),false,(29729/50000)⟩, ⟨areaIndex (3,8,9),true,(62673/500000)⟩,
   ⟨areaIndex (4,7,9),true,(192557/1000000)⟩, ⟨areaIndex (3,7,9),true,(15537/125000)⟩, ⟨areaIndex (3,8,9),true,(30057/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 12, 85, 88, 91, 15],⟨areaIndex (2,4,7),true,(121919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[62, 78, 81, 83, 116, 113, 3],⟨areaIndex (0,7,8),true,(126539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[63, 79, 82, 84, 12, 11, 76],⟨areaIndex (7,8,9),true,(28459/250000)⟩⟩, .regular ⟨.polynomial 37,[79, 0],⟨areaIndex (0,4,9),true,(356843/500000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 115, 101],⟨areaIndex (0,1,4),true,(349397/1000000)⟩⟩, .regular ⟨.polynomial 39,[120, 111, 15],⟨areaIndex (0,3,9),true,(38787/125000)⟩⟩,
   .regular ⟨.polynomial 40,[117, 4, 82],⟨areaIndex (0,4,7),true,(312539/1000000)⟩⟩, .regular ⟨.polynomial 1,[75, 0, 113],⟨areaIndex (4,7,9),false,(237299/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 114, 82],⟨areaIndex (0,5,9),true,(37953/125000)⟩⟩, .regular ⟨.polynomial 42,[14, 107, 8],⟨areaIndex (1,2,4),true,(334953/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 106, 95],⟨areaIndex (1,2,8),true,(153017/500000)⟩⟩, .regular ⟨.polynomial 44,[110, 109, 17],⟨areaIndex (1,3,4),true,(80219/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(80219/250000)⟩, ⟨areaIndex (1,2,8),true,(153017/500000)⟩, ⟨areaIndex (1,2,4),true,(334953/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(37953/125000)⟩, ⟨areaIndex (4,7,9),false,(237299/500000)⟩, ⟨areaIndex (0,4,7),true,(312539/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(38787/125000)⟩, ⟨areaIndex (0,1,4),true,(349397/1000000)⟩, ⟨areaIndex (0,4,9),true,(356843/500000)⟩,
   ⟨areaIndex (7,8,9),true,(28459/250000)⟩, ⟨areaIndex (0,7,8),true,(126539/1000000)⟩, ⟨areaIndex (2,4,7),true,(121919/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[110, 107, 21],⟨areaIndex (1,4,9),true,(378557/1000000)⟩⟩, .regular ⟨.polynomial 46,[101, 98, 25],⟨areaIndex (2,5,8),true,(74571/250000)⟩⟩,
   .regular ⟨.polynomial 47,[102, 17, 88],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩, .regular ⟨.polynomial 48,[92, 91, 27],⟨areaIndex (4,5,7),true,(74571/250000)⟩⟩,
   .regular ⟨.polynomial 49,[140, 129, 137, 135, 43],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 3,[141, 13, 12, 69, 88],⟨areaIndex (0,1,9),true,(4507/40000)⟩⟩,
   .regular ⟨.polynomial 4,[137, 124, 70, 11, 86],⟨areaIndex (0,2,7),true,(106829/1000000)⟩⟩, .regular ⟨.polynomial 9,[113, 4, 111, 110, 40],⟨areaIndex (2,4,9),true,(138211/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[139, 117, 131, 10, 47],⟨areaIndex (2,4,8),true,(66361/500000)⟩⟩, .regular ⟨.polynomial 12,[132, 30, 17, 97, 28],⟨areaIndex (4,8,9),true,(35437/250000)⟩⟩,
   .regular ⟨.polynomial 51,[113, 103, 2, 105, 45],⟨areaIndex (2,3,4),true,(142999/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 97, 129, 7, 15],⟨areaIndex (0,5,7),true,(59847/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(59847/500000)⟩, ⟨areaIndex (2,3,4),true,(142999/1000000)⟩, ⟨areaIndex (4,8,9),true,(35437/250000)⟩,
   ⟨areaIndex (2,4,8),true,(66361/500000)⟩, ⟨areaIndex (2,4,9),true,(138211/1000000)⟩, ⟨areaIndex (0,2,7),true,(106829/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(4507/40000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (4,5,7),true,(74571/250000)⟩,
   ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (2,5,8),true,(74571/250000)⟩, ⟨areaIndex (1,4,9),true,(378557/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[6, 4, 20, 126, 88],⟨areaIndex (0,2,9),true,(47901/500000)⟩⟩, .regular ⟨.polynomial 53,[127, 106, 12, 117, 50],⟨areaIndex (1,3,9),true,(35829/250000)⟩⟩,
   .regular ⟨.polynomial 15,[102, 1, 111, 22, 5, 132, 43],⟨areaIndex (2,4,7),true,(34237/250000)⟩⟩, .regular ⟨.polynomial 54,[118, 28, 140, 32, 10, 125, 98],⟨areaIndex (1,5,7),true,(115469/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[109, 33, 8, 127, 120, 126, 48],⟨areaIndex (1,7,9),true,(427/4000)⟩⟩, .regular ⟨.polynomial 56,[64, 32, 110, 10, 23, 2, 97],⟨areaIndex (2,3,7),true,(97639/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[143, 38, 21, 112, 26, 110, 53],⟨areaIndex (0,3,8),true,(36847/250000)⟩⟩, .regular ⟨.polynomial 57,[8, 105, 112, 119, 123, 15, 56],⟨areaIndex (3,5,7),true,(8119/50000)⟩⟩,
   .regular ⟨.polynomial 58,[113, 18, 12, 112, 124, 109, 52],⟨areaIndex (5,8,9),true,(40231/250000)⟩⟩, .regular ⟨.polynomial 59,[104, 68, 53],⟨areaIndex (0,2,3),false,(110533/125000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 145, 116],⟨areaIndex (0,3,4),true,(83347/250000)⟩⟩, .regular ⟨.polynomial 25,[11, 141, 109],⟨areaIndex (0,5,9),true,(152847/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(152847/500000)⟩, ⟨areaIndex (0,3,4),true,(83347/250000)⟩, ⟨areaIndex (0,2,3),false,(110533/125000)⟩,
   ⟨areaIndex (5,8,9),true,(40231/250000)⟩, ⟨areaIndex (3,5,7),true,(8119/50000)⟩, ⟨areaIndex (0,3,8),true,(36847/250000)⟩,
   ⟨areaIndex (2,3,7),true,(97639/1000000)⟩, ⟨areaIndex (1,7,9),true,(427/4000)⟩, ⟨areaIndex (1,5,7),true,(115469/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(34237/250000)⟩, ⟨areaIndex (1,3,9),true,(35829/250000)⟩, ⟨areaIndex (0,2,9),true,(47901/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[41, 134, 9],⟨areaIndex (1,2,4),true,(174991/500000)⟩⟩, .regular ⟨.polynomial 28,[135, 8, 46],⟨areaIndex (1,4,9),true,(392307/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[115, 16, 5],⟨areaIndex (4,5,9),true,(49459/125000)⟩⟩, .regular ⟨.polynomial 31,[27],⟨areaIndex (0,1,4),false,(169781/250000)⟩⟩,
   .regular ⟨.polynomial 33,[1],⟨areaIndex (2,5,9),false,(75541/125000)⟩⟩, .regular ⟨.polynomial 33,[26],⟨areaIndex (4,5,9),false,(703531/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 1] ⟨areaIndex (0,2,5),true,(31277/250000)⟩, .regular ⟨.polynomial 36,[20],⟨areaIndex (2,4,5),false,(857001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 141, 155, 44, 168, 115],⟨areaIndex (0,2,8),false,(313697/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 142, 156, 45, 27, 113],⟨areaIndex (0,8,9),false,(311827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 143, 157, 46, 119, 110],⟨areaIndex (1,8,9),false,(364811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 144, 158, 47, 166, 10],⟨areaIndex (2,4,8),true,(35741/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(35741/250000)⟩, ⟨areaIndex (1,8,9),false,(364811/500000)⟩, ⟨areaIndex (0,8,9),false,(311827/500000)⟩,
   ⟨areaIndex (0,2,8),false,(313697/500000)⟩, ⟨areaIndex (2,4,5),false,(857001/1000000)⟩, ⟨areaIndex (0,2,5),true,(31277/250000)⟩,
   ⟨areaIndex (4,5,9),false,(703531/1000000)⟩, ⟨areaIndex (2,5,9),false,(75541/125000)⟩, ⟨areaIndex (0,1,4),false,(169781/250000)⟩,
   ⟨areaIndex (4,5,9),true,(49459/125000)⟩, ⟨areaIndex (1,4,9),true,(392307/1000000)⟩, ⟨areaIndex (1,2,4),true,(174991/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 145, 159, 48, 42, 22, 129],⟨areaIndex (3,8,9),true,(129647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 146, 160, 49, 45, 11],⟨areaIndex (4,8,9),true,(30291/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 20, 165, 31, 159, 36, 130],⟨areaIndex (5,7,8),true,(11459/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[6, 136, 49, 32, 16, 28, 133],⟨areaIndex (3,4,7),true,(138717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 137, 50, 33, 46, 144, 3],⟨areaIndex (3,7,9),true,(2629/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 138, 51, 34, 49, 33, 3],⟨areaIndex (4,7,9),true,(22577/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[61, 130, 52, 165, 48, 135, 1],⟨areaIndex (3,8,9),true,(133001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[123, 1, 161, 48, 123],⟨areaIndex (0,4,7),false,(561367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 53, 162, 54, 180, 45, 158],⟨areaIndex (1,2,7),true,(124767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[122, 25, 29, 156, 159, 149, 42],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[11, 55, 29, 154, 179, 167, 22],⟨areaIndex (0,5,7),true,(12011/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 43, 147, 32, 183, 54, 180],⟨areaIndex (0,1,7),true,(120823/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(120823/1000000)⟩, ⟨areaIndex (0,5,7),true,(12011/100000)⟩, ⟨areaIndex (2,7,9),true,(11211/100000)⟩,
   ⟨areaIndex (1,2,7),true,(124767/1000000)⟩, ⟨areaIndex (0,4,7),false,(561367/1000000)⟩, ⟨areaIndex (3,8,9),true,(133001/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(22577/100000)⟩, ⟨areaIndex (3,7,9),true,(2629/20000)⟩, ⟨areaIndex (3,4,7),true,(138717/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(11459/100000)⟩, ⟨areaIndex (4,8,9),true,(30291/200000)⟩, ⟨areaIndex (3,8,9),true,(129647/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 137, 46, 12, 184, 55, 181],⟨areaIndex (0,1,8),true,(1139/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[122, 138, 141, 143, 176, 54, 2],⟨areaIndex (0,7,8),true,(5291/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[123, 139, 142, 144, 9, 8, 136],⟨areaIndex (7,8,9),true,(15033/125000)⟩⟩, .regular ⟨.polynomial 37,[139, 0],⟨areaIndex (0,4,9),true,(360057/500000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 175, 161],⟨areaIndex (0,1,4),true,(4603/12500)⟩⟩, .regular ⟨.polynomial 39,[180, 171, 12],⟨areaIndex (0,3,9),true,(6349/20000)⟩⟩,
   .regular ⟨.polynomial 40,[177, 4, 142],⟨areaIndex (0,4,7),true,(12731/40000)⟩⟩, .regular ⟨.polynomial 1,[135, 0, 173],⟨areaIndex (4,7,9),false,(234431/500000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 174, 142],⟨areaIndex (0,5,9),true,(30611/100000)⟩⟩, .regular ⟨.polynomial 42,[12, 167, 42],⟨areaIndex (1,2,4),true,(70943/200000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 166, 155],⟨areaIndex (1,2,8),true,(310767/1000000)⟩⟩, .regular ⟨.polynomial 44,[170, 169, 19],⟨areaIndex (1,3,4),true,(324717/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(324717/1000000)⟩, ⟨areaIndex (1,2,8),true,(310767/1000000)⟩, ⟨areaIndex (1,2,4),true,(70943/200000)⟩,
   ⟨areaIndex (0,5,9),true,(30611/100000)⟩, ⟨areaIndex (4,7,9),false,(234431/500000)⟩, ⟨areaIndex (0,4,7),true,(12731/40000)⟩,
   ⟨areaIndex (0,3,9),true,(6349/20000)⟩, ⟨areaIndex (0,1,4),true,(4603/12500)⟩, ⟨areaIndex (0,4,9),true,(360057/500000)⟩,
   ⟨areaIndex (7,8,9),true,(15033/125000)⟩, ⟨areaIndex (0,7,8),true,(5291/40000)⟩, ⟨areaIndex (0,1,8),true,(1139/6250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[170, 43, 18],⟨areaIndex (1,4,9),true,(5319/12500)⟩⟩, .regular ⟨.polynomial 46,[161, 158, 22],⟨areaIndex (2,5,8),true,(30059/100000)⟩⟩,
   .regular ⟨.polynomial 47,[162, 16, 148],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩, .regular ⟨.polynomial 48,[152, 151, 24],⟨areaIndex (4,5,7),true,(30059/100000)⟩⟩,
   .regular ⟨.polynomial 3,[200, 12, 11, 51, 147],⟨areaIndex (0,1,9),true,(115983/1000000)⟩⟩, .regular ⟨.polynomial 4,[196, 183, 52, 10, 145],⟨areaIndex (0,2,7),true,(4319/40000)⟩⟩,
   .regular ⟨.polynomial 7,[202, 58, 197, 180, 144],⟨areaIndex (0,2,9),true,(99751/1000000)⟩⟩, .regular ⟨.polynomial 9,[56, 4, 171, 170, 100],⟨areaIndex (2,4,9),true,(74321/500000)⟩⟩,
   .regular ⟨.polynomial 50,[199, 177, 191, 10, 40],⟨areaIndex (2,4,8),true,(35903/250000)⟩⟩, .regular ⟨.polynomial 60,[192, 8, 17, 178, 41],⟨areaIndex (4,8,9),true,(39221/250000)⟩⟩,
   .regular ⟨.polynomial 51,[173, 163, 2, 165, 40],⟨areaIndex (2,3,4),true,(150687/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 157, 189, 7, 15],⟨areaIndex (0,5,7),true,(122753/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(122753/1000000)⟩, ⟨areaIndex (2,3,4),true,(150687/1000000)⟩, ⟨areaIndex (4,8,9),true,(39221/250000)⟩,
   ⟨areaIndex (2,4,8),true,(35903/250000)⟩, ⟨areaIndex (2,4,9),true,(74321/500000)⟩, ⟨areaIndex (0,2,9),true,(99751/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4319/40000)⟩, ⟨areaIndex (0,1,9),true,(115983/1000000)⟩, ⟨areaIndex (4,5,7),true,(30059/100000)⟩,
   ⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (2,5,8),true,(30059/100000)⟩, ⟨areaIndex (1,4,9),true,(5319/12500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 15,[160, 5, 169, 20, 3, 190, 38],⟨areaIndex (2,4,7),true,(71837/500000)⟩⟩, .regular ⟨.polynomial 54,[176, 25, 198, 28, 42, 183, 156],⟨areaIndex (1,5,7),true,(60737/500000)⟩⟩,
   .regular ⟨.polynomial 55,[167, 29, 6, 185, 178, 184, 106],⟨areaIndex (1,7,9),true,(111359/1000000)⟩⟩, .regular ⟨.polynomial 56,[52, 29, 168, 9, 21, 2, 155],⟨areaIndex (2,3,7),true,(3303/31250)⟩⟩,
   .regular ⟨.polynomial 18,[201, 33, 19, 170, 24, 168, 46],⟨areaIndex (0,3,8),true,(76619/500000)⟩⟩, .regular ⟨.polynomial 57,[6, 163, 170, 177, 181, 13, 114],⟨areaIndex (3,5,7),true,(165417/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[171, 16, 10, 170, 182, 167, 110],⟨areaIndex (5,8,9),true,(41199/250000)⟩⟩, .regular ⟨.polynomial 59,[162, 56, 111],⟨areaIndex (0,2,3),false,(854189/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 203, 174],⟨areaIndex (0,3,4),true,(169619/500000)⟩⟩, .regular ⟨.polynomial 25,[9, 199, 167],⟨areaIndex (0,5,9),true,(308753/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 192, 9],⟨areaIndex (1,2,4),true,(361441/1000000)⟩⟩, .regular ⟨.polynomial 28,[193, 8, 41],⟨areaIndex (1,4,9),true,(430129/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(430129/1000000)⟩, ⟨areaIndex (1,2,4),true,(361441/1000000)⟩, ⟨areaIndex (0,5,9),true,(308753/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(169619/500000)⟩, ⟨areaIndex (0,2,3),false,(854189/1000000)⟩, ⟨areaIndex (5,8,9),true,(41199/250000)⟩,
   ⟨areaIndex (3,5,7),true,(165417/1000000)⟩, ⟨areaIndex (0,3,8),true,(76619/500000)⟩, ⟨areaIndex (2,3,7),true,(3303/31250)⟩,
   ⟨areaIndex (1,7,9),true,(111359/1000000)⟩, ⟨areaIndex (1,5,7),true,(60737/500000)⟩, ⟨areaIndex (2,4,7),true,(71837/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[173, 14, 5],⟨areaIndex (4,5,9),true,(10367/25000)⟩⟩, .regular ⟨.polynomial 31,[25],⟨areaIndex (0,1,4),false,(675283/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1],⟨areaIndex (2,5,9),false,(14633/25000)⟩⟩, .regular ⟨.polynomial 33,[24],⟨areaIndex (4,5,9),false,(70189/100000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 1] ⟨areaIndex (0,2,5),true,(2064/15625)⟩, .regular ⟨.polynomial 36,[18],⟨areaIndex (2,4,5),false,(849313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 199, 213, 41, 226, 173],⟨areaIndex (0,2,8),false,(156487/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 200, 214, 42, 26, 171],⟨areaIndex (0,8,9),false,(621739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 201, 215, 43, 223, 9],⟨areaIndex (2,4,8),true,(29071/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 202, 216, 44, 41, 9],⟨areaIndex (4,8,9),true,(158411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[14, 18, 221, 28, 215, 32, 186],⟨areaIndex (5,7,8),true,(115601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[4, 192, 45, 29, 14, 24, 189],⟨areaIndex (3,4,7),true,(5671/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5671/40000)⟩, ⟨areaIndex (5,7,8),true,(115601/1000000)⟩, ⟨areaIndex (4,8,9),true,(158411/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(29071/200000)⟩, ⟨areaIndex (0,8,9),false,(621739/1000000)⟩, ⟨areaIndex (0,2,8),false,(156487/250000)⟩,
   ⟨areaIndex (2,4,5),false,(849313/1000000)⟩, ⟨areaIndex (0,2,5),true,(2064/15625)⟩, ⟨areaIndex (4,5,9),false,(70189/100000)⟩,
   ⟨areaIndex (2,5,9),false,(14633/25000)⟩, ⟨areaIndex (0,1,4),false,(675283/1000000)⟩, ⟨areaIndex (4,5,9),true,(10367/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 193, 46, 30, 42, 200, 53],⟨areaIndex (3,7,9),true,(133247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 194, 47, 31, 45, 29, 3],⟨areaIndex (4,7,9),true,(235233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[54, 186, 48, 221, 44, 191, 1],⟨areaIndex (3,8,9),true,(136851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[55, 187, 49, 222, 17, 11, 185],⟨areaIndex (5,8,9),false,(402773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[180, 2, 218, 45, 180],⟨areaIndex (0,4,7),false,(17247/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 50, 219, 51, 237, 42, 215],⟨areaIndex (1,2,7),true,(125573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[179, 24, 28, 213, 216, 206, 39],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 39, 203, 30, 239, 50, 236],⟨areaIndex (0,1,7),true,(61569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 193, 42, 11, 240, 51, 237],⟨areaIndex (0,1,8),true,(190413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[178, 194, 197, 199, 232, 50, 33],⟨areaIndex (0,7,8),true,(133609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[179, 195, 198, 200, 9, 8, 192],⟨areaIndex (7,8,9),true,(122057/1000000)⟩⟩, .regular ⟨.polynomial 37,[195, 0],⟨areaIndex (0,4,9),true,(721907/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(721907/1000000)⟩, ⟨areaIndex (7,8,9),true,(122057/1000000)⟩, ⟨areaIndex (0,7,8),true,(133609/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(190413/1000000)⟩, ⟨areaIndex (0,1,7),true,(61569/500000)⟩, ⟨areaIndex (2,7,9),true,(14033/125000)⟩,
   ⟨areaIndex (1,2,7),true,(125573/1000000)⟩, ⟨areaIndex (0,4,7),false,(17247/31250)⟩, ⟨areaIndex (5,8,9),false,(402773/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(136851/1000000)⟩, ⟨areaIndex (4,7,9),true,(235233/1000000)⟩, ⟨areaIndex (3,7,9),true,(133247/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[3, 231, 217],⟨areaIndex (0,1,4),true,(376413/1000000)⟩⟩, .regular ⟨.polynomial 39,[236, 227, 12],⟨areaIndex (0,3,9),true,(319247/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[233, 4, 198],⟨areaIndex (0,4,7),true,(319609/1000000)⟩⟩, .regular ⟨.polynomial 1,[191, 0, 229],⟨areaIndex (4,7,9),false,(58441/125000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 222, 39],⟨areaIndex (1,2,4),true,(362247/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 221, 210],⟨areaIndex (1,2,8),true,(311573/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[225, 224, 18],⟨areaIndex (1,3,4),true,(13111/40000)⟩⟩, .regular ⟨.polynomial 46,[215, 212, 20],⟨areaIndex (2,5,8),true,(301601/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[216, 13, 202],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩, .regular ⟨.polynomial 48,[206, 205, 22],⟨areaIndex (4,5,7),true,(301601/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[207, 24, 39],⟨areaIndex (4,5,9),true,(416207/1000000)⟩⟩, .regular ⟨.polynomial 3,[255, 11, 10, 52, 202],⟨areaIndex (0,1,9),true,(118747/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(118747/1000000)⟩, ⟨areaIndex (4,5,9),true,(416207/1000000)⟩, ⟨areaIndex (4,5,7),true,(301601/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(37283/125000)⟩, ⟨areaIndex (2,5,8),true,(301601/1000000)⟩, ⟨areaIndex (1,3,4),true,(13111/40000)⟩,
   ⟨areaIndex (1,2,8),true,(311573/1000000)⟩, ⟨areaIndex (1,2,4),true,(362247/1000000)⟩, ⟨areaIndex (4,7,9),false,(58441/125000)⟩,
   ⟨areaIndex (0,4,7),true,(319609/1000000)⟩, ⟨areaIndex (0,3,9),true,(319247/1000000)⟩, ⟨areaIndex (0,1,4),true,(376413/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 4,[251, 238, 53, 9, 200],⟨areaIndex (0,2,7),true,(54777/500000)⟩⟩, .regular ⟨.polynomial 7,[257, 53, 252, 235, 199],⟨areaIndex (0,2,9),true,(50501/500000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 5, 226, 225, 155],⟨areaIndex (2,4,9),true,(151853/1000000)⟩⟩, .regular ⟨.polynomial 50,[254, 232, 246, 10, 37],⟨areaIndex (2,4,8),true,(72733/500000)⟩⟩,
   .regular ⟨.polynomial 12,[247, 26, 16, 212, 23],⟨areaIndex (4,8,9),true,(32257/200000)⟩⟩, .regular ⟨.polynomial 51,[228, 218, 2, 220, 37],⟨areaIndex (2,3,4),true,(30463/200000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 212, 244, 8, 14],⟨areaIndex (0,5,7),true,(12357/100000)⟩⟩, .regular ⟨.polynomial 62,[231, 8, 10, 220, 164],⟨areaIndex (3,5,9),true,(217143/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[216, 6, 225, 20, 4, 246, 36],⟨areaIndex (2,4,7),true,(144849/1000000)⟩⟩, .regular ⟨.polynomial 54,[232, 25, 254, 27, 40, 239, 212],⟨areaIndex (1,5,7),true,(124119/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[222, 27, 31, 230, 2, 227, 30],⟨areaIndex (2,3,7),true,(53829/500000)⟩⟩, .regular ⟨.polynomial 18,[256, 32, 49, 225, 23, 223, 43],⟨areaIndex (0,3,8),true,(77347/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(77347/500000)⟩, ⟨areaIndex (2,3,7),true,(53829/500000)⟩, ⟨areaIndex (1,5,7),true,(124119/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(144849/1000000)⟩, ⟨areaIndex (3,5,9),true,(217143/1000000)⟩, ⟨areaIndex (0,5,7),true,(12357/100000)⟩,
   ⟨areaIndex (2,3,4),true,(30463/200000)⟩, ⟨areaIndex (4,8,9),true,(32257/200000)⟩, ⟨areaIndex (2,4,8),true,(72733/500000)⟩,
   ⟨areaIndex (2,4,9),true,(151853/1000000)⟩, ⟨areaIndex (0,2,9),true,(50501/500000)⟩, ⟨areaIndex (0,2,7),true,(54777/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 57,[6, 218, 225, 232, 236, 14, 169],⟨areaIndex (3,5,7),true,(166219/1000000)⟩⟩, .regular ⟨.polynomial 58,[226, 17, 10, 225, 237, 222, 165],⟨areaIndex (5,8,9),true,(166079/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[217, 53, 166],⟨areaIndex (0,2,3),false,(848339/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 258, 229],⟨areaIndex (0,3,4),true,(170347/500000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 254, 222],⟨areaIndex (0,5,9),true,(30957/100000)⟩⟩, .regular ⟨.polynomial 26,[35, 247, 8],⟨areaIndex (1,2,4),true,(181711/500000)⟩⟩,
   .regular ⟨.polynomial 29,[227, 13, 4],⟨areaIndex (4,5,9),true,(105091/250000)⟩⟩, .regular ⟨.polynomial 31,[24],⟨areaIndex (0,1,4),false,(26889/40000)⟩⟩,
   .regular ⟨.polynomial 33,[1],⟨areaIndex (2,5,9),false,(144909/250000)⟩⟩, .regular ⟨.polynomial 33,[24],⟨areaIndex (4,5,9),false,(87717/125000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [5, 1] ⟨areaIndex (0,2,5),true,(67083/500000)⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (2,4,5),false,(169537/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(169537/200000)⟩, ⟨areaIndex (0,2,5),true,(67083/500000)⟩, ⟨areaIndex (4,5,9),false,(87717/125000)⟩,
   ⟨areaIndex (2,5,9),false,(144909/250000)⟩, ⟨areaIndex (0,1,4),false,(26889/40000)⟩, ⟨areaIndex (4,5,9),true,(105091/250000)⟩,
   ⟨areaIndex (1,2,4),true,(181711/500000)⟩, ⟨areaIndex (0,5,9),true,(30957/100000)⟩, ⟨areaIndex (0,3,4),true,(170347/500000)⟩,
   ⟨areaIndex (0,2,3),false,(848339/1000000)⟩, ⟨areaIndex (5,8,9),true,(166079/1000000)⟩, ⟨areaIndex (3,5,7),true,(166219/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 253, 267, 39, 280, 227],⟨areaIndex (0,2,8),false,(124957/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 254, 268, 40, 25, 225],⟨areaIndex (0,8,9),false,(620181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 255, 269, 41, 277, 8],⟨areaIndex (2,4,8),true,(14629/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 16, 274, 26, 268, 31, 239],⟨areaIndex (5,7,8),true,(28967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 245, 42, 27, 12, 22, 242],⟨areaIndex (3,4,7),true,(142553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 246, 43, 28, 39, 253, 50],⟨areaIndex (3,7,9),true,(67183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 247, 44, 29, 42, 27, 25],⟨areaIndex (4,7,9),true,(5959/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[50, 239, 45, 274, 41, 244, 1],⟨areaIndex (3,8,9),true,(69047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[51, 240, 46, 275, 44, 1],⟨areaIndex (4,8,9),true,(40453/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[52, 241, 47, 276, 16, 11, 239],⟨areaIndex (5,8,9),false,(79481/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[234, 3, 272, 43, 234],⟨areaIndex (0,4,7),false,(548777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 48, 273, 49, 291, 41, 269],⟨areaIndex (1,2,7),true,(7861/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(7861/62500)⟩, ⟨areaIndex (0,4,7),false,(548777/1000000)⟩, ⟨areaIndex (5,8,9),false,(79481/200000)⟩,
   ⟨areaIndex (4,8,9),true,(40453/250000)⟩, ⟨areaIndex (3,8,9),true,(69047/500000)⟩, ⟨areaIndex (4,7,9),true,(5959/25000)⟩,
   ⟨areaIndex (3,7,9),true,(67183/500000)⟩, ⟨areaIndex (3,4,7),true,(142553/1000000)⟩, ⟨areaIndex (5,7,8),true,(28967/250000)⟩,
   ⟨areaIndex (2,4,8),true,(14629/100000)⟩, ⟨areaIndex (0,8,9),false,(620181/1000000)⟩, ⟨areaIndex (0,2,8),false,(124957/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[233, 23, 26, 267, 270, 260, 39],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 39, 257, 28, 293, 48, 290],⟨areaIndex (0,1,7),true,(124093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 247, 42, 11, 294, 49, 291],⟨areaIndex (0,1,8),true,(48459/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[232, 248, 251, 253, 286, 48, 32],⟨areaIndex (0,7,8),true,(2093/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[233, 249, 252, 254, 10, 9, 246],⟨areaIndex (7,8,9),true,(122733/1000000)⟩⟩, .regular ⟨.polynomial 37,[249, 0],⟨areaIndex (0,4,9),true,(722583/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 285, 271],⟨areaIndex (0,1,4),true,(94959/250000)⟩⟩, .regular ⟨.polynomial 39,[290, 281, 13],⟨areaIndex (0,3,9),true,(160183/500000)⟩⟩,
   .regular ⟨.polynomial 40,[287, 4, 252],⟨areaIndex (0,4,7),true,(19997/62500)⟩⟩, .regular ⟨.polynomial 1,[245, 0, 283],⟨areaIndex (4,7,9),false,(93437/200000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 276, 37],⟨areaIndex (1,2,4),true,(2909/8000)⟩⟩, .regular ⟨.polynomial 43,[11, 275, 264],⟨areaIndex (1,2,8),true,(9743/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(9743/31250)⟩, ⟨areaIndex (1,2,4),true,(2909/8000)⟩, ⟨areaIndex (4,7,9),false,(93437/200000)⟩,
   ⟨areaIndex (0,4,7),true,(19997/62500)⟩, ⟨areaIndex (0,3,9),true,(160183/500000)⟩, ⟨areaIndex (0,1,4),true,(94959/250000)⟩,
   ⟨areaIndex (0,4,9),true,(722583/1000000)⟩, ⟨areaIndex (7,8,9),true,(122733/1000000)⟩, ⟨areaIndex (0,7,8),true,(2093/15625)⟩,
   ⟨areaIndex (0,1,8),true,(48459/250000)⟩, ⟨areaIndex (0,1,7),true,(124093/1000000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[279, 278, 19],⟨areaIndex (1,3,4),true,(328553/1000000)⟩⟩, .regular ⟨.polynomial 46,[269, 266, 21],⟨areaIndex (2,5,8),true,(75467/250000)⟩⟩,
   .regular ⟨.polynomial 47,[270, 13, 256],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩, .regular ⟨.polynomial 48,[260, 259, 23],⟨areaIndex (4,5,7),true,(75467/250000)⟩⟩,
   .regular ⟨.polynomial 61,[261, 19, 38],⟨areaIndex (4,5,9),true,(420891/1000000)⟩⟩, .regular ⟨.polynomial 3,[309, 11, 10, 51, 256],⟨areaIndex (0,1,9),true,(1871/15625)⟩⟩,
   .regular ⟨.polynomial 4,[305, 292, 52, 9, 254],⟨areaIndex (0,2,7),true,(3439/31250)⟩⟩, .regular ⟨.polynomial 7,[311, 52, 306, 289, 253],⟨areaIndex (0,2,9),true,(50693/500000)⟩⟩,
   .regular ⟨.polynomial 9,[50, 5, 280, 279, 209],⟨areaIndex (2,4,9),true,(15253/100000)⟩⟩, .regular ⟨.polynomial 50,[308, 286, 300, 10, 37],⟨areaIndex (2,4,8),true,(73159/500000)⟩⟩,
   .regular ⟨.polynomial 12,[301, 27, 16, 266, 23],⟨areaIndex (4,8,9),true,(5089/31250)⟩⟩, .regular ⟨.polynomial 51,[282, 272, 2, 274, 37],⟨areaIndex (2,3,4),true,(76309/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(76309/500000)⟩, ⟨areaIndex (4,8,9),true,(5089/31250)⟩, ⟨areaIndex (2,4,8),true,(73159/500000)⟩,
   ⟨areaIndex (2,4,9),true,(15253/100000)⟩, ⟨areaIndex (0,2,9),true,(50693/500000)⟩, ⟨areaIndex (0,2,7),true,(3439/31250)⟩,
   ⟨areaIndex (0,1,9),true,(1871/15625)⟩, ⟨areaIndex (4,5,9),true,(420891/1000000)⟩, ⟨areaIndex (4,5,7),true,(75467/250000)⟩,
   ⟨areaIndex (2,5,9),true,(298279/1000000)⟩, ⟨areaIndex (2,5,8),true,(75467/250000)⟩, ⟨areaIndex (1,3,4),true,(328553/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 13,[15, 266, 298, 8, 14],⟨areaIndex (0,5,7),true,(61891/500000)⟩⟩, .regular ⟨.polynomial 62,[285, 8, 10, 274, 218],⟨areaIndex (3,5,9),true,(218571/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[270, 6, 279, 20, 4, 300, 36],⟨areaIndex (2,4,7),true,(291/2000)⟩⟩, .regular ⟨.polynomial 54,[286, 25, 308, 27, 40, 293, 266],⟨areaIndex (1,5,7),true,(125111/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[276, 27, 32, 284, 2, 281, 30],⟨areaIndex (2,3,7),true,(109741/1000000)⟩⟩, .regular ⟨.polynomial 18,[310, 33, 48, 279, 23, 277, 43],⟨areaIndex (0,3,8),true,(155091/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 272, 279, 286, 290, 14, 223],⟨areaIndex (3,5,7),true,(20799/125000)⟩⟩, .regular ⟨.polynomial 58,[280, 17, 10, 279, 291, 276, 219],⟨areaIndex (5,8,9),true,(83183/500000)⟩⟩,
   .regular ⟨.polynomial 59,[271, 52, 220],⟨areaIndex (0,2,3),false,(846883/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 312, 283],⟨areaIndex (0,3,4),true,(341091/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 308, 276],⟨areaIndex (0,5,9),true,(154891/500000)⟩⟩, .regular ⟨.polynomial 26,[35, 301, 8],⟨areaIndex (1,2,4),true,(91069/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(91069/250000)⟩, ⟨areaIndex (0,5,9),true,(154891/500000)⟩, ⟨areaIndex (0,3,4),true,(341091/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(846883/1000000)⟩, ⟨areaIndex (5,8,9),true,(83183/500000)⟩, ⟨areaIndex (3,5,7),true,(20799/125000)⟩,
   ⟨areaIndex (0,3,8),true,(155091/1000000)⟩, ⟨areaIndex (2,3,7),true,(109741/1000000)⟩, ⟨areaIndex (1,5,7),true,(125111/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(291/2000)⟩, ⟨areaIndex (3,5,9),true,(218571/1000000)⟩, ⟨areaIndex (0,5,7),true,(61891/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[23],⟨areaIndex (0,1,4),false,(671447/1000000)⟩⟩, .regular ⟨.polynomial 33,[22],⟨areaIndex (4,5,9),false,(701721/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14],⟨areaIndex (2,4,5),false,(423691/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[2, 304, 318, 36, 331, 278],⟨areaIndex (0,2,8),false,(624487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[3, 305, 319, 37, 22, 276],⟨areaIndex (0,8,9),false,(309871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 306, 320, 38, 328, 5],⟨areaIndex (2,4,8),true,(73289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[9, 13, 325, 23, 319, 28, 290],⟨areaIndex (5,7,8),true,(3623/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 296, 39, 24, 9, 19, 293],⟨areaIndex (3,4,7),true,(71367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 297, 40, 25, 36, 304, 48],⟨areaIndex (3,7,9),true,(67403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 298, 41, 26, 39, 24, 22],⟨areaIndex (4,7,9),true,(239241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[47, 290, 42, 325, 38, 295, 1],⟨areaIndex (3,8,9),true,(27723/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[48, 291, 43, 326, 41, 1],⟨areaIndex (4,8,9),true,(81499/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(81499/500000)⟩, ⟨areaIndex (3,8,9),true,(27723/200000)⟩, ⟨areaIndex (4,7,9),true,(239241/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(67403/500000)⟩, ⟨areaIndex (3,4,7),true,(71367/500000)⟩, ⟨areaIndex (5,7,8),true,(3623/31250)⟩,
   ⟨areaIndex (2,4,8),true,(73289/500000)⟩, ⟨areaIndex (0,8,9),false,(309871/500000)⟩, ⟨areaIndex (0,2,8),false,(624487/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(423691/500000)⟩, ⟨areaIndex (4,5,9),false,(701721/1000000)⟩, ⟨areaIndex (0,1,4),false,(671447/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[49, 292, 44, 327, 13, 10, 290],⟨areaIndex (5,8,9),false,(633/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[285, 3, 323, 40, 285],⟨areaIndex (0,4,7),false,(68487/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 45, 324, 46, 342, 38, 320],⟨areaIndex (1,2,7),true,(12583/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[284, 20, 23, 318, 321, 311, 36],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 297, 38, 10, 344, 45, 341],⟨areaIndex (0,1,8),true,(195181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[282, 298, 301, 303, 336, 44, 28],⟨areaIndex (0,7,8),true,(3351/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[283, 299, 302, 304, 9, 8, 296],⟨areaIndex (7,8,9),true,(1921/15625)⟩⟩, .regular ⟨.polynomial 37,[299, 0],⟨areaIndex (0,4,9),true,(361397/500000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 335, 321],⟨areaIndex (0,1,4),true,(381181/1000000)⟩⟩, .regular ⟨.polynomial 39,[340, 331, 12],⟨areaIndex (0,3,9),true,(160403/500000)⟩⟩,
   .regular ⟨.polynomial 40,[337, 4, 302],⟨areaIndex (0,4,7),true,(8001/25000)⟩⟩, .regular ⟨.polynomial 1,[295, 0, 333],⟨areaIndex (4,7,9),false,(467097/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(467097/1000000)⟩, ⟨areaIndex (0,4,7),true,(8001/25000)⟩, ⟨areaIndex (0,3,9),true,(160403/500000)⟩,
   ⟨areaIndex (0,1,4),true,(381181/1000000)⟩, ⟨areaIndex (0,4,9),true,(361397/500000)⟩, ⟨areaIndex (7,8,9),true,(1921/15625)⟩,
   ⟨areaIndex (0,7,8),true,(3351/25000)⟩, ⟨areaIndex (0,1,8),true,(195181/1000000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩,
   ⟨areaIndex (1,2,7),true,(12583/100000)⟩, ⟨areaIndex (0,4,7),false,(68487/125000)⟩, ⟨areaIndex (5,8,9),false,(633/1600)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 42,[9, 326, 33],⟨areaIndex (1,2,4),true,(36433/100000)⟩⟩, .regular ⟨.polynomial 43,[10, 325, 314],⟨areaIndex (1,2,8),true,(31183/100000)⟩⟩,
   .regular ⟨.polynomial 44,[329, 328, 18],⟨areaIndex (1,3,4),true,(164367/500000)⟩⟩, .regular ⟨.polynomial 46,[319, 316, 20],⟨areaIndex (2,5,8),true,(18871/62500)⟩⟩,
   .regular ⟨.polynomial 47,[320, 12, 306],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩, .regular ⟨.polynomial 48,[310, 309, 22],⟨areaIndex (4,5,7),true,(18871/62500)⟩⟩,
   .regular ⟨.polynomial 61,[311, 18, 34],⟨areaIndex (4,5,9),true,(105591/250000)⟩⟩, .regular ⟨.polynomial 3,[359, 11, 10, 47, 306],⟨areaIndex (0,1,9),true,(120087/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[355, 342, 48, 9, 304],⟨areaIndex (0,2,7),true,(55099/500000)⟩⟩, .regular ⟨.polynomial 7,[361, 48, 356, 339, 303],⟨areaIndex (0,2,9),true,(25367/250000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 5, 330, 329, 259],⟨areaIndex (2,4,9),true,(30531/200000)⟩⟩, .regular ⟨.polynomial 50,[358, 336, 350, 10, 34],⟨areaIndex (2,4,8),true,(29317/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(29317/200000)⟩, ⟨areaIndex (2,4,9),true,(30531/200000)⟩, ⟨areaIndex (0,2,9),true,(25367/250000)⟩,
   ⟨areaIndex (0,2,7),true,(55099/500000)⟩, ⟨areaIndex (0,1,9),true,(120087/1000000)⟩, ⟨areaIndex (4,5,9),true,(105591/250000)⟩,
   ⟨areaIndex (4,5,7),true,(18871/62500)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩, ⟨areaIndex (2,5,8),true,(18871/62500)⟩,
   ⟨areaIndex (1,3,4),true,(164367/500000)⟩, ⟨areaIndex (1,2,8),true,(31183/100000)⟩, ⟨areaIndex (1,2,4),true,(36433/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 12,[351, 26, 16, 316, 22],⟨areaIndex (4,8,9),true,(5103/31250)⟩⟩, .regular ⟨.polynomial 51,[332, 322, 2, 324, 35],⟨areaIndex (2,3,4),true,(152671/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 316, 348, 8, 14],⟨areaIndex (0,5,7),true,(30959/250000)⟩⟩, .regular ⟨.polynomial 62,[335, 8, 10, 324, 268],⟨areaIndex (3,5,9),true,(219019/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[320, 6, 329, 20, 4, 350, 35],⟨areaIndex (2,4,7),true,(145687/1000000)⟩⟩, .regular ⟨.polynomial 63,[325, 25, 30, 333, 1, 330, 28],⟨areaIndex (2,3,7),true,(110463/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[359, 31, 43, 328, 22, 326, 40],⟨areaIndex (0,3,8),true,(155219/1000000)⟩⟩, .regular ⟨.polynomial 58,[328, 15, 8, 327, 339, 324, 267],⟨areaIndex (5,8,9),true,(20803/125000)⟩⟩,
   .regular ⟨.polynomial 59,[319, 46, 268],⟨areaIndex (0,2,3),false,(423243/500000)⟩⟩, .regular ⟨.polynomial 24,[2, 360, 331],⟨areaIndex (0,3,4),true,(341219/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 356, 324],⟨areaIndex (0,5,9),true,(77459/250000)⟩⟩, .regular ⟨.polynomial 26,[32, 349, 6],⟨areaIndex (1,2,4),true,(364517/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(364517/1000000)⟩, ⟨areaIndex (0,5,9),true,(77459/250000)⟩, ⟨areaIndex (0,3,4),true,(341219/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(423243/500000)⟩, ⟨areaIndex (5,8,9),true,(20803/125000)⟩, ⟨areaIndex (0,3,8),true,(155219/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(110463/1000000)⟩, ⟨areaIndex (2,4,7),true,(145687/1000000)⟩, ⟨areaIndex (3,5,9),true,(219019/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(30959/250000)⟩, ⟨areaIndex (2,3,4),true,(152671/1000000)⟩, ⟨areaIndex (4,8,9),true,(5103/31250)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[21],⟨areaIndex (0,1,4),false,(335633/500000)⟩⟩, .regular ⟨.polynomial 33,[20],⟨areaIndex (4,5,9),false,(17543/25000)⟩⟩,
   .regular ⟨.polynomial 36,[12],⟨areaIndex (2,4,5),false,(847329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[2, 352, 366, 34, 379, 326],⟨areaIndex (0,2,8),false,(312209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[3, 353, 367, 35, 20, 324],⟨areaIndex (0,8,9),false,(77453/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 354, 368, 36, 376, 5],⟨areaIndex (2,4,8),true,(146651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[9, 12, 373, 21, 367, 26, 338],⟨areaIndex (5,7,8),true,(57977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 344, 37, 22, 9, 17, 341],⟨areaIndex (3,4,7),true,(71389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 345, 38, 23, 34, 352, 45],⟨areaIndex (3,7,9),true,(134979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 346, 39, 24, 37, 22, 20],⟨areaIndex (4,7,9),true,(29931/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[44, 338, 40, 373, 36, 343, 1],⟨areaIndex (3,8,9),true,(138793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[45, 339, 41, 374, 39, 1],⟨areaIndex (4,8,9),true,(163331/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(163331/1000000)⟩, ⟨areaIndex (3,8,9),true,(138793/1000000)⟩, ⟨areaIndex (4,7,9),true,(29931/125000)⟩,
   ⟨areaIndex (3,7,9),true,(134979/1000000)⟩, ⟨areaIndex (3,4,7),true,(71389/500000)⟩, ⟨areaIndex (5,7,8),true,(57977/500000)⟩,
   ⟨areaIndex (2,4,8),true,(146651/1000000)⟩, ⟨areaIndex (0,8,9),false,(77453/125000)⟩, ⟨areaIndex (0,2,8),false,(312209/500000)⟩,
   ⟨areaIndex (2,4,5),false,(847329/1000000)⟩, ⟨areaIndex (4,5,9),false,(17543/25000)⟩, ⟨areaIndex (0,1,4),false,(335633/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[46, 340, 42, 375, 13, 10, 338],⟨areaIndex (5,8,9),false,(395123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[333, 3, 371, 38, 333],⟨areaIndex (0,4,7),false,(547689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 43, 372, 44, 390, 36, 368],⟨areaIndex (1,2,7),true,(31461/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 344, 35, 9, 391, 42, 388],⟨areaIndex (0,1,8),true,(19569/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[329, 345, 348, 350, 383, 41, 25],⟨areaIndex (0,7,8),true,(134063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[330, 346, 349, 351, 8, 7, 343],⟨areaIndex (7,8,9),true,(30751/250000)⟩⟩,
   .regular ⟨.polynomial 37,[346, 0],⟨areaIndex (0,4,9),true,(361427/500000)⟩⟩, .regular ⟨.polynomial 38,[3, 382, 368],⟨areaIndex (0,1,4),true,(38169/100000)⟩⟩,
   .regular ⟨.polynomial 39,[387, 378, 11],⟨areaIndex (0,3,9),true,(320979/1000000)⟩⟩, .regular ⟨.polynomial 40,[384, 4, 349],⟨areaIndex (0,4,7),true,(320063/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[342, 0, 380],⟨areaIndex (4,7,9),false,(233537/500000)⟩⟩, .regular ⟨.polynomial 42,[8, 373, 30],⟨areaIndex (1,2,4),true,(364531/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(364531/1000000)⟩, ⟨areaIndex (4,7,9),false,(233537/500000)⟩, ⟨areaIndex (0,4,7),true,(320063/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(320979/1000000)⟩, ⟨areaIndex (0,1,4),true,(38169/100000)⟩, ⟨areaIndex (0,4,9),true,(361427/500000)⟩,
   ⟨areaIndex (7,8,9),true,(30751/250000)⟩, ⟨areaIndex (0,7,8),true,(134063/1000000)⟩, ⟨areaIndex (0,1,8),true,(19569/100000)⟩,
   ⟨areaIndex (1,2,7),true,(31461/250000)⟩, ⟨areaIndex (0,4,7),false,(547689/1000000)⟩, ⟨areaIndex (5,8,9),false,(395123/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 43,[9, 372, 361],⟨areaIndex (1,2,8),true,(77961/250000)⟩⟩, .regular ⟨.polynomial 44,[376, 375, 17],⟨areaIndex (1,3,4),true,(164389/500000)⟩⟩,
   .regular ⟨.polynomial 46,[366, 363, 19],⟨areaIndex (2,5,8),true,(150977/500000)⟩⟩, .regular ⟨.polynomial 48,[356, 355, 20],⟨areaIndex (4,5,7),true,(150977/500000)⟩⟩,
   .regular ⟨.polynomial 61,[357, 16, 32],⟨areaIndex (4,5,9),true,(84551/200000)⟩⟩, .regular ⟨.polynomial 3,[405, 10, 9, 43, 352],⟨areaIndex (0,1,9),true,(120187/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[401, 388, 44, 8, 350],⟨areaIndex (0,2,7),true,(11023/100000)⟩⟩, .regular ⟨.polynomial 7,[407, 44, 402, 385, 349],⟨areaIndex (0,2,9),true,(101483/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[42, 51, 376, 375, 305],⟨areaIndex (2,4,9),true,(152677/1000000)⟩⟩, .regular ⟨.polynomial 50,[404, 382, 396, 9, 32],⟨areaIndex (2,4,8),true,(146653/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[397, 24, 15, 362, 20],⟨areaIndex (4,8,9),true,(163403/1000000)⟩⟩, .regular ⟨.polynomial 51,[378, 368, 2, 370, 33],⟨areaIndex (2,3,4),true,(3817/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(3817/25000)⟩, ⟨areaIndex (4,8,9),true,(163403/1000000)⟩, ⟨areaIndex (2,4,8),true,(146653/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(152677/1000000)⟩, ⟨areaIndex (0,2,9),true,(101483/1000000)⟩, ⟨areaIndex (0,2,7),true,(11023/100000)⟩,
   ⟨areaIndex (0,1,9),true,(120187/1000000)⟩, ⟨areaIndex (4,5,9),true,(84551/200000)⟩, ⟨areaIndex (4,5,7),true,(150977/500000)⟩,
   ⟨areaIndex (2,5,8),true,(150977/500000)⟩, ⟨areaIndex (1,3,4),true,(164389/500000)⟩, ⟨areaIndex (1,2,8),true,(77961/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 13,[14, 362, 394, 8, 13],⟨areaIndex (0,5,7),true,(2477/20000)⟩⟩, .regular ⟨.polynomial 62,[381, 8, 56, 370, 314],⟨areaIndex (3,5,9),true,(109569/500000)⟩⟩,
   .regular ⟨.polynomial 15,[366, 6, 375, 19, 4, 396, 33],⟨areaIndex (2,4,7),true,(18217/125000)⟩⟩, .regular ⟨.polynomial 63,[371, 71, 28, 379, 1, 376, 26],⟨areaIndex (2,3,7),true,(110673/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[405, 29, 41, 374, 21, 372, 38],⟨areaIndex (0,3,8),true,(77629/500000)⟩⟩, .regular ⟨.polynomial 58,[374, 14, 8, 373, 385, 370, 313],⟨areaIndex (5,8,9),true,(41609/250000)⟩⟩,
   .regular ⟨.polynomial 59,[365, 44, 314],⟨areaIndex (0,2,3),false,(423179/500000)⟩⟩, .regular ⟨.polynomial 24,[2, 406, 377],⟨areaIndex (0,3,4),true,(170629/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 402, 370],⟨areaIndex (0,5,9),true,(6197/20000)⟩⟩, .regular ⟨.polynomial 26,[30, 395, 6],⟨areaIndex (1,2,4),true,(18229/50000)⟩⟩,
   .regular ⟨.polynomial 31,[20],⟨areaIndex (0,1,4),false,(335611/500000)⟩⟩, .regular ⟨.polynomial 36,[11],⟨areaIndex (2,4,5),false,(21183/25000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(21183/25000)⟩, ⟨areaIndex (0,1,4),false,(335611/500000)⟩, ⟨areaIndex (1,2,4),true,(18229/50000)⟩,
   ⟨areaIndex (0,5,9),true,(6197/20000)⟩, ⟨areaIndex (0,3,4),true,(170629/500000)⟩, ⟨areaIndex (0,2,3),false,(423179/500000)⟩,
   ⟨areaIndex (5,8,9),true,(41609/250000)⟩, ⟨areaIndex (0,3,8),true,(77629/500000)⟩, ⟨areaIndex (2,3,7),true,(110673/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(18217/125000)⟩, ⟨areaIndex (3,5,9),true,(109569/500000)⟩, ⟨areaIndex (0,5,7),true,(2477/20000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[1, 397, 411, 32, 424, 371],⟨areaIndex (0,2,8),false,(624401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[2, 398, 412, 33, 19, 369],⟨areaIndex (0,8,9),false,(619593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 399, 413, 34, 421, 4],⟨areaIndex (2,4,8),true,(146669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[8, 11, 418, 20, 412, 24, 383],⟨areaIndex (5,7,8),true,(2899/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 389, 35, 21, 8, 16, 386],⟨areaIndex (3,4,7),true,(142789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 390, 36, 22, 32, 397, 42],⟨areaIndex (3,7,9),true,(135039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 391, 37, 23, 35, 21, 19],⟨areaIndex (4,7,9),true,(119747/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[41, 383, 38, 418, 34, 388, 1],⟨areaIndex (3,8,9),true,(2777/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[42, 384, 39, 419, 37, 1],⟨areaIndex (4,8,9),true,(16341/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[43, 385, 40, 420, 12, 55, 383],⟨areaIndex (5,8,9),false,(79001/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[378, 3, 416, 36, 429, 26],⟨areaIndex (0,2,7),true,(27559/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[379, 4, 417, 37, 379],⟨areaIndex (0,4,7),false,(547643/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(547643/1000000)⟩, ⟨areaIndex (0,2,7),true,(27559/250000)⟩, ⟨areaIndex (5,8,9),false,(79001/200000)⟩,
   ⟨areaIndex (4,8,9),true,(16341/100000)⟩, ⟨areaIndex (3,8,9),true,(2777/20000)⟩, ⟨areaIndex (4,7,9),true,(119747/500000)⟩,
   ⟨areaIndex (3,7,9),true,(135039/1000000)⟩, ⟨areaIndex (3,4,7),true,(142789/1000000)⟩, ⟨areaIndex (5,7,8),true,(2899/25000)⟩,
   ⟨areaIndex (2,4,8),true,(146669/1000000)⟩, ⟨areaIndex (0,8,9),false,(619593/1000000)⟩, ⟨areaIndex (0,2,8),false,(624401/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 42, 418, 43, 436, 35, 414],⟨areaIndex (1,2,7),true,(15731/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 390, 34, 10, 437, 41, 434],⟨areaIndex (0,1,8),true,(97939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[375, 391, 394, 396, 429, 40, 25],⟨areaIndex (0,7,8),true,(134069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[376, 392, 395, 397, 9, 8, 389],⟨areaIndex (7,8,9),true,(123021/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[392, 0],⟨areaIndex (0,4,9),true,(722871/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 428, 414],⟨areaIndex (0,1,4),true,(190939/500000)⟩⟩,
   .regular ⟨.polynomial 39,[433, 424, 12],⟨areaIndex (0,3,9),true,(321039/1000000)⟩⟩, .regular ⟨.polynomial 40,[430, 4, 395],⟨areaIndex (0,4,7),true,(320069/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[388, 0, 426],⟨areaIndex (4,7,9),false,(116767/250000)⟩⟩, .regular ⟨.polynomial 42,[8, 419, 30],⟨areaIndex (1,2,4),true,(45573/125000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 418, 407],⟨areaIndex (1,2,8),true,(38981/125000)⟩⟩, .regular ⟨.polynomial 44,[422, 421, 18],⟨areaIndex (1,3,4),true,(328789/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(328789/1000000)⟩, ⟨areaIndex (1,2,8),true,(38981/125000)⟩, ⟨areaIndex (1,2,4),true,(45573/125000)⟩,
   ⟨areaIndex (4,7,9),false,(116767/250000)⟩, ⟨areaIndex (0,4,7),true,(320069/1000000)⟩, ⟨areaIndex (0,3,9),true,(321039/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(190939/500000)⟩, ⟨areaIndex (0,4,9),true,(722871/1000000)⟩, ⟨areaIndex (7,8,9),true,(123021/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(134069/1000000)⟩, ⟨areaIndex (0,1,8),true,(97939/500000)⟩, ⟨areaIndex (1,2,7),true,(15731/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 46,[412, 409, 20],⟨areaIndex (2,5,8),true,(7549/25000)⟩⟩, .regular ⟨.polynomial 48,[402, 401, 21],⟨areaIndex (4,5,7),true,(7549/25000)⟩⟩,
   .regular ⟨.polynomial 61,[403, 17, 32],⟨areaIndex (4,5,9),true,(211423/500000)⟩⟩, .regular ⟨.polynomial 3,[451, 10, 9, 43, 398],⟨areaIndex (0,1,9),true,(120217/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[452, 43, 447, 430, 394],⟨areaIndex (0,2,9),true,(20297/200000)⟩⟩, .regular ⟨.polynomial 9,[41, 96, 421, 420, 350],⟨areaIndex (2,4,9),true,(152681/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[449, 427, 441, 8, 31],⟨areaIndex (2,4,8),true,(14667/100000)⟩⟩, .regular ⟨.polynomial 12,[442, 24, 14, 407, 19],⟨areaIndex (4,8,9),true,(163427/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[423, 413, 2, 415, 78],⟨areaIndex (2,3,4),true,(152681/1000000)⟩⟩, .regular ⟨.polynomial 13,[13, 407, 439, 7, 12],⟨areaIndex (0,5,7),true,(61927/500000)⟩⟩,
   .regular ⟨.polynomial 62,[426, 7, 101, 415, 359],⟨areaIndex (3,5,9),true,(43833/200000)⟩⟩, .regular ⟨.polynomial 15,[411, 6, 420, 18, 4, 441, 33],⟨areaIndex (2,4,7),true,(145749/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(145749/1000000)⟩, ⟨areaIndex (3,5,9),true,(43833/200000)⟩, ⟨areaIndex (0,5,7),true,(61927/500000)⟩,
   ⟨areaIndex (2,3,4),true,(152681/1000000)⟩, ⟨areaIndex (4,8,9),true,(163427/1000000)⟩, ⟨areaIndex (2,4,8),true,(14667/100000)⟩,
   ⟨areaIndex (2,4,9),true,(152681/1000000)⟩, ⟨areaIndex (0,2,9),true,(20297/200000)⟩, ⟨areaIndex (0,1,9),true,(120217/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(211423/500000)⟩, ⟨areaIndex (4,5,7),true,(7549/25000)⟩, ⟨areaIndex (2,5,8),true,(7549/25000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 63,[416, 116, 28, 424, 1, 421, 26],⟨areaIndex (2,3,7),true,(55363/500000)⟩⟩, .regular ⟨.polynomial 18,[450, 29, 40, 419, 20, 417, 83],⟨areaIndex (0,3,8),true,(15527/100000)⟩⟩,
   .regular ⟨.polynomial 59,[409, 42, 358],⟨areaIndex (0,2,3),false,(846319/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 450, 421],⟨areaIndex (0,3,4),true,(34127/100000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 446, 414],⟨areaIndex (0,5,9),true,(154927/500000)⟩⟩, .regular ⟨.polynomial 26,[28, 439, 5],⟨areaIndex (1,2,4),true,(364597/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[18],⟨areaIndex (0,1,4),false,(671211/1000000)⟩⟩, .regular ⟨.polynomial 32,[13],⟨areaIndex (2,4,5),false,(847319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[1, 441, 455, 30, 468, 415],⟨areaIndex (0,2,8),false,(624397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[2, 442, 456, 31, 17, 413],⟨areaIndex (0,8,9),false,(123917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 443, 457, 32, 465, 4],⟨areaIndex (2,4,8),true,(73337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[8, 10, 462, 36, 456, 22, 427],⟨areaIndex (5,7,8),true,(57981/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(57981/500000)⟩, ⟨areaIndex (2,4,8),true,(73337/500000)⟩, ⟨areaIndex (0,8,9),false,(123917/200000)⟩,
   ⟨areaIndex (0,2,8),false,(624397/1000000)⟩, ⟨areaIndex (2,4,5),false,(847319/1000000)⟩, ⟨areaIndex (0,1,4),false,(671211/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(364597/1000000)⟩, ⟨areaIndex (0,5,9),true,(154927/500000)⟩, ⟨areaIndex (0,3,4),true,(34127/100000)⟩,
   ⟨areaIndex (0,2,3),false,(846319/1000000)⟩, ⟨areaIndex (0,3,8),true,(15527/100000)⟩, ⟨areaIndex (2,3,7),true,(55363/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 433, 33, 37, 8, 15, 430],⟨areaIndex (3,4,7),true,(17849/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 434, 34, 38, 30, 441, 41],⟨areaIndex (3,7,9),true,(135059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 435, 35, 39, 33, 20, 18],⟨areaIndex (4,7,9),true,(14969/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[39, 427, 36, 462, 32, 432, 1],⟨areaIndex (3,8,9),true,(138867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[420, 1, 458, 32, 471, 23],⟨areaIndex (0,2,7),true,(110237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[421, 2, 459, 33, 421],⟨areaIndex (0,4,7),false,(547633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 38, 460, 39, 478, 31, 456],⟨areaIndex (1,2,7),true,(125849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 432, 30, 8, 479, 37, 476],⟨areaIndex (0,1,8),true,(195947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[417, 433, 436, 438, 471, 36, 22],⟨areaIndex (0,7,8),true,(13407/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[418, 434, 437, 439, 7, 6, 431],⟨areaIndex (7,8,9),true,(61513/500000)⟩⟩,
   .regular ⟨.polynomial 37,[434, 0],⟨areaIndex (0,4,9),true,(180719/250000)⟩⟩, .regular ⟨.polynomial 38,[3, 470, 456],⟨areaIndex (0,1,4),true,(381947/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(381947/1000000)⟩, ⟨areaIndex (0,4,9),true,(180719/250000)⟩, ⟨areaIndex (7,8,9),true,(61513/500000)⟩,
   ⟨areaIndex (0,7,8),true,(13407/100000)⟩, ⟨areaIndex (0,1,8),true,(195947/1000000)⟩, ⟨areaIndex (1,2,7),true,(125849/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(547633/1000000)⟩, ⟨areaIndex (0,2,7),true,(110237/1000000)⟩, ⟨areaIndex (3,8,9),true,(138867/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(14969/62500)⟩, ⟨areaIndex (3,7,9),true,(135059/1000000)⟩, ⟨areaIndex (3,4,7),true,(17849/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 39,[475, 466, 10],⟨areaIndex (0,3,9),true,(321059/1000000)⟩⟩, .regular ⟨.polynomial 40,[472, 4, 437],⟨areaIndex (0,4,7),true,(32007/100000)⟩⟩,
   .regular ⟨.polynomial 1,[430, 0, 468],⟨areaIndex (4,7,9),false,(467067/1000000)⟩⟩, .regular ⟨.polynomial 44,[462, 461, 14],⟨areaIndex (1,3,4),true,(41099/125000)⟩⟩,
   .regular ⟨.polynomial 46,[452, 449, 16],⟨areaIndex (2,5,8),true,(150981/500000)⟩⟩, .regular ⟨.polynomial 48,[442, 441, 17],⟨areaIndex (4,5,7),true,(150981/500000)⟩⟩,
   .regular ⟨.polynomial 3,[490, 7, 6, 37, 437],⟨areaIndex (0,1,9),true,(120227/1000000)⟩⟩, .regular ⟨.polynomial 7,[491, 37, 486, 469, 433],⟨areaIndex (0,2,9),true,(50743/500000)⟩⟩,
   .regular ⟨.polynomial 12,[479, 17, 9, 444, 14],⟨areaIndex (4,8,9),true,(163433/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 443, 475, 3, 6],⟨areaIndex (0,5,7),true,(24771/200000)⟩⟩,
   .regular ⟨.polynomial 15,[446, 2, 455, 11, 23, 476, 24],⟨areaIndex (2,4,7),true,(18219/125000)⟩⟩, .regular ⟨.polynomial 18,[484, 19, 30, 453, 12, 451, 117],⟨areaIndex (0,3,8),true,(155273/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(155273/1000000)⟩, ⟨areaIndex (2,4,7),true,(18219/125000)⟩, ⟨areaIndex (0,5,7),true,(24771/200000)⟩,
   ⟨areaIndex (4,8,9),true,(163433/1000000)⟩, ⟨areaIndex (0,2,9),true,(50743/500000)⟩, ⟨areaIndex (0,1,9),true,(120227/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(150981/500000)⟩, ⟨areaIndex (2,5,8),true,(150981/500000)⟩, ⟨areaIndex (1,3,4),true,(41099/125000)⟩,
   ⟨areaIndex (4,7,9),false,(467067/1000000)⟩, ⟨areaIndex (0,4,7),true,(32007/100000)⟩, ⟨areaIndex (0,3,9),true,(321059/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 24,[0, 483, 454],⟨areaIndex (0,3,4),true,(341273/1000000)⟩⟩, .regular ⟨.polynomial 26,[18, 471, 2],⟨areaIndex (1,2,4),true,(364601/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (0,1,4),false,(83901/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[0, 472, 486, 19, 499, 446],⟨areaIndex (0,2,8),false,(156099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 473, 487, 20, 9, 444],⟨areaIndex (0,8,9),false,(619583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 474, 488, 21, 496, 3],⟨areaIndex (2,4,8),true,(5867/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[2, 463, 21, 25, 5, 45, 460],⟨areaIndex (3,4,7),true,(142793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 464, 22, 26, 18, 471, 27],⟨areaIndex (3,7,9),true,(27013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 465, 23, 27, 21, 50, 11],⟨areaIndex (4,7,9),true,(119753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[37, 458, 16, 3, 505, 21, 502],⟨areaIndex (0,1,8),true,(195973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[443, 459, 462, 464, 497, 20, 12],⟨areaIndex (0,7,8),true,(134071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[444, 460, 463, 465, 3, 2, 457],⟨areaIndex (7,8,9),true,(123027/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(123027/1000000)⟩, ⟨areaIndex (0,7,8),true,(134071/1000000)⟩, ⟨areaIndex (0,1,8),true,(195973/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(119753/500000)⟩, ⟨areaIndex (3,7,9),true,(27013/200000)⟩, ⟨areaIndex (3,4,7),true,(142793/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(5867/40000)⟩, ⟨areaIndex (0,8,9),false,(619583/1000000)⟩, ⟨areaIndex (0,2,8),false,(156099/250000)⟩,
   ⟨areaIndex (0,1,4),false,(83901/125000)⟩, ⟨areaIndex (1,2,4),true,(364601/1000000)⟩, ⟨areaIndex (0,3,4),true,(341273/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 37,[460, 0],⟨areaIndex (0,4,9),true,(722877/1000000)⟩⟩, .regular ⟨.polynomial 40,[496, 2, 461],⟨areaIndex (0,4,7),true,(320071/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[454, 0, 492],⟨areaIndex (4,7,9),false,(233533/500000)⟩⟩, .regular ⟨.polynomial 44,[486, 485, 8],⟨areaIndex (1,3,4),true,(328793/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 462, 494, 22, 1],⟨areaIndex (0,5,7),true,(7741/62500)⟩⟩, .regular ⟨.polynomial 15,[465, 21, 474, 4, 11, 495, 12],⟨areaIndex (2,4,7),true,(145753/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 496, 464],⟨areaIndex (0,5,9),true,(9683/31250)⟩⟩, .regular ⟨.polynomial 26,[36, 489, 1],⟨areaIndex (1,2,4),true,(182301/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (0,1,4),false,(671207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[0, 490, 504, 11, 512, 1],⟨areaIndex (2,4,8),true,(36669/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(36669/250000)⟩, ⟨areaIndex (0,1,4),false,(671207/1000000)⟩, ⟨areaIndex (1,2,4),true,(182301/500000)⟩,
   ⟨areaIndex (0,5,9),true,(9683/31250)⟩, ⟨areaIndex (2,4,7),true,(145753/1000000)⟩, ⟨areaIndex (0,5,7),true,(7741/62500)⟩,
   ⟨areaIndex (1,3,4),true,(328793/1000000)⟩, ⟨areaIndex (4,7,9),false,(233533/500000)⟩, ⟨areaIndex (0,4,7),true,(320071/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(722877/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(722877/1000000)⟩, ⟨areaIndex (0,5,9),true,(9683/31250)⟩, ⟨areaIndex (1,2,4),true,(182301/500000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(145753/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(36669/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmppStage0
