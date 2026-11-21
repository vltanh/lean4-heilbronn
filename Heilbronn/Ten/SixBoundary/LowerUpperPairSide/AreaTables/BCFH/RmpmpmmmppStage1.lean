module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmmmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(21567/31250)), ((21139/200000),(20679/40000)), ((470297/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((222533/500000),(881577/1000000)), ((429719/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((135467/500000),(45989/62500)), ((212863/1000000),(667273/1000000)), ((21133/200000),(734901/1000000)), ((512611/1000000),(907/1000)), ((177607/250000),(1)), ((119863/1000000),(118301/250000))]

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
  [⟨areaIndex (4,5,9),false,(26357591341/31250000000)⟩, ⟨areaIndex (3,4,5),false,(291203105029/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(956262379/1000000000)⟩, ⟨areaIndex (1,4,9),false,(853626973827/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(187088016817/250000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(110164907739/125000000000)⟩,
   ⟨areaIndex (0,1,9),false,(6672145267/10000000000)⟩, ⟨areaIndex (0,1,4),false,(6004710021/7812500000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(8452170517/20000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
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
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (26357591341/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (291203105029/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956262379/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (853626973827/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (187088016817/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (110164907739/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (6672145267/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (6004710021/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (8452170517/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 1 2 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 8 0 4 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 5 0 1 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 8 0 4 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 7 0 3 4 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 8 0 3 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 2 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (4,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,4,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,4,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,5,8) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (4,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 7 0 2 4 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 7 2 3 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 7 0 3 4 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 7 2 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 5 8 2 3 4 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,2,3,4)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (4,5,9) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 7 3 5 8 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 52, 30],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 54, 48],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 54, 17],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 57, 64, 62, 16],⟨areaIndex (0,2,5),true,(47613/500000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 55, 66, 62, 14],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[64, 52, 63, 58, 13],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 55, 61, 60, 14],⟨areaIndex (0,3,5),true,(58961/500000)⟩⟩, .regular ⟨.polynomial 7,[71, 38, 3, 53, 17],⟨areaIndex (1,2,5),true,(25837/250000)⟩⟩,
   .regular ⟨.polynomial 8,[72, 37, 67, 51, 14],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 9,[43, 35, 41, 40, 12],⟨areaIndex (2,4,9),true,(20409/200000)⟩⟩,
   .regular ⟨.polynomial 10,[69, 48, 62, 56, 23],⟨areaIndex (2,4,8),true,(117731/1000000)⟩⟩, .regular ⟨.polynomial 11,[63, 48, 62, 49, 24],⟨areaIndex (4,8,9),true,(117731/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(117731/1000000)⟩, ⟨areaIndex (2,4,8),true,(117731/1000000)⟩, ⟨areaIndex (2,4,9),true,(20409/200000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(25837/250000)⟩, ⟨areaIndex (0,3,5),true,(58961/500000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,2,5),true,(47613/500000)⟩,
   ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (4,7,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 26, 59, 30, 10],⟨areaIndex (0,5,7),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 65, 40, 75, 57, 67, 23],⟨areaIndex (1,5,8),true,(16079/125000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 5, 39, 65, 3, 61, 11],⟨areaIndex (2,4,7),true,(121393/1000000)⟩⟩, .regular ⟨.polynomial 15,[68, 39, 62, 4, 66, 40, 14],⟨areaIndex (4,7,9),true,(18229/125000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 36, 54, 9, 68, 57, 17],⟨areaIndex (0,1,8),true,(8179/62500)⟩⟩, .regular ⟨.polynomial 17,[71, 36, 66, 39, 68, 37, 17],⟨areaIndex (0,3,8),true,(117539/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 32, 39, 5, 73, 36, 26],⟨areaIndex (3,5,7),true,(128713/1000000)⟩⟩, .regular ⟨.polynomial 19,[40, 69, 70, 39, 74, 36, 28],⟨areaIndex (5,8,9),true,(5299/40000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 68, 71, 45, 11, 36, 30],⟨areaIndex (7,8,9),true,(11741/125000)⟩⟩, .regular ⟨.polynomial 21,[4, 73, 59],⟨areaIndex (0,1,4),true,(4951/15625)⟩⟩,
   .regular ⟨.polynomial 22,[16, 70, 47],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 23,[5, 75, 45],⟨areaIndex (0,3,4),true,(303539/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(303539/1000000)⟩, ⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(4951/15625)⟩,
   ⟨areaIndex (7,8,9),true,(11741/125000)⟩, ⟨areaIndex (5,8,9),true,(5299/40000)⟩, ⟨areaIndex (3,5,7),true,(128713/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(117539/1000000)⟩, ⟨areaIndex (0,1,8),true,(8179/62500)⟩, ⟨areaIndex (4,7,9),true,(18229/125000)⟩,
   ⟨areaIndex (2,4,7),true,(121393/1000000)⟩, ⟨areaIndex (1,5,8),true,(16079/125000)⟩, ⟨areaIndex (0,5,7),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[11, 71, 38],⟨areaIndex (0,5,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 25,[70, 64, 10],⟨areaIndex (1,2,4),true,(307393/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[64, 12, 43],⟨areaIndex (1,4,5),true,(39329/125000)⟩⟩, .regular ⟨.polynomial 27,[66, 62, 11],⟨areaIndex (1,4,9),true,(41479/125000)⟩⟩,
   .regular ⟨.polynomial 28,[45, 16, 8],⟨areaIndex (4,5,9),true,(171603/500000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (0,1,3),false,(696461/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[93],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 30,[73],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (1,3,4),false,(10674/15625)⟩⟩, .regular ⟨.polynomial 31,[64],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (2,5,9),false,(328397/500000)⟩⟩, .regular ⟨.polynomial 32,[61],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,5,9),false,(328397/500000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (1,3,4),false,(10674/15625)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(696461/1000000)⟩, ⟨areaIndex (4,5,9),true,(171603/500000)⟩, ⟨areaIndex (1,4,9),true,(41479/125000)⟩,
   ⟨areaIndex (1,4,5),true,(39329/125000)⟩, ⟨areaIndex (1,2,4),true,(307393/1000000)⟩, ⟨areaIndex (0,5,9),true,(144063/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [11, 1] ⟨areaIndex (0,2,5),true,(103141/1000000)⟩, .regular ⟨.polynomial 34,[60],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 35,[69],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[9, 79, 95, 99, 7, 8],⟨areaIndex (0,4,7),false,(156181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[8, 78, 92, 23, 104, 50],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[9, 79, 93, 24, 36, 49],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[10, 80, 94, 25, 54, 46],⟨areaIndex (1,8,9),false,(28779/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[11, 81, 95, 26, 102, 17],⟨areaIndex (2,4,8),true,(129167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[12, 82, 96, 27, 7, 36, 46],⟨areaIndex (2,5,8),false,(313759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[13, 83, 97, 28, 96, 17],⟨areaIndex (4,8,9),true,(132319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[57, 79, 102, 40, 96, 73, 66],⟨areaIndex (5,7,8),true,(112627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[57, 3, 99, 24, 102, 79, 68],⟨areaIndex (3,8,9),true,(30063/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(30063/250000)⟩, ⟨areaIndex (5,7,8),true,(112627/1000000)⟩, ⟨areaIndex (4,8,9),true,(132319/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(313759/500000)⟩, ⟨areaIndex (2,4,8),true,(129167/1000000)⟩, ⟨areaIndex (1,8,9),false,(28779/40000)⟩,
   ⟨areaIndex (0,8,9),false,(159961/250000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩, ⟨areaIndex (0,4,7),false,(156181/250000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(103141/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 73, 96, 42, 103, 80, 0],⟨areaIndex (3,7,9),true,(1243/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 74, 97, 43, 100, 39, 3],⟨areaIndex (4,7,9),true,(192621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[10, 66, 98, 102, 105, 71, 1],⟨areaIndex (3,8,9),true,(31337/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[59, 1, 98, 104, 59],⟨areaIndex (0,4,7),false,(148629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[59, 66, 99, 39, 28, 75, 73],⟨areaIndex (3,4,7),true,(1349/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[11, 32, 100, 101, 117, 97, 96],⟨areaIndex (1,2,7),true,(60017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[21, 1, 93, 94, 95, 27],⟨areaIndex (1,5,7),true,(20073/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[60, 36, 0, 95, 98, 87, 81],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[13, 35, 91, 92, 117, 106, 31],⟨areaIndex (0,5,7),true,(59111/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 85, 90, 121, 120, 118],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[60, 75, 85, 14, 122, 36, 119],⟨areaIndex (0,1,8),true,(20481/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 12, 84, 87, 90, 15],⟨areaIndex (2,4,7),true,(24399/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(24399/200000)⟩, ⟨areaIndex (0,1,8),true,(20481/125000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(59111/500000)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (1,5,7),true,(20073/200000)⟩,
   ⟨areaIndex (1,2,7),true,(60017/500000)⟩, ⟨areaIndex (3,4,7),true,(1349/10000)⟩, ⟨areaIndex (0,4,7),false,(148629/250000)⟩,
   ⟨areaIndex (3,8,9),true,(31337/250000)⟩, ⟨areaIndex (4,7,9),true,(192621/1000000)⟩, ⟨areaIndex (3,7,9),true,(1243/10000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[61, 77, 80, 82, 116, 113, 3],⟨areaIndex (0,7,8),true,(15841/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[62, 78, 81, 83, 12, 11, 75],⟨areaIndex (7,8,9),true,(22781/200000)⟩⟩,
   .regular ⟨.polynomial 36,[78, 0],⟨areaIndex (0,4,9),true,(142751/200000)⟩⟩, .regular ⟨.polynomial 37,[4, 115, 101],⟨areaIndex (0,1,4),true,(43731/125000)⟩⟩,
   .regular ⟨.polynomial 38,[120, 111, 15],⟨areaIndex (0,3,9),true,(3103/10000)⟩⟩, .regular ⟨.polynomial 39,[117, 4, 81],⟨areaIndex (0,4,7),true,(39091/125000)⟩⟩,
   .regular ⟨.polynomial 1,[74, 0, 113],⟨areaIndex (4,7,9),false,(474409/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 114, 81],⟨areaIndex (0,5,9),true,(152111/500000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 107, 8],⟨areaIndex (1,2,4),true,(335029/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 105, 94],⟨areaIndex (1,2,8),true,(153017/500000)⟩⟩,
   .regular ⟨.polynomial 43,[110, 109, 17],⟨areaIndex (1,3,4),true,(3209/10000)⟩⟩, .regular ⟨.polynomial 44,[110, 106, 21],⟨areaIndex (1,4,9),true,(378621/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(378621/1000000)⟩, ⟨areaIndex (1,3,4),true,(3209/10000)⟩, ⟨areaIndex (1,2,8),true,(153017/500000)⟩,
   ⟨areaIndex (1,2,4),true,(335029/1000000)⟩, ⟨areaIndex (0,5,9),true,(152111/500000)⟩, ⟨areaIndex (4,7,9),false,(474409/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(39091/125000)⟩, ⟨areaIndex (0,3,9),true,(3103/10000)⟩, ⟨areaIndex (0,1,4),true,(43731/125000)⟩,
   ⟨areaIndex (0,4,9),true,(142751/200000)⟩, ⟨areaIndex (7,8,9),true,(22781/200000)⟩, ⟨areaIndex (0,7,8),true,(15841/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[100, 97, 25],⟨areaIndex (2,5,8),true,(298627/1000000)⟩⟩, .regular ⟨.polynomial 46,[101, 17, 87],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[91, 90, 27],⟨areaIndex (4,5,7),true,(298627/1000000)⟩⟩, .regular ⟨.polynomial 4,[139, 12, 11, 66, 85],⟨areaIndex (0,1,9),true,(112731/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[135, 123, 67, 10, 84],⟨areaIndex (0,2,7),true,(106849/1000000)⟩⟩, .regular ⟨.polynomial 9,[111, 3, 109, 108, 39],⟨areaIndex (2,4,9),true,(138211/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[137, 116, 130, 9, 46],⟨areaIndex (2,4,8),true,(132731/1000000)⟩⟩, .regular ⟨.polynomial 48,[131, 29, 16, 95, 27],⟨areaIndex (4,8,9),true,(17723/125000)⟩⟩,
   .regular ⟨.polynomial 49,[111, 101, 2, 103, 44],⟨areaIndex (2,3,4),true,(142999/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 95, 128, 6, 14],⟨areaIndex (0,5,7),true,(23969/200000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 4, 19, 125, 86],⟨areaIndex (0,2,9),true,(96013/1000000)⟩⟩, .regular ⟨.polynomial 51,[126, 104, 11, 115, 49],⟨areaIndex (1,3,9),true,(28667/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(28667/200000)⟩, ⟨areaIndex (0,2,9),true,(96013/1000000)⟩, ⟨areaIndex (0,5,7),true,(23969/200000)⟩,
   ⟨areaIndex (2,3,4),true,(142999/1000000)⟩, ⟨areaIndex (4,8,9),true,(17723/125000)⟩, ⟨areaIndex (2,4,8),true,(132731/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(138211/1000000)⟩, ⟨areaIndex (0,2,7),true,(106849/1000000)⟩, ⟨areaIndex (0,1,9),true,(112731/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(298627/1000000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (2,5,8),true,(298627/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[100, 1, 109, 21, 5, 131, 42],⟨areaIndex (2,4,7),true,(13699/100000)⟩⟩, .regular ⟨.polynomial 52,[116, 27, 139, 31, 48, 124, 95],⟨areaIndex (1,5,7),true,(115641/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[107, 32, 8, 126, 118, 125, 47],⟨areaIndex (1,7,9),true,(427/4000)⟩⟩, .regular ⟨.polynomial 54,[63, 31, 108, 10, 22, 2, 95],⟨areaIndex (2,3,7),true,(19537/200000)⟩⟩,
   .regular ⟨.polynomial 17,[142, 37, 20, 110, 25, 108, 52],⟨areaIndex (0,3,8),true,(73737/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 103, 110, 117, 121, 14, 55],⟨areaIndex (3,5,7),true,(40621/250000)⟩⟩,
   .regular ⟨.polynomial 56,[111, 17, 12, 110, 122, 107, 51],⟨areaIndex (5,8,9),true,(161029/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 143, 113],⟨areaIndex (0,3,4),true,(166737/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 139, 106],⟨areaIndex (0,5,9),true,(61169/200000)⟩⟩, .regular ⟨.polynomial 25,[39, 132, 8],⟨areaIndex (1,2,4),true,(43753/125000)⟩⟩,
   .regular ⟨.polynomial 27,[133, 7, 44],⟨areaIndex (1,4,9),true,(392371/1000000)⟩⟩, .regular ⟨.polynomial 28,[112, 15, 4],⟨areaIndex (4,5,9),true,(395813/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(395813/1000000)⟩, ⟨areaIndex (1,4,9),true,(392371/1000000)⟩, ⟨areaIndex (1,2,4),true,(43753/125000)⟩,
   ⟨areaIndex (0,5,9),true,(61169/200000)⟩, ⟨areaIndex (0,3,4),true,(166737/500000)⟩, ⟨areaIndex (5,8,9),true,(161029/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(40621/250000)⟩, ⟨areaIndex (0,3,8),true,(73737/500000)⟩, ⟨areaIndex (2,3,7),true,(19537/200000)⟩,
   ⟨areaIndex (1,7,9),true,(427/4000)⟩, ⟨areaIndex (1,5,7),true,(115641/1000000)⟩, ⟨areaIndex (2,4,7),true,(13699/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[25],⟨areaIndex (0,1,4),false,(6791/10000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(604187/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[24],⟨areaIndex (4,5,9),false,(703531/1000000)⟩⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 1] ⟨areaIndex (0,2,5),true,(125211/1000000)⟩,
   .regular ⟨.polynomial 35,[19],⟨areaIndex (2,4,5),false,(857001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 139, 153, 42, 165, 111],⟨areaIndex (0,2,8),false,(125477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 140, 154, 43, 26, 110],⟨areaIndex (0,8,9),false,(623637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 141, 155, 44, 115, 107],⟨areaIndex (1,8,9),false,(355599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 142, 156, 45, 163, 10],⟨areaIndex (2,4,8),true,(71487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 143, 157, 46, 40, 21, 126],⟨areaIndex (3,8,9),true,(129651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 144, 158, 47, 43, 11],⟨areaIndex (4,8,9),true,(151479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[118, 19, 163, 30, 157, 34, 127],⟨areaIndex (5,7,8),true,(57349/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(57349/500000)⟩, ⟨areaIndex (4,8,9),true,(151479/1000000)⟩, ⟨areaIndex (3,8,9),true,(129651/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(71487/500000)⟩, ⟨areaIndex (1,8,9),false,(355599/500000)⟩, ⟨areaIndex (0,8,9),false,(623637/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(125477/200000)⟩, ⟨areaIndex (2,4,5),false,(857001/1000000)⟩, ⟨areaIndex (0,2,5),true,(125211/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(703531/1000000)⟩, ⟨areaIndex (2,5,9),false,(604187/1000000)⟩, ⟨areaIndex (0,1,4),false,(6791/10000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[6, 133, 47, 31, 16, 27, 130],⟨areaIndex (3,4,7),true,(69373/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 134, 48, 32, 44, 141, 3],⟨areaIndex (3,7,9),true,(131453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 135, 49, 33, 47, 32, 3],⟨areaIndex (4,7,9),true,(112893/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[59, 127, 50, 163, 46, 132, 1],⟨areaIndex (3,8,9),true,(133007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[120, 1, 159, 46, 120],⟨areaIndex (0,4,7),false,(561351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 51, 160, 52, 177, 43, 156],⟨areaIndex (1,2,7),true,(3899/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[119, 24, 28, 154, 157, 146, 40],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[11, 53, 28, 151, 176, 165, 22],⟨areaIndex (0,5,7),true,(1888/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[15, 41, 144, 31, 180, 52, 177],⟨areaIndex (0,1,7),true,(15109/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 134, 44, 12, 181, 53, 178],⟨areaIndex (0,1,8),true,(73/400)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[119, 135, 138, 140, 174, 52, 2],⟨areaIndex (0,7,8),true,(13253/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[120, 136, 139, 141, 9, 8, 133],⟨areaIndex (7,8,9),true,(120343/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(120343/1000000)⟩, ⟨areaIndex (0,7,8),true,(13253/100000)⟩, ⟨areaIndex (0,1,8),true,(73/400)⟩,
   ⟨areaIndex (0,1,7),true,(15109/125000)⟩, ⟨areaIndex (0,5,7),true,(1888/15625)⟩, ⟨areaIndex (2,7,9),true,(11211/100000)⟩,
   ⟨areaIndex (1,2,7),true,(3899/31250)⟩, ⟨areaIndex (0,4,7),false,(561351/1000000)⟩, ⟨areaIndex (3,8,9),true,(133007/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(112893/500000)⟩, ⟨areaIndex (3,7,9),true,(131453/1000000)⟩, ⟨areaIndex (3,4,7),true,(69373/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[136, 0],⟨areaIndex (0,4,9),true,(720193/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 173, 159],⟨areaIndex (0,1,4),true,(737/2000)⟩⟩,
   .regular ⟨.polynomial 38,[178, 169, 12],⟨areaIndex (0,3,9),true,(317453/1000000)⟩⟩, .regular ⟨.polynomial 39,[175, 4, 139],⟨areaIndex (0,4,7),true,(31853/100000)⟩⟩,
   .regular ⟨.polynomial 1,[132, 0, 171],⟨areaIndex (4,7,9),false,(468607/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 172, 139],⟨areaIndex (0,5,9),true,(19177/62500)⟩⟩,
   .regular ⟨.polynomial 41,[12, 165, 41],⟨areaIndex (1,2,4),true,(177379/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 163, 152],⟨areaIndex (1,2,8),true,(19423/62500)⟩⟩,
   .regular ⟨.polynomial 43,[168, 167, 19],⟨areaIndex (1,3,4),true,(162373/500000)⟩⟩, .regular ⟨.polynomial 44,[168, 42, 18],⟨areaIndex (1,4,9),true,(6649/15625)⟩⟩,
   .regular ⟨.polynomial 45,[158, 155, 22],⟨areaIndex (2,5,8),true,(150349/500000)⟩⟩, .regular ⟨.polynomial 46,[159, 16, 145],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (2,5,8),true,(150349/500000)⟩, ⟨areaIndex (1,4,9),true,(6649/15625)⟩,
   ⟨areaIndex (1,3,4),true,(162373/500000)⟩, ⟨areaIndex (1,2,8),true,(19423/62500)⟩, ⟨areaIndex (1,2,4),true,(177379/500000)⟩,
   ⟨areaIndex (0,5,9),true,(19177/62500)⟩, ⟨areaIndex (4,7,9),false,(468607/1000000)⟩, ⟨areaIndex (0,4,7),true,(31853/100000)⟩,
   ⟨areaIndex (0,3,9),true,(317453/1000000)⟩, ⟨areaIndex (0,1,4),true,(737/2000)⟩, ⟨areaIndex (0,4,9),true,(720193/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[149, 148, 24],⟨areaIndex (4,5,7),true,(150349/500000)⟩⟩, .regular ⟨.polynomial 4,[197, 12, 11, 50, 143],⟨areaIndex (0,1,9),true,(29027/250000)⟩⟩,
   .regular ⟨.polynomial 5,[193, 181, 51, 10, 142],⟨areaIndex (0,2,7),true,(108079/1000000)⟩⟩, .regular ⟨.polynomial 8,[199, 57, 194, 178, 141],⟨areaIndex (0,2,9),true,(99751/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[55, 4, 168, 167, 98],⟨areaIndex (2,4,9),true,(74321/500000)⟩⟩, .regular ⟨.polynomial 10,[196, 175, 189, 10, 40],⟨areaIndex (2,4,8),true,(143623/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[190, 8, 17, 176, 41],⟨areaIndex (4,8,9),true,(78451/500000)⟩⟩, .regular ⟨.polynomial 49,[170, 160, 2, 162, 40],⟨areaIndex (2,3,4),true,(150687/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 154, 187, 7, 15],⟨areaIndex (0,5,7),true,(30723/250000)⟩⟩, .regular ⟨.polynomial 14,[157, 5, 166, 20, 3, 188, 38],⟨areaIndex (2,4,7),true,(35923/250000)⟩⟩,
   .regular ⟨.polynomial 52,[173, 25, 196, 28, 42, 181, 152],⟨areaIndex (1,5,7),true,(30381/250000)⟩⟩, .regular ⟨.polynomial 53,[164, 29, 6, 183, 175, 182, 104],⟨areaIndex (1,7,9),true,(111359/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(111359/1000000)⟩, ⟨areaIndex (1,5,7),true,(30381/250000)⟩, ⟨areaIndex (2,4,7),true,(35923/250000)⟩,
   ⟨areaIndex (0,5,7),true,(30723/250000)⟩, ⟨areaIndex (2,3,4),true,(150687/1000000)⟩, ⟨areaIndex (4,8,9),true,(78451/500000)⟩,
   ⟨areaIndex (2,4,8),true,(143623/1000000)⟩, ⟨areaIndex (2,4,9),true,(74321/500000)⟩, ⟨areaIndex (0,2,9),true,(99751/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(108079/1000000)⟩, ⟨areaIndex (0,1,9),true,(29027/250000)⟩, ⟨areaIndex (4,5,7),true,(150349/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 54,[52, 29, 165, 9, 21, 2, 152],⟨areaIndex (2,3,7),true,(4229/40000)⟩⟩, .regular ⟨.polynomial 17,[199, 33, 19, 167, 24, 165, 46],⟨areaIndex (0,3,8),true,(30669/200000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 160, 167, 174, 178, 13, 112],⟨areaIndex (3,5,7),true,(3309/20000)⟩⟩, .regular ⟨.polynomial 56,[168, 16, 10, 167, 179, 164, 108],⟨areaIndex (5,8,9),true,(41207/250000)⟩⟩,
   .regular ⟨.polynomial 57,[158, 56, 109],⟨areaIndex (0,2,3),false,(854103/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 201, 171],⟨areaIndex (0,3,4),true,(67869/200000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 197, 164],⟨areaIndex (0,5,9),true,(77223/250000)⟩⟩, .regular ⟨.polynomial 25,[37, 190, 9],⟨areaIndex (1,2,4),true,(18073/50000)⟩⟩,
   .regular ⟨.polynomial 27,[191, 8, 41],⟨areaIndex (1,4,9),true,(86029/200000)⟩⟩, .regular ⟨.polynomial 28,[170, 14, 5],⟨areaIndex (4,5,9),true,(41473/100000)⟩⟩,
   .regular ⟨.polynomial 30,[25],⟨areaIndex (0,1,4),false,(337627/500000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(58527/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(58527/100000)⟩, ⟨areaIndex (0,1,4),false,(337627/500000)⟩, ⟨areaIndex (4,5,9),true,(41473/100000)⟩,
   ⟨areaIndex (1,4,9),true,(86029/200000)⟩, ⟨areaIndex (1,2,4),true,(18073/50000)⟩, ⟨areaIndex (0,5,9),true,(77223/250000)⟩,
   ⟨areaIndex (0,3,4),true,(67869/200000)⟩, ⟨areaIndex (0,2,3),false,(854103/1000000)⟩, ⟨areaIndex (5,8,9),true,(41207/250000)⟩,
   ⟨areaIndex (3,5,7),true,(3309/20000)⟩, ⟨areaIndex (0,3,8),true,(30669/200000)⟩, ⟨areaIndex (2,3,7),true,(4229/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[24],⟨areaIndex (4,5,9),false,(70189/100000)⟩⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 1] ⟨areaIndex (0,2,5),true,(132171/1000000)⟩,
   .regular ⟨.polynomial 35,[18],⟨areaIndex (2,4,5),false,(849313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 197, 211, 41, 223, 169],⟨areaIndex (0,2,8),false,(625937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 198, 212, 42, 26, 168],⟨areaIndex (0,8,9),false,(621711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 199, 213, 43, 220, 9],⟨areaIndex (2,4,8),true,(36341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 200, 214, 44, 41, 9],⟨areaIndex (4,8,9),true,(158431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[14, 18, 219, 28, 213, 32, 183],⟨areaIndex (5,7,8),true,(23123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[4, 189, 45, 29, 14, 24, 186],⟨areaIndex (3,4,7),true,(28363/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 190, 46, 30, 42, 197, 53],⟨areaIndex (3,7,9),true,(16657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 191, 47, 31, 45, 29, 3],⟨areaIndex (4,7,9),true,(235251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[54, 183, 48, 219, 44, 188, 1],⟨areaIndex (3,8,9),true,(68427/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(68427/500000)⟩, ⟨areaIndex (4,7,9),true,(235251/1000000)⟩, ⟨areaIndex (3,7,9),true,(16657/125000)⟩,
   ⟨areaIndex (3,4,7),true,(28363/200000)⟩, ⟨areaIndex (5,7,8),true,(23123/200000)⟩, ⟨areaIndex (4,8,9),true,(158431/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(36341/250000)⟩, ⟨areaIndex (0,8,9),false,(621711/1000000)⟩, ⟨areaIndex (0,2,8),false,(625937/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(849313/1000000)⟩, ⟨areaIndex (0,2,5),true,(132171/1000000)⟩, ⟨areaIndex (4,5,9),false,(70189/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[55, 184, 49, 220, 17, 11, 182],⟨areaIndex (5,8,9),false,(201371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[177, 2, 216, 45, 177],⟨areaIndex (0,4,7),false,(275943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 50, 217, 51, 234, 42, 213],⟨areaIndex (1,2,7),true,(5023/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[176, 24, 28, 211, 214, 203, 39],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 39, 200, 30, 236, 50, 233],⟨areaIndex (0,1,7),true,(123167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 190, 42, 11, 237, 51, 234],⟨areaIndex (0,1,8),true,(9527/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[175, 191, 194, 196, 230, 50, 33],⟨areaIndex (0,7,8),true,(66893/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[176, 192, 195, 197, 9, 8, 189],⟨areaIndex (7,8,9),true,(122143/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[192, 0],⟨areaIndex (0,4,9),true,(721993/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 229, 215],⟨areaIndex (0,1,4),true,(18827/50000)⟩⟩,
   .regular ⟨.polynomial 38,[234, 225, 12],⟨areaIndex (0,3,9),true,(39907/125000)⟩⟩, .regular ⟨.polynomial 39,[231, 4, 195],⟨areaIndex (0,4,7),true,(159893/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(159893/500000)⟩, ⟨areaIndex (0,3,9),true,(39907/125000)⟩, ⟨areaIndex (0,1,4),true,(18827/50000)⟩,
   ⟨areaIndex (0,4,9),true,(721993/1000000)⟩, ⟨areaIndex (7,8,9),true,(122143/1000000)⟩, ⟨areaIndex (0,7,8),true,(66893/500000)⟩,
   ⟨areaIndex (0,1,8),true,(9527/50000)⟩, ⟨areaIndex (0,1,7),true,(123167/1000000)⟩, ⟨areaIndex (2,7,9),true,(14033/125000)⟩,
   ⟨areaIndex (1,2,7),true,(5023/40000)⟩, ⟨areaIndex (0,4,7),false,(275943/500000)⟩, ⟨areaIndex (5,8,9),false,(201371/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 1,[188, 0, 227],⟨areaIndex (4,7,9),false,(467351/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 220, 39],⟨areaIndex (1,2,4),true,(362267/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 218, 207],⟨areaIndex (1,2,8),true,(12463/40000)⟩⟩, .regular ⟨.polynomial 43,[223, 222, 18],⟨areaIndex (1,3,4),true,(65563/200000)⟩⟩,
   .regular ⟨.polynomial 45,[212, 209, 20],⟨areaIndex (2,5,8),true,(60323/200000)⟩⟩, .regular ⟨.polynomial 46,[213, 13, 199],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩,
   .regular ⟨.polynomial 47,[203, 202, 22],⟨areaIndex (4,5,7),true,(60323/200000)⟩⟩, .regular ⟨.polynomial 58,[204, 24, 39],⟨areaIndex (4,5,9),true,(416259/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[252, 11, 10, 52, 198],⟨areaIndex (0,1,9),true,(11877/100000)⟩⟩, .regular ⟨.polynomial 5,[248, 236, 53, 9, 197],⟨areaIndex (0,2,7),true,(54787/500000)⟩⟩,
   .regular ⟨.polynomial 8,[254, 53, 249, 233, 196],⟨areaIndex (0,2,9),true,(50501/500000)⟩⟩, .regular ⟨.polynomial 9,[51, 5, 223, 222, 153],⟨areaIndex (2,4,9),true,(151853/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(151853/1000000)⟩, ⟨areaIndex (0,2,9),true,(50501/500000)⟩, ⟨areaIndex (0,2,7),true,(54787/500000)⟩,
   ⟨areaIndex (0,1,9),true,(11877/100000)⟩, ⟨areaIndex (4,5,9),true,(416259/1000000)⟩, ⟨areaIndex (4,5,7),true,(60323/200000)⟩,
   ⟨areaIndex (2,5,9),true,(37283/125000)⟩, ⟨areaIndex (2,5,8),true,(60323/200000)⟩, ⟨areaIndex (1,3,4),true,(65563/200000)⟩,
   ⟨areaIndex (1,2,8),true,(12463/40000)⟩, ⟨areaIndex (1,2,4),true,(362267/1000000)⟩, ⟨areaIndex (4,7,9),false,(467351/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[251, 230, 244, 10, 37],⟨areaIndex (2,4,8),true,(5819/40000)⟩⟩, .regular ⟨.polynomial 48,[245, 26, 16, 209, 23],⟨areaIndex (4,8,9),true,(40327/250000)⟩⟩,
   .regular ⟨.polynomial 49,[225, 215, 2, 217, 37],⟨areaIndex (2,3,4),true,(30463/200000)⟩⟩, .regular ⟨.polynomial 12,[15, 209, 242, 8, 14],⟨areaIndex (0,5,7),true,(24731/200000)⟩⟩,
   .regular ⟨.polynomial 59,[228, 8, 10, 217, 162],⟨areaIndex (3,5,9),true,(108579/500000)⟩⟩, .regular ⟨.polynomial 14,[213, 6, 222, 20, 4, 244, 36],⟨areaIndex (2,4,7),true,(14487/100000)⟩⟩,
   .regular ⟨.polynomial 52,[229, 25, 252, 27, 40, 237, 208],⟨areaIndex (1,5,7),true,(2483/20000)⟩⟩, .regular ⟨.polynomial 60,[219, 27, 31, 227, 2, 224, 30],⟨areaIndex (2,3,7),true,(107671/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[254, 32, 49, 222, 23, 220, 43],⟨areaIndex (0,3,8),true,(38681/250000)⟩⟩, .regular ⟨.polynomial 55,[6, 215, 222, 229, 233, 14, 167],⟨areaIndex (3,5,7),true,(166223/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[223, 17, 10, 222, 234, 219, 163],⟨areaIndex (5,8,9),true,(166083/1000000)⟩⟩, .regular ⟨.polynomial 57,[213, 53, 164],⟨areaIndex (0,2,3),false,(106029/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(106029/125000)⟩, ⟨areaIndex (5,8,9),true,(166083/1000000)⟩, ⟨areaIndex (3,5,7),true,(166223/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(38681/250000)⟩, ⟨areaIndex (2,3,7),true,(107671/1000000)⟩, ⟨areaIndex (1,5,7),true,(2483/20000)⟩,
   ⟨areaIndex (2,4,7),true,(14487/100000)⟩, ⟨areaIndex (3,5,9),true,(108579/500000)⟩, ⟨areaIndex (0,5,7),true,(24731/200000)⟩,
   ⟨areaIndex (2,3,4),true,(30463/200000)⟩, ⟨areaIndex (4,8,9),true,(40327/250000)⟩, ⟨areaIndex (2,4,8),true,(5819/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 23,[3, 256, 226],⟨areaIndex (0,3,4),true,(85181/250000)⟩⟩, .regular ⟨.polynomial 24,[9, 252, 219],⟨areaIndex (0,5,9),true,(61931/200000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 245, 8],⟨areaIndex (1,2,4),true,(72689/200000)⟩⟩, .regular ⟨.polynomial 28,[224, 13, 4],⟨areaIndex (4,5,9),true,(420391/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[24],⟨areaIndex (0,1,4),false,(134437/200000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(579609/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[24],⟨areaIndex (4,5,9),false,(87717/125000)⟩⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [5, 1] ⟨areaIndex (0,2,5),true,(134211/1000000)⟩,
   .regular ⟨.polynomial 35,[17],⟨areaIndex (2,4,5),false,(169537/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 251, 265, 39, 277, 223],⟨areaIndex (0,2,8),false,(62477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 252, 266, 40, 25, 222],⟨areaIndex (0,8,9),false,(620163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 253, 267, 41, 274, 8],⟨areaIndex (2,4,8),true,(73151/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(73151/500000)⟩, ⟨areaIndex (0,8,9),false,(620163/1000000)⟩, ⟨areaIndex (0,2,8),false,(62477/100000)⟩,
   ⟨areaIndex (2,4,5),false,(169537/200000)⟩, ⟨areaIndex (0,2,5),true,(134211/1000000)⟩, ⟨areaIndex (4,5,9),false,(87717/125000)⟩,
   ⟨areaIndex (2,5,9),false,(579609/1000000)⟩, ⟨areaIndex (0,1,4),false,(134437/200000)⟩, ⟨areaIndex (4,5,9),true,(420391/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(72689/200000)⟩, ⟨areaIndex (0,5,9),true,(61931/200000)⟩, ⟨areaIndex (0,3,4),true,(85181/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 16, 272, 26, 266, 31, 236],⟨areaIndex (5,7,8),true,(3621/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 242, 42, 27, 12, 22, 239],⟨areaIndex (3,4,7),true,(8911/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 243, 43, 28, 39, 250, 50],⟨areaIndex (3,7,9),true,(13437/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 244, 44, 29, 42, 27, 25],⟨areaIndex (4,7,9),true,(238379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[50, 236, 45, 272, 41, 241, 1],⟨areaIndex (3,8,9),true,(69049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[51, 237, 46, 273, 44, 1],⟨areaIndex (4,8,9),true,(32367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[52, 238, 47, 274, 16, 11, 236],⟨areaIndex (5,8,9),false,(397381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[231, 3, 270, 43, 231],⟨areaIndex (0,4,7),false,(274379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 48, 271, 49, 288, 41, 267],⟨areaIndex (1,2,7),true,(125777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[230, 23, 26, 265, 268, 257, 39],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 39, 254, 28, 290, 48, 287],⟨areaIndex (0,1,7),true,(124107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 244, 42, 11, 291, 49, 288],⟨areaIndex (0,1,8),true,(96943/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(96943/500000)⟩, ⟨areaIndex (0,1,7),true,(124107/1000000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(125777/1000000)⟩, ⟨areaIndex (0,4,7),false,(274379/500000)⟩, ⟨areaIndex (5,8,9),false,(397381/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(32367/200000)⟩, ⟨areaIndex (3,8,9),true,(69049/500000)⟩, ⟨areaIndex (4,7,9),true,(238379/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(13437/100000)⟩, ⟨areaIndex (3,4,7),true,(8911/62500)⟩, ⟨areaIndex (5,7,8),true,(3621/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[229, 245, 248, 250, 284, 48, 32],⟨areaIndex (0,7,8),true,(33527/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[230, 246, 249, 251, 10, 9, 243],⟨areaIndex (7,8,9),true,(6141/50000)⟩⟩,
   .regular ⟨.polynomial 36,[246, 0],⟨areaIndex (0,4,9),true,(72267/100000)⟩⟩, .regular ⟨.polynomial 37,[3, 283, 269],⟨areaIndex (0,1,4),true,(189943/500000)⟩⟩,
   .regular ⟨.polynomial 38,[288, 279, 13],⟨areaIndex (0,3,9),true,(32037/100000)⟩⟩, .regular ⟨.polynomial 39,[285, 4, 249],⟨areaIndex (0,4,7),true,(80027/250000)⟩⟩,
   .regular ⟨.polynomial 1,[242, 0, 281],⟨areaIndex (4,7,9),false,(467029/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 274, 37],⟨areaIndex (1,2,4),true,(363647/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 272, 261],⟨areaIndex (1,2,8),true,(311777/1000000)⟩⟩, .regular ⟨.polynomial 43,[277, 276, 19],⟨areaIndex (1,3,4),true,(5134/15625)⟩⟩,
   .regular ⟨.polynomial 45,[266, 263, 21],⟨areaIndex (2,5,8),true,(18867/62500)⟩⟩, .regular ⟨.polynomial 46,[267, 13, 253],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(298279/1000000)⟩, ⟨areaIndex (2,5,8),true,(18867/62500)⟩, ⟨areaIndex (1,3,4),true,(5134/15625)⟩,
   ⟨areaIndex (1,2,8),true,(311777/1000000)⟩, ⟨areaIndex (1,2,4),true,(363647/1000000)⟩, ⟨areaIndex (4,7,9),false,(467029/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(80027/250000)⟩, ⟨areaIndex (0,3,9),true,(32037/100000)⟩, ⟨areaIndex (0,1,4),true,(189943/500000)⟩,
   ⟨areaIndex (0,4,9),true,(72267/100000)⟩, ⟨areaIndex (7,8,9),true,(6141/50000)⟩, ⟨areaIndex (0,7,8),true,(33527/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[257, 256, 23],⟨areaIndex (4,5,7),true,(18867/62500)⟩⟩, .regular ⟨.polynomial 58,[258, 19, 38],⟨areaIndex (4,5,9),true,(210459/500000)⟩⟩,
   .regular ⟨.polynomial 4,[306, 11, 10, 51, 252],⟨areaIndex (0,1,9),true,(119759/1000000)⟩⟩, .regular ⟨.polynomial 5,[302, 290, 52, 9, 251],⟨areaIndex (0,2,7),true,(55033/500000)⟩⟩,
   .regular ⟨.polynomial 8,[308, 52, 303, 287, 250],⟨areaIndex (0,2,9),true,(50693/500000)⟩⟩, .regular ⟨.polynomial 9,[50, 5, 277, 276, 207],⟨areaIndex (2,4,9),true,(15253/100000)⟩⟩,
   .regular ⟨.polynomial 10,[305, 284, 298, 10, 37],⟨areaIndex (2,4,8),true,(14633/100000)⟩⟩, .regular ⟨.polynomial 48,[299, 27, 16, 263, 23],⟨areaIndex (4,8,9),true,(20359/125000)⟩⟩,
   .regular ⟨.polynomial 49,[279, 269, 2, 271, 37],⟨areaIndex (2,3,4),true,(76309/500000)⟩⟩, .regular ⟨.polynomial 12,[15, 263, 296, 8, 14],⟨areaIndex (0,5,7),true,(24771/200000)⟩⟩,
   .regular ⟨.polynomial 59,[282, 8, 10, 271, 216],⟨areaIndex (3,5,9),true,(218579/1000000)⟩⟩, .regular ⟨.polynomial 14,[267, 6, 276, 20, 4, 298, 36],⟨areaIndex (2,4,7),true,(145519/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(145519/1000000)⟩, ⟨areaIndex (3,5,9),true,(218579/1000000)⟩, ⟨areaIndex (0,5,7),true,(24771/200000)⟩,
   ⟨areaIndex (2,3,4),true,(76309/500000)⟩, ⟨areaIndex (4,8,9),true,(20359/125000)⟩, ⟨areaIndex (2,4,8),true,(14633/100000)⟩,
   ⟨areaIndex (2,4,9),true,(15253/100000)⟩, ⟨areaIndex (0,2,9),true,(50693/500000)⟩, ⟨areaIndex (0,2,7),true,(55033/500000)⟩,
   ⟨areaIndex (0,1,9),true,(119759/1000000)⟩, ⟨areaIndex (4,5,9),true,(210459/500000)⟩, ⟨areaIndex (4,5,7),true,(18867/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 52,[283, 25, 306, 27, 40, 291, 262],⟨areaIndex (1,5,7),true,(125127/1000000)⟩⟩, .regular ⟨.polynomial 60,[273, 27, 32, 281, 2, 278, 30],⟨areaIndex (2,3,7),true,(439/4000)⟩⟩,
   .regular ⟨.polynomial 17,[308, 33, 48, 276, 23, 274, 43],⟨areaIndex (0,3,8),true,(77557/500000)⟩⟩, .regular ⟨.polynomial 55,[6, 269, 276, 283, 287, 14, 221],⟨areaIndex (3,5,7),true,(83197/500000)⟩⟩,
   .regular ⟨.polynomial 56,[277, 17, 10, 276, 288, 273, 217],⟨areaIndex (5,8,9),true,(166367/1000000)⟩⟩, .regular ⟨.polynomial 57,[267, 52, 218],⟨areaIndex (0,2,3),false,(846853/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 310, 280],⟨areaIndex (0,3,4),true,(170557/500000)⟩⟩, .regular ⟨.polynomial 24,[9, 306, 273],⟨areaIndex (0,5,9),true,(61971/200000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 299, 8],⟨areaIndex (1,2,4),true,(45537/125000)⟩⟩, .regular ⟨.polynomial 30,[23],⟨areaIndex (0,1,4),false,(10491/15625)⟩⟩,
   .regular ⟨.polynomial 32,[22],⟨areaIndex (4,5,9),false,(701721/1000000)⟩⟩, .regular ⟨.polynomial 35,[14],⟨areaIndex (2,4,5),false,(423691/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(423691/500000)⟩, ⟨areaIndex (4,5,9),false,(701721/1000000)⟩, ⟨areaIndex (0,1,4),false,(10491/15625)⟩,
   ⟨areaIndex (1,2,4),true,(45537/125000)⟩, ⟨areaIndex (0,5,9),true,(61971/200000)⟩, ⟨areaIndex (0,3,4),true,(170557/500000)⟩,
   ⟨areaIndex (0,2,3),false,(846853/1000000)⟩, ⟨areaIndex (5,8,9),true,(166367/1000000)⟩, ⟨areaIndex (3,5,7),true,(83197/500000)⟩,
   ⟨areaIndex (0,3,8),true,(77557/500000)⟩, ⟨areaIndex (2,3,7),true,(439/4000)⟩, ⟨areaIndex (1,5,7),true,(125127/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[2, 302, 316, 36, 328, 274],⟨areaIndex (0,2,8),false,(624479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[3, 303, 317, 37, 22, 273],⟨areaIndex (0,8,9),false,(619731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 304, 318, 38, 325, 5],⟨areaIndex (2,4,8),true,(73293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[9, 13, 323, 23, 317, 28, 287],⟨areaIndex (5,7,8),true,(115937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 293, 39, 24, 9, 19, 290],⟨areaIndex (3,4,7),true,(142753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 294, 40, 25, 36, 301, 48],⟨areaIndex (3,7,9),true,(134809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 295, 41, 26, 39, 24, 22],⟨areaIndex (4,7,9),true,(11963/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[47, 287, 42, 323, 38, 292, 1],⟨areaIndex (3,8,9),true,(69309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[48, 288, 43, 324, 41, 1],⟨areaIndex (4,8,9),true,(163021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[49, 289, 44, 325, 13, 10, 287],⟨areaIndex (5,8,9),false,(197801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[282, 3, 321, 40, 282],⟨areaIndex (0,4,7),false,(547877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 45, 322, 46, 339, 38, 318],⟨areaIndex (1,2,7),true,(12583/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12583/100000)⟩, ⟨areaIndex (0,4,7),false,(547877/1000000)⟩, ⟨areaIndex (5,8,9),false,(197801/500000)⟩,
   ⟨areaIndex (4,8,9),true,(163021/1000000)⟩, ⟨areaIndex (3,8,9),true,(69309/500000)⟩, ⟨areaIndex (4,7,9),true,(11963/50000)⟩,
   ⟨areaIndex (3,7,9),true,(134809/1000000)⟩, ⟨areaIndex (3,4,7),true,(142753/1000000)⟩, ⟨areaIndex (5,7,8),true,(115937/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(73293/500000)⟩, ⟨areaIndex (0,8,9),false,(619731/1000000)⟩, ⟨areaIndex (0,2,8),false,(624479/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[281, 20, 23, 316, 319, 308, 36],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[13, 294, 38, 10, 341, 45, 338],⟨areaIndex (0,1,8),true,(122/625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[279, 295, 298, 300, 334, 44, 28],⟨areaIndex (0,7,8),true,(8387/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[280, 296, 299, 301, 9, 8, 293],⟨areaIndex (7,8,9),true,(123031/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[296, 0],⟨areaIndex (0,4,9),true,(722881/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 333, 319],⟨areaIndex (0,1,4),true,(953/2500)⟩⟩,
   .regular ⟨.polynomial 38,[338, 329, 12],⟨areaIndex (0,3,9),true,(320809/1000000)⟩⟩, .regular ⟨.polynomial 39,[335, 4, 299],⟨areaIndex (0,4,7),true,(5003/15625)⟩⟩,
   .regular ⟨.polynomial 1,[292, 0, 331],⟨areaIndex (4,7,9),false,(93389/200000)⟩⟩, .regular ⟨.polynomial 41,[9, 324, 33],⟨areaIndex (1,2,4),true,(364349/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 322, 311],⟨areaIndex (1,2,8),true,(31183/100000)⟩⟩, .regular ⟨.polynomial 43,[327, 326, 18],⟨areaIndex (1,3,4),true,(328753/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(328753/1000000)⟩, ⟨areaIndex (1,2,8),true,(31183/100000)⟩, ⟨areaIndex (1,2,4),true,(364349/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(93389/200000)⟩, ⟨areaIndex (0,4,7),true,(5003/15625)⟩, ⟨areaIndex (0,3,9),true,(320809/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(953/2500)⟩, ⟨areaIndex (0,4,9),true,(722881/1000000)⟩, ⟨areaIndex (7,8,9),true,(123031/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(8387/62500)⟩, ⟨areaIndex (0,1,8),true,(122/625)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 45,[316, 313, 20],⟨areaIndex (2,5,8),true,(301937/1000000)⟩⟩, .regular ⟨.polynomial 46,[317, 12, 303],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩,
   .regular ⟨.polynomial 47,[307, 306, 22],⟨areaIndex (4,5,7),true,(301937/1000000)⟩⟩, .regular ⟨.polynomial 58,[308, 18, 34],⟨areaIndex (4,5,9),true,(105597/250000)⟩⟩,
   .regular ⟨.polynomial 4,[356, 11, 10, 47, 302],⟨areaIndex (0,1,9),true,(60049/500000)⟩⟩, .regular ⟨.polynomial 5,[352, 340, 48, 9, 301],⟨areaIndex (0,2,7),true,(22043/200000)⟩⟩,
   .regular ⟨.polynomial 8,[358, 48, 353, 337, 300],⟨areaIndex (0,2,9),true,(25367/250000)⟩⟩, .regular ⟨.polynomial 9,[46, 5, 327, 326, 257],⟨areaIndex (2,4,9),true,(30531/200000)⟩⟩,
   .regular ⟨.polynomial 10,[355, 334, 348, 10, 34],⟨areaIndex (2,4,8),true,(146593/1000000)⟩⟩, .regular ⟨.polynomial 48,[349, 26, 16, 313, 22],⟨areaIndex (4,8,9),true,(163319/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[329, 319, 2, 321, 35],⟨areaIndex (2,3,4),true,(152671/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 313, 346, 8, 14],⟨areaIndex (0,5,7),true,(123907/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(123907/1000000)⟩, ⟨areaIndex (2,3,4),true,(152671/1000000)⟩, ⟨areaIndex (4,8,9),true,(163319/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(146593/1000000)⟩, ⟨areaIndex (2,4,9),true,(30531/200000)⟩, ⟨areaIndex (0,2,9),true,(25367/250000)⟩,
   ⟨areaIndex (0,2,7),true,(22043/200000)⟩, ⟨areaIndex (0,1,9),true,(60049/500000)⟩, ⟨areaIndex (4,5,9),true,(105597/250000)⟩,
   ⟨areaIndex (4,5,7),true,(301937/1000000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩, ⟨areaIndex (2,5,8),true,(301937/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 59,[332, 8, 10, 321, 266],⟨areaIndex (3,5,9),true,(109513/500000)⟩⟩, .regular ⟨.polynomial 14,[317, 6, 326, 20, 4, 348, 35],⟨areaIndex (2,4,7),true,(18213/125000)⟩⟩,
   .regular ⟨.polynomial 60,[322, 25, 30, 330, 1, 327, 28],⟨areaIndex (2,3,7),true,(110471/1000000)⟩⟩, .regular ⟨.polynomial 17,[357, 31, 43, 325, 22, 323, 40],⟨areaIndex (0,3,8),true,(155241/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[325, 15, 8, 324, 336, 321, 265],⟨areaIndex (5,8,9),true,(6657/40000)⟩⟩, .regular ⟨.polynomial 57,[315, 46, 266],⟨areaIndex (0,2,3),false,(846463/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 358, 328],⟨areaIndex (0,3,4),true,(341241/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 354, 321],⟨areaIndex (0,5,9),true,(309907/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[32, 347, 6],⟨areaIndex (1,2,4),true,(182267/500000)⟩⟩, .regular ⟨.polynomial 30,[21],⟨areaIndex (0,1,4),false,(671247/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (4,5,9),false,(17543/25000)⟩⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (2,4,5),false,(847329/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(847329/1000000)⟩, ⟨areaIndex (4,5,9),false,(17543/25000)⟩, ⟨areaIndex (0,1,4),false,(671247/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(182267/500000)⟩, ⟨areaIndex (0,5,9),true,(309907/1000000)⟩, ⟨areaIndex (0,3,4),true,(341241/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(846463/1000000)⟩, ⟨areaIndex (5,8,9),true,(6657/40000)⟩, ⟨areaIndex (0,3,8),true,(155241/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(110471/1000000)⟩, ⟨areaIndex (2,4,7),true,(18213/125000)⟩, ⟨areaIndex (3,5,9),true,(109513/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[2, 350, 364, 34, 376, 322],⟨areaIndex (0,2,8),false,(624411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[3, 351, 365, 35, 20, 321],⟨areaIndex (0,8,9),false,(19363/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 352, 366, 36, 373, 5],⟨areaIndex (2,4,8),true,(146657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[9, 12, 371, 21, 365, 26, 335],⟨areaIndex (5,7,8),true,(23191/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 341, 37, 22, 9, 17, 338],⟨areaIndex (3,4,7),true,(35699/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 342, 38, 23, 34, 349, 45],⟨areaIndex (3,7,9),true,(67491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 343, 39, 24, 37, 22, 20],⟨areaIndex (4,7,9),true,(119733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[44, 335, 40, 371, 36, 340, 1],⟨areaIndex (3,8,9),true,(27759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[45, 336, 41, 372, 39, 1],⟨areaIndex (4,8,9),true,(81677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[46, 337, 42, 373, 13, 10, 335],⟨areaIndex (5,8,9),false,(3951/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[330, 3, 369, 38, 330],⟨areaIndex (0,4,7),false,(547671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 43, 370, 44, 387, 36, 366],⟨areaIndex (1,2,7),true,(31461/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(31461/250000)⟩, ⟨areaIndex (0,4,7),false,(547671/1000000)⟩, ⟨areaIndex (5,8,9),false,(3951/10000)⟩,
   ⟨areaIndex (4,8,9),true,(81677/500000)⟩, ⟨areaIndex (3,8,9),true,(27759/200000)⟩, ⟨areaIndex (4,7,9),true,(119733/500000)⟩,
   ⟨areaIndex (3,7,9),true,(67491/500000)⟩, ⟨areaIndex (3,4,7),true,(35699/250000)⟩, ⟨areaIndex (5,7,8),true,(23191/200000)⟩,
   ⟨areaIndex (2,4,8),true,(146657/1000000)⟩, ⟨areaIndex (0,8,9),false,(19363/31250)⟩, ⟨areaIndex (0,2,8),false,(624411/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 341, 35, 9, 388, 42, 385],⟨areaIndex (0,1,8),true,(195697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[326, 342, 345, 347, 381, 41, 25],⟨areaIndex (0,7,8),true,(134213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[327, 343, 346, 348, 8, 7, 340],⟨areaIndex (7,8,9),true,(123091/1000000)⟩⟩, .regular ⟨.polynomial 36,[343, 0],⟨areaIndex (0,4,9),true,(722941/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 380, 366],⟨areaIndex (0,1,4),true,(381697/1000000)⟩⟩, .regular ⟨.polynomial 38,[385, 376, 11],⟨areaIndex (0,3,9),true,(160491/500000)⟩⟩,
   .regular ⟨.polynomial 39,[382, 4, 346],⟨areaIndex (0,4,7),true,(320213/1000000)⟩⟩, .regular ⟨.polynomial 1,[339, 0, 378],⟨areaIndex (4,7,9),false,(116731/250000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 371, 30],⟨areaIndex (1,2,4),true,(91137/250000)⟩⟩, .regular ⟨.polynomial 42,[9, 369, 358],⟨areaIndex (1,2,8),true,(77961/250000)⟩⟩,
   .regular ⟨.polynomial 43,[374, 373, 17],⟨areaIndex (1,3,4),true,(82199/250000)⟩⟩, .regular ⟨.polynomial 45,[363, 360, 19],⟨areaIndex (2,5,8),true,(60391/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(60391/200000)⟩, ⟨areaIndex (1,3,4),true,(82199/250000)⟩, ⟨areaIndex (1,2,8),true,(77961/250000)⟩,
   ⟨areaIndex (1,2,4),true,(91137/250000)⟩, ⟨areaIndex (4,7,9),false,(116731/250000)⟩, ⟨areaIndex (0,4,7),true,(320213/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(160491/500000)⟩, ⟨areaIndex (0,1,4),true,(381697/1000000)⟩, ⟨areaIndex (0,4,9),true,(722941/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(123091/1000000)⟩, ⟨areaIndex (0,7,8),true,(134213/1000000)⟩, ⟨areaIndex (0,1,8),true,(195697/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[353, 352, 20],⟨areaIndex (4,5,7),true,(60391/200000)⟩⟩, .regular ⟨.polynomial 58,[354, 16, 32],⟨areaIndex (4,5,9),true,(422779/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[402, 10, 9, 43, 348],⟨areaIndex (0,1,9),true,(120197/1000000)⟩⟩, .regular ⟨.polynomial 5,[398, 386, 44, 8, 347],⟨areaIndex (0,2,7),true,(13781/125000)⟩⟩,
   .regular ⟨.polynomial 8,[404, 44, 399, 383, 346],⟨areaIndex (0,2,9),true,(101483/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 51, 373, 372, 303],⟨areaIndex (2,4,9),true,(152677/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[401, 380, 394, 9, 32],⟨areaIndex (2,4,8),true,(146659/1000000)⟩⟩, .regular ⟨.polynomial 48,[395, 24, 15, 359, 20],⟨areaIndex (4,8,9),true,(81713/500000)⟩⟩,
   .regular ⟨.polynomial 49,[375, 365, 2, 367, 33],⟨areaIndex (2,3,4),true,(3817/25000)⟩⟩, .regular ⟨.polynomial 12,[14, 359, 392, 8, 13],⟨areaIndex (0,5,7),true,(1549/12500)⟩⟩,
   .regular ⟨.polynomial 59,[378, 8, 56, 367, 312],⟨areaIndex (3,5,9),true,(43829/200000)⟩⟩, .regular ⟨.polynomial 14,[363, 6, 372, 19, 4, 394, 33],⟨areaIndex (2,4,7),true,(18219/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(18219/125000)⟩, ⟨areaIndex (3,5,9),true,(43829/200000)⟩, ⟨areaIndex (0,5,7),true,(1549/12500)⟩,
   ⟨areaIndex (2,3,4),true,(3817/25000)⟩, ⟨areaIndex (4,8,9),true,(81713/500000)⟩, ⟨areaIndex (2,4,8),true,(146659/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(152677/1000000)⟩, ⟨areaIndex (0,2,9),true,(101483/1000000)⟩, ⟨areaIndex (0,2,7),true,(13781/125000)⟩,
   ⟨areaIndex (0,1,9),true,(120197/1000000)⟩, ⟨areaIndex (4,5,9),true,(422779/1000000)⟩, ⟨areaIndex (4,5,7),true,(60391/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 60,[368, 71, 28, 376, 1, 373, 26],⟨areaIndex (2,3,7),true,(55341/500000)⟩⟩, .regular ⟨.polynomial 17,[403, 29, 41, 371, 21, 369, 38],⟨areaIndex (0,3,8),true,(155279/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[371, 14, 8, 370, 382, 367, 311],⟨areaIndex (5,8,9),true,(166437/1000000)⟩⟩, .regular ⟨.polynomial 57,[361, 44, 312],⟨areaIndex (0,2,3),false,(13224/15625)⟩⟩,
   .regular ⟨.polynomial 23,[2, 404, 374],⟨areaIndex (0,3,4),true,(341279/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 400, 367],⟨areaIndex (0,5,9),true,(1937/6250)⟩⟩,
   .regular ⟨.polynomial 25,[30, 393, 6],⟨areaIndex (1,2,4),true,(91149/250000)⟩⟩, .regular ⟨.polynomial 30,[20],⟨areaIndex (0,1,4),false,(167801/250000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (2,4,5),false,(21183/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[1, 395, 409, 32, 421, 367],⟨areaIndex (0,2,8),false,(312197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[2, 396, 410, 33, 19, 366],⟨areaIndex (0,8,9),false,(123917/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 397, 411, 34, 418, 4],⟨areaIndex (2,4,8),true,(5867/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(5867/40000)⟩, ⟨areaIndex (0,8,9),false,(123917/200000)⟩, ⟨areaIndex (0,2,8),false,(312197/500000)⟩,
   ⟨areaIndex (2,4,5),false,(21183/25000)⟩, ⟨areaIndex (0,1,4),false,(167801/250000)⟩, ⟨areaIndex (1,2,4),true,(91149/250000)⟩,
   ⟨areaIndex (0,5,9),true,(1937/6250)⟩, ⟨areaIndex (0,3,4),true,(341279/1000000)⟩, ⟨areaIndex (0,2,3),false,(13224/15625)⟩,
   ⟨areaIndex (5,8,9),true,(166437/1000000)⟩, ⟨areaIndex (0,3,8),true,(155279/1000000)⟩, ⟨areaIndex (2,3,7),true,(55341/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[8, 11, 416, 20, 410, 24, 380],⟨areaIndex (5,7,8),true,(115961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 386, 35, 21, 8, 16, 383],⟨areaIndex (3,4,7),true,(142807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 387, 36, 22, 32, 394, 42],⟨areaIndex (3,7,9),true,(67521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 388, 37, 23, 35, 21, 19],⟨areaIndex (4,7,9),true,(29939/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[41, 380, 38, 416, 34, 385, 1],⟨areaIndex (3,8,9),true,(34713/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[42, 381, 39, 417, 37, 1],⟨areaIndex (4,8,9),true,(81717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[43, 382, 40, 418, 12, 55, 380],⟨areaIndex (5,8,9),false,(394983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[375, 3, 414, 36, 375],⟨areaIndex (0,4,7),false,(4381/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 41, 415, 42, 432, 34, 411],⟨areaIndex (1,2,7),true,(15731/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 386, 33, 9, 433, 40, 430],⟨areaIndex (0,1,8),true,(195881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[371, 387, 390, 392, 426, 39, 24],⟨areaIndex (0,7,8),true,(134219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[372, 388, 391, 393, 8, 7, 385],⟨areaIndex (7,8,9),true,(30777/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(30777/250000)⟩, ⟨areaIndex (0,7,8),true,(134219/1000000)⟩, ⟨areaIndex (0,1,8),true,(195881/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(15731/125000)⟩, ⟨areaIndex (0,4,7),false,(4381/8000)⟩, ⟨areaIndex (5,8,9),false,(394983/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(81717/500000)⟩, ⟨areaIndex (3,8,9),true,(34713/250000)⟩, ⟨areaIndex (4,7,9),true,(29939/125000)⟩,
   ⟨areaIndex (3,7,9),true,(67521/500000)⟩, ⟨areaIndex (3,4,7),true,(142807/1000000)⟩, ⟨areaIndex (5,7,8),true,(115961/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[388, 0],⟨areaIndex (0,4,9),true,(361479/500000)⟩⟩, .regular ⟨.polynomial 37,[3, 425, 411],⟨areaIndex (0,1,4),true,(381881/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[430, 421, 11],⟨areaIndex (0,3,9),true,(160521/500000)⟩⟩, .regular ⟨.polynomial 39,[427, 4, 391],⟨areaIndex (0,4,7),true,(320219/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[384, 0, 423],⟨areaIndex (4,7,9),false,(233459/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 416, 29],⟨areaIndex (1,2,4),true,(1823/5000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 414, 403],⟨areaIndex (1,2,8),true,(38981/125000)⟩⟩, .regular ⟨.polynomial 43,[419, 418, 17],⟨areaIndex (1,3,4),true,(328807/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[408, 405, 19],⟨areaIndex (2,5,8),true,(301961/1000000)⟩⟩, .regular ⟨.polynomial 47,[398, 397, 20],⟨areaIndex (4,5,7),true,(301961/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[399, 16, 31],⟨areaIndex (4,5,9),true,(422871/1000000)⟩⟩, .regular ⟨.polynomial 4,[447, 10, 9, 42, 393],⟨areaIndex (0,1,9),true,(120227/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(120227/1000000)⟩, ⟨areaIndex (4,5,9),true,(422871/1000000)⟩, ⟨areaIndex (4,5,7),true,(301961/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(301961/1000000)⟩, ⟨areaIndex (1,3,4),true,(328807/1000000)⟩, ⟨areaIndex (1,2,8),true,(38981/125000)⟩,
   ⟨areaIndex (1,2,4),true,(1823/5000)⟩, ⟨areaIndex (4,7,9),false,(233459/500000)⟩, ⟨areaIndex (0,4,7),true,(320219/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(160521/500000)⟩, ⟨areaIndex (0,1,4),true,(381881/1000000)⟩, ⟨areaIndex (0,4,9),true,(361479/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 5,[443, 431, 43, 8, 392],⟨areaIndex (0,2,7),true,(55127/500000)⟩⟩, .regular ⟨.polynomial 8,[449, 43, 444, 428, 391],⟨areaIndex (0,2,9),true,(20297/200000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 96, 418, 417, 348],⟨areaIndex (2,4,9),true,(152681/1000000)⟩⟩, .regular ⟨.polynomial 10,[446, 425, 439, 9, 31],⟨areaIndex (2,4,8),true,(36669/250000)⟩⟩,
   .regular ⟨.polynomial 48,[440, 24, 15, 404, 20],⟨areaIndex (4,8,9),true,(3269/20000)⟩⟩, .regular ⟨.polynomial 49,[420, 410, 2, 412, 78],⟨areaIndex (2,3,4),true,(152681/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 404, 437, 8, 13],⟨areaIndex (0,5,7),true,(30981/250000)⟩⟩, .regular ⟨.polynomial 59,[423, 8, 101, 412, 357],⟨areaIndex (3,5,9),true,(219173/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[408, 6, 417, 19, 4, 439, 33],⟨areaIndex (2,4,7),true,(29153/200000)⟩⟩, .regular ⟨.polynomial 60,[413, 116, 28, 421, 1, 418, 26],⟨areaIndex (2,3,7),true,(55367/500000)⟩⟩,
   .regular ⟨.polynomial 17,[448, 29, 40, 416, 21, 414, 83],⟨areaIndex (0,3,8),true,(155291/1000000)⟩⟩, .regular ⟨.polynomial 56,[416, 14, 8, 415, 427, 412, 356],⟨areaIndex (5,8,9),true,(4161/25000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(4161/25000)⟩, ⟨areaIndex (0,3,8),true,(155291/1000000)⟩, ⟨areaIndex (2,3,7),true,(55367/500000)⟩,
   ⟨areaIndex (2,4,7),true,(29153/200000)⟩, ⟨areaIndex (3,5,9),true,(219173/1000000)⟩, ⟨areaIndex (0,5,7),true,(30981/250000)⟩,
   ⟨areaIndex (2,3,4),true,(152681/1000000)⟩, ⟨areaIndex (4,8,9),true,(3269/20000)⟩, ⟨areaIndex (2,4,8),true,(36669/250000)⟩,
   ⟨areaIndex (2,4,9),true,(152681/1000000)⟩, ⟨areaIndex (0,2,9),true,(20297/200000)⟩, ⟨areaIndex (0,2,7),true,(55127/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 57,[406, 43, 357],⟨areaIndex (0,2,3),false,(423149/500000)⟩⟩, .regular ⟨.polynomial 23,[2, 449, 419],⟨areaIndex (0,3,4),true,(341291/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 445, 412],⟨areaIndex (0,5,9),true,(77481/250000)⟩⟩, .regular ⟨.polynomial 25,[30, 438, 6],⟨areaIndex (1,2,4),true,(364613/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[20],⟨areaIndex (0,1,4),false,(671193/1000000)⟩⟩, .regular ⟨.polynomial 31,[14],⟨areaIndex (2,4,5),false,(847319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[1, 440, 454, 32, 466, 412],⟨areaIndex (0,2,8),false,(62439/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[2, 441, 455, 33, 19, 411],⟨areaIndex (0,8,9),false,(619577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[3, 442, 456, 34, 463, 4],⟨areaIndex (2,4,8),true,(3667/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[8, 11, 461, 20, 455, 24, 425],⟨areaIndex (5,7,8),true,(57981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 431, 35, 21, 8, 16, 428],⟨areaIndex (3,4,7),true,(14281/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 432, 36, 22, 32, 439, 42],⟨areaIndex (3,7,9),true,(67531/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(67531/500000)⟩, ⟨areaIndex (3,4,7),true,(14281/100000)⟩, ⟨areaIndex (5,7,8),true,(57981/500000)⟩,
   ⟨areaIndex (2,4,8),true,(3667/25000)⟩, ⟨areaIndex (0,8,9),false,(619577/1000000)⟩, ⟨areaIndex (0,2,8),false,(62439/100000)⟩,
   ⟨areaIndex (2,4,5),false,(847319/1000000)⟩, ⟨areaIndex (0,1,4),false,(671193/1000000)⟩, ⟨areaIndex (1,2,4),true,(364613/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(77481/250000)⟩, ⟨areaIndex (0,3,4),true,(341291/1000000)⟩, ⟨areaIndex (0,2,3),false,(423149/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 433, 37, 23, 35, 21, 19],⟨areaIndex (4,7,9),true,(119761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[41, 425, 38, 461, 34, 430, 1],⟨areaIndex (3,8,9),true,(13887/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[42, 426, 39, 462, 37, 1],⟨areaIndex (4,8,9),true,(40863/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[43, 427, 40, 463, 12, 100, 425],⟨areaIndex (5,8,9),false,(98739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[420, 3, 459, 36, 420],⟨areaIndex (0,4,7),false,(109523/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 41, 460, 42, 477, 34, 456],⟨areaIndex (1,2,7),true,(125849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 431, 33, 9, 478, 40, 475],⟨areaIndex (0,1,8),true,(195949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[416, 432, 435, 437, 471, 39, 24],⟨areaIndex (0,7,8),true,(6711/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[417, 433, 436, 438, 8, 7, 430],⟨areaIndex (7,8,9),true,(123113/1000000)⟩⟩, .regular ⟨.polynomial 36,[433, 0],⟨areaIndex (0,4,9),true,(722963/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 470, 456],⟨areaIndex (0,1,4),true,(381949/1000000)⟩⟩, .regular ⟨.polynomial 38,[475, 466, 11],⟨areaIndex (0,3,9),true,(160531/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(160531/500000)⟩, ⟨areaIndex (0,1,4),true,(381949/1000000)⟩, ⟨areaIndex (0,4,9),true,(722963/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(123113/1000000)⟩, ⟨areaIndex (0,7,8),true,(6711/50000)⟩, ⟨areaIndex (0,1,8),true,(195949/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(125849/1000000)⟩, ⟨areaIndex (0,4,7),false,(109523/200000)⟩, ⟨areaIndex (5,8,9),false,(98739/250000)⟩,
   ⟨areaIndex (4,8,9),true,(40863/250000)⟩, ⟨areaIndex (3,8,9),true,(13887/100000)⟩, ⟨areaIndex (4,7,9),true,(119761/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 39,[472, 4, 436],⟨areaIndex (0,4,7),true,(16011/50000)⟩⟩, .regular ⟨.polynomial 1,[429, 0, 468],⟨areaIndex (4,7,9),false,(466917/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[462, 461, 15],⟨areaIndex (1,3,4),true,(32881/100000)⟩⟩, .regular ⟨.polynomial 45,[451, 448, 17],⟨areaIndex (2,5,8),true,(150981/500000)⟩⟩,
   .regular ⟨.polynomial 47,[441, 440, 18],⟨areaIndex (4,5,7),true,(150981/500000)⟩⟩, .regular ⟨.polynomial 58,[442, 14, 29],⟨areaIndex (4,5,9),true,(105723/250000)⟩⟩,
   .regular ⟨.polynomial 4,[490, 8, 7, 40, 436],⟨areaIndex (0,1,9),true,(30059/250000)⟩⟩, .regular ⟨.polynomial 5,[486, 474, 41, 6, 435],⟨areaIndex (0,2,7),true,(22051/200000)⟩⟩,
   .regular ⟨.polynomial 8,[492, 41, 487, 471, 434],⟨areaIndex (0,2,9),true,(50743/500000)⟩⟩, .regular ⟨.polynomial 48,[481, 20, 11, 445, 16],⟨areaIndex (4,8,9),true,(2554/15625)⟩⟩,
   .regular ⟨.polynomial 12,[9, 444, 477, 5, 8],⟨areaIndex (0,5,7),true,(4957/40000)⟩⟩, .regular ⟨.polynomial 59,[463, 5, 141, 452, 397],⟨areaIndex (3,5,9),true,(219179/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(219179/1000000)⟩, ⟨areaIndex (0,5,7),true,(4957/40000)⟩, ⟨areaIndex (4,8,9),true,(2554/15625)⟩,
   ⟨areaIndex (0,2,9),true,(50743/500000)⟩, ⟨areaIndex (0,2,7),true,(22051/200000)⟩, ⟨areaIndex (0,1,9),true,(30059/250000)⟩,
   ⟨areaIndex (4,5,9),true,(105723/250000)⟩, ⟨areaIndex (4,5,7),true,(150981/500000)⟩, ⟨areaIndex (2,5,8),true,(150981/500000)⟩,
   ⟨areaIndex (1,3,4),true,(32881/100000)⟩, ⟨areaIndex (4,7,9),false,(466917/1000000)⟩, ⟨areaIndex (0,4,7),true,(16011/50000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 14,[448, 3, 457, 14, 27, 479, 28],⟨areaIndex (2,4,7),true,(18221/125000)⟩⟩, .regular ⟨.polynomial 60,[453, 156, 23, 461, 1, 458, 21],⟨areaIndex (2,3,7),true,(27687/250000)⟩⟩,
   .regular ⟨.polynomial 57,[444, 36, 395],⟨areaIndex (0,2,3),false,(423143/500000)⟩⟩, .regular ⟨.polynomial 25,[21, 474, 2],⟨areaIndex (1,2,4),true,(364617/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13],⟨areaIndex (0,1,4),false,(67119/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[0, 475, 489, 22, 501, 447],⟨areaIndex (0,2,8),false,(624389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[1, 476, 490, 23, 11, 446],⟨areaIndex (0,8,9),false,(309787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[2, 477, 491, 24, 498, 3],⟨areaIndex (2,4,8),true,(146681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[5, 6, 496, 12, 490, 16, 460],⟨areaIndex (5,7,8),true,(115963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 466, 25, 13, 21, 473, 31],⟨areaIndex (3,7,9),true,(33767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 467, 26, 14, 24, 55, 12],⟨areaIndex (4,7,9),true,(59881/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[444, 460, 463, 465, 499, 22, 12],⟨areaIndex (0,7,8),true,(134221/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(134221/1000000)⟩, ⟨areaIndex (4,7,9),true,(59881/250000)⟩, ⟨areaIndex (3,7,9),true,(33767/250000)⟩,
   ⟨areaIndex (5,7,8),true,(115963/1000000)⟩, ⟨areaIndex (2,4,8),true,(146681/1000000)⟩, ⟨areaIndex (0,8,9),false,(309787/500000)⟩,
   ⟨areaIndex (0,2,8),false,(624389/1000000)⟩, ⟨areaIndex (0,1,4),false,(67119/100000)⟩, ⟨areaIndex (1,2,4),true,(364617/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(423143/500000)⟩, ⟨areaIndex (2,3,7),true,(27687/250000)⟩, ⟨areaIndex (2,4,7),true,(18221/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[445, 461, 464, 466, 2, 1, 458],⟨areaIndex (7,8,9),true,(61557/500000)⟩⟩, .regular ⟨.polynomial 36,[461, 0],⟨areaIndex (0,4,9),true,(180741/250000)⟩⟩,
   .regular ⟨.polynomial 39,[498, 2, 462],⟨areaIndex (0,4,7),true,(320221/1000000)⟩⟩, .regular ⟨.polynomial 1,[455, 0, 494],⟨areaIndex (4,7,9),false,(116729/250000)⟩⟩,
   .regular ⟨.polynomial 47,[465, 464, 7],⟨areaIndex (4,5,7),true,(301963/1000000)⟩⟩, .regular ⟨.polynomial 12,[2, 463, 496, 0, 1],⟨areaIndex (0,5,7),true,(61963/500000)⟩⟩,
   .regular ⟨.polynomial 14,[466, 21, 475, 4, 10, 497, 11],⟨areaIndex (2,4,7),true,(145769/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 498, 465],⟨areaIndex (0,5,9),true,(154963/500000)⟩⟩,
   .regular ⟨.polynomial 25,[38, 491, 1],⟨areaIndex (1,2,4),true,(182309/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(182309/500000)⟩, ⟨areaIndex (0,5,9),true,(154963/500000)⟩, ⟨areaIndex (2,4,7),true,(145769/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(61963/500000)⟩, ⟨areaIndex (4,5,7),true,(301963/1000000)⟩, ⟨areaIndex (4,7,9),false,(116729/250000)⟩,
   ⟨areaIndex (0,4,7),true,(320221/1000000)⟩, ⟨areaIndex (0,4,9),true,(180741/250000)⟩, ⟨areaIndex (7,8,9),true,(61557/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(180741/250000)⟩, ⟨areaIndex (0,5,9),true,(154963/500000)⟩, ⟨areaIndex (1,2,4),true,(182309/500000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(145769/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmppStage1
