module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmpmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmpmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(33343/40000)), ((21139/200000),(55881/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((118821/500000),(148961/200000)), ((119863/1000000),(666191/1000000)), ((21133/200000),(36993/50000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(346463/500000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(71171/125000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(35932191649/40000000000)⟩,
   ⟨areaIndex (0,1,9),false,(163741820789/200000000000)⟩, ⟨areaIndex (0,1,5),false,(49182935697/100000000000)⟩, ⟨areaIndex (0,1,4),false,(33114420081/40000000000)⟩,
   ⟨areaIndex (0,1,2),false,(12935116763/20000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (35932191649/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (163741820789/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (49182935697/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (33114420081/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (12935116763/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 4 0 3 5 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 5 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 5 0 1 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,1,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,2,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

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

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,4) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,2,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,2,9) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,4,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (1,2,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,8) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (4,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 7 2 3 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 8 2 3 4 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 3 0 4 7 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 7 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 7 3 4 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 5 7 2 3 4 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 5 8 2 3 4 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 9 0 2 4 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 9 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,1,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,4,8,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,4,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,1,3) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨0,1,3,5,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,7,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (4,5,9) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,3,4)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,1,9) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 4 1 2 5 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,3,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,3,7,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (1,4,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 51, 29],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[65, 31, 59, 47, 11],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 33, 58, 36, 13],⟨areaIndex (2,4,9),true,(108629/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 29, 60, 32, 2],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 26, 35, 28, 6],⟨areaIndex (3,5,9),true,(56757/500000)⟩⟩, .regular ⟨.polynomial 5,[64, 42, 56, 51, 19],⟨areaIndex (2,4,8),true,(13663/125000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 0, 27, 65, 55, 40, 7],⟨areaIndex (0,3,8),true,(19447/200000)⟩⟩, .regular ⟨.polynomial 7,[57, 4, 54, 37, 55, 3, 17],⟨areaIndex (5,7,9),true,(95771/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 29, 45, 63, 59, 49, 8],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 60, 46],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 61, 33],⟨areaIndex (0,3,4),true,(56647/200000)⟩⟩, .regular ⟨.polynomial 11,[56, 49, 7],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(291223/1000000)⟩, ⟨areaIndex (0,3,4),true,(56647/200000)⟩, ⟨areaIndex (0,1,4),true,(311473/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125473/1000000)⟩, ⟨areaIndex (5,7,9),true,(95771/1000000)⟩, ⟨areaIndex (0,3,8),true,(19447/200000)⟩,
   ⟨areaIndex (2,4,8),true,(13663/125000)⟩, ⟨areaIndex (3,5,9),true,(56757/500000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(108629/1000000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 37, 4],⟨areaIndex (2,5,9),true,(281771/1000000)⟩⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (0,1,3),false,(143353/200000)⟩⟩,
   .regular ⟨.polynomial 14,[56],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[45],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (4,5,9),false,(718229/1000000)⟩⟩, .regular ⟨.polynomial 17,[41],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 18,[48],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[5, 59, 73, 79, 75, 62, 50],⟨areaIndex (2,7,9),true,(117133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 57, 71, 11, 79, 8],⟨areaIndex (2,4,8),true,(127081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 58, 72, 12, 79, 19, 22],⟨areaIndex (2,5,8),false,(628917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[34, 57, 69, 82, 11, 64, 44],⟨areaIndex (3,4,7),true,(135737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[35, 58, 70, 83, 16, 62, 43],⟨areaIndex (3,7,8),true,(114609/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(114609/1000000)⟩, ⟨areaIndex (3,4,7),true,(135737/1000000)⟩, ⟨areaIndex (2,5,8),false,(628917/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(127081/1000000)⟩, ⟨areaIndex (2,7,9),true,(117133/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (4,5,9),false,(718229/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(143353/200000)⟩, ⟨areaIndex (2,5,9),true,(281771/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[32, 4, 71, 81, 79, 57, 19],⟨areaIndex (3,5,7),true,(34757/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[33, 5, 72, 82, 74, 52, 41],⟨areaIndex (5,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 1, 54, 58, 90, 89, 87],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[28, 46, 54, 6, 91, 17, 88],⟨areaIndex (0,1,8),true,(162141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[29, 47, 55, 7, 59, 50, 23],⟨areaIndex (3,8,9),true,(95957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 3, 55, 57, 59, 8],⟨areaIndex (2,4,7),true,(24283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 4, 56, 58, 61, 25, 1],⟨areaIndex (3,7,9),true,(9647/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[31, 50, 52, 54, 85, 83, 81],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 83, 69],⟨areaIndex (0,1,4),true,(348141/1000000)⟩⟩, .regular ⟨.polynomial 20,[90, 1, 59],⟨areaIndex (0,2,8),true,(154309/500000)⟩⟩,
   .regular ⟨.polynomial 21,[91, 81, 14],⟨areaIndex (0,2,9),true,(303133/1000000)⟩⟩, .regular ⟨.polynomial 22,[86, 3, 53],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,2,9),true,(303133/1000000)⟩, ⟨areaIndex (0,2,8),true,(154309/500000)⟩,
   ⟨areaIndex (0,1,4),true,(348141/1000000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (3,7,9),true,(9647/100000)⟩,
   ⟨areaIndex (2,4,7),true,(24283/200000)⟩, ⟨areaIndex (3,8,9),true,(95957/1000000)⟩, ⟨areaIndex (0,1,8),true,(162141/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (5,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,5,7),true,(34757/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[81, 74, 6],⟨areaIndex (1,2,4),true,(61483/200000)⟩⟩, .regular ⟨.polynomial 24,[77, 75, 14],⟨areaIndex (1,3,4),true,(321737/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[78, 74, 14],⟨areaIndex (1,3,8),true,(300609/1000000)⟩⟩, .regular ⟨.polynomial 26,[67, 65, 13],⟨areaIndex (2,5,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 27,[68, 20, 32],⟨areaIndex (2,5,9),true,(19119/62500)⟩⟩, .regular ⟨.polynomial 28,[60, 59, 15],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 29,[106, 95, 103, 101, 27],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 74, 86, 77, 27],⟨areaIndex (1,2,3),true,(129421/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[78, 3, 75, 74, 26],⟨areaIndex (2,4,9),true,(139761/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 67, 7, 76, 26],⟨areaIndex (1,3,9),true,(34279/250000)⟩⟩,
   .regular ⟨.polynomial 4,[79, 68, 77, 70, 27],⟨areaIndex (3,5,9),true,(105607/500000)⟩⟩, .regular ⟨.polynomial 5,[106, 84, 98, 10, 32],⟨areaIndex (2,4,8),true,(12917/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(12917/100000)⟩, ⟨areaIndex (3,5,9),true,(105607/500000)⟩, ⟨areaIndex (1,3,9),true,(34279/250000)⟩,
   ⟨areaIndex (2,4,9),true,(139761/1000000)⟩, ⟨areaIndex (1,2,3),true,(129421/1000000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(12157/40000)⟩, ⟨areaIndex (2,5,9),true,(19119/62500)⟩, ⟨areaIndex (2,5,8),true,(12157/40000)⟩,
   ⟨areaIndex (1,3,8),true,(300609/1000000)⟩, ⟨areaIndex (1,3,4),true,(321737/1000000)⟩, ⟨areaIndex (1,2,4),true,(61483/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[107, 70, 37, 3, 29],⟨areaIndex (0,4,9),true,(85071/250000)⟩⟩, .regular ⟨.polynomial 34,[79, 71, 4, 73, 32],⟨areaIndex (2,3,4),true,(144153/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 72, 1, 81, 34],⟨areaIndex (0,3,9),true,(48887/250000)⟩⟩, .regular ⟨.polynomial 36,[1, 98, 73, 108, 82, 15, 35],⟨areaIndex (0,3,7),true,(165871/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[74, 18, 7, 45, 83, 103, 33],⟨areaIndex (0,8,9),true,(166471/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 7, 100, 15, 4, 93, 39],⟨areaIndex (4,7,9),true,(28987/200000)⟩⟩,
   .regular ⟨.polynomial 39,[76, 99, 9, 94, 85, 92, 35],⟨areaIndex (1,7,9),true,(19801/200000)⟩⟩, .regular ⟨.polynomial 6,[110, 7, 76, 114, 104, 5, 56],⟨areaIndex (0,3,8),true,(20409/200000)⟩⟩,
   .regular ⟨.polynomial 7,[106, 11, 103, 86, 104, 26, 66],⟨areaIndex (5,7,9),true,(25191/250000)⟩⟩, .regular ⟨.polynomial 40,[81, 37, 10, 27, 79, 85, 40],⟨areaIndex (2,3,7),true,(1457/15625)⟩⟩,
   .regular ⟨.polynomial 41,[8, 1, 80, 86, 89, 16, 42],⟨areaIndex (3,5,7),true,(84051/500000)⟩⟩, .regular ⟨.polynomial 42,[81, 19, 14, 80, 90, 78, 40],⟨areaIndex (5,8,9),true,(16311/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(16311/100000)⟩, ⟨areaIndex (3,5,7),true,(84051/500000)⟩, ⟨areaIndex (2,3,7),true,(1457/15625)⟩,
   ⟨areaIndex (5,7,9),true,(25191/250000)⟩, ⟨areaIndex (0,3,8),true,(20409/200000)⟩, ⟨areaIndex (1,7,9),true,(19801/200000)⟩,
   ⟨areaIndex (4,7,9),true,(28987/200000)⟩, ⟨areaIndex (0,8,9),true,(166471/1000000)⟩, ⟨areaIndex (0,3,7),true,(165871/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(48887/250000)⟩, ⟨areaIndex (2,3,4),true,(144153/1000000)⟩, ⟨areaIndex (0,4,9),true,(85071/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[90, 107, 113, 40, 17, 6, 70],⟨areaIndex (5,7,9),true,(102257/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 0, 85, 41, 91, 30, 43],⟨areaIndex (4,7,9),true,(39657/250000)⟩⟩,
   .regular ⟨.polynomial 45,[35, 10, 102],⟨areaIndex (0,1,3),true,(187931/500000)⟩⟩, .regular ⟨.polynomial 10,[7, 114, 86],⟨areaIndex (0,3,4),true,(57609/200000)⟩⟩,
   .regular ⟨.polynomial 46,[115, 11, 81],⟨areaIndex (0,4,9),true,(352471/1000000)⟩⟩, .regular ⟨.polynomial 47,[103, 10, 3],⟨areaIndex (1,4,9),true,(350633/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[94, 46, 5],⟨areaIndex (2,5,9),true,(31239/100000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(142391/200000)⟩⟩,
   .regular ⟨.polynomial 13,[5],⟨areaIndex (0,3,4),false,(312069/500000)⟩⟩, .regular ⟨.polynomial 14,[31],⟨areaIndex (0,1,4),false,(678263/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (4,5,9),false,(68761/100000)⟩⟩, .regular ⟨.polynomial 48,[27],⟨areaIndex (1,2,5),true,(129421/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(129421/1000000)⟩, ⟨areaIndex (4,5,9),false,(68761/100000)⟩, ⟨areaIndex (0,1,4),false,(678263/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(312069/500000)⟩, ⟨areaIndex (0,1,3),false,(142391/200000)⟩, ⟨areaIndex (2,5,9),true,(31239/100000)⟩,
   ⟨areaIndex (1,4,9),true,(350633/1000000)⟩, ⟨areaIndex (0,4,9),true,(352471/1000000)⟩, ⟨areaIndex (0,3,4),true,(57609/200000)⟩,
   ⟨areaIndex (0,1,3),true,(187931/500000)⟩, ⟨areaIndex (4,7,9),true,(39657/250000)⟩, ⟨areaIndex (5,7,9),true,(102257/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[22],⟨areaIndex (2,4,5),false,(855847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[5, 113, 21, 46, 3, 4],⟨areaIndex (0,4,7),false,(580771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 114, 22, 47, 39, 117, 105],⟨areaIndex (2,7,9),true,(1882/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[5, 112, 126, 47, 139, 85],⟨areaIndex (0,2,8),false,(627071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[6, 113, 127, 48, 89, 82],⟨areaIndex (0,5,8),false,(630569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[7, 114, 128, 49, 92, 82],⟨areaIndex (1,2,8),false,(40737/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 115, 129, 50, 137, 41],⟨areaIndex (2,4,8),true,(34327/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[9, 116, 130, 51, 36, 7, 6],⟨areaIndex (2,5,8),false,(147371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[10, 117, 131, 52, 29, 34, 102],⟨areaIndex (3,8,9),true,(113109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 118, 132, 53, 16, 15],⟨areaIndex (4,8,9),true,(48203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[94, 27, 129, 55, 18, 44, 104],⟨areaIndex (3,4,7),true,(142569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[95, 28, 130, 56, 27, 44, 2],⟨areaIndex (3,7,8),true,(126181/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(126181/1000000)⟩, ⟨areaIndex (3,4,7),true,(142569/1000000)⟩, ⟨areaIndex (4,8,9),true,(48203/500000)⟩,
   ⟨areaIndex (3,8,9),true,(113109/1000000)⟩, ⟨areaIndex (2,5,8),false,(147371/250000)⟩, ⟨areaIndex (2,4,8),true,(34327/250000)⟩,
   ⟨areaIndex (1,2,8),false,(40737/62500)⟩, ⟨areaIndex (0,5,8),false,(630569/1000000)⟩, ⟨areaIndex (0,2,8),false,(627071/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1882/15625)⟩, ⟨areaIndex (0,4,7),false,(580771/1000000)⟩, ⟨areaIndex (2,4,5),false,(855847/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[95, 26, 32, 141, 133, 44, 105],⟨areaIndex (5,7,8),true,(131947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,5, false⟩,[9, 111, 53, 142, 94, 8],⟨areaIndex (0,5,7),false,(7991/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[12, 104, 54, 137, 92, 0],⟨areaIndex (0,5,8),false,(629783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[9, 113, 123, 132, 148, 44, 136],⟨areaIndex (0,5,7),true,(47107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[70, 29, 116, 30, 152, 25, 149],⟨areaIndex (0,1,7),true,(25897/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 108, 49, 10, 153, 56, 150],⟨areaIndex (0,1,8),true,(45901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[10, 5, 116, 118, 99, 3],⟨areaIndex (0,5,7),false,(157611/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 6, 117, 119, 121, 12],⟨areaIndex (2,4,7),true,(131151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 7, 118, 120, 123, 45, 11],⟨areaIndex (3,7,9),true,(57411/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[22, 33, 11, 112, 57, 5, 140],⟨areaIndex (0,7,8),true,(144317/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 145, 131],⟨areaIndex (0,1,4),true,(92401/250000)⟩⟩, .regular ⟨.polynomial 20,[152, 1, 121],⟨areaIndex (0,2,8),true,(330317/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(330317/1000000)⟩, ⟨areaIndex (0,1,4),true,(92401/250000)⟩, ⟨areaIndex (0,7,8),true,(144317/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(57411/500000)⟩, ⟨areaIndex (2,4,7),true,(131151/1000000)⟩, ⟨areaIndex (0,5,7),false,(157611/250000)⟩,
   ⟨areaIndex (0,1,8),true,(45901/250000)⟩, ⟨areaIndex (0,1,7),true,(25897/200000)⟩, ⟨areaIndex (0,5,7),true,(47107/500000)⟩,
   ⟨areaIndex (0,5,8),false,(629783/1000000)⟩, ⟨areaIndex (0,5,7),false,(7991/12500)⟩, ⟨areaIndex (5,7,8),true,(131947/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[153, 143, 21],⟨areaIndex (0,2,9),true,(19153/62500)⟩⟩, .regular ⟨.polynomial 22,[148, 3, 115],⟨areaIndex (0,4,7),true,(330317/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[149, 45, 16],⟨areaIndex (0,4,9),true,(355877/1000000)⟩⟩, .regular ⟨.polynomial 23,[144, 137, 7],⟨areaIndex (1,2,4),true,(317151/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[140, 138, 17],⟨areaIndex (1,3,4),true,(328569/1000000)⟩⟩, .regular ⟨.polynomial 25,[141, 137, 17],⟨areaIndex (1,3,8),true,(312181/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[130, 128, 17],⟨areaIndex (2,5,8),true,(317947/1000000)⟩⟩, .regular ⟨.polynomial 27,[131, 28, 42],⟨areaIndex (2,5,9),true,(63141/200000)⟩⟩,
   .regular ⟨.polynomial 28,[123, 122, 19],⟨areaIndex (4,5,7),true,(317947/1000000)⟩⟩, .regular ⟨.polynomial 29,[169, 158, 166, 164, 35],⟨areaIndex (0,2,5),true,(107909/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[116, 88, 0, 56, 136],⟨areaIndex (0,2,3),false,(893461/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 138, 150, 57, 91],⟨areaIndex (1,2,3),true,(701/5000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(701/5000)⟩, ⟨areaIndex (0,2,3),false,(893461/1000000)⟩, ⟨areaIndex (0,2,5),true,(107909/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(317947/1000000)⟩, ⟨areaIndex (2,5,9),true,(63141/200000)⟩, ⟨areaIndex (2,5,8),true,(317947/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(312181/1000000)⟩, ⟨areaIndex (1,3,4),true,(328569/1000000)⟩, ⟨areaIndex (1,2,4),true,(317151/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(355877/1000000)⟩, ⟨areaIndex (0,4,7),true,(330317/1000000)⟩, ⟨areaIndex (0,2,9),true,(19153/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[58, 4, 139, 138, 90],⟨areaIndex (2,4,9),true,(152637/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 131, 8, 140, 90],⟨areaIndex (1,3,9),true,(142469/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[169, 147, 161, 10, 40],⟨areaIndex (2,4,8),true,(138643/1000000)⟩⟩, .regular ⟨.polynomial 51,[162, 45, 12, 148, 41],⟨areaIndex (4,8,9),true,(96873/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[142, 134, 3, 136, 41],⟨areaIndex (2,3,4),true,(155797/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 135, 14, 144, 97],⟨areaIndex (0,3,9),true,(100647/500000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 161, 136, 171, 145, 16, 98],⟨areaIndex (0,3,7),true,(35201/200000)⟩⟩, .regular ⟨.polynomial 37,[137, 19, 6, 59, 146, 166, 96],⟨areaIndex (0,8,9),true,(44889/250000)⟩⟩,
   .regular ⟨.polynomial 39,[138, 161, 7, 156, 147, 154, 97],⟨areaIndex (1,7,9),true,(102919/1000000)⟩⟩, .regular ⟨.polynomial 6,[172, 6, 138, 176, 166, 4, 44],⟨areaIndex (0,3,8),true,(6713/62500)⟩⟩,
   .regular ⟨.polynomial 7,[30, 9, 165, 148, 166, 26, 128],⟨areaIndex (5,7,9),true,(103359/1000000)⟩⟩, .regular ⟨.polynomial 40,[143, 44, 72, 27, 141, 147, 48],⟨areaIndex (2,3,7),true,(12717/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(12717/125000)⟩, ⟨areaIndex (5,7,9),true,(103359/1000000)⟩, ⟨areaIndex (0,3,8),true,(6713/62500)⟩,
   ⟨areaIndex (1,7,9),true,(102919/1000000)⟩, ⟨areaIndex (0,8,9),true,(44889/250000)⟩, ⟨areaIndex (0,3,7),true,(35201/200000)⟩,
   ⟨areaIndex (0,3,9),true,(100647/500000)⟩, ⟨areaIndex (2,3,4),true,(155797/1000000)⟩, ⟨areaIndex (4,8,9),true,(96873/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(138643/1000000)⟩, ⟨areaIndex (1,3,9),true,(142469/1000000)⟩, ⟨areaIndex (2,4,9),true,(152637/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[7, 1, 142, 148, 151, 15, 104],⟨areaIndex (3,5,7),true,(177519/1000000)⟩⟩, .regular ⟨.polynomial 42,[143, 18, 12, 142, 152, 140, 102],⟨areaIndex (5,8,9),true,(34257/200000)⟩⟩,
   .regular ⟨.polynomial 43,[152, 169, 175, 47, 16, 60, 132],⟨areaIndex (5,7,9),true,(21067/200000)⟩⟩, .regular ⟨.polynomial 44,[10, 0, 147, 48, 153, 30, 105],⟨areaIndex (4,7,9),true,(44973/250000)⟩⟩,
   .regular ⟨.polynomial 45,[35, 9, 164],⟨areaIndex (0,1,3),true,(39849/100000)⟩⟩, .regular ⟨.polynomial 10,[7, 176, 148],⟨areaIndex (0,3,4),true,(9169/31250)⟩⟩,
   .regular ⟨.polynomial 46,[177, 10, 14],⟨areaIndex (0,4,9),true,(369429/1000000)⟩⟩, .regular ⟨.polynomial 47,[165, 10, 3],⟨areaIndex (1,4,9),true,(375811/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[156, 53, 5],⟨areaIndex (2,5,9),true,(318783/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(22081/31250)⟩⟩,
   .regular ⟨.polynomial 13,[5],⟨areaIndex (0,3,4),false,(60151/100000)⟩⟩, .regular ⟨.polynomial 14,[30],⟨areaIndex (0,1,4),false,(671431/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(671431/1000000)⟩, ⟨areaIndex (0,3,4),false,(60151/100000)⟩, ⟨areaIndex (0,1,3),false,(22081/31250)⟩,
   ⟨areaIndex (2,5,9),true,(318783/1000000)⟩, ⟨areaIndex (1,4,9),true,(375811/1000000)⟩, ⟨areaIndex (0,4,9),true,(369429/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(9169/31250)⟩, ⟨areaIndex (0,1,3),true,(39849/100000)⟩, ⟨areaIndex (4,7,9),true,(44973/250000)⟩,
   ⟨areaIndex (5,7,9),true,(21067/200000)⟩, ⟨areaIndex (5,8,9),true,(34257/200000)⟩, ⟨areaIndex (3,5,7),true,(177519/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[37],⟨areaIndex (1,3,4),false,(157599/250000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(681217/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[26],⟨areaIndex (1,2,5),true,(701/5000)⟩⟩, .regular ⟨.polynomial 18,[22],⟨areaIndex (2,4,5),false,(844203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 176, 21, 47, 4, 5],⟨areaIndex (0,4,7),false,(285123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 177, 22, 48, 40, 180, 168],⟨areaIndex (2,7,9),true,(121093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[6, 175, 189, 48, 6],⟨areaIndex (0,1,8),false,(485431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[7, 176, 190, 49, 154, 144],⟨areaIndex (1,2,8),false,(65053/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[8, 177, 191, 50, 199, 40],⟨areaIndex (2,4,8),true,(70027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[9, 178, 192, 51, 35, 6, 5],⟨areaIndex (2,5,8),false,(575977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[10, 179, 193, 52, 28, 32, 164],⟨areaIndex (3,8,9),true,(114851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 180, 194, 53, 16, 15],⟨areaIndex (4,8,9),true,(103223/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(103223/1000000)⟩, ⟨areaIndex (3,8,9),true,(114851/1000000)⟩, ⟨areaIndex (2,5,8),false,(575977/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70027/500000)⟩, ⟨areaIndex (1,2,8),false,(65053/100000)⟩, ⟨areaIndex (0,1,8),false,(485431/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(121093/1000000)⟩, ⟨areaIndex (0,4,7),false,(285123/500000)⟩, ⟨areaIndex (2,4,5),false,(844203/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(701/5000)⟩, ⟨areaIndex (4,5,9),false,(681217/1000000)⟩, ⟨areaIndex (1,3,4),false,(157599/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[156, 27, 191, 55, 18, 43, 166],⟨areaIndex (3,4,7),true,(18119/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[157, 28, 192, 56, 27, 43, 2],⟨areaIndex (3,7,8),true,(65923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[39, 26, 31, 203, 195, 43, 167],⟨areaIndex (5,7,8),true,(4291/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[10, 165, 53, 198, 153, 56],⟨areaIndex (0,5,8),false,(125129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[8, 174, 184, 193, 209, 42, 197],⟨areaIndex (0,5,7),true,(95131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 4, 187, 189, 17, 18],⟨areaIndex (0,4,7),false,(562063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[132, 29, 178, 30, 214, 25, 211],⟨areaIndex (0,1,7),true,(33101/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[15, 46, 179, 59, 210, 45],⟨areaIndex (0,2,7),true,(93217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 171, 49, 11, 216, 57, 213],⟨areaIndex (0,1,8),true,(7887/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[11, 6, 179, 181, 162, 5],⟨areaIndex (0,5,7),false,(125273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 7, 180, 182, 184, 13],⟨areaIndex (2,4,7),true,(13467/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 8, 181, 183, 186, 108, 12],⟨areaIndex (3,7,9),true,(23123/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(23123/200000)⟩, ⟨areaIndex (2,4,7),true,(13467/100000)⟩, ⟨areaIndex (0,5,7),false,(125273/200000)⟩,
   ⟨areaIndex (0,1,8),true,(7887/40000)⟩, ⟨areaIndex (0,2,7),true,(93217/1000000)⟩, ⟨areaIndex (0,1,7),true,(33101/250000)⟩,
   ⟨areaIndex (0,4,7),false,(562063/1000000)⟩, ⟨areaIndex (0,5,7),true,(95131/1000000)⟩, ⟨areaIndex (0,5,8),false,(125129/200000)⟩,
   ⟨areaIndex (5,7,8),true,(4291/31250)⟩, ⟨areaIndex (3,7,8),true,(65923/500000)⟩, ⟨areaIndex (3,4,7),true,(18119/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[22, 34, 12, 175, 58, 7, 203],⟨areaIndex (0,7,8),true,(152993/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 42, 197],⟨areaIndex (0,1,3),true,(401409/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 209, 195],⟨areaIndex (0,1,4),true,(15327/40000)⟩⟩, .regular ⟨.polynomial 20,[7, 2, 185],⟨areaIndex (0,2,8),true,(33921/100000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 207, 22],⟨areaIndex (0,2,9),true,(30731/100000)⟩⟩, .regular ⟨.polynomial 22,[212, 4, 179],⟨areaIndex (0,4,7),true,(338993/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[213, 46, 18],⟨areaIndex (0,4,9),true,(375779/1000000)⟩⟩, .regular ⟨.polynomial 23,[208, 201, 8],⟨areaIndex (1,2,4),true,(32067/100000)⟩⟩,
   .regular ⟨.polynomial 24,[204, 202, 19],⟨areaIndex (1,3,4),true,(41369/125000)⟩⟩, .regular ⟨.polynomial 25,[205, 201, 19],⟨areaIndex (1,3,8),true,(158923/500000)⟩⟩,
   .regular ⟨.polynomial 26,[194, 192, 19],⟨areaIndex (2,5,8),true,(20207/62500)⟩⟩, .regular ⟨.polynomial 27,[195, 29, 44],⟨areaIndex (2,5,9),true,(79857/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(79857/250000)⟩, ⟨areaIndex (2,5,8),true,(20207/62500)⟩, ⟨areaIndex (1,3,8),true,(158923/500000)⟩,
   ⟨areaIndex (1,3,4),true,(41369/125000)⟩, ⟨areaIndex (1,2,4),true,(32067/100000)⟩, ⟨areaIndex (0,4,9),true,(375779/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(338993/1000000)⟩, ⟨areaIndex (0,2,9),true,(30731/100000)⟩, ⟨areaIndex (0,2,8),true,(33921/100000)⟩,
   ⟨areaIndex (0,1,4),true,(15327/40000)⟩, ⟨areaIndex (0,1,3),true,(401409/1000000)⟩, ⟨areaIndex (0,7,8),true,(152993/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[187, 186, 21],⟨areaIndex (4,5,7),true,(20207/62500)⟩⟩, .regular ⟨.polynomial 29,[233, 222, 230, 228, 37],⟨areaIndex (0,2,5),true,(109007/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 219, 231, 52, 31],⟨areaIndex (0,3,5),true,(2437/25000)⟩⟩, .regular ⟨.polynomial 50,[181, 153, 1, 58, 201],⟨areaIndex (0,2,3),false,(222851/250000)⟩⟩,
   .regular ⟨.polynomial 54,[231, 200, 2, 17, 36],⟨areaIndex (0,2,7),true,(46921/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 204, 216, 60, 157],⟨areaIndex (1,2,3),true,(18101/125000)⟩⟩,
   .regular ⟨.polynomial 31,[61, 6, 205, 204, 156],⟨areaIndex (2,4,9),true,(7927/50000)⟩⟩, .regular ⟨.polynomial 32,[1, 197, 10, 206, 156],⟨areaIndex (1,3,9),true,(144593/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[235, 213, 227, 12, 44],⟨areaIndex (2,4,8),true,(70271/500000)⟩⟩, .regular ⟨.polynomial 51,[228, 49, 14, 214, 45],⟨areaIndex (4,8,9),true,(52051/500000)⟩⟩,
   .regular ⟨.polynomial 34,[208, 200, 3, 202, 44],⟨areaIndex (2,3,4),true,(39919/250000)⟩⟩, .regular ⟨.polynomial 35,[18, 201, 16, 210, 163],⟨areaIndex (0,3,9),true,(41521/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(41521/200000)⟩, ⟨areaIndex (2,3,4),true,(39919/250000)⟩, ⟨areaIndex (4,8,9),true,(52051/500000)⟩,
   ⟨areaIndex (2,4,8),true,(70271/500000)⟩, ⟨areaIndex (1,3,9),true,(144593/1000000)⟩, ⟨areaIndex (2,4,9),true,(7927/50000)⟩,
   ⟨areaIndex (1,2,3),true,(18101/125000)⟩, ⟨areaIndex (0,2,7),true,(46921/500000)⟩, ⟨areaIndex (0,2,3),false,(222851/250000)⟩,
   ⟨areaIndex (0,3,5),true,(2437/25000)⟩, ⟨areaIndex (0,2,5),true,(109007/1000000)⟩, ⟨areaIndex (4,5,7),true,(20207/62500)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[1, 227, 202, 7, 211, 18, 164],⟨areaIndex (0,3,7),true,(45019/250000)⟩⟩, .regular ⟨.polynomial 37,[203, 21, 6, 63, 212, 232, 162],⟨areaIndex (0,8,9),true,(93503/500000)⟩⟩,
   .regular ⟨.polynomial 39,[204, 227, 7, 222, 213, 220, 163],⟨areaIndex (1,7,9),true,(104713/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 6, 204, 242, 232, 4, 47],⟨areaIndex (0,3,8),true,(110271/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[208, 46, 137, 29, 206, 212, 50],⟨areaIndex (2,3,7),true,(52023/500000)⟩⟩, .regular ⟨.polynomial 41,[6, 62, 207, 213, 216, 16, 169],⟨areaIndex (3,5,7),true,(181491/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[208, 19, 11, 207, 217, 205, 167],⟨areaIndex (5,8,9),true,(174709/1000000)⟩⟩, .regular ⟨.polynomial 43,[217, 234, 240, 49, 17, 63, 197],⟨areaIndex (5,7,9),true,(10823/100000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 0, 212, 50, 218, 32, 170],⟨areaIndex (4,7,9),true,(182113/1000000)⟩⟩, .regular ⟨.polynomial 45,[38, 8, 229],⟨areaIndex (0,1,3),true,(10137/25000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 237, 52],⟨areaIndex (0,2,9),true,(61587/200000)⟩⟩, .regular ⟨.polynomial 10,[7, 242, 214],⟨areaIndex (0,3,4),true,(296271/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(296271/1000000)⟩, ⟨areaIndex (0,2,9),true,(61587/200000)⟩, ⟨areaIndex (0,1,3),true,(10137/25000)⟩,
   ⟨areaIndex (4,7,9),true,(182113/1000000)⟩, ⟨areaIndex (5,7,9),true,(10823/100000)⟩, ⟨areaIndex (5,8,9),true,(174709/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(181491/1000000)⟩, ⟨areaIndex (2,3,7),true,(52023/500000)⟩, ⟨areaIndex (0,3,8),true,(110271/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(104713/1000000)⟩, ⟨areaIndex (0,8,9),true,(93503/500000)⟩, ⟨areaIndex (0,3,7),true,(45019/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[243, 10, 14],⟨areaIndex (0,4,9),true,(96027/250000)⟩⟩, .regular ⟨.polynomial 47,[231, 10, 4],⟨areaIndex (1,4,9),true,(189913/500000)⟩⟩,
   .regular ⟨.polynomial 12,[222, 56, 6],⟨areaIndex (2,5,9),true,(322323/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(703729/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (0,3,4),false,(14863/25000)⟩⟩, .regular ⟨.polynomial 14,[32],⟨areaIndex (0,1,4),false,(83631/125000)⟩⟩,
   .regular ⟨.polynomial 14,[39],⟨areaIndex (1,3,4),false,(24673/40000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(677677/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[26],⟨areaIndex (1,2,5),true,(18101/125000)⟩⟩, .regular ⟨.polynomial 18,[22],⟨areaIndex (2,4,5),false,(210081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 242, 21, 51, 11, 245, 233],⟨areaIndex (2,7,9),true,(30351/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 240, 254, 50, 5],⟨areaIndex (0,1,8),false,(60381/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(60381/125000)⟩, ⟨areaIndex (2,7,9),true,(30351/250000)⟩, ⟨areaIndex (2,4,5),false,(210081/250000)⟩,
   ⟨areaIndex (1,2,5),true,(18101/125000)⟩, ⟨areaIndex (4,5,9),false,(677677/1000000)⟩, ⟨areaIndex (1,3,4),false,(24673/40000)⟩,
   ⟨areaIndex (0,1,4),false,(83631/125000)⟩, ⟨areaIndex (0,3,4),false,(14863/25000)⟩, ⟨areaIndex (0,1,3),false,(703729/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(322323/1000000)⟩, ⟨areaIndex (1,4,9),true,(189913/500000)⟩, ⟨areaIndex (0,4,9),true,(96027/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 241, 255, 51, 219, 209],⟨areaIndex (1,2,8),false,(650083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 242, 256, 52, 264, 41],⟨areaIndex (2,4,8),true,(70521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 243, 257, 53, 36, 5, 4],⟨areaIndex (2,5,8),false,(571427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[9, 244, 258, 54, 27, 31, 229],⟨areaIndex (3,8,9),true,(58051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 245, 259, 55, 15, 14],⟨areaIndex (4,8,9),true,(106189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[221, 26, 256, 58, 17, 44, 231],⟨areaIndex (3,4,7),true,(36507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[222, 27, 257, 59, 26, 44, 2],⟨areaIndex (3,7,8),true,(134793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[39, 26, 30, 38, 260, 44, 232],⟨areaIndex (5,7,8),true,(69763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[62, 230, 55, 263, 218, 58],⟨areaIndex (0,5,8),false,(311391/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[8, 239, 249, 258, 274, 43, 262],⟨areaIndex (0,5,7),true,(95289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 4, 252, 254, 16, 17],⟨areaIndex (0,4,7),false,(278469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[197, 29, 243, 30, 279, 25, 276],⟨areaIndex (0,1,7),true,(66653/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(66653/500000)⟩, ⟨areaIndex (0,4,7),false,(278469/500000)⟩, ⟨areaIndex (0,5,7),true,(95289/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(311391/500000)⟩, ⟨areaIndex (5,7,8),true,(69763/500000)⟩, ⟨areaIndex (3,7,8),true,(134793/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(36507/250000)⟩, ⟨areaIndex (4,8,9),true,(106189/1000000)⟩, ⟨areaIndex (3,8,9),true,(58051/500000)⟩,
   ⟨areaIndex (2,5,8),false,(571427/1000000)⟩, ⟨areaIndex (2,4,8),true,(70521/500000)⟩, ⟨areaIndex (1,2,8),false,(650083/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 47, 244, 61, 275, 46],⟨areaIndex (0,2,7),true,(3771/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 236, 50, 11, 281, 58, 278],⟨areaIndex (0,1,8),true,(204643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[11, 6, 244, 246, 227, 5],⟨areaIndex (0,5,7),false,(156177/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 7, 245, 247, 249, 13],⟨areaIndex (2,4,7),true,(135903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 8, 246, 248, 251, 173, 12],⟨areaIndex (3,7,9),true,(115999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 34, 12, 240, 59, 7, 268],⟨areaIndex (0,7,8),true,(156777/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 41, 262],⟨areaIndex (0,1,3),true,(203191/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 274, 260],⟨areaIndex (0,1,4),true,(390643/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 2, 250],⟨areaIndex (0,2,8),true,(86013/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 272, 22],⟨areaIndex (0,2,9),true,(308679/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[277, 4, 244],⟨areaIndex (0,4,7),true,(342777/1000000)⟩⟩, .regular ⟨.polynomial 49,[278, 45, 18],⟨areaIndex (0,4,9),true,(77239/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(77239/200000)⟩, ⟨areaIndex (0,4,7),true,(342777/1000000)⟩, ⟨areaIndex (0,2,9),true,(308679/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(86013/250000)⟩, ⟨areaIndex (0,1,4),true,(390643/1000000)⟩, ⟨areaIndex (0,1,3),true,(203191/500000)⟩,
   ⟨areaIndex (0,7,8),true,(156777/1000000)⟩, ⟨areaIndex (3,7,9),true,(115999/1000000)⟩, ⟨areaIndex (2,4,7),true,(135903/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(156177/250000)⟩, ⟨areaIndex (0,1,8),true,(204643/1000000)⟩, ⟨areaIndex (0,2,7),true,(3771/40000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[273, 266, 8],⟨areaIndex (1,2,4),true,(321903/1000000)⟩⟩, .regular ⟨.polynomial 24,[269, 267, 19],⟨areaIndex (1,3,4),true,(83007/250000)⟩⟩,
   .regular ⟨.polynomial 25,[270, 266, 19],⟨areaIndex (1,3,8),true,(320793/1000000)⟩⟩, .regular ⟨.polynomial 26,[259, 257, 19],⟨areaIndex (2,5,8),true,(162763/500000)⟩⟩,
   .regular ⟨.polynomial 27,[260, 29, 44],⟨areaIndex (2,5,9),true,(161317/500000)⟩⟩, .regular ⟨.polynomial 28,[252, 251, 21],⟨areaIndex (4,5,7),true,(162763/500000)⟩⟩,
   .regular ⟨.polynomial 56,[253, 25, 47],⟨areaIndex (4,5,9),true,(186949/500000)⟩⟩, .regular ⟨.polynomial 29,[299, 288, 296, 294, 37],⟨areaIndex (0,2,5),true,(21879/200000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 285, 297, 52, 32],⟨areaIndex (0,3,5),true,(99469/1000000)⟩⟩, .regular ⟨.polynomial 50,[247, 219, 1, 58, 267],⟨areaIndex (0,2,3),false,(178141/200000)⟩⟩,
   .regular ⟨.polynomial 54,[297, 266, 2, 18, 36],⟨areaIndex (0,2,7),true,(47249/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 270, 282, 60, 223],⟨areaIndex (1,2,3),true,(73181/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(73181/500000)⟩, ⟨areaIndex (0,2,7),true,(47249/500000)⟩, ⟨areaIndex (0,2,3),false,(178141/200000)⟩,
   ⟨areaIndex (0,3,5),true,(99469/1000000)⟩, ⟨areaIndex (0,2,5),true,(21879/200000)⟩, ⟨areaIndex (4,5,9),true,(186949/500000)⟩,
   ⟨areaIndex (4,5,7),true,(162763/500000)⟩, ⟨areaIndex (2,5,9),true,(161317/500000)⟩, ⟨areaIndex (2,5,8),true,(162763/500000)⟩,
   ⟨areaIndex (1,3,8),true,(320793/1000000)⟩, ⟨areaIndex (1,3,4),true,(83007/250000)⟩, ⟨areaIndex (1,2,4),true,(321903/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[61, 7, 271, 270, 222],⟨areaIndex (2,4,9),true,(160969/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 263, 11, 272, 222],⟨areaIndex (1,3,9),true,(145393/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[301, 279, 293, 13, 44],⟨areaIndex (2,4,8),true,(70607/500000)⟩⟩, .regular ⟨.polynomial 51,[294, 49, 15, 280, 45],⟨areaIndex (4,8,9),true,(106479/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[274, 266, 3, 268, 44],⟨areaIndex (2,3,4),true,(161511/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 267, 17, 276, 229],⟨areaIndex (0,3,9),true,(211187/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[277, 11, 13, 268, 230],⟨areaIndex (3,5,9),true,(211691/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 294, 269, 8, 278, 20, 231],⟨areaIndex (0,3,7),true,(181983/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[270, 23, 7, 64, 279, 299, 229],⟨areaIndex (0,8,9),true,(47709/250000)⟩⟩, .regular ⟨.polynomial 39,[271, 294, 8, 289, 280, 287, 230],⟨areaIndex (1,7,9),true,(105451/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 7, 271, 309, 299, 5, 48],⟨areaIndex (0,3,8),true,(27849/250000)⟩⟩, .regular ⟨.polynomial 40,[275, 48, 4, 31, 273, 279, 51],⟨areaIndex (2,3,7),true,(105197/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(105197/1000000)⟩, ⟨areaIndex (0,3,8),true,(27849/250000)⟩, ⟨areaIndex (1,7,9),true,(105451/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(47709/250000)⟩, ⟨areaIndex (0,3,7),true,(181983/1000000)⟩, ⟨areaIndex (3,5,9),true,(211691/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(211187/1000000)⟩, ⟨areaIndex (2,3,4),true,(161511/1000000)⟩, ⟨areaIndex (4,8,9),true,(106479/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70607/500000)⟩, ⟨areaIndex (1,3,9),true,(145393/1000000)⟩, ⟨areaIndex (2,4,9),true,(160969/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[7, 64, 274, 280, 283, 18, 236],⟨areaIndex (3,5,7),true,(46081/250000)⟩⟩, .regular ⟨.polynomial 42,[275, 21, 12, 274, 284, 272, 234],⟨areaIndex (5,8,9),true,(176121/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[284, 301, 307, 51, 18, 65, 264],⟨areaIndex (5,7,9),true,(108617/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 0, 279, 52, 285, 34, 237],⟨areaIndex (4,7,9),true,(36593/200000)⟩⟩,
   .regular ⟨.polynomial 45,[40, 8, 296],⟨areaIndex (0,1,3),true,(408289/1000000)⟩⟩, .regular ⟨.polynomial 55,[18, 304, 54],⟨areaIndex (0,2,9),true,(154451/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 309, 281],⟨areaIndex (0,3,4),true,(74349/250000)⟩⟩, .regular ⟨.polynomial 46,[310, 10, 15],⟨areaIndex (0,4,9),true,(78063/200000)⟩⟩,
   .regular ⟨.polynomial 47,[298, 10, 4],⟨areaIndex (1,4,9),true,(47677/125000)⟩⟩, .regular ⟨.polynomial 12,[289, 58, 6],⟨areaIndex (2,5,9),true,(323021/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(175651/250000)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (0,3,4),false,(591711/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(591711/1000000)⟩, ⟨areaIndex (0,1,3),false,(175651/250000)⟩, ⟨areaIndex (2,5,9),true,(323021/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(47677/125000)⟩, ⟨areaIndex (0,4,9),true,(78063/200000)⟩, ⟨areaIndex (0,3,4),true,(74349/250000)⟩,
   ⟨areaIndex (0,2,9),true,(154451/500000)⟩, ⟨areaIndex (0,1,3),true,(408289/1000000)⟩, ⟨areaIndex (4,7,9),true,(36593/200000)⟩,
   ⟨areaIndex (5,7,9),true,(108617/1000000)⟩, ⟨areaIndex (5,8,9),true,(176121/1000000)⟩, ⟨areaIndex (3,5,7),true,(46081/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 14,[34],⟨areaIndex (0,1,4),false,(166993/250000)⟩⟩, .regular ⟨.polynomial 14,[41],⟨areaIndex (1,3,4),false,(609357/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(676979/1000000)⟩⟩, .regular ⟨.polynomial 48,[27],⟨areaIndex (1,2,5),true,(73181/500000)⟩⟩,
   .regular ⟨.polynomial 18,[23],⟨areaIndex (2,4,5),false,(838489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 309, 21, 53, 11, 312, 300],⟨areaIndex (2,7,9),true,(121577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 307, 321, 52, 5],⟨areaIndex (0,1,8),false,(120493/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 308, 322, 53, 286, 276],⟨areaIndex (1,2,8),false,(649881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 309, 323, 54, 331, 43],⟨areaIndex (2,4,8),true,(141441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 310, 324, 55, 37, 5, 4],⟨areaIndex (2,5,8),false,(2847/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[9, 311, 325, 56, 28, 32, 296],⟨areaIndex (3,8,9),true,(116749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 312, 326, 57, 15, 14],⟨areaIndex (4,8,9),true,(53723/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(53723/500000)⟩, ⟨areaIndex (3,8,9),true,(116749/1000000)⟩, ⟨areaIndex (2,5,8),false,(2847/5000)⟩,
   ⟨areaIndex (2,4,8),true,(141441/1000000)⟩, ⟨areaIndex (1,2,8),false,(649881/1000000)⟩, ⟨areaIndex (0,1,8),false,(120493/250000)⟩,
   ⟨areaIndex (2,7,9),true,(121577/1000000)⟩, ⟨areaIndex (2,4,5),false,(838489/1000000)⟩, ⟨areaIndex (1,2,5),true,(73181/500000)⟩,
   ⟨areaIndex (4,5,9),false,(676979/1000000)⟩, ⟨areaIndex (1,3,4),false,(609357/1000000)⟩, ⟨areaIndex (0,1,4),false,(166993/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[288, 26, 323, 60, 17, 46, 298],⟨areaIndex (3,4,7),true,(73239/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[289, 27, 324, 61, 26, 46, 2],⟨areaIndex (3,7,8),true,(136053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[40, 26, 30, 39, 327, 46, 299],⟨areaIndex (5,7,8),true,(35127/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[64, 297, 57, 330, 285, 60],⟨areaIndex (0,5,8),false,(77637/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[8, 306, 316, 325, 341, 44, 329],⟨areaIndex (0,5,7),true,(47673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 4, 319, 321, 16, 17],⟨areaIndex (0,4,7),false,(138597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[264, 29, 310, 30, 346, 25, 343],⟨areaIndex (0,1,7),true,(33417/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 49, 311, 63, 342, 47],⟨areaIndex (0,2,7),true,(18941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 303, 52, 11, 348, 60, 345],⟨areaIndex (0,1,8),true,(208553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[11, 6, 311, 313, 294, 5],⟨areaIndex (0,5,7),false,(124779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 7, 312, 314, 316, 13],⟨areaIndex (2,4,7),true,(34113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 8, 313, 315, 318, 40, 12],⟨areaIndex (3,7,9),true,(14533/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(14533/125000)⟩, ⟨areaIndex (2,4,7),true,(34113/250000)⟩, ⟨areaIndex (0,5,7),false,(124779/200000)⟩,
   ⟨areaIndex (0,1,8),true,(208553/1000000)⟩, ⟨areaIndex (0,2,7),true,(18941/200000)⟩, ⟨areaIndex (0,1,7),true,(33417/250000)⟩,
   ⟨areaIndex (0,4,7),false,(138597/250000)⟩, ⟨areaIndex (0,5,7),true,(47673/500000)⟩, ⟨areaIndex (0,5,8),false,(77637/125000)⟩,
   ⟨areaIndex (5,7,8),true,(35127/250000)⟩, ⟨areaIndex (3,7,8),true,(136053/1000000)⟩, ⟨areaIndex (3,4,7),true,(73239/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 34, 12, 307, 61, 7, 335],⟨areaIndex (0,7,8),true,(158353/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 41, 329],⟨areaIndex (0,1,3),true,(408651/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 341, 327],⟨areaIndex (0,1,4),true,(394553/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 2, 317],⟨areaIndex (0,2,8),true,(173029/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 339, 22],⟨areaIndex (0,2,9),true,(154641/500000)⟩⟩, .regular ⟨.polynomial 22,[344, 4, 311],⟨areaIndex (0,4,7),true,(344353/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[345, 45, 18],⟨areaIndex (0,4,9),true,(195641/500000)⟩⟩, .regular ⟨.polynomial 23,[340, 333, 8],⟨areaIndex (1,2,4),true,(80613/250000)⟩⟩,
   .regular ⟨.polynomial 24,[336, 334, 19],⟨areaIndex (1,3,4),true,(166239/500000)⟩⟩, .regular ⟨.polynomial 25,[337, 333, 19],⟨areaIndex (1,3,8),true,(322053/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[326, 324, 19],⟨areaIndex (2,5,8),true,(81627/250000)⟩⟩, .regular ⟨.polynomial 27,[327, 29, 44],⟨areaIndex (2,5,9),true,(161597/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(161597/500000)⟩, ⟨areaIndex (2,5,8),true,(81627/250000)⟩, ⟨areaIndex (1,3,8),true,(322053/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(166239/500000)⟩, ⟨areaIndex (1,2,4),true,(80613/250000)⟩, ⟨areaIndex (0,4,9),true,(195641/500000)⟩,
   ⟨areaIndex (0,4,7),true,(344353/1000000)⟩, ⟨areaIndex (0,2,9),true,(154641/500000)⟩, ⟨areaIndex (0,2,8),true,(173029/500000)⟩,
   ⟨areaIndex (0,1,4),true,(394553/1000000)⟩, ⟨areaIndex (0,1,3),true,(408651/1000000)⟩, ⟨areaIndex (0,7,8),true,(158353/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 28,[319, 318, 21],⟨areaIndex (4,5,7),true,(81627/250000)⟩⟩, .regular ⟨.polynomial 56,[320, 25, 47],⟨areaIndex (4,5,9),true,(376567/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[366, 355, 363, 361, 37],⟨areaIndex (0,2,5),true,(109571/1000000)⟩⟩, .regular ⟨.polynomial 53,[13, 352, 364, 52, 32],⟨areaIndex (0,3,5),true,(50173/500000)⟩⟩,
   .regular ⟨.polynomial 54,[363, 332, 1, 17, 35],⟨areaIndex (0,2,7),true,(18961/200000)⟩⟩, .regular ⟨.polynomial 30,[9, 336, 348, 60, 289],⟨areaIndex (1,2,3),true,(73543/500000)⟩⟩,
   .regular ⟨.polynomial 31,[61, 6, 337, 336, 288],⟨areaIndex (2,4,9),true,(32383/200000)⟩⟩, .regular ⟨.polynomial 32,[1, 329, 10, 338, 288],⟨areaIndex (1,3,9),true,(145749/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[367, 345, 359, 12, 43],⟨areaIndex (2,4,8),true,(141517/1000000)⟩⟩, .regular ⟨.polynomial 51,[360, 48, 14, 346, 44],⟨areaIndex (4,8,9),true,(5379/50000)⟩⟩,
   .regular ⟨.polynomial 34,[340, 332, 3, 334, 43],⟨areaIndex (2,3,4),true,(162067/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 333, 16, 342, 295],⟨areaIndex (0,3,9),true,(53229/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(53229/250000)⟩, ⟨areaIndex (2,3,4),true,(162067/1000000)⟩, ⟨areaIndex (4,8,9),true,(5379/50000)⟩,
   ⟨areaIndex (2,4,8),true,(141517/1000000)⟩, ⟨areaIndex (1,3,9),true,(145749/1000000)⟩, ⟨areaIndex (2,4,9),true,(32383/200000)⟩,
   ⟨areaIndex (1,2,3),true,(73543/500000)⟩, ⟨areaIndex (0,2,7),true,(18961/200000)⟩, ⟨areaIndex (0,3,5),true,(50173/500000)⟩,
   ⟨areaIndex (0,2,5),true,(109571/1000000)⟩, ⟨areaIndex (4,5,9),true,(376567/1000000)⟩, ⟨areaIndex (4,5,7),true,(81627/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 57,[343, 10, 12, 334, 296],⟨areaIndex (3,5,9),true,(3323/15625)⟩⟩, .regular ⟨.polynomial 36,[2, 360, 335, 8, 344, 19, 297],⟨areaIndex (0,3,7),true,(7309/40000)⟩⟩,
   .regular ⟨.polynomial 37,[336, 22, 7, 63, 345, 365, 295],⟨areaIndex (0,8,9),true,(96191/500000)⟩⟩, .regular ⟨.polynomial 39,[337, 360, 8, 355, 346, 353, 296],⟨areaIndex (1,7,9),true,(52869/500000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 7, 337, 375, 365, 5, 47],⟨areaIndex (0,3,8),true,(22377/200000)⟩⟩, .regular ⟨.polynomial 40,[341, 47, 4, 30, 339, 345, 50],⟨areaIndex (2,3,7),true,(105747/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 63, 340, 346, 349, 17, 302],⟨areaIndex (3,5,7),true,(2891/15625)⟩⟩, .regular ⟨.polynomial 42,[341, 20, 12, 340, 350, 338, 300],⟨areaIndex (5,8,9),true,(88353/500000)⟩⟩,
   .regular ⟨.polynomial 43,[350, 367, 373, 50, 17, 64, 330],⟨areaIndex (5,7,9),true,(54389/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 0, 345, 51, 351, 33, 303],⟨areaIndex (4,7,9),true,(183407/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[39, 8, 362],⟨areaIndex (0,1,3),true,(409393/1000000)⟩⟩, .regular ⟨.polynomial 58,[333, 64, 304],⟨areaIndex (0,2,3),false,(890181/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(890181/1000000)⟩, ⟨areaIndex (0,1,3),true,(409393/1000000)⟩, ⟨areaIndex (4,7,9),true,(183407/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(54389/500000)⟩, ⟨areaIndex (5,8,9),true,(88353/500000)⟩, ⟨areaIndex (3,5,7),true,(2891/15625)⟩,
   ⟨areaIndex (2,3,7),true,(105747/1000000)⟩, ⟨areaIndex (0,3,8),true,(22377/200000)⟩, ⟨areaIndex (1,7,9),true,(52869/500000)⟩,
   ⟨areaIndex (0,8,9),true,(96191/500000)⟩, ⟨areaIndex (0,3,7),true,(7309/40000)⟩, ⟨areaIndex (3,5,9),true,(3323/15625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 55,[19, 371, 54],⟨areaIndex (0,2,9),true,(154691/500000)⟩⟩, .regular ⟨.polynomial 10,[8, 376, 348],⟨areaIndex (0,3,4),true,(59577/200000)⟩⟩,
   .regular ⟨.polynomial 46,[377, 11, 16],⟨areaIndex (0,4,9),true,(196481/500000)⟩⟩, .regular ⟨.polynomial 47,[365, 11, 5],⟨areaIndex (1,4,9),true,(76429/200000)⟩⟩,
   .regular ⟨.polynomial 12,[356, 58, 7],⟨areaIndex (2,5,9),true,(64671/200000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(140423/200000)⟩⟩,
   .regular ⟨.polynomial 13,[7],⟨areaIndex (0,3,4),false,(590607/1000000)⟩⟩, .regular ⟨.polynomial 14,[34],⟨areaIndex (0,1,4),false,(333761/500000)⟩⟩,
   .regular ⟨.polynomial 14,[41],⟨areaIndex (1,3,4),false,(605447/1000000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(135329/200000)⟩⟩,
   .regular ⟨.polynomial 48,[28],⟨areaIndex (1,2,5),true,(73543/500000)⟩⟩, .regular ⟨.polynomial 18,[24],⟨areaIndex (2,4,5),false,(837933/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(837933/1000000)⟩, ⟨areaIndex (1,2,5),true,(73543/500000)⟩, ⟨areaIndex (4,5,9),false,(135329/200000)⟩,
   ⟨areaIndex (1,3,4),false,(605447/1000000)⟩, ⟨areaIndex (0,1,4),false,(333761/500000)⟩, ⟨areaIndex (0,3,4),false,(590607/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(140423/200000)⟩, ⟨areaIndex (2,5,9),true,(64671/200000)⟩, ⟨areaIndex (1,4,9),true,(76429/200000)⟩,
   ⟨areaIndex (0,4,9),true,(196481/500000)⟩, ⟨areaIndex (0,3,4),true,(59577/200000)⟩, ⟨areaIndex (0,2,9),true,(154691/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 376, 22, 53, 11, 379, 367],⟨areaIndex (2,7,9),true,(121661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 374, 388, 52, 5],⟨areaIndex (0,1,8),false,(240761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 375, 389, 53, 353, 343],⟨areaIndex (1,2,8),false,(162449/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 376, 390, 54, 398, 43],⟨areaIndex (2,4,8),true,(141613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 377, 391, 55, 37, 5, 4],⟨areaIndex (2,5,8),false,(142173/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[9, 378, 392, 56, 29, 33, 363],⟨areaIndex (3,8,9),true,(23411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 379, 393, 57, 15, 14],⟨areaIndex (4,8,9),true,(26997/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[355, 27, 390, 60, 17, 46, 365],⟨areaIndex (3,4,7),true,(18333/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[356, 28, 391, 61, 27, 46, 2],⟨areaIndex (3,7,8),true,(68301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[21, 27, 31, 40, 394, 46, 366],⟨areaIndex (5,7,8),true,(140931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[64, 364, 57, 397, 352, 60],⟨areaIndex (0,5,8),false,(77531/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[8, 373, 383, 392, 408, 44, 396],⟨areaIndex (0,5,7),true,(95371/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(95371/1000000)⟩, ⟨areaIndex (0,5,8),false,(77531/125000)⟩, ⟨areaIndex (5,7,8),true,(140931/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(68301/500000)⟩, ⟨areaIndex (3,4,7),true,(18333/125000)⟩, ⟨areaIndex (4,8,9),true,(26997/250000)⟩,
   ⟨areaIndex (3,8,9),true,(23411/200000)⟩, ⟨areaIndex (2,5,8),false,(142173/250000)⟩, ⟨areaIndex (2,4,8),true,(141613/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(162449/250000)⟩, ⟨areaIndex (0,1,8),false,(240761/500000)⟩, ⟨areaIndex (2,7,9),true,(121661/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 4, 386, 388, 16, 17],⟨areaIndex (0,4,7),false,(553173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[331, 30, 377, 31, 413, 26, 410],⟨areaIndex (0,1,7),true,(13381/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 49, 378, 63, 409, 47],⟨areaIndex (0,2,7),true,(23717/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 370, 52, 11, 415, 60, 412],⟨areaIndex (0,1,8),true,(105251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[11, 6, 378, 380, 361, 5],⟨areaIndex (0,5,7),false,(623567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 7, 379, 381, 383, 13],⟨areaIndex (2,4,7),true,(2733/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 8, 380, 382, 385, 41, 12],⟨areaIndex (3,7,9),true,(14563/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 35, 12, 374, 61, 7, 402],⟨areaIndex (0,7,8),true,(159019/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 42, 396],⟨areaIndex (0,1,3),true,(81907/200000)⟩⟩, .regular ⟨.polynomial 19,[5, 408, 394],⟨areaIndex (0,1,4),true,(198251/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 2, 384],⟨areaIndex (0,2,8),true,(346887/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 406, 22],⟨areaIndex (0,2,9),true,(309529/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(309529/1000000)⟩, ⟨areaIndex (0,2,8),true,(346887/1000000)⟩, ⟨areaIndex (0,1,4),true,(198251/500000)⟩,
   ⟨areaIndex (0,1,3),true,(81907/200000)⟩, ⟨areaIndex (0,7,8),true,(159019/1000000)⟩, ⟨areaIndex (3,7,9),true,(14563/125000)⟩,
   ⟨areaIndex (2,4,7),true,(2733/20000)⟩, ⟨areaIndex (0,5,7),false,(623567/1000000)⟩, ⟨areaIndex (0,1,8),true,(105251/500000)⟩,
   ⟨areaIndex (0,2,7),true,(23717/250000)⟩, ⟨areaIndex (0,1,7),true,(13381/100000)⟩, ⟨areaIndex (0,4,7),false,(553173/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[411, 4, 378],⟨areaIndex (0,4,7),true,(345019/1000000)⟩⟩, .regular ⟨.polynomial 49,[412, 46, 18],⟨areaIndex (0,4,9),true,(39337/100000)⟩⟩,
   .regular ⟨.polynomial 23,[407, 400, 8],⟨areaIndex (1,2,4),true,(6453/20000)⟩⟩, .regular ⟨.polynomial 24,[403, 401, 19],⟨areaIndex (1,3,4),true,(41583/125000)⟩⟩,
   .regular ⟨.polynomial 25,[404, 400, 19],⟨areaIndex (1,3,8),true,(161301/500000)⟩⟩, .regular ⟨.polynomial 26,[393, 391, 19],⟨areaIndex (2,5,8),true,(326931/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[394, 29, 45],⟨areaIndex (2,5,9),true,(323439/1000000)⟩⟩, .regular ⟨.polynomial 28,[386, 385, 21],⟨areaIndex (4,5,7),true,(326931/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[387, 25, 48],⟨areaIndex (4,5,9),true,(188847/500000)⟩⟩, .regular ⟨.polynomial 29,[433, 422, 430, 428, 37],⟨areaIndex (0,2,5),true,(21929/200000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 419, 431, 53, 32],⟨areaIndex (0,3,5),true,(20141/200000)⟩⟩, .regular ⟨.polynomial 54,[430, 399, 1, 17, 35],⟨areaIndex (0,2,7),true,(47453/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(47453/500000)⟩, ⟨areaIndex (0,3,5),true,(20141/200000)⟩, ⟨areaIndex (0,2,5),true,(21929/200000)⟩,
   ⟨areaIndex (4,5,9),true,(188847/500000)⟩, ⟨areaIndex (4,5,7),true,(326931/1000000)⟩, ⟨areaIndex (2,5,9),true,(323439/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(326931/1000000)⟩, ⟨areaIndex (1,3,8),true,(161301/500000)⟩, ⟨areaIndex (1,3,4),true,(41583/125000)⟩,
   ⟨areaIndex (1,2,4),true,(6453/20000)⟩, ⟨areaIndex (0,4,9),true,(39337/100000)⟩, ⟨areaIndex (0,4,7),true,(345019/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 30,[9, 403, 415, 61, 356],⟨areaIndex (1,2,3),true,(29463/200000)⟩⟩, .regular ⟨.polynomial 31,[62, 6, 404, 403, 355],⟨areaIndex (2,4,9),true,(8111/50000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 396, 10, 405, 355],⟨areaIndex (1,3,9),true,(1167/8000)⟩⟩, .regular ⟨.polynomial 5,[434, 412, 426, 12, 43],⟨areaIndex (2,4,8),true,(3541/25000)⟩⟩,
   .regular ⟨.polynomial 51,[427, 48, 14, 413, 44],⟨areaIndex (4,8,9),true,(21609/200000)⟩⟩, .regular ⟨.polynomial 34,[407, 399, 3, 401, 43],⟨areaIndex (2,3,4),true,(162273/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 400, 16, 409, 362],⟨areaIndex (0,3,9),true,(106813/500000)⟩⟩, .regular ⟨.polynomial 57,[410, 10, 12, 401, 363],⟨areaIndex (3,5,9),true,(213089/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 427, 402, 8, 411, 19, 364],⟨areaIndex (0,3,7),true,(9151/50000)⟩⟩, .regular ⟨.polynomial 37,[403, 22, 7, 64, 412, 432, 362],⟨areaIndex (0,8,9),true,(48251/250000)⟩⟩,
   .regular ⟨.polynomial 39,[404, 427, 8, 422, 413, 420, 363],⟨areaIndex (1,7,9),true,(105831/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 7, 404, 442, 432, 5, 47],⟨areaIndex (0,3,8),true,(56029/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(56029/500000)⟩, ⟨areaIndex (1,7,9),true,(105831/1000000)⟩, ⟨areaIndex (0,8,9),true,(48251/250000)⟩,
   ⟨areaIndex (0,3,7),true,(9151/50000)⟩, ⟨areaIndex (3,5,9),true,(213089/1000000)⟩, ⟨areaIndex (0,3,9),true,(106813/500000)⟩,
   ⟨areaIndex (2,3,4),true,(162273/1000000)⟩, ⟨areaIndex (4,8,9),true,(21609/200000)⟩, ⟨areaIndex (2,4,8),true,(3541/25000)⟩,
   ⟨areaIndex (1,3,9),true,(1167/8000)⟩, ⟨areaIndex (2,4,9),true,(8111/50000)⟩, ⟨areaIndex (1,2,3),true,(29463/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 40,[408, 47, 4, 30, 406, 412, 50],⟨areaIndex (2,3,7),true,(5299/50000)⟩⟩, .regular ⟨.polynomial 41,[7, 64, 407, 413, 416, 17, 369],⟨areaIndex (3,5,7),true,(185311/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[408, 20, 12, 407, 417, 405, 367],⟨areaIndex (5,8,9),true,(5529/31250)⟩⟩, .regular ⟨.polynomial 43,[417, 434, 440, 50, 17, 65, 397],⟨areaIndex (5,7,9),true,(108857/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 0, 412, 51, 418, 33, 370],⟨areaIndex (4,7,9),true,(183719/1000000)⟩⟩, .regular ⟨.polynomial 45,[39, 8, 429],⟨areaIndex (0,1,3),true,(40983/100000)⟩⟩,
   .regular ⟨.polynomial 58,[400, 64, 371],⟨areaIndex (0,2,3),false,(222423/250000)⟩⟩, .regular ⟨.polynomial 55,[19, 438, 54],⟨areaIndex (0,2,9),true,(309567/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 443, 415],⟨areaIndex (0,3,4),true,(149029/500000)⟩⟩, .regular ⟨.polynomial 46,[444, 11, 16],⟨areaIndex (0,4,9),true,(394049/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[432, 11, 5],⟨areaIndex (1,4,9),true,(7651/20000)⟩⟩, .regular ⟨.polynomial 12,[423, 58, 7],⟨areaIndex (2,5,9),true,(161759/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(161759/500000)⟩, ⟨areaIndex (1,4,9),true,(7651/20000)⟩, ⟨areaIndex (0,4,9),true,(394049/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(149029/500000)⟩, ⟨areaIndex (0,2,9),true,(309567/1000000)⟩, ⟨areaIndex (0,2,3),false,(222423/250000)⟩,
   ⟨areaIndex (0,1,3),true,(40983/100000)⟩, ⟨areaIndex (4,7,9),true,(183719/1000000)⟩, ⟨areaIndex (5,7,9),true,(108857/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(5529/31250)⟩, ⟨areaIndex (3,5,7),true,(185311/1000000)⟩, ⟨areaIndex (2,3,7),true,(5299/50000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(350971/500000)⟩⟩, .regular ⟨.polynomial 13,[7],⟨areaIndex (0,3,4),false,(59017/100000)⟩⟩,
   .regular ⟨.polynomial 14,[34],⟨areaIndex (0,1,4),false,(83417/125000)⟩⟩, .regular ⟨.polynomial 14,[41],⟨areaIndex (1,3,4),false,(301749/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(338241/500000)⟩⟩, .regular ⟨.polynomial 48,[28],⟨areaIndex (1,2,5),true,(29463/200000)⟩⟩,
   .regular ⟨.polynomial 18,[24],⟨areaIndex (2,4,5),false,(837727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 443, 22, 53, 11, 446, 434],⟨areaIndex (2,7,9),true,(30423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 441, 455, 52, 5],⟨areaIndex (0,1,8),false,(60167/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 442, 456, 53, 420, 410],⟨areaIndex (1,2,8),false,(4061/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 443, 457, 54, 465, 43],⟨areaIndex (2,4,8),true,(1771/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 444, 458, 55, 37, 5, 4],⟨areaIndex (2,5,8),false,(284213/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(284213/500000)⟩, ⟨areaIndex (2,4,8),true,(1771/12500)⟩, ⟨areaIndex (1,2,8),false,(4061/6250)⟩,
   ⟨areaIndex (0,1,8),false,(60167/125000)⟩, ⟨areaIndex (2,7,9),true,(30423/250000)⟩, ⟨areaIndex (2,4,5),false,(837727/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(29463/200000)⟩, ⟨areaIndex (4,5,9),false,(338241/500000)⟩, ⟨areaIndex (1,3,4),false,(301749/500000)⟩,
   ⟨areaIndex (0,1,4),false,(83417/125000)⟩, ⟨areaIndex (0,3,4),false,(59017/100000)⟩, ⟨areaIndex (0,1,3),false,(350971/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[9, 445, 459, 56, 29, 33, 430],⟨areaIndex (3,8,9),true,(117179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 446, 460, 57, 15, 14],⟨areaIndex (4,8,9),true,(54113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[422, 27, 457, 60, 17, 46, 432],⟨areaIndex (3,4,7),true,(146731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[423, 28, 458, 61, 27, 46, 2],⟨areaIndex (3,7,8),true,(136811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[21, 27, 31, 40, 461, 46, 433],⟨areaIndex (5,7,8),true,(70561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[64, 431, 57, 464, 419, 60],⟨areaIndex (0,5,8),false,(619851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[65, 432, 58, 465, 35, 436, 59],⟨areaIndex (3,8,9),true,(117231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[9, 441, 451, 460, 476, 45, 464],⟨areaIndex (0,5,7),true,(47691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 5, 454, 456, 17, 18],⟨areaIndex (0,4,7),false,(17269/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[399, 31, 445, 32, 481, 27, 478],⟨areaIndex (0,1,7),true,(133867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[15, 50, 446, 64, 477, 48],⟨areaIndex (0,2,7),true,(94929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[16, 438, 53, 12, 483, 61, 480],⟨areaIndex (0,1,8),true,(52861/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(52861/250000)⟩, ⟨areaIndex (0,2,7),true,(94929/1000000)⟩, ⟨areaIndex (0,1,7),true,(133867/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(17269/31250)⟩, ⟨areaIndex (0,5,7),true,(47691/500000)⟩, ⟨areaIndex (3,8,9),true,(117231/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(619851/1000000)⟩, ⟨areaIndex (5,7,8),true,(70561/500000)⟩, ⟨areaIndex (3,7,8),true,(136811/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(146731/1000000)⟩, ⟨areaIndex (4,8,9),true,(54113/500000)⟩, ⟨areaIndex (3,8,9),true,(117179/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[12, 7, 446, 448, 429, 6],⟨areaIndex (0,5,7),false,(62343/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[13, 8, 447, 449, 451, 14],⟨areaIndex (2,4,7),true,(5469/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[14, 9, 448, 450, 453, 42, 7],⟨areaIndex (3,7,9),true,(29153/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[22, 36, 13, 442, 62, 7, 470],⟨areaIndex (0,7,8),true,(79647/500000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 43, 464],⟨areaIndex (0,1,3),true,(409887/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 476, 462],⟨areaIndex (0,1,4),true,(99361/250000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 2, 452],⟨areaIndex (0,2,8),true,(347223/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 474, 23],⟨areaIndex (0,2,9),true,(309621/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[479, 4, 446],⟨areaIndex (0,4,7),true,(172647/500000)⟩⟩, .regular ⟨.polynomial 49,[480, 47, 19],⟨areaIndex (0,4,9),true,(39423/100000)⟩⟩,
   .regular ⟨.polynomial 23,[475, 468, 8],⟨areaIndex (1,2,4),true,(12909/40000)⟩⟩, .regular ⟨.polynomial 24,[471, 469, 20],⟨areaIndex (1,3,4),true,(332731/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(332731/1000000)⟩, ⟨areaIndex (1,2,4),true,(12909/40000)⟩, ⟨areaIndex (0,4,9),true,(39423/100000)⟩,
   ⟨areaIndex (0,4,7),true,(172647/500000)⟩, ⟨areaIndex (0,2,9),true,(309621/1000000)⟩, ⟨areaIndex (0,2,8),true,(347223/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(99361/250000)⟩, ⟨areaIndex (0,1,3),true,(409887/1000000)⟩, ⟨areaIndex (0,7,8),true,(79647/500000)⟩,
   ⟨areaIndex (3,7,9),true,(29153/250000)⟩, ⟨areaIndex (2,4,7),true,(5469/40000)⟩, ⟨areaIndex (0,5,7),false,(62343/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 25,[472, 468, 20],⟨areaIndex (1,3,8),true,(322811/1000000)⟩⟩, .regular ⟨.polynomial 26,[461, 459, 20],⟨areaIndex (2,5,8),true,(163561/500000)⟩⟩,
   .regular ⟨.polynomial 27,[462, 30, 46],⟨areaIndex (2,5,9),true,(323549/1000000)⟩⟩, .regular ⟨.polynomial 28,[454, 453, 22],⟨areaIndex (4,5,7),true,(163561/500000)⟩⟩,
   .regular ⟨.polynomial 56,[455, 26, 49],⟨areaIndex (4,5,9),true,(189077/500000)⟩⟩, .regular ⟨.polynomial 29,[501, 490, 498, 496, 38],⟨areaIndex (0,2,5),true,(27419/250000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 487, 499, 54, 33],⟨areaIndex (0,3,5),true,(50423/500000)⟩⟩, .regular ⟨.polynomial 54,[498, 467, 1, 17, 36],⟨areaIndex (0,2,7),true,(2967/31250)⟩⟩,
   .regular ⟨.polynomial 30,[9, 471, 483, 62, 424],⟨areaIndex (1,2,3),true,(147401/1000000)⟩⟩, .regular ⟨.polynomial 31,[63, 6, 472, 471, 423],⟨areaIndex (2,4,9),true,(162337/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[64, 38, 473, 20, 426],⟨areaIndex (2,3,7),true,(106087/1000000)⟩⟩, .regular ⟨.polynomial 5,[502, 480, 494, 12, 44],⟨areaIndex (2,4,8),true,(14169/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(14169/100000)⟩, ⟨areaIndex (2,3,7),true,(106087/1000000)⟩, ⟨areaIndex (2,4,9),true,(162337/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(147401/1000000)⟩, ⟨areaIndex (0,2,7),true,(2967/31250)⟩, ⟨areaIndex (0,3,5),true,(50423/500000)⟩,
   ⟨areaIndex (0,2,5),true,(27419/250000)⟩, ⟨areaIndex (4,5,9),true,(189077/500000)⟩, ⟨areaIndex (4,5,7),true,(163561/500000)⟩,
   ⟨areaIndex (2,5,9),true,(323549/1000000)⟩, ⟨areaIndex (2,5,8),true,(163561/500000)⟩, ⟨areaIndex (1,3,8),true,(322811/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 51,[495, 49, 14, 481, 45],⟨areaIndex (4,8,9),true,(27063/250000)⟩⟩, .regular ⟨.polynomial 34,[475, 467, 3, 469, 44],⟨areaIndex (2,3,4),true,(4059/25000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 468, 16, 477, 430],⟨areaIndex (0,3,9),true,(42783/200000)⟩⟩, .regular ⟨.polynomial 57,[478, 10, 12, 469, 431],⟨areaIndex (3,5,9),true,(106631/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 495, 470, 8, 479, 19, 432],⟨areaIndex (0,3,7),true,(91571/500000)⟩⟩, .regular ⟨.polynomial 37,[471, 22, 7, 65, 480, 500, 430],⟨areaIndex (0,8,9),true,(193241/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[472, 495, 8, 490, 481, 488, 431],⟨areaIndex (1,7,9),true,(105867/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 7, 472, 510, 500, 5, 48],⟨areaIndex (0,3,8),true,(897/8000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 64, 474, 480, 483, 16, 436],⟨areaIndex (3,5,7),true,(92721/500000)⟩⟩, .regular ⟨.polynomial 42,[475, 19, 11, 474, 484, 472, 434],⟨areaIndex (5,8,9),true,(177021/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[484, 501, 507, 50, 16, 65, 464],⟨areaIndex (5,7,9),true,(21781/200000)⟩⟩, .regular ⟨.polynomial 44,[9, 0, 479, 51, 485, 32, 437],⟨areaIndex (4,7,9),true,(183859/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(183859/1000000)⟩, ⟨areaIndex (5,7,9),true,(21781/200000)⟩, ⟨areaIndex (5,8,9),true,(177021/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(92721/500000)⟩, ⟨areaIndex (0,3,8),true,(897/8000)⟩, ⟨areaIndex (1,7,9),true,(105867/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(193241/1000000)⟩, ⟨areaIndex (0,3,7),true,(91571/500000)⟩, ⟨areaIndex (3,5,9),true,(106631/500000)⟩,
   ⟨areaIndex (0,3,9),true,(42783/200000)⟩, ⟨areaIndex (2,3,4),true,(4059/25000)⟩, ⟨areaIndex (4,8,9),true,(27063/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 45,[38, 7, 496],⟨areaIndex (0,1,3),true,(410009/1000000)⟩⟩, .regular ⟨.polynomial 58,[467, 64, 438],⟨areaIndex (0,2,3),false,(889519/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 505, 54],⟨areaIndex (0,2,9),true,(77409/250000)⟩⟩, .regular ⟨.polynomial 10,[7, 510, 482],⟨areaIndex (0,3,4),true,(477/1600)⟩⟩,
   .regular ⟨.polynomial 46,[511, 10, 15],⟨areaIndex (0,4,9),true,(394493/1000000)⟩⟩, .regular ⟨.polynomial 47,[499, 10, 5],⟨areaIndex (1,4,9),true,(191363/500000)⟩⟩,
   .regular ⟨.polynomial 12,[490, 58, 7],⟨areaIndex (2,5,9),true,(323597/1000000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(1123/1600)⟩⟩,
   .regular ⟨.polynomial 13,[7],⟨areaIndex (0,3,4),false,(589991/1000000)⟩⟩, .regular ⟨.polynomial 14,[33],⟨areaIndex (0,1,4),false,(667269/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[40],⟨areaIndex (1,3,4),false,(150639/250000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(676403/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(676403/1000000)⟩, ⟨areaIndex (1,3,4),false,(150639/250000)⟩, ⟨areaIndex (0,1,4),false,(667269/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(589991/1000000)⟩, ⟨areaIndex (0,1,3),false,(1123/1600)⟩, ⟨areaIndex (2,5,9),true,(323597/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(191363/500000)⟩, ⟨areaIndex (0,4,9),true,(394493/1000000)⟩, ⟨areaIndex (0,3,4),true,(477/1600)⟩,
   ⟨areaIndex (0,2,9),true,(77409/250000)⟩, ⟨areaIndex (0,2,3),false,(889519/1000000)⟩, ⟨areaIndex (0,1,3),true,(410009/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 48,[27],⟨areaIndex (1,2,5),true,(147401/1000000)⟩⟩, .regular ⟨.polynomial 18,[23],⟨areaIndex (2,4,5),false,(20941/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 510, 21, 52, 11, 513, 501],⟨areaIndex (2,7,9),true,(15213/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 508, 522, 51, 5],⟨areaIndex (0,1,8),false,(481269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 509, 523, 52, 487, 477],⟨areaIndex (1,2,8),false,(162437/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 510, 524, 53, 532, 42],⟨areaIndex (2,4,8),true,(28341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 511, 525, 54, 36, 5, 4],⟨areaIndex (2,5,8),false,(1776/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 512, 526, 55, 14, 13],⟨areaIndex (4,8,9),true,(27081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[488, 25, 523, 58, 16, 44, 498],⟨areaIndex (3,4,7),true,(36689/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[489, 26, 524, 59, 25, 44, 62],⟨areaIndex (3,7,8),true,(34223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 35, 29, 38, 527, 44, 499],⟨areaIndex (5,7,8),true,(141203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[62, 497, 55, 530, 485, 58],⟨areaIndex (0,5,8),false,(154917/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(154917/250000)⟩, ⟨areaIndex (5,7,8),true,(141203/1000000)⟩, ⟨areaIndex (3,7,8),true,(34223/250000)⟩,
   ⟨areaIndex (3,4,7),true,(36689/250000)⟩, ⟨areaIndex (4,8,9),true,(27081/250000)⟩, ⟨areaIndex (2,5,8),false,(1776/3125)⟩,
   ⟨areaIndex (2,4,8),true,(28341/200000)⟩, ⟨areaIndex (1,2,8),false,(162437/250000)⟩, ⟨areaIndex (0,1,8),false,(481269/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(15213/125000)⟩, ⟨areaIndex (2,4,5),false,(20941/25000)⟩, ⟨areaIndex (1,2,5),true,(147401/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[63, 498, 56, 531, 33, 502, 57],⟨areaIndex (3,8,9),true,(58661/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[8, 507, 517, 526, 542, 43, 530],⟨areaIndex (0,5,7),true,(47693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 5, 520, 522, 16, 17],⟨areaIndex (0,4,7),false,(276177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[465, 30, 511, 40, 547, 26, 544],⟨areaIndex (0,1,7),true,(13389/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 48, 512, 62, 543, 46],⟨areaIndex (0,2,7),true,(47477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 504, 51, 11, 549, 59, 546],⟨areaIndex (0,1,8),true,(211893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[11, 7, 512, 514, 495, 6],⟨areaIndex (0,5,7),false,(155843/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[12, 8, 513, 515, 517, 13],⟨areaIndex (2,4,7),true,(68377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 9, 514, 516, 519, 40, 7],⟨areaIndex (3,7,9),true,(116659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 35, 13, 508, 60, 7, 536],⟨areaIndex (0,7,8),true,(159409/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 41, 530],⟨areaIndex (0,1,3),true,(25627/62500)⟩⟩, .regular ⟨.polynomial 19,[5, 542, 528],⟨areaIndex (0,1,4),true,(397893/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(397893/1000000)⟩, ⟨areaIndex (0,1,3),true,(25627/62500)⟩, ⟨areaIndex (0,7,8),true,(159409/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(116659/1000000)⟩, ⟨areaIndex (2,4,7),true,(68377/500000)⟩, ⟨areaIndex (0,5,7),false,(155843/250000)⟩,
   ⟨areaIndex (0,1,8),true,(211893/1000000)⟩, ⟨areaIndex (0,2,7),true,(47477/500000)⟩, ⟨areaIndex (0,1,7),true,(13389/100000)⟩,
   ⟨areaIndex (0,4,7),false,(276177/500000)⟩, ⟨areaIndex (0,5,7),true,(47693/500000)⟩, ⟨areaIndex (3,8,9),true,(58661/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 20,[7, 2, 518],⟨areaIndex (0,2,8),true,(347363/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 540, 22],⟨areaIndex (0,2,9),true,(154829/500000)⟩⟩,
   .regular ⟨.polynomial 22,[545, 4, 512],⟨areaIndex (0,4,7),true,(345409/1000000)⟩⟩, .regular ⟨.polynomial 49,[546, 45, 19],⟨areaIndex (0,4,9),true,(78913/200000)⟩⟩,
   .regular ⟨.polynomial 23,[541, 534, 8],⟨areaIndex (1,2,4),true,(161377/500000)⟩⟩, .regular ⟨.polynomial 24,[537, 535, 20],⟨areaIndex (1,3,4),true,(83189/250000)⟩⟩,
   .regular ⟨.polynomial 25,[538, 534, 20],⟨areaIndex (1,3,8),true,(80723/250000)⟩⟩, .regular ⟨.polynomial 26,[527, 525, 20],⟨areaIndex (2,5,8),true,(327203/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[528, 29, 45],⟨areaIndex (2,5,9),true,(323609/1000000)⟩⟩, .regular ⟨.polynomial 28,[520, 519, 22],⟨areaIndex (4,5,7),true,(327203/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[521, 26, 48],⟨areaIndex (4,5,9),true,(75669/200000)⟩⟩, .regular ⟨.polynomial 29,[567, 556, 564, 562, 37],⟨areaIndex (0,2,5),true,(109687/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(109687/1000000)⟩, ⟨areaIndex (4,5,9),true,(75669/200000)⟩, ⟨areaIndex (4,5,7),true,(327203/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(323609/1000000)⟩, ⟨areaIndex (2,5,8),true,(327203/1000000)⟩, ⟨areaIndex (1,3,8),true,(80723/250000)⟩,
   ⟨areaIndex (1,3,4),true,(83189/250000)⟩, ⟨areaIndex (1,2,4),true,(161377/500000)⟩, ⟨areaIndex (0,4,9),true,(78913/200000)⟩,
   ⟨areaIndex (0,4,7),true,(345409/1000000)⟩, ⟨areaIndex (0,2,9),true,(154829/500000)⟩, ⟨areaIndex (0,2,8),true,(347363/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 53,[13, 553, 565, 52, 32],⟨areaIndex (0,3,5),true,(100901/1000000)⟩⟩, .regular ⟨.polynomial 54,[564, 533, 1, 17, 35],⟨areaIndex (0,2,7),true,(94959/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 537, 549, 60, 490],⟨areaIndex (1,2,3),true,(36859/250000)⟩⟩, .regular ⟨.polynomial 31,[61, 6, 538, 537, 489],⟨areaIndex (2,4,9),true,(162389/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[62, 37, 539, 20, 492],⟨areaIndex (2,3,7),true,(106137/1000000)⟩⟩, .regular ⟨.polynomial 5,[568, 546, 560, 12, 43],⟨areaIndex (2,4,8),true,(141709/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[561, 48, 14, 547, 44],⟨areaIndex (4,8,9),true,(54167/500000)⟩⟩, .regular ⟨.polynomial 34,[541, 533, 3, 535, 43],⟨areaIndex (2,3,4),true,(162401/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 534, 16, 543, 496],⟨areaIndex (0,3,9),true,(53507/250000)⟩⟩, .regular ⟨.polynomial 57,[544, 10, 12, 535, 497],⟨areaIndex (3,5,9),true,(106669/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 561, 536, 8, 545, 19, 498],⟨areaIndex (0,3,7),true,(91597/500000)⟩⟩, .regular ⟨.polynomial 37,[537, 22, 7, 63, 546, 566, 496],⟨areaIndex (0,8,9),true,(96669/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(96669/500000)⟩, ⟨areaIndex (0,3,7),true,(91597/500000)⟩, ⟨areaIndex (3,5,9),true,(106669/500000)⟩,
   ⟨areaIndex (0,3,9),true,(53507/250000)⟩, ⟨areaIndex (2,3,4),true,(162401/1000000)⟩, ⟨areaIndex (4,8,9),true,(54167/500000)⟩,
   ⟨areaIndex (2,4,8),true,(141709/1000000)⟩, ⟨areaIndex (2,3,7),true,(106137/1000000)⟩, ⟨areaIndex (2,4,9),true,(162389/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(36859/250000)⟩, ⟨areaIndex (0,2,7),true,(94959/1000000)⟩, ⟨areaIndex (0,3,5),true,(100901/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 39,[538, 561, 8, 556, 547, 554, 497],⟨areaIndex (1,7,9),true,(52941/500000)⟩⟩, .regular ⟨.polynomial 6,[12, 7, 538, 576, 566, 5, 47],⟨areaIndex (0,3,8),true,(112153/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 63, 540, 546, 549, 16, 502],⟨areaIndex (3,5,7),true,(185507/1000000)⟩⟩, .regular ⟨.polynomial 42,[541, 19, 11, 540, 550, 538, 500],⟨areaIndex (5,8,9),true,(88531/500000)⟩⟩,
   .regular ⟨.polynomial 43,[550, 567, 573, 49, 16, 64, 530],⟨areaIndex (5,7,9),true,(54463/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 0, 545, 50, 551, 32, 503],⟨areaIndex (4,7,9),true,(2299/12500)⟩⟩,
   .regular ⟨.polynomial 45,[38, 7, 562],⟨areaIndex (0,1,3),true,(102521/250000)⟩⟩, .regular ⟨.polynomial 58,[533, 63, 504],⟨areaIndex (0,2,3),false,(222363/250000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 571, 53],⟨areaIndex (0,2,9),true,(309663/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 576, 548],⟨areaIndex (0,3,4),true,(298153/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[577, 10, 15],⟨areaIndex (0,4,9),true,(24667/62500)⟩⟩, .regular ⟨.polynomial 47,[565, 10, 5],⟨areaIndex (1,4,9),true,(191401/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(191401/500000)⟩, ⟨areaIndex (0,4,9),true,(24667/62500)⟩, ⟨areaIndex (0,3,4),true,(298153/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(309663/1000000)⟩, ⟨areaIndex (0,2,3),false,(222363/250000)⟩, ⟨areaIndex (0,1,3),true,(102521/250000)⟩,
   ⟨areaIndex (4,7,9),true,(2299/12500)⟩, ⟨areaIndex (5,7,9),true,(54463/500000)⟩, ⟨areaIndex (5,8,9),true,(88531/500000)⟩,
   ⟨areaIndex (3,5,7),true,(185507/1000000)⟩, ⟨areaIndex (0,3,8),true,(112153/1000000)⟩, ⟨areaIndex (1,7,9),true,(52941/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 12,[556, 57, 7],⟨areaIndex (2,5,9),true,(32363/100000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (0,1,3),false,(701847/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7],⟨areaIndex (0,3,4),false,(147479/250000)⟩⟩, .regular ⟨.polynomial 14,[33],⟨areaIndex (0,1,4),false,(166811/250000)⟩⟩,
   .regular ⟨.polynomial 14,[40],⟨areaIndex (1,3,4),false,(602107/1000000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(67637/100000)⟩⟩,
   .regular ⟨.polynomial 48,[27],⟨areaIndex (1,2,5),true,(36859/250000)⟩⟩, .regular ⟨.polynomial 18,[23],⟨areaIndex (2,4,5),false,(837599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[6, 576, 21, 52, 11, 579, 567],⟨areaIndex (2,7,9),true,(121709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[5, 574, 588, 51, 5],⟨areaIndex (0,1,8),false,(120311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[6, 575, 589, 52, 553, 543],⟨areaIndex (1,2,8),false,(649743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 576, 590, 53, 598, 42],⟨areaIndex (2,4,8),true,(70857/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(70857/500000)⟩, ⟨areaIndex (1,2,8),false,(649743/1000000)⟩, ⟨areaIndex (0,1,8),false,(120311/250000)⟩,
   ⟨areaIndex (2,7,9),true,(121709/1000000)⟩, ⟨areaIndex (2,4,5),false,(837599/1000000)⟩, ⟨areaIndex (1,2,5),true,(36859/250000)⟩,
   ⟨areaIndex (4,5,9),false,(67637/100000)⟩, ⟨areaIndex (1,3,4),false,(602107/1000000)⟩, ⟨areaIndex (0,1,4),false,(166811/250000)⟩,
   ⟨areaIndex (0,3,4),false,(147479/250000)⟩, ⟨areaIndex (0,1,3),false,(701847/1000000)⟩, ⟨areaIndex (2,5,9),true,(32363/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 577, 591, 54, 36, 5, 4],⟨areaIndex (2,5,8),false,(284137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 578, 592, 55, 14, 13],⟨areaIndex (4,8,9),true,(108363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[554, 25, 589, 58, 16, 44, 564],⟨areaIndex (3,4,7),true,(73383/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[555, 26, 590, 59, 25, 44, 62],⟨areaIndex (3,7,8),true,(17117/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 35, 29, 38, 593, 44, 565],⟨areaIndex (5,7,8),true,(141237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[62, 563, 55, 596, 551, 58],⟨areaIndex (0,5,8),false,(309793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[63, 564, 56, 597, 33, 568, 57],⟨areaIndex (3,8,9),true,(1467/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[8, 573, 583, 592, 608, 43, 596],⟨areaIndex (0,5,7),true,(23847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[15, 5, 586, 588, 18, 22],⟨areaIndex (0,3,7),false,(54873/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 6, 587, 589, 17, 18],⟨areaIndex (0,4,7),false,(6903/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[532, 31, 578, 41, 614, 27, 611],⟨areaIndex (0,1,7),true,(133899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[15, 49, 579, 63, 610, 47],⟨areaIndex (0,2,7),true,(23741/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(23741/250000)⟩, ⟨areaIndex (0,1,7),true,(133899/1000000)⟩, ⟨areaIndex (0,4,7),false,(6903/12500)⟩,
   ⟨areaIndex (0,3,7),false,(54873/125000)⟩, ⟨areaIndex (0,5,7),true,(23847/250000)⟩, ⟨areaIndex (3,8,9),true,(1467/12500)⟩,
   ⟨areaIndex (0,5,8),false,(309793/500000)⟩, ⟨areaIndex (5,7,8),true,(141237/1000000)⟩, ⟨areaIndex (3,7,8),true,(17117/125000)⟩,
   ⟨areaIndex (3,4,7),true,(73383/500000)⟩, ⟨areaIndex (4,8,9),true,(108363/1000000)⟩, ⟨areaIndex (2,5,8),false,(284137/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 50, 580, 64, 533, 552],⟨areaIndex (3,4,7),false,(25661/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[17, 51, 581, 65, 537, 19],⟨areaIndex (4,7,9),false,(456589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[18, 573, 54, 14, 618, 62, 615],⟨areaIndex (0,1,8),true,(26513/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[14, 10, 581, 583, 564, 9],⟨areaIndex (0,5,7),false,(311673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 11, 582, 584, 586, 16],⟨areaIndex (2,4,7),true,(136767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 12, 583, 585, 588, 43, 10],⟨areaIndex (3,7,9),true,(2917/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 38, 16, 577, 63, 10, 605],⟨areaIndex (0,7,8),true,(79729/500000)⟩⟩, .regular ⟨.polynomial 52,[8, 44, 599],⟨areaIndex (0,1,3),true,(410093/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 611, 597],⟨areaIndex (0,1,4),true,(49763/125000)⟩⟩, .regular ⟨.polynomial 60,[10, 608, 44],⟨areaIndex (0,1,9),true,(332781/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 3, 588],⟨areaIndex (0,2,8),true,(173711/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 610, 26],⟨areaIndex (0,2,9),true,(309673/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(309673/1000000)⟩, ⟨areaIndex (0,2,8),true,(173711/500000)⟩, ⟨areaIndex (0,1,9),true,(332781/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(49763/125000)⟩, ⟨areaIndex (0,1,3),true,(410093/1000000)⟩, ⟨areaIndex (0,7,8),true,(79729/500000)⟩,
   ⟨areaIndex (3,7,9),true,(2917/25000)⟩, ⟨areaIndex (2,4,7),true,(136767/1000000)⟩, ⟨areaIndex (0,5,7),false,(311673/500000)⟩,
   ⟨areaIndex (0,1,8),true,(26513/125000)⟩, ⟨areaIndex (4,7,9),false,(456589/1000000)⟩, ⟨areaIndex (3,4,7),false,(25661/62500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 22,[615, 5, 582],⟨areaIndex (0,4,7),true,(172729/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 6, 583],⟨areaIndex (0,4,8),false,(149891/500000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 617, 584],⟨areaIndex (0,7,8),false,(2289/6250)⟩⟩, .regular ⟨.polynomial 49,[618, 51, 25],⟨areaIndex (0,4,9),true,(394701/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[613, 606, 11],⟨areaIndex (1,2,4),true,(322767/1000000)⟩⟩, .regular ⟨.polynomial 24,[609, 607, 26],⟨areaIndex (1,3,4),true,(166383/500000)⟩⟩,
   .regular ⟨.polynomial 25,[610, 606, 26],⟨areaIndex (1,3,8),true,(40367/125000)⟩⟩, .regular ⟨.polynomial 26,[599, 597, 26],⟨areaIndex (2,5,8),true,(327237/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[600, 35, 51],⟨areaIndex (2,5,9),true,(64727/200000)⟩⟩, .regular ⟨.polynomial 28,[592, 591, 28],⟨areaIndex (4,5,7),true,(327237/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[593, 32, 54],⟨areaIndex (4,5,9),true,(15137/40000)⟩⟩, .regular ⟨.polynomial 29,[639, 628, 636, 634, 43],⟨areaIndex (0,2,5),true,(109691/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(109691/1000000)⟩, ⟨areaIndex (4,5,9),true,(15137/40000)⟩, ⟨areaIndex (4,5,7),true,(327237/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(64727/200000)⟩, ⟨areaIndex (2,5,8),true,(327237/1000000)⟩, ⟨areaIndex (1,3,8),true,(40367/125000)⟩,
   ⟨areaIndex (1,3,4),true,(166383/500000)⟩, ⟨areaIndex (1,2,4),true,(322767/1000000)⟩, ⟨areaIndex (0,4,9),true,(394701/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(2289/6250)⟩, ⟨areaIndex (0,4,8),false,(149891/500000)⟩, ⟨areaIndex (0,4,7),true,(172729/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 53,[16, 625, 637, 58, 38],⟨areaIndex (0,3,5),true,(100923/1000000)⟩⟩, .regular ⟨.polynomial 61,[638, 61, 15, 626, 39],⟨areaIndex (0,5,9),true,(12709/125000)⟩⟩,
   .regular ⟨.polynomial 54,[637, 606, 2, 21, 42],⟨areaIndex (0,2,7),true,(47483/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 610, 622, 67, 563],⟨areaIndex (1,2,3),true,(147453/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[68, 7, 611, 610, 562],⟨areaIndex (2,4,9),true,(81207/500000)⟩⟩, .regular ⟨.polynomial 59,[69, 44, 612, 24, 565],⟨areaIndex (2,3,7),true,(1327/12500)⟩⟩,
   .regular ⟨.polynomial 5,[641, 619, 633, 13, 50],⟨areaIndex (2,4,8),true,(35429/250000)⟩⟩, .regular ⟨.polynomial 51,[634, 55, 15, 620, 51],⟨areaIndex (4,8,9),true,(108367/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[614, 606, 3, 608, 50],⟨areaIndex (2,3,4),true,(162419/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 607, 17, 616, 569],⟨areaIndex (0,3,9),true,(107037/500000)⟩⟩,
   .regular ⟨.polynomial 57,[617, 11, 13, 608, 570],⟨areaIndex (3,5,9),true,(213371/1000000)⟩⟩, .regular ⟨.polynomial 62,[52, 638, 15, 26, 631, 640, 597],⟨areaIndex (1,5,8),true,(4819/25000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(4819/25000)⟩, ⟨areaIndex (3,5,9),true,(213371/1000000)⟩, ⟨areaIndex (0,3,9),true,(107037/500000)⟩,
   ⟨areaIndex (2,3,4),true,(162419/1000000)⟩, ⟨areaIndex (4,8,9),true,(108367/1000000)⟩, ⟨areaIndex (2,4,8),true,(35429/250000)⟩,
   ⟨areaIndex (2,3,7),true,(1327/12500)⟩, ⟨areaIndex (2,4,9),true,(81207/500000)⟩, ⟨areaIndex (1,2,3),true,(147453/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47483/500000)⟩, ⟨areaIndex (0,5,9),true,(12709/125000)⟩, ⟨areaIndex (0,3,5),true,(100923/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 36,[3, 635, 610, 9, 619, 23, 572],⟨areaIndex (0,3,7),true,(11451/62500)⟩⟩, .regular ⟨.polynomial 37,[611, 26, 8, 71, 620, 640, 570],⟨areaIndex (0,8,9),true,(9669/50000)⟩⟩,
   .regular ⟨.polynomial 39,[612, 635, 9, 630, 621, 628, 571],⟨areaIndex (1,7,9),true,(10589/100000)⟩⟩, .regular ⟨.polynomial 6,[14, 8, 612, 650, 640, 6, 55],⟨areaIndex (0,3,8),true,(22433/200000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 71, 614, 620, 623, 18, 576],⟨areaIndex (3,5,7),true,(92767/500000)⟩⟩, .regular ⟨.polynomial 42,[615, 21, 12, 614, 624, 612, 574],⟨areaIndex (5,8,9),true,(4427/25000)⟩⟩,
   .regular ⟨.polynomial 43,[624, 641, 647, 57, 18, 72, 604],⟨areaIndex (5,7,9),true,(21787/200000)⟩⟩, .regular ⟨.polynomial 44,[577, 41, 10, 0, 619, 58, 625],⟨areaIndex (3,7,9),false,(39993/100000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 1, 620, 59, 626, 38, 578],⟨areaIndex (4,7,9),true,(183947/1000000)⟩⟩, .regular ⟨.polynomial 45,[46, 8, 637],⟨areaIndex (0,1,3),true,(82023/200000)⟩⟩,
   .regular ⟨.polynomial 58,[608, 72, 579],⟨areaIndex (0,2,3),false,(55589/62500)⟩⟩, .regular ⟨.polynomial 63,[20, 10, 17],⟨areaIndex (0,2,3),true,(192171/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(192171/500000)⟩, ⟨areaIndex (0,2,3),false,(55589/62500)⟩, ⟨areaIndex (0,1,3),true,(82023/200000)⟩,
   ⟨areaIndex (4,7,9),true,(183947/1000000)⟩, ⟨areaIndex (3,7,9),false,(39993/100000)⟩, ⟨areaIndex (5,7,9),true,(21787/200000)⟩,
   ⟨areaIndex (5,8,9),true,(4427/25000)⟩, ⟨areaIndex (3,5,7),true,(92767/500000)⟩, ⟨areaIndex (0,3,8),true,(22433/200000)⟩,
   ⟨areaIndex (1,7,9),true,(10589/100000)⟩, ⟨areaIndex (0,8,9),true,(9669/50000)⟩, ⟨areaIndex (0,3,7),true,(11451/62500)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 64,[21, 41, 626],⟨areaIndex (0,2,8),true,(10857/31250)⟩⟩, .regular ⟨.polynomial 55,[22, 648, 64],⟨areaIndex (0,2,9),true,(12387/40000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 653, 625],⟨areaIndex (0,3,4),true,(59633/200000)⟩⟩, .regular ⟨.polynomial 65,[54, 650, 7],⟨areaIndex (0,3,9),false,(372957/500000)⟩⟩,
   .regular ⟨.polynomial 46,[655, 14, 20],⟨areaIndex (0,4,9),true,(394747/1000000)⟩⟩, .regular ⟨.polynomial 66,[642, 17, 624],⟨areaIndex (1,4,5),true,(9469/25000)⟩⟩,
   .regular ⟨.polynomial 47,[644, 15, 9],⟨areaIndex (1,4,9),true,(382837/1000000)⟩⟩, .regular ⟨.polynomial 12,[635, 70, 12],⟨areaIndex (2,5,9),true,(80911/250000)⟩⟩,
   .regular ⟨.polynomial 13,[5],⟨areaIndex (0,1,3),false,(140367/200000)⟩⟩, .regular ⟨.polynomial 13,[11],⟨areaIndex (0,3,4),false,(117977/200000)⟩⟩,
   .regular ⟨.polynomial 14,[40],⟨areaIndex (0,1,4),false,(333617/500000)⟩⟩, .regular ⟨.polynomial 14,[50],⟨areaIndex (1,3,4),false,(75237/125000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(75237/125000)⟩, ⟨areaIndex (0,1,4),false,(333617/500000)⟩, ⟨areaIndex (0,3,4),false,(117977/200000)⟩,
   ⟨areaIndex (0,1,3),false,(140367/200000)⟩, ⟨areaIndex (2,5,9),true,(80911/250000)⟩, ⟨areaIndex (1,4,9),true,(382837/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(9469/25000)⟩, ⟨areaIndex (0,4,9),true,(394747/1000000)⟩, ⟨areaIndex (0,3,9),false,(372957/500000)⟩,
   ⟨areaIndex (0,3,4),true,(59633/200000)⟩, ⟨areaIndex (0,2,9),true,(12387/40000)⟩, ⟨areaIndex (0,2,8),true,(10857/31250)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 16,[4],⟨areaIndex (4,5,9),false,(169089/250000)⟩⟩, .regular ⟨.polynomial 48,[33],⟨areaIndex (1,2,5),true,(147453/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[29],⟨areaIndex (2,4,5),false,(837581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 655, 26, 64, 54, 3],⟨areaIndex (1,4,7),false,(15613/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[7, 656, 27, 65, 14, 659, 647],⟨areaIndex (2,7,9),true,(121711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[6, 654, 668, 62, 6],⟨areaIndex (0,1,8),false,(240617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[7, 655, 669, 63, 682, 628],⟨areaIndex (0,2,8),false,(38929/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[8, 656, 670, 64, 634, 624],⟨areaIndex (1,2,8),false,(649741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[9, 657, 671, 65, 679, 51],⟨areaIndex (2,4,8),true,(70859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[10, 658, 672, 66, 45, 7, 6],⟨areaIndex (2,5,8),false,(284127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, false⟩,[11, 659, 673, 67, 73, 662, 69],⟨areaIndex (3,7,8),false,(71161/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[12, 660, 674, 68, 18, 16],⟨areaIndex (4,8,9),true,(5419/50000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(5419/50000)⟩, ⟨areaIndex (3,7,8),false,(71161/200000)⟩, ⟨areaIndex (2,5,8),false,(284127/500000)⟩,
   ⟨areaIndex (2,4,8),true,(70859/500000)⟩, ⟨areaIndex (1,2,8),false,(649741/1000000)⟩, ⟨areaIndex (0,2,8),false,(38929/62500)⟩,
   ⟨areaIndex (0,1,8),false,(240617/500000)⟩, ⟨areaIndex (2,7,9),true,(121711/1000000)⟩, ⟨areaIndex (1,4,7),false,(15613/50000)⟩,
   ⟨areaIndex (2,4,5),false,(837581/1000000)⟩, ⟨areaIndex (1,2,5),true,(147453/1000000)⟩, ⟨areaIndex (4,5,9),false,(169089/250000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[636, 33, 671, 73, 21, 54, 646],⟨areaIndex (3,4,7),true,(146771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[637, 34, 672, 74, 33, 54, 78],⟨areaIndex (3,7,8),true,(34239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 44, 37, 47, 675, 54, 647],⟨areaIndex (5,7,8),true,(141251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, true⟩,[637, 70, 62, 48, 642, 632],⟨areaIndex (1,2,7),false,(45181/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,2, true⟩,[9, 654, 69, 49, 9],⟨areaIndex (0,2,7),false,(185203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[79, 647, 70, 680, 635, 73],⟨areaIndex (0,5,8),false,(12391/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[80, 648, 71, 681, 28, 49, 13],⟨areaIndex (2,8,9),true,(165117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[81, 649, 72, 682, 53, 18, 36],⟨areaIndex (5,8,9),false,(206543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[12, 658, 668, 677, 693, 56, 681],⟨areaIndex (0,5,7),true,(95389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[21, 8, 671, 673, 22, 23],⟨areaIndex (0,4,7),false,(138047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[616, 41, 662, 52, 698, 36, 695],⟨areaIndex (0,1,7),true,(133903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[20, 61, 663, 78, 694, 59],⟨areaIndex (0,2,7),true,(11871/125000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(11871/125000)⟩, ⟨areaIndex (0,1,7),true,(133903/1000000)⟩, ⟨areaIndex (0,4,7),false,(138047/250000)⟩,
   ⟨areaIndex (0,5,7),true,(95389/1000000)⟩, ⟨areaIndex (5,8,9),false,(206543/500000)⟩, ⟨areaIndex (2,8,9),true,(165117/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(12391/20000)⟩, ⟨areaIndex (0,2,7),false,(185203/500000)⟩, ⟨areaIndex (1,2,7),false,(45181/100000)⟩,
   ⟨areaIndex (5,7,8),true,(141251/1000000)⟩, ⟨areaIndex (3,7,8),true,(34239/250000)⟩, ⟨areaIndex (3,4,7),true,(146771/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[21, 62, 664, 79, 617, 636],⟨areaIndex (3,4,7),false,(410561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[22, 63, 665, 80, 22],⟨areaIndex (4,5,7),false,(303907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, false⟩,[23, 64, 666, 81, 622, 25],⟨areaIndex (4,7,9),false,(228281/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[24, 658, 67, 18, 24],⟨areaIndex (2,4,8),false,(6521/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[18, 13, 666, 668, 649, 10],⟨areaIndex (0,5,7),false,(124667/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[28, 47, 17, 660, 76, 8, 688],⟨areaIndex (0,7,8),true,(3987/25000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(3987/25000)⟩, ⟨areaIndex (0,5,7),false,(124667/200000)⟩, ⟨areaIndex (2,4,8),false,(6521/15625)⟩,
   ⟨areaIndex (4,7,9),false,(228281/500000)⟩, ⟨areaIndex (4,5,7),false,(303907/500000)⟩, ⟨areaIndex (3,4,7),false,(410561/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(49763/125000)⟩, ⟨areaIndex (0,1,4),false,(333617/500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(133903/1000000)⟩, ⟨areaIndex (0,1,8),false,(240617/500000)⟩,
   ⟨areaIndex (0,2,3),true,(192171/500000)⟩, ⟨areaIndex (0,2,3),false,(55589/62500)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,5),true,(109691/1000000)⟩, ⟨areaIndex (0,2,7),true,(11871/125000)⟩,
   ⟨areaIndex (0,2,7),false,(185203/500000)⟩, ⟨areaIndex (0,2,8),true,(10857/31250)⟩, ⟨areaIndex (0,3,4),true,(59633/200000)⟩,
   ⟨areaIndex (0,3,4),false,(117977/200000)⟩, ⟨areaIndex (0,3,5),true,(100923/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(11451/62500)⟩, ⟨areaIndex (0,3,9),true,(107037/500000)⟩, ⟨areaIndex (0,3,9),false,(372957/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(172729/500000)⟩,
   ⟨areaIndex (0,4,7),false,(138047/250000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(149891/500000)⟩,
   ⟨areaIndex (0,5,7),true,(95389/1000000)⟩, ⟨areaIndex (0,5,7),false,(124667/200000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),false,(12391/20000)⟩, ⟨areaIndex (0,7,8),true,(3987/25000)⟩, ⟨areaIndex (0,7,8),false,(2289/6250)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(322767/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,7),false,(45181/100000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(9469/25000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(15613/50000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(4819/25000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(10589/100000)⟩, ⟨areaIndex (2,3,4),true,(162419/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(837581/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70859/500000)⟩, ⟨areaIndex (2,4,8),false,(6521/15625)⟩, ⟨areaIndex (2,4,9),true,(81207/500000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(327237/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(284127/500000)⟩, ⟨areaIndex (2,5,9),true,(80911/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(121711/1000000)⟩, ⟨areaIndex (2,8,9),true,(165117/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(146771/1000000)⟩, ⟨areaIndex (3,4,7),false,(410561/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(213371/1000000)⟩, ⟨areaIndex (3,7,8),true,(34239/250000)⟩,
   ⟨areaIndex (3,7,8),false,(71161/200000)⟩, ⟨areaIndex (4,5,7),true,(327237/1000000)⟩, ⟨areaIndex (4,5,7),false,(303907/500000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(183947/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(228281/500000)⟩, ⟨areaIndex (5,7,9),true,(21787/200000)⟩, ⟨areaIndex (5,8,9),true,(4427/25000)⟩,
   ⟨areaIndex (5,8,9),false,(206543/500000)⟩]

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
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hsub : exported.all (state53.contains) = true := by decide +kernel
  intro e he
  exact hb54 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmpmpStage2
