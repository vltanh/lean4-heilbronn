module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(98647/125000)), ((21139/200000),(3529/8000)), ((546147/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((281941/1000000),(697187/1000000)), ((4003/15625),(649201/1000000)), ((21133/200000),(351941/500000)), ((131827/250000),(907/1000)), ((71/100),(1)), ((119863/1000000),(139451/500000))]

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
   Bracket.fact (1,4,8) true, Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(422535856427/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(855357076369/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(38553136741/62500000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(73524258957/100000000000)⟩, ⟨areaIndex (0,1,4),false,(24647473361/31250000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (855357076369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (38553136741/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (73524258957/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (24647473361/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (4,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 2 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 9 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 0 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 8 0 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 5 0 1 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 0 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 9 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 9 2 4 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 2 3 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 4 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 9 0 2 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (5,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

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

def terms34 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,1,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,2,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,4,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,5,8) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,5,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 1 7 2 3 4 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 9 0 3 5 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 8 0 1 2 4

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 7 8 0 2 4 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,3,4,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,4,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .fan (1,2,8) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 4 1 2 5 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 7 9 1 2 4 5

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,2,4,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,7,8,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (3,4,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (4,5,7,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (1,4,5) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (3,4,5) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (0,4,9) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,4,5,7)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,4,5,8)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (0,1,3) 7

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (0,2,4,7)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,2,5,8)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,4,8,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,5,7,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def terms85 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   clause85_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 15],⟨areaIndex (7,8,9),false,(122611/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 52, 30],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 53, 16],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 20, 17],⟨areaIndex (5,8,9),false,(10298/15625)⟩⟩,
   .regular ⟨.polynomial 4,[65, 54, 64, 60, 13],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[64, 55, 0, 58, 16],⟨areaIndex (0,5,9),true,(46967/500000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 52, 62, 58, 12],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 7,[68, 37, 64, 52, 16],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 36, 66, 50, 13],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 9,[67, 36, 2, 38, 7],⟨areaIndex (2,4,7),true,(21307/200000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 38, 52, 40, 15],⟨areaIndex (2,5,9),true,(1492/15625)⟩⟩, .regular ⟨.polynomial 11,[69, 26, 62, 1, 18],⟨areaIndex (2,4,8),true,(120693/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(120693/1000000)⟩, ⟨areaIndex (2,5,9),true,(1492/15625)⟩, ⟨areaIndex (2,4,7),true,(21307/200000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩,
   ⟨areaIndex (0,5,9),true,(46967/500000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (5,8,9),false,(10298/15625)⟩,
   ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (7,8,9),false,(122611/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 34, 62, 43, 20],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 13,[25, 71, 39, 66, 2, 65, 19],⟨areaIndex (2,5,7),true,(113427/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 5, 41, 64, 2, 60, 11],⟨areaIndex (2,4,7),true,(12179/100000)⟩⟩, .regular ⟨.polynomial 15,[64, 2, 27, 73, 9, 0, 17],⟨areaIndex (0,7,9),true,(48007/500000)⟩⟩,
   .regular ⟨.polynomial 16,[68, 41, 0, 4, 66, 43, 14],⟨areaIndex (4,7,9),true,(146751/1000000)⟩⟩, .regular ⟨.polynomial 17,[77, 38, 53, 72, 68, 57, 18],⟨areaIndex (0,1,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 1, 67, 40, 72, 34, 24],⟨areaIndex (3,5,7),true,(19733/200000)⟩⟩, .regular ⟨.polynomial 19,[77, 31, 4, 13, 71, 8, 19],⟨areaIndex (0,2,7),true,(121437/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[35, 9, 47, 36, 8, 32, 16],⟨areaIndex (2,4,7),true,(128433/1000000)⟩⟩, .regular ⟨.polynomial 21,[52, 56, 59, 48, 63, 41, 20],⟨areaIndex (1,2,3),true,(10581/100000)⟩⟩,
   .regular ⟨.polynomial 22,[38, 49, 11, 37, 9, 35, 24],⟨areaIndex (7,8,9),true,(9311/100000)⟩⟩, .regular ⟨.polynomial 23,[81, 35, 76, 49, 80, 6, 25],⟨areaIndex (0,7,9),true,(98503/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(98503/1000000)⟩, ⟨areaIndex (7,8,9),true,(9311/100000)⟩, ⟨areaIndex (1,2,3),true,(10581/100000)⟩,
   ⟨areaIndex (2,4,7),true,(128433/1000000)⟩, ⟨areaIndex (0,2,7),true,(121437/1000000)⟩, ⟨areaIndex (3,5,7),true,(19733/200000)⟩,
   ⟨areaIndex (0,1,8),true,(125473/1000000)⟩, ⟨areaIndex (4,7,9),true,(146751/1000000)⟩, ⟨areaIndex (0,7,9),true,(48007/500000)⟩,
   ⟨areaIndex (2,4,7),true,(12179/100000)⟩, ⟨areaIndex (2,5,7),true,(113427/1000000)⟩, ⟨areaIndex (2,4,9),true,(93141/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6, 75, 60],⟨areaIndex (0,1,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 72, 52],⟨areaIndex (0,2,8),true,(307437/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[80, 2, 45],⟨areaIndex (0,3,9),true,(284503/1000000)⟩⟩, .regular ⟨.polynomial 27,[71, 64, 6],⟨areaIndex (1,2,4),true,(314433/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[65, 62, 11],⟨areaIndex (1,4,9),true,(332751/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 48, 41],⟨areaIndex (3,5,9),true,(56933/200000)⟩⟩,
   .regular ⟨.polynomial 30,[43, 42, 7],⟨areaIndex (5,8,9),true,(27911/100000)⟩⟩, .regular ⟨.polynomial 31,[72],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 32,[62],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 33,[49],⟨areaIndex (2,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 34,[56],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 35,[59],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (5,8,9),true,(27911/100000)⟩,
   ⟨areaIndex (3,5,9),true,(56933/200000)⟩, ⟨areaIndex (1,4,9),true,(332751/1000000)⟩, ⟨areaIndex (1,2,4),true,(314433/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(284503/1000000)⟩, ⟨areaIndex (0,2,8),true,(307437/1000000)⟩, ⟨areaIndex (0,1,4),true,(311473/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 36 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [76, 0] ⟨areaIndex (1,5,9),true,(85767/500000)⟩, .regular ⟨.polynomial 37,[15],⟨areaIndex (1,2,5),true,(10581/100000)⟩⟩,
   .regular ⟨.polynomial 38,[62],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 39,[69],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[8, 76, 91, 22, 101, 49],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[9, 77, 92, 23, 51, 44],⟨areaIndex (1,8,9),false,(364767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[10, 78, 93, 24, 100, 14],⟨areaIndex (2,4,8),true,(5203/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[11, 79, 94, 25, 100, 5, 45],⟨areaIndex (2,5,8),false,(628509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[12, 80, 95, 26, 94, 15],⟨areaIndex (4,8,9),true,(66219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,5,9, true⟩,[13, 81, 96, 27, 39, 8, 10],⟨areaIndex (5,8,9),false,(274917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[55, 3, 97, 20, 19, 77, 68],⟨areaIndex (3,8,9),true,(24251/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 74, 94, 27, 20, 78, 0],⟨areaIndex (3,7,9),true,(126077/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(126077/1000000)⟩, ⟨areaIndex (3,8,9),true,(24251/200000)⟩, ⟨areaIndex (5,8,9),false,(274917/500000)⟩,
   ⟨areaIndex (4,8,9),true,(66219/500000)⟩, ⟨areaIndex (2,5,8),false,(628509/1000000)⟩, ⟨areaIndex (2,4,8),true,(5203/40000)⟩,
   ⟨areaIndex (1,8,9),false,(364767/500000)⟩, ⟨areaIndex (0,2,8),false,(642157/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(10581/100000)⟩, ⟨areaIndex (1,5,9),true,(85767/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 75, 95, 28, 98, 35, 3],⟨areaIndex (4,7,9),true,(187591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[57, 1, 25, 103, 97, 70, 18],⟨areaIndex (5,7,8),true,(28747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[57, 65, 97, 101, 23, 72, 2],⟨areaIndex (3,8,9),true,(126859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[58, 66, 98, 102, 101, 2],⟨areaIndex (4,8,9),true,(132913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[10, 29, 86, 87, 111, 100, 46],⟨areaIndex (0,5,7),true,(93119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 3, 80, 39, 86, 77, 76],⟨areaIndex (3,4,7),true,(125173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 4, 81, 40, 85, 24, 3],⟨areaIndex (3,7,9),true,(127471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[11, 5, 82, 41, 42, 71, 3],⟨areaIndex (4,7,9),true,(189227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[57, 73, 77, 79, 110, 108, 3],⟨areaIndex (0,7,8),true,(122637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[21, 69, 2, 38, 58, 22],⟨areaIndex (4,5,7),false,(147201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[0, 8, 73, 75, 74, 2],⟨areaIndex (4,8,9),true,(139503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[24, 71, 3, 77, 117, 116, 50],⟨areaIndex (0,2,7),true,(514/3125)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(514/3125)⟩, ⟨areaIndex (4,8,9),true,(139503/1000000)⟩, ⟨areaIndex (4,5,7),false,(147201/250000)⟩,
   ⟨areaIndex (0,7,8),true,(122637/1000000)⟩, ⟨areaIndex (4,7,9),true,(189227/1000000)⟩, ⟨areaIndex (3,7,9),true,(127471/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(125173/1000000)⟩, ⟨areaIndex (0,5,7),true,(93119/1000000)⟩, ⟨areaIndex (4,8,9),true,(132913/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(126859/1000000)⟩, ⟨areaIndex (5,7,8),true,(28747/250000)⟩, ⟨areaIndex (4,7,9),true,(187591/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[25, 72, 4, 78, 90, 49],⟨areaIndex (2,5,7),true,(115841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[26, 73, 5, 79, 26],⟨areaIndex (4,5,7),false,(50491/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[27, 31, 3, 79, 37, 121, 57],⟨areaIndex (0,1,8),true,(171607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[17, 40, 75, 13, 25, 106, 105],⟨areaIndex (1,2,7),true,(126629/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[29, 79],⟨areaIndex (7,8,9),false,(187287/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 116, 101],⟨areaIndex (0,1,4),true,(357607/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 9, 93],⟨areaIndex (0,2,8),true,(380117/1000000)⟩⟩, .regular ⟨.polynomial 42,[118, 10, 82],⟨areaIndex (0,4,7),true,(308637/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 105, 47],⟨areaIndex (1,2,4),true,(174031/500000)⟩⟩, .regular ⟨.polynomial 44,[108, 106, 15],⟨areaIndex (1,3,4),true,(311173/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 97, 20],⟨areaIndex (2,5,8),true,(323829/1000000)⟩⟩, .regular ⟨.polynomial 46,[52, 16, 83],⟨areaIndex (3,5,9),true,(9973/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(9973/31250)⟩, ⟨areaIndex (2,5,8),true,(323829/1000000)⟩, ⟨areaIndex (1,3,4),true,(311173/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(174031/500000)⟩, ⟨areaIndex (0,4,7),true,(308637/1000000)⟩, ⟨areaIndex (0,2,8),true,(380117/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(357607/1000000)⟩, ⟨areaIndex (7,8,9),false,(187287/1000000)⟩, ⟨areaIndex (1,2,7),true,(126629/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(171607/1000000)⟩, ⟨areaIndex (4,5,7),false,(50491/100000)⟩, ⟨areaIndex (2,5,7),true,(115841/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[89, 87, 22],⟨areaIndex (4,5,7),true,(75247/250000)⟩⟩, .regular ⟨.polynomial 48,[134, 126, 132, 131, 41],⟨areaIndex (0,2,5),true,(101513/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[135, 124, 8, 65, 83],⟨areaIndex (0,1,9),true,(111477/1000000)⟩⟩, .regular ⟨.polynomial 5,[134, 125, 0, 128, 43],⟨areaIndex (0,5,9),true,(12987/125000)⟩⟩,
   .regular ⟨.polynomial 7,[137, 106, 2, 7, 85],⟨areaIndex (1,2,5),true,(113291/1000000)⟩⟩, .regular ⟨.polynomial 8,[138, 64, 135, 119, 82],⟨areaIndex (0,2,9),true,(94349/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[136, 105, 18, 35, 37],⟨areaIndex (2,4,7),true,(5353/40000)⟩⟩, .regular ⟨.polynomial 10,[2, 66, 121, 109, 84],⟨areaIndex (2,5,9),true,(19357/200000)⟩⟩,
   .regular ⟨.polynomial 49,[113, 0, 111, 110, 41],⟨areaIndex (2,4,9),true,(52707/500000)⟩⟩, .regular ⟨.polynomial 50,[111, 103, 0, 105, 46],⟨areaIndex (2,3,4),true,(119359/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[112, 97, 3, 99, 20],⟨areaIndex (2,4,8),true,(76239/500000)⟩⟩, .regular ⟨.polynomial 52,[100, 27, 99, 98, 21],⟨areaIndex (4,8,9),true,(81341/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(81341/500000)⟩, ⟨areaIndex (2,4,8),true,(76239/500000)⟩, ⟨areaIndex (2,3,4),true,(119359/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(52707/500000)⟩, ⟨areaIndex (2,5,9),true,(19357/200000)⟩, ⟨areaIndex (2,4,7),true,(5353/40000)⟩,
   ⟨areaIndex (0,2,9),true,(94349/1000000)⟩, ⟨areaIndex (1,2,5),true,(113291/1000000)⟩, ⟨areaIndex (0,5,9),true,(12987/125000)⟩,
   ⟨areaIndex (0,1,9),true,(111477/1000000)⟩, ⟨areaIndex (0,2,5),true,(101513/1000000)⟩, ⟨areaIndex (4,5,7),true,(75247/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[114, 96, 4, 11, 49],⟨areaIndex (2,5,7),true,(29751/250000)⟩⟩, .regular ⟨.polynomial 54,[91, 49, 9, 107, 101],⟨areaIndex (0,3,9),false,(149689/200000)⟩⟩,
   .regular ⟨.polynomial 55,[136, 98, 10, 30, 51],⟨areaIndex (0,7,9),true,(26743/250000)⟩⟩, .regular ⟨.polynomial 56,[129, 15, 50, 118, 53],⟨areaIndex (1,3,9),true,(1193/8000)⟩⟩,
   .regular ⟨.polynomial 57,[119, 104, 8, 110, 52],⟨areaIndex (2,4,9),true,(122339/1000000)⟩⟩, .regular ⟨.polynomial 58,[111, 25, 0, 128, 120, 126, 49],⟨areaIndex (1,7,9),true,(103931/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[145, 34, 37, 112, 144, 106, 96],⟨areaIndex (3,5,7),true,(20633/200000)⟩⟩, .regular ⟨.polynomial 59,[146, 7, 112, 141, 139, 113, 56],⟨areaIndex (0,3,8),true,(28051/250000)⟩⟩,
   .regular ⟨.polynomial 60,[153, 109, 23, 140, 26, 21, 101],⟨areaIndex (1,5,8),true,(5559/31250)⟩⟩, .regular ⟨.polynomial 20,[108, 13, 120, 109, 10, 105, 47],⟨areaIndex (2,4,7),true,(31909/200000)⟩⟩,
   .regular ⟨.polynomial 61,[5, 37, 144, 121, 16, 109, 103],⟨areaIndex (7,8,9),true,(100183/1000000)⟩⟩, .regular ⟨.polynomial 21,[126, 130, 7, 122, 137, 115, 30],⟨areaIndex (1,2,3),true,(166411/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(166411/1000000)⟩, ⟨areaIndex (7,8,9),true,(100183/1000000)⟩, ⟨areaIndex (2,4,7),true,(31909/200000)⟩,
   ⟨areaIndex (1,5,8),true,(5559/31250)⟩, ⟨areaIndex (0,3,8),true,(28051/250000)⟩, ⟨areaIndex (3,5,7),true,(20633/200000)⟩,
   ⟨areaIndex (1,7,9),true,(103931/1000000)⟩, ⟨areaIndex (2,4,9),true,(122339/1000000)⟩, ⟨areaIndex (1,3,9),true,(1193/8000)⟩,
   ⟨areaIndex (0,7,9),true,(26743/250000)⟩, ⟨areaIndex (0,3,9),false,(149689/200000)⟩, ⟨areaIndex (2,5,7),true,(29751/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[4, 147, 119],⟨areaIndex (0,3,4),true,(74551/250000)⟩⟩, .regular ⟨.polynomial 26,[151, 10, 42],⟨areaIndex (0,3,9),true,(327443/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[34, 135, 4],⟨areaIndex (1,2,4),true,(189587/500000)⟩⟩, .regular ⟨.polynomial 63,[135, 6, 116],⟨areaIndex (1,4,5),true,(22743/62500)⟩⟩,
   .regular ⟨.polynomial 29,[9, 45, 112],⟨areaIndex (3,5,9),true,(80909/250000)⟩⟩, .regular ⟨.polynomial 30,[51, 113, 6],⟨areaIndex (5,8,9),true,(308171/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[32],⟨areaIndex (0,1,4),false,(688827/1000000)⟩⟩, .regular ⟨.polynomial 31,[37],⟨areaIndex (1,3,4),false,(642393/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15],⟨areaIndex (2,4,5),false,(877661/1000000)⟩⟩, .regular ⟨.polynomial 35,[4],⟨areaIndex (3,4,5),false,(556501/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10],⟨areaIndex (1,2,5),true,(166411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 143, 158, 44, 168, 116],⟨areaIndex (0,2,8),false,(315487/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(315487/500000)⟩, ⟨areaIndex (1,2,5),true,(166411/1000000)⟩, ⟨areaIndex (3,4,5),false,(556501/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(877661/1000000)⟩, ⟨areaIndex (1,3,4),false,(642393/1000000)⟩, ⟨areaIndex (0,1,4),false,(688827/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(308171/1000000)⟩, ⟨areaIndex (3,5,9),true,(80909/250000)⟩, ⟨areaIndex (1,4,5),true,(22743/62500)⟩,
   ⟨areaIndex (1,2,4),true,(189587/500000)⟩, ⟨areaIndex (0,3,9),true,(327443/1000000)⟩, ⟨areaIndex (0,3,4),true,(74551/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[5, 144, 159, 45, 118, 111],⟨areaIndex (1,8,9),false,(723657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 145, 160, 46, 35, 2, 4],⟨areaIndex (2,5,8),false,(604499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[119, 27, 161, 43, 12, 141, 132],⟨areaIndex (3,8,9),true,(133549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 138, 54, 51, 14, 29, 134],⟨areaIndex (3,4,7),true,(8023/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 139, 55, 52, 14, 143, 1],⟨areaIndex (3,7,9),true,(34531/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[27, 0, 26, 167, 161, 134, 11],⟨areaIndex (5,7,8),true,(14967/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 2, 151, 153, 156, 145, 25],⟨areaIndex (2,7,9),true,(97247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 20, 25, 150, 174, 163, 39],⟨areaIndex (0,5,7),true,(59/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 2, 143, 31, 27, 132, 32],⟨areaIndex (4,7,9),true,(218229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 134, 138, 140, 171, 49, 1],⟨areaIndex (0,7,8),true,(12927/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[56, 4, 133, 135, 140, 17, 5],⟨areaIndex (3,8,9),true,(8987/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[57, 5, 134, 136, 135, 2],⟨areaIndex (4,8,9),true,(21003/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(21003/125000)⟩, ⟨areaIndex (3,8,9),true,(8987/62500)⟩, ⟨areaIndex (0,7,8),true,(12927/100000)⟩,
   ⟨areaIndex (4,7,9),true,(218229/1000000)⟩, ⟨areaIndex (0,5,7),true,(59/625)⟩, ⟨areaIndex (2,7,9),true,(97247/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(14967/125000)⟩, ⟨areaIndex (3,7,9),true,(34531/250000)⟩, ⟨areaIndex (3,4,7),true,(8023/62500)⟩,
   ⟨areaIndex (3,8,9),true,(133549/1000000)⟩, ⟨areaIndex (2,5,8),false,(604499/1000000)⟩, ⟨areaIndex (1,8,9),false,(723657/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[85, 132, 3, 47, 178, 46, 42],⟨areaIndex (0,2,7),true,(167183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[86, 133, 4, 48, 22, 14, 163],⟨areaIndex (1,2,7),true,(36791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[87, 134, 5, 49, 87],⟨areaIndex (4,5,7),false,(118977/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[88, 21, 3, 140, 57, 182, 48],⟨areaIndex (0,1,8),true,(198779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[89, 22, 4, 141, 89],⟨areaIndex (5,8,9),false,(526113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,3,4, false⟩,[0, 30, 137, 11, 149, 148, 147],⟨areaIndex (3,4,7),true,(64209/500000)⟩⟩,
   .regular ⟨.polynomial 64,[141, 31],⟨areaIndex (0,4,9),true,(700033/1000000)⟩⟩, .regular ⟨.polynomial 0,[142, 32],⟨areaIndex (4,5,9),true,(700033/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 179, 164],⟨areaIndex (0,1,4),true,(384779/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 11, 156],⟨areaIndex (0,2,8),true,(389453/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[181, 12, 145],⟨areaIndex (0,4,7),true,(31527/100000)⟩⟩, .regular ⟨.polynomial 43,[9, 168, 37],⟨areaIndex (1,2,4),true,(399709/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(399709/1000000)⟩, ⟨areaIndex (0,4,7),true,(31527/100000)⟩, ⟨areaIndex (0,2,8),true,(389453/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(384779/1000000)⟩, ⟨areaIndex (4,5,9),true,(700033/1000000)⟩, ⟨areaIndex (0,4,9),true,(700033/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(64209/500000)⟩, ⟨areaIndex (5,8,9),false,(526113/1000000)⟩, ⟨areaIndex (0,1,8),true,(198779/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(118977/250000)⟩, ⟨areaIndex (1,2,7),true,(36791/250000)⟩, ⟨areaIndex (0,2,7),true,(167183/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 65,[10, 167, 159],⟨areaIndex (1,2,8),true,(83291/250000)⟩⟩, .regular ⟨.polynomial 44,[172, 170, 7],⟨areaIndex (1,3,4),true,(157209/500000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 161, 20],⟨areaIndex (2,5,8),true,(16587/50000)⟩⟩, .regular ⟨.polynomial 47,[152, 150, 21],⟨areaIndex (4,5,7),true,(38217/125000)⟩⟩,
   .regular ⟨.polynomial 48,[197, 189, 195, 194, 33],⟨areaIndex (0,2,5),true,(53127/500000)⟩⟩, .regular ⟨.polynomial 4,[198, 10, 8, 59, 146],⟨areaIndex (0,1,9),true,(28757/250000)⟩⟩,
   .regular ⟨.polynomial 5,[197, 11, 0, 191, 35],⟨areaIndex (0,5,9),true,(110043/1000000)⟩⟩, .regular ⟨.polynomial 8,[200, 50, 197, 181, 144],⟨areaIndex (0,2,9),true,(97849/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[33, 171, 182, 172, 106],⟨areaIndex (1,2,3),true,(44249/250000)⟩⟩, .regular ⟨.polynomial 10,[34, 52, 183, 171, 146],⟨areaIndex (2,5,9),true,(6839/62500)⟩⟩,
   .regular ⟨.polynomial 50,[172, 164, 53, 166, 107],⟨areaIndex (2,3,4),true,(62679/500000)⟩⟩, .regular ⟨.polynomial 51,[173, 158, 49, 160, 20],⟨areaIndex (2,4,8),true,(41699/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(41699/250000)⟩, ⟨areaIndex (2,3,4),true,(62679/500000)⟩, ⟨areaIndex (2,5,9),true,(6839/62500)⟩,
   ⟨areaIndex (1,2,3),true,(44249/250000)⟩, ⟨areaIndex (0,2,9),true,(97849/1000000)⟩, ⟨areaIndex (0,5,9),true,(110043/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(28757/250000)⟩, ⟨areaIndex (0,2,5),true,(53127/500000)⟩, ⟨areaIndex (4,5,7),true,(38217/125000)⟩,
   ⟨areaIndex (2,5,8),true,(16587/50000)⟩, ⟨areaIndex (1,3,4),true,(157209/500000)⟩, ⟨areaIndex (1,2,8),true,(83291/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[161, 27, 16, 159, 21],⟨areaIndex (4,8,9),true,(179443/1000000)⟩⟩, .regular ⟨.polynomial 53,[175, 157, 3, 9, 110],⟨areaIndex (2,5,7),true,(124497/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[152, 110, 7, 168, 18],⟨areaIndex (0,3,9),false,(370589/500000)⟩⟩, .regular ⟨.polynomial 55,[20, 159, 8, 30, 112],⟨areaIndex (0,7,9),true,(113217/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[179, 20, 6, 170, 112],⟨areaIndex (2,4,9),true,(31307/250000)⟩⟩, .regular ⟨.polynomial 67,[42, 200, 14, 20, 16, 202, 158],⟨areaIndex (1,5,8),true,(39499/200000)⟩⟩,
   .regular ⟨.polynomial 18,[205, 33, 34, 172, 204, 22, 156],⟨areaIndex (3,5,7),true,(107003/1000000)⟩⟩, .regular ⟨.polynomial 59,[206, 6, 172, 24, 199, 173, 116],⟨areaIndex (0,3,8),true,(114897/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[167, 10, 179, 24, 8, 164, 27],⟨areaIndex (2,4,7),true,(17257/100000)⟩⟩, .regular ⟨.polynomial 22,[25, 180, 11, 168, 4, 39, 48],⟨areaIndex (7,8,9),true,(102857/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 166, 54, 39, 47, 37, 49],⟨areaIndex (1,7,9),true,(31013/250000)⟩⟩, .regular ⟨.polynomial 69,[164, 206, 11],⟨areaIndex (0,2,8),false,(621781/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(621781/1000000)⟩, ⟨areaIndex (1,7,9),true,(31013/250000)⟩, ⟨areaIndex (7,8,9),true,(102857/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(17257/100000)⟩, ⟨areaIndex (0,3,8),true,(114897/1000000)⟩, ⟨areaIndex (3,5,7),true,(107003/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(39499/200000)⟩, ⟨areaIndex (2,4,9),true,(31307/250000)⟩, ⟨areaIndex (0,7,9),true,(113217/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(370589/500000)⟩, ⟨areaIndex (2,5,7),true,(124497/1000000)⟩, ⟨areaIndex (4,8,9),true,(179443/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 62,[4, 207, 179],⟨areaIndex (0,3,4),true,(300897/1000000)⟩⟩, .regular ⟨.polynomial 26,[211, 9, 44],⟨areaIndex (0,3,9),true,(344341/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 195, 5],⟨areaIndex (1,2,4),true,(206367/500000)⟩⟩, .regular ⟨.polynomial 63,[195, 9, 176],⟨areaIndex (1,4,5),true,(76699/200000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 47, 172],⟨areaIndex (3,5,9),true,(338127/1000000)⟩⟩, .regular ⟨.polynomial 30,[47, 173, 7],⟨areaIndex (5,8,9),true,(315593/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[28],⟨areaIndex (0,1,4),false,(342791/500000)⟩⟩, .regular ⟨.polynomial 31,[34],⟨areaIndex (1,3,4),false,(615221/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[36],⟨areaIndex (2,5,9),false,(299967/1000000)⟩⟩, .regular ⟨.polynomial 35,[4],⟨areaIndex (3,4,5),false,(54201/100000)⟩⟩,
   .regular ⟨.polynomial 37,[25],⟨areaIndex (1,2,5),true,(44249/250000)⟩⟩, .regular ⟨.polynomial 39,[24],⟨areaIndex (2,4,5),false,(437321/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(437321/500000)⟩, ⟨areaIndex (1,2,5),true,(44249/250000)⟩, ⟨areaIndex (3,4,5),false,(54201/100000)⟩,
   ⟨areaIndex (2,5,9),false,(299967/1000000)⟩, ⟨areaIndex (1,3,4),false,(615221/1000000)⟩, ⟨areaIndex (0,1,4),false,(342791/500000)⟩,
   ⟨areaIndex (5,8,9),true,(315593/1000000)⟩, ⟨areaIndex (3,5,9),true,(338127/1000000)⟩, ⟨areaIndex (1,4,5),true,(76699/200000)⟩,
   ⟨areaIndex (1,2,4),true,(206367/500000)⟩, ⟨areaIndex (0,3,9),true,(344341/1000000)⟩, ⟨areaIndex (0,3,4),true,(300897/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[5, 204, 219, 44, 178, 171],⟨areaIndex (1,8,9),false,(361517/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[178, 25, 220, 39, 32, 1],⟨areaIndex (2,5,8),false,(596787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[14, 197, 52, 49, 13, 27, 193],⟨areaIndex (3,4,7),true,(65411/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[15, 198, 53, 50, 13, 202, 52],⟨areaIndex (3,7,9),true,(144249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[25, 0, 24, 226, 220, 193, 10],⟨areaIndex (5,7,8),true,(12093/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[9, 2, 210, 212, 215, 204, 24],⟨areaIndex (2,7,9),true,(97871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[5, 20, 19, 209, 233, 222, 35],⟨areaIndex (0,5,7),true,(11899/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[5, 2, 202, 29, 26, 47, 30],⟨areaIndex (4,7,9),true,(3533/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[10, 193, 197, 199, 230, 45, 1],⟨areaIndex (0,7,8),true,(131513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[54, 4, 192, 194, 199, 16, 5],⟨areaIndex (3,8,9),true,(37729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[55, 5, 193, 195, 50, 2],⟨areaIndex (4,8,9),true,(180983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[144, 191, 3, 43, 237, 42, 39],⟨areaIndex (0,2,7),true,(85349/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(85349/500000)⟩, ⟨areaIndex (4,8,9),true,(180983/1000000)⟩, ⟨areaIndex (3,8,9),true,(37729/250000)⟩,
   ⟨areaIndex (0,7,8),true,(131513/1000000)⟩, ⟨areaIndex (4,7,9),true,(3533/15625)⟩, ⟨areaIndex (0,5,7),true,(11899/125000)⟩,
   ⟨areaIndex (2,7,9),true,(97871/1000000)⟩, ⟨areaIndex (5,7,8),true,(12093/100000)⟩, ⟨areaIndex (3,7,9),true,(144249/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65411/500000)⟩, ⟨areaIndex (2,5,8),false,(596787/1000000)⟩, ⟨areaIndex (1,8,9),false,(361517/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[145, 192, 4, 44, 21, 13, 222],⟨areaIndex (1,2,7),true,(30981/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[146, 193, 5, 45, 146],⟨areaIndex (4,5,7),false,(18721/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[147, 20, 3, 199, 53, 241, 44],⟨areaIndex (0,1,8),true,(212587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[148, 21, 4, 200, 148],⟨areaIndex (5,8,9),false,(256577/500000)⟩⟩,
   .regular ⟨.polynomial 64,[199, 30],⟨areaIndex (0,4,9),true,(702707/1000000)⟩⟩, .regular ⟨.polynomial 0,[200, 31],⟨areaIndex (4,5,9),true,(702707/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 237, 222],⟨areaIndex (0,1,4),true,(398587/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 10, 214],⟨areaIndex (0,2,8),true,(395211/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[239, 11, 203],⟨areaIndex (0,4,7),true,(317513/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 226, 36],⟨areaIndex (1,2,4),true,(16819/40000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 225, 217],⟨areaIndex (1,2,8),true,(68181/200000)⟩⟩, .regular ⟨.polynomial 44,[230, 228, 20],⟨areaIndex (1,3,4),true,(158411/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(158411/500000)⟩, ⟨areaIndex (1,2,8),true,(68181/200000)⟩, ⟨areaIndex (1,2,4),true,(16819/40000)⟩,
   ⟨areaIndex (0,4,7),true,(317513/1000000)⟩, ⟨areaIndex (0,2,8),true,(395211/1000000)⟩, ⟨areaIndex (0,1,4),true,(398587/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(702707/1000000)⟩, ⟨areaIndex (0,4,9),true,(702707/1000000)⟩, ⟨areaIndex (5,8,9),false,(256577/500000)⟩,
   ⟨areaIndex (0,1,8),true,(212587/1000000)⟩, ⟨areaIndex (4,5,7),false,(18721/40000)⟩, ⟨areaIndex (1,2,7),true,(30981/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[46, 219, 19],⟨areaIndex (2,5,8),true,(338427/1000000)⟩⟩, .regular ⟨.polynomial 47,[210, 208, 20],⟨areaIndex (4,5,7),true,(30693/100000)⟩⟩,
   .regular ⟨.polynomial 48,[255, 247, 253, 252, 31],⟨areaIndex (0,2,5),true,(106757/1000000)⟩⟩, .regular ⟨.polynomial 4,[256, 10, 8, 55, 204],⟨areaIndex (0,1,9),true,(11837/100000)⟩⟩,
   .regular ⟨.polynomial 5,[255, 11, 0, 249, 33],⟨areaIndex (0,5,9),true,(5569/50000)⟩⟩, .regular ⟨.polynomial 8,[258, 48, 255, 239, 202],⟨areaIndex (0,2,9),true,(19639/200000)⟩⟩,
   .regular ⟨.polynomial 66,[31, 229, 240, 230, 33],⟨areaIndex (1,2,3),true,(91919/500000)⟩⟩, .regular ⟨.polynomial 10,[32, 50, 241, 229, 204],⟨areaIndex (2,5,9),true,(13969/125000)⟩⟩,
   .regular ⟨.polynomial 70,[253, 21, 251, 14, 206],⟨areaIndex (4,5,8),true,(747/8000)⟩⟩, .regular ⟨.polynomial 50,[231, 223, 52, 225, 166],⟨areaIndex (2,3,4),true,(63191/500000)⟩⟩,
   .regular ⟨.polynomial 51,[232, 217, 49, 1, 20],⟨areaIndex (2,4,8),true,(43083/250000)⟩⟩, .regular ⟨.polynomial 52,[2, 27, 17, 218, 21],⟨areaIndex (4,8,9),true,(23093/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(23093/125000)⟩, ⟨areaIndex (2,4,8),true,(43083/250000)⟩, ⟨areaIndex (2,3,4),true,(63191/500000)⟩,
   ⟨areaIndex (4,5,8),true,(747/8000)⟩, ⟨areaIndex (2,5,9),true,(13969/125000)⟩, ⟨areaIndex (1,2,3),true,(91919/500000)⟩,
   ⟨areaIndex (0,2,9),true,(19639/200000)⟩, ⟨areaIndex (0,5,9),true,(5569/50000)⟩, ⟨areaIndex (0,1,9),true,(11837/100000)⟩,
   ⟨areaIndex (0,2,5),true,(106757/1000000)⟩, ⟨areaIndex (4,5,7),true,(30693/100000)⟩, ⟨areaIndex (2,5,8),true,(338427/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[234, 216, 4, 10, 169],⟨areaIndex (2,5,7),true,(125571/1000000)⟩⟩, .regular ⟨.polynomial 54,[211, 169, 8, 227, 19],⟨areaIndex (0,3,9),false,(738181/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 218, 9, 30, 171],⟨areaIndex (0,7,9),true,(115019/1000000)⟩⟩, .regular ⟨.polynomial 57,[238, 21, 7, 229, 171],⟨areaIndex (2,4,9),true,(63001/500000)⟩⟩,
   .regular ⟨.polynomial 67,[41, 259, 15, 21, 17, 261, 217],⟨areaIndex (1,5,8),true,(207647/1000000)⟩⟩, .regular ⟨.polynomial 18,[264, 33, 34, 231, 263, 23, 215],⟨areaIndex (3,5,7),true,(54101/500000)⟩⟩,
   .regular ⟨.polynomial 59,[265, 6, 231, 25, 258, 232, 175],⟨areaIndex (0,3,8),true,(115839/1000000)⟩⟩, .regular ⟨.polynomial 20,[226, 11, 238, 25, 8, 223, 27],⟨areaIndex (2,4,7),true,(89419/500000)⟩⟩,
   .regular ⟨.polynomial 22,[26, 239, 12, 227, 4, 39, 44],⟨areaIndex (7,8,9),true,(52011/500000)⟩⟩, .regular ⟨.polynomial 68,[23, 225, 53, 39, 46, 37, 45],⟨areaIndex (1,7,9),true,(66689/500000)⟩⟩,
   .regular ⟨.polynomial 69,[223, 265, 11],⟨areaIndex (0,2,8),false,(123249/200000)⟩⟩, .regular ⟨.polynomial 62,[4, 266, 238],⟨areaIndex (0,3,4),true,(301839/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(301839/1000000)⟩, ⟨areaIndex (0,2,8),false,(123249/200000)⟩, ⟨areaIndex (1,7,9),true,(66689/500000)⟩,
   ⟨areaIndex (7,8,9),true,(52011/500000)⟩, ⟨areaIndex (2,4,7),true,(89419/500000)⟩, ⟨areaIndex (0,3,8),true,(115839/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(54101/500000)⟩, ⟨areaIndex (1,5,8),true,(207647/1000000)⟩, ⟨areaIndex (2,4,9),true,(63001/500000)⟩,
   ⟨areaIndex (0,7,9),true,(115019/1000000)⟩, ⟨areaIndex (0,3,9),false,(738181/1000000)⟩, ⟨areaIndex (2,5,7),true,(125571/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[270, 9, 44],⟨areaIndex (0,3,9),true,(88067/250000)⟩⟩, .regular ⟨.polynomial 71,[40, 10, 4],⟨areaIndex (0,8,9),true,(175277/500000)⟩⟩,
   .regular ⟨.polynomial 27,[37, 255, 6],⟨areaIndex (1,2,4),true,(426743/1000000)⟩⟩, .regular ⟨.polynomial 72,[242, 240, 18],⟨areaIndex (3,4,5),true,(447/1600)⟩⟩,
   .regular ⟨.polynomial 29,[10, 48, 232],⟨areaIndex (3,5,9),true,(345451/1000000)⟩⟩, .regular ⟨.polynomial 73,[20, 236, 48],⟨areaIndex (4,5,7),true,(61461/200000)⟩⟩,
   .regular ⟨.polynomial 30,[49, 234, 9],⟨areaIndex (5,8,9),true,(4968/15625)⟩⟩, .regular ⟨.polynomial 31,[31],⟨areaIndex (0,1,4),false,(341589/500000)⟩⟩,
   .regular ⟨.polynomial 31,[37],⟨areaIndex (1,3,4),false,(601413/1000000)⟩⟩, .regular ⟨.polynomial 33,[39],⟨areaIndex (2,5,9),false,(297293/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (3,5,9),false,(300381/500000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (3,4,5),false,(267343/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(267343/500000)⟩, ⟨areaIndex (3,5,9),false,(300381/500000)⟩, ⟨areaIndex (2,5,9),false,(297293/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(601413/1000000)⟩, ⟨areaIndex (0,1,4),false,(341589/500000)⟩, ⟨areaIndex (5,8,9),true,(4968/15625)⟩,
   ⟨areaIndex (4,5,7),true,(61461/200000)⟩, ⟨areaIndex (3,5,9),true,(345451/1000000)⟩, ⟨areaIndex (3,4,5),true,(447/1600)⟩,
   ⟨areaIndex (1,2,4),true,(426743/1000000)⟩, ⟨areaIndex (0,8,9),true,(175277/500000)⟩, ⟨areaIndex (0,3,9),true,(88067/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 37,[29],⟨areaIndex (1,2,5),true,(91919/500000)⟩⟩, .regular ⟨.polynomial 39,[27],⟨areaIndex (2,4,5),false,(436809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 266, 281, 47, 240, 233],⟨areaIndex (1,8,9),false,(90321/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[240, 28, 282, 43, 36, 1],⟨areaIndex (2,5,8),false,(589813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[17, 259, 55, 52, 16, 30, 255],⟨areaIndex (3,4,7),true,(3291/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 260, 56, 53, 16, 264, 55],⟨areaIndex (3,7,9),true,(148169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 0, 27, 288, 282, 255, 11],⟨areaIndex (5,7,8),true,(6067/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[241, 31, 17, 286, 288, 49],⟨areaIndex (4,5,8),true,(23443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 3, 273, 275, 278, 267, 28],⟨areaIndex (2,7,9),true,(98103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 24, 23, 272, 296, 285, 40],⟨areaIndex (0,5,7),true,(19073/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 265, 33, 30, 52, 34],⟨areaIndex (4,7,9),true,(229441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 260, 262, 293, 50, 1],⟨areaIndex (0,7,8),true,(132461/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(132461/1000000)⟩, ⟨areaIndex (4,7,9),true,(229441/1000000)⟩, ⟨areaIndex (0,5,7),true,(19073/200000)⟩,
   ⟨areaIndex (2,7,9),true,(98103/1000000)⟩, ⟨areaIndex (4,5,8),true,(23443/250000)⟩, ⟨areaIndex (5,7,8),true,(6067/50000)⟩,
   ⟨areaIndex (3,7,9),true,(148169/1000000)⟩, ⟨areaIndex (3,4,7),true,(3291/25000)⟩, ⟨areaIndex (2,5,8),false,(589813/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(90321/125000)⟩, ⟨areaIndex (2,4,5),false,(436809/500000)⟩, ⟨areaIndex (1,2,5),true,(91919/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[58, 5, 255, 4, 262, 19, 6],⟨areaIndex (3,8,9),true,(154217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[59, 6, 256, 5, 55, 2],⟨areaIndex (4,8,9),true,(185603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[207, 254, 3, 20, 300, 47, 44],⟨areaIndex (0,2,7),true,(42771/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[208, 255, 4, 21, 24, 14, 285],⟨areaIndex (1,2,7),true,(158909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[209, 256, 5, 22, 274, 44],⟨areaIndex (2,5,7),true,(15703/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[210, 257, 6, 23, 210],⟨areaIndex (4,5,7),false,(58087/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[211, 23, 4, 10, 59, 305, 50],⟨areaIndex (0,1,8),true,(219459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[212, 24, 5, 11, 212],⟨areaIndex (5,8,9),false,(253881/500000)⟩⟩,
   .regular ⟨.polynomial 64,[263, 35],⟨areaIndex (0,4,9),true,(10998/15625)⟩⟩, .regular ⟨.polynomial 0,[264, 36],⟨areaIndex (4,5,9),true,(10998/15625)⟩⟩,
   .regular ⟨.polynomial 40,[3, 301, 286],⟨areaIndex (0,1,4),true,(405459/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 11, 278],⟨areaIndex (0,2,8),true,(79309/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(79309/200000)⟩, ⟨areaIndex (0,1,4),true,(405459/1000000)⟩, ⟨areaIndex (4,5,9),true,(10998/15625)⟩,
   ⟨areaIndex (0,4,9),true,(10998/15625)⟩, ⟨areaIndex (5,8,9),false,(253881/500000)⟩, ⟨areaIndex (0,1,8),true,(219459/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(58087/125000)⟩, ⟨areaIndex (2,5,7),true,(15703/125000)⟩, ⟨areaIndex (1,2,7),true,(158909/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(42771/250000)⟩, ⟨areaIndex (4,8,9),true,(185603/1000000)⟩, ⟨areaIndex (3,8,9),true,(154217/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[303, 12, 267],⟨areaIndex (0,4,7),true,(318461/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 290, 41],⟨areaIndex (1,2,4),true,(430747/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 289, 281],⟨areaIndex (1,2,8),true,(344909/1000000)⟩⟩, .regular ⟨.polynomial 44,[294, 292, 22],⟨areaIndex (1,3,4),true,(7941/25000)⟩⟩,
   .regular ⟨.polynomial 74,[292, 47, 20],⟨areaIndex (1,4,5),true,(394419/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 284, 22],⟨areaIndex (2,5,8),true,(84991/250000)⟩⟩,
   .regular ⟨.polynomial 75,[281, 279, 22],⟨areaIndex (3,4,5),true,(69943/250000)⟩⟩, .regular ⟨.polynomial 47,[23, 274, 24],⟨areaIndex (4,5,7),true,(19257/62500)⟩⟩,
   .regular ⟨.polynomial 48,[321, 313, 319, 318, 36],⟨areaIndex (0,2,5),true,(107133/1000000)⟩⟩, .regular ⟨.polynomial 4,[322, 12, 10, 63, 270],⟨areaIndex (0,1,9),true,(23883/200000)⟩⟩,
   .regular ⟨.polynomial 5,[321, 13, 0, 315, 38],⟨areaIndex (0,5,9),true,(14009/125000)⟩⟩, .regular ⟨.polynomial 8,[324, 55, 321, 305, 268],⟨areaIndex (0,2,9),true,(6143/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(6143/62500)⟩, ⟨areaIndex (0,5,9),true,(14009/125000)⟩, ⟨areaIndex (0,1,9),true,(23883/200000)⟩,
   ⟨areaIndex (0,2,5),true,(107133/1000000)⟩, ⟨areaIndex (4,5,7),true,(19257/62500)⟩, ⟨areaIndex (3,4,5),true,(69943/250000)⟩,
   ⟨areaIndex (2,5,8),true,(84991/250000)⟩, ⟨areaIndex (1,4,5),true,(394419/1000000)⟩, ⟨areaIndex (1,3,4),true,(7941/25000)⟩,
   ⟨areaIndex (1,2,8),true,(344909/1000000)⟩, ⟨areaIndex (1,2,4),true,(430747/1000000)⟩, ⟨areaIndex (0,4,7),true,(318461/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 66,[35, 295, 306, 296, 38],⟨areaIndex (1,2,3),true,(187631/1000000)⟩⟩, .regular ⟨.polynomial 10,[36, 57, 307, 295, 270],⟨areaIndex (2,5,9),true,(1413/12500)⟩⟩,
   .regular ⟨.polynomial 70,[319, 24, 317, 16, 272],⟨areaIndex (4,5,8),true,(46993/500000)⟩⟩, .regular ⟨.polynomial 50,[297, 289, 59, 8, 232],⟨areaIndex (2,3,4),true,(6339/50000)⟩⟩,
   .regular ⟨.polynomial 51,[298, 283, 56, 1, 22],⟨areaIndex (2,4,8),true,(175061/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 30, 19, 284, 23],⟨areaIndex (4,8,9),true,(187271/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[300, 282, 4, 10, 235],⟨areaIndex (2,5,7),true,(126243/1000000)⟩⟩, .regular ⟨.polynomial 54,[277, 44, 8, 293, 21],⟨areaIndex (0,3,9),false,(736399/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 284, 9, 33, 237],⟨areaIndex (0,7,9),true,(115829/1000000)⟩⟩, .regular ⟨.polynomial 57,[304, 23, 7, 295, 46],⟨areaIndex (2,4,9),true,(6323/50000)⟩⟩,
   .regular ⟨.polynomial 67,[45, 325, 16, 23, 19, 327, 283],⟨areaIndex (1,5,8),true,(26517/125000)⟩⟩, .regular ⟨.polynomial 18,[330, 36, 37, 297, 329, 25, 281],⟨areaIndex (3,5,7),true,(21739/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(21739/200000)⟩, ⟨areaIndex (1,5,8),true,(26517/125000)⟩, ⟨areaIndex (2,4,9),true,(6323/50000)⟩,
   ⟨areaIndex (0,7,9),true,(115829/1000000)⟩, ⟨areaIndex (0,3,9),false,(736399/1000000)⟩, ⟨areaIndex (2,5,7),true,(126243/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(187271/1000000)⟩, ⟨areaIndex (2,4,8),true,(175061/1000000)⟩, ⟨areaIndex (2,3,4),true,(6339/50000)⟩,
   ⟨areaIndex (4,5,8),true,(46993/500000)⟩, ⟨areaIndex (2,5,9),true,(1413/12500)⟩, ⟨areaIndex (1,2,3),true,(187631/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 59,[331, 6, 297, 27, 324, 298, 241],⟨areaIndex (0,3,8),true,(29069/250000)⟩⟩, .regular ⟨.polynomial 20,[292, 11, 304, 27, 8, 289, 29],⟨areaIndex (2,4,7),true,(90843/500000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 305, 12, 293, 4, 43, 48],⟨areaIndex (7,8,9),true,(104527/1000000)⟩⟩, .regular ⟨.polynomial 68,[25, 291, 22, 42, 50, 40, 49],⟨areaIndex (1,7,9),true,(138427/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[289, 331, 11],⟨areaIndex (0,2,8),false,(153379/250000)⟩⟩, .regular ⟨.polynomial 62,[4, 332, 304],⟨areaIndex (0,3,4),true,(75569/250000)⟩⟩,
   .regular ⟨.polynomial 26,[336, 9, 48],⟨areaIndex (0,3,9),true,(178499/500000)⟩⟩, .regular ⟨.polynomial 71,[43, 10, 4],⟨areaIndex (0,8,9),true,(352817/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[40, 321, 6],⟨areaIndex (1,2,4),true,(86719/200000)⟩⟩, .regular ⟨.polynomial 72,[308, 306, 18],⟨areaIndex (3,4,5),true,(139993/500000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 52, 298],⟨areaIndex (3,5,9),true,(43733/125000)⟩⟩, .regular ⟨.polynomial 73,[20, 302, 52],⟨areaIndex (4,5,7),true,(154163/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(154163/500000)⟩, ⟨areaIndex (3,5,9),true,(43733/125000)⟩, ⟨areaIndex (3,4,5),true,(139993/500000)⟩,
   ⟨areaIndex (1,2,4),true,(86719/200000)⟩, ⟨areaIndex (0,8,9),true,(352817/1000000)⟩, ⟨areaIndex (0,3,9),true,(178499/500000)⟩,
   ⟨areaIndex (0,3,4),true,(75569/250000)⟩, ⟨areaIndex (0,2,8),false,(153379/250000)⟩, ⟨areaIndex (1,7,9),true,(138427/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(104527/1000000)⟩, ⟨areaIndex (2,4,7),true,(90843/500000)⟩, ⟨areaIndex (0,3,8),true,(29069/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[53, 300, 9],⟨areaIndex (5,8,9),true,(318867/1000000)⟩⟩, .regular ⟨.polynomial 31,[33],⟨areaIndex (0,1,4),false,(17059/25000)⟩⟩,
   .regular ⟨.polynomial 31,[39],⟨areaIndex (1,3,4),false,(594541/1000000)⟩⟩, .regular ⟨.polynomial 33,[41],⟨areaIndex (2,5,9),false,(4627/15625)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (3,5,9),false,(600151/1000000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (3,4,5),false,(530273/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[29],⟨areaIndex (1,2,5),true,(187631/1000000)⟩⟩, .regular ⟨.polynomial 39,[27],⟨areaIndex (2,4,5),false,(43661/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 332, 347, 49, 306, 299],⟨areaIndex (1,8,9),false,(722409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[306, 28, 348, 45, 36, 1],⟨areaIndex (2,5,8),false,(293213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[17, 325, 58, 55, 16, 30, 321],⟨areaIndex (3,4,7),true,(8251/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 326, 59, 56, 16, 330, 58],⟨areaIndex (3,7,9),true,(150089/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(150089/1000000)⟩, ⟨areaIndex (3,4,7),true,(8251/62500)⟩, ⟨areaIndex (2,5,8),false,(293213/500000)⟩,
   ⟨areaIndex (1,8,9),false,(722409/1000000)⟩, ⟨areaIndex (2,4,5),false,(43661/50000)⟩, ⟨areaIndex (1,2,5),true,(187631/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(530273/1000000)⟩, ⟨areaIndex (3,5,9),false,(600151/1000000)⟩, ⟨areaIndex (2,5,9),false,(4627/15625)⟩,
   ⟨areaIndex (1,3,4),false,(594541/1000000)⟩, ⟨areaIndex (0,1,4),false,(17059/25000)⟩, ⟨areaIndex (5,8,9),true,(318867/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 0, 27, 354, 348, 321, 11],⟨areaIndex (5,7,8),true,(30381/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[307, 31, 17, 352, 354, 51],⟨areaIndex (4,5,8),true,(47081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 3, 339, 341, 344, 333, 28],⟨areaIndex (2,7,9),true,(98233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 24, 23, 338, 362, 351, 40],⟨areaIndex (0,5,7),true,(19091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 331, 33, 30, 54, 34],⟨areaIndex (4,7,9),true,(231121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 326, 328, 359, 52, 1],⟨areaIndex (0,7,8),true,(33243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[60, 5, 321, 4, 328, 19, 6],⟨areaIndex (3,8,9),true,(77987/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[61, 6, 322, 5, 57, 2],⟨areaIndex (4,8,9),true,(93849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[273, 320, 3, 20, 366, 47, 44],⟨areaIndex (0,2,7),true,(42817/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[274, 321, 4, 21, 24, 14, 351],⟨areaIndex (1,2,7),true,(80513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[275, 322, 5, 22, 340, 44],⟨areaIndex (2,5,7),true,(63137/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[276, 323, 6, 23, 276],⟨areaIndex (4,5,7),false,(57877/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(57877/125000)⟩, ⟨areaIndex (2,5,7),true,(63137/500000)⟩, ⟨areaIndex (1,2,7),true,(80513/500000)⟩,
   ⟨areaIndex (0,2,7),true,(42817/250000)⟩, ⟨areaIndex (4,8,9),true,(93849/500000)⟩, ⟨areaIndex (3,8,9),true,(77987/500000)⟩,
   ⟨areaIndex (0,7,8),true,(33243/250000)⟩, ⟨areaIndex (4,7,9),true,(231121/1000000)⟩, ⟨areaIndex (0,5,7),true,(19091/200000)⟩,
   ⟨areaIndex (2,7,9),true,(98233/1000000)⟩, ⟨areaIndex (4,5,8),true,(47081/500000)⟩, ⟨areaIndex (5,7,8),true,(30381/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[277, 23, 4, 10, 61, 371, 50],⟨areaIndex (0,1,8),true,(13921/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[278, 24, 5, 11, 278],⟨areaIndex (5,8,9),false,(505277/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[329, 35],⟨areaIndex (0,4,9),true,(704377/1000000)⟩⟩, .regular ⟨.polynomial 0,[330, 36],⟨areaIndex (4,5,9),true,(704377/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 367, 352],⟨areaIndex (0,1,4),true,(12773/31250)⟩⟩, .regular ⟨.polynomial 41,[8, 11, 344],⟨areaIndex (0,2,8),true,(9931/25000)⟩⟩,
   .regular ⟨.polynomial 42,[369, 12, 333],⟨areaIndex (0,4,7),true,(79743/250000)⟩⟩, .regular ⟨.polynomial 76,[325, 0, 14],⟨areaIndex (0,7,9),false,(82511/250000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 357, 42],⟨areaIndex (1,2,4),true,(6808/15625)⟩⟩, .regular ⟨.polynomial 65,[11, 356, 348],⟨areaIndex (1,2,8),true,(173513/500000)⟩⟩,
   .regular ⟨.polynomial 44,[361, 359, 23],⟨areaIndex (1,3,4),true,(4969/15625)⟩⟩, .regular ⟨.polynomial 74,[359, 48, 21],⟨areaIndex (1,4,5),true,(199649/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(199649/500000)⟩, ⟨areaIndex (1,3,4),true,(4969/15625)⟩, ⟨areaIndex (1,2,8),true,(173513/500000)⟩,
   ⟨areaIndex (1,2,4),true,(6808/15625)⟩, ⟨areaIndex (0,7,9),false,(82511/250000)⟩, ⟨areaIndex (0,4,7),true,(79743/250000)⟩,
   ⟨areaIndex (0,2,8),true,(9931/25000)⟩, ⟨areaIndex (0,1,4),true,(12773/31250)⟩, ⟨areaIndex (4,5,9),true,(704377/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(704377/1000000)⟩, ⟨areaIndex (5,8,9),false,(505277/1000000)⟩, ⟨areaIndex (0,1,8),true,(13921/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[13, 351, 23],⟨areaIndex (2,5,8),true,(170399/500000)⟩⟩, .regular ⟨.polynomial 75,[348, 346, 23],⟨areaIndex (3,4,5),true,(140081/500000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 341, 25],⟨areaIndex (4,5,7),true,(154343/500000)⟩⟩, .regular ⟨.polynomial 48,[388, 380, 386, 385, 37],⟨areaIndex (0,2,5),true,(107261/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[389, 13, 11, 64, 337],⟨areaIndex (0,1,9),true,(119877/1000000)⟩⟩, .regular ⟨.polynomial 5,[388, 14, 0, 382, 39],⟨areaIndex (0,5,9),true,(56169/500000)⟩⟩,
   .regular ⟨.polynomial 8,[391, 56, 388, 372, 335],⟨areaIndex (0,2,9),true,(98343/1000000)⟩⟩, .regular ⟨.polynomial 66,[36, 362, 373, 363, 39],⟨areaIndex (1,2,3),true,(189561/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 58, 374, 362, 337],⟨areaIndex (2,5,9),true,(113767/1000000)⟩⟩, .regular ⟨.polynomial 70,[386, 25, 384, 17, 339],⟨areaIndex (4,5,8),true,(94261/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[364, 356, 60, 8, 299],⟨areaIndex (2,3,4),true,(63503/500000)⟩⟩, .regular ⟨.polynomial 51,[365, 350, 57, 1, 23],⟨areaIndex (2,4,8),true,(88191/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(88191/500000)⟩, ⟨areaIndex (2,3,4),true,(63503/500000)⟩, ⟨areaIndex (4,5,8),true,(94261/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(113767/1000000)⟩, ⟨areaIndex (1,2,3),true,(189561/1000000)⟩, ⟨areaIndex (0,2,9),true,(98343/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(56169/500000)⟩, ⟨areaIndex (0,1,9),true,(119877/1000000)⟩, ⟨areaIndex (0,2,5),true,(107261/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(154343/500000)⟩, ⟨areaIndex (3,4,5),true,(140081/500000)⟩, ⟨areaIndex (2,5,8),true,(170399/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 52,[2, 31, 20, 351, 24],⟨areaIndex (4,8,9),true,(18853/100000)⟩⟩, .regular ⟨.polynomial 53,[367, 349, 4, 10, 302],⟨areaIndex (2,5,7),true,(126611/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[18, 26, 19, 350, 33],⟨areaIndex (0,5,7),false,(133211/250000)⟩⟩, .regular ⟨.polynomial 54,[345, 46, 9, 361, 23],⟨areaIndex (0,3,9),false,(22971/31250)⟩⟩,
   .regular ⟨.polynomial 55,[25, 352, 10, 35, 305],⟨areaIndex (0,7,9),true,(58103/500000)⟩⟩, .regular ⟨.polynomial 57,[372, 25, 8, 363, 48],⟨areaIndex (2,4,9),true,(6339/50000)⟩⟩,
   .regular ⟨.polynomial 67,[47, 393, 17, 25, 20, 395, 351],⟨areaIndex (1,5,8),true,(21441/100000)⟩⟩, .regular ⟨.polynomial 18,[398, 38, 39, 365, 397, 27, 349],⟨areaIndex (3,5,7),true,(13617/125000)⟩⟩,
   .regular ⟨.polynomial 59,[399, 7, 365, 29, 392, 366, 309],⟨areaIndex (0,3,8),true,(29121/250000)⟩⟩, .regular ⟨.polynomial 20,[360, 12, 372, 29, 9, 357, 31],⟨areaIndex (2,4,7),true,(183049/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[30, 373, 13, 361, 4, 45, 50],⟨areaIndex (7,8,9),true,(104777/1000000)⟩⟩, .regular ⟨.polynomial 68,[26, 359, 23, 44, 52, 42, 51],⟨areaIndex (1,7,9),true,(17623/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(17623/125000)⟩, ⟨areaIndex (7,8,9),true,(104777/1000000)⟩, ⟨areaIndex (2,4,7),true,(183049/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(29121/250000)⟩, ⟨areaIndex (3,5,7),true,(13617/125000)⟩, ⟨areaIndex (1,5,8),true,(21441/100000)⟩,
   ⟨areaIndex (2,4,9),true,(6339/50000)⟩, ⟨areaIndex (0,7,9),true,(58103/500000)⟩, ⟨areaIndex (0,3,9),false,(22971/31250)⟩,
   ⟨areaIndex (0,5,7),false,(133211/250000)⟩, ⟨areaIndex (2,5,7),true,(126611/1000000)⟩, ⟨areaIndex (4,8,9),true,(18853/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 69,[357, 399, 12],⟨areaIndex (0,2,8),false,(122439/200000)⟩⟩, .regular ⟨.polynomial 62,[4, 400, 372],⟨areaIndex (0,3,4),true,(75621/250000)⟩⟩,
   .regular ⟨.polynomial 26,[404, 9, 50],⟨areaIndex (0,3,9),true,(71859/200000)⟩⟩, .regular ⟨.polynomial 78,[32, 12, 39],⟨areaIndex (0,4,5),false,(84611/125000)⟩⟩,
   .regular ⟨.polynomial 71,[46, 11, 5],⟨areaIndex (0,8,9),true,(70791/200000)⟩⟩, .regular ⟨.polynomial 27,[43, 390, 7],⟨areaIndex (1,2,4),true,(17483/40000)⟩⟩,
   .regular ⟨.polynomial 72,[377, 375, 20],⟨areaIndex (3,4,5),true,(280261/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 55, 367],⟨areaIndex (3,5,9),true,(14081/40000)⟩⟩,
   .regular ⟨.polynomial 73,[22, 371, 55],⟨areaIndex (4,5,7),true,(61757/200000)⟩⟩, .regular ⟨.polynomial 30,[56, 369, 10],⟨areaIndex (5,8,9),true,(319301/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[35],⟨areaIndex (0,1,4),false,(10656/15625)⟩⟩, .regular ⟨.polynomial 31,[42],⟨areaIndex (1,3,4),false,(18477/31250)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(18477/31250)⟩, ⟨areaIndex (0,1,4),false,(10656/15625)⟩, ⟨areaIndex (5,8,9),true,(319301/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61757/200000)⟩, ⟨areaIndex (3,5,9),true,(14081/40000)⟩, ⟨areaIndex (3,4,5),true,(280261/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(17483/40000)⟩, ⟨areaIndex (0,8,9),true,(70791/200000)⟩, ⟨areaIndex (0,4,5),false,(84611/125000)⟩,
   ⟨areaIndex (0,3,9),true,(71859/200000)⟩, ⟨areaIndex (0,3,4),true,(75621/250000)⟩, ⟨areaIndex (0,2,8),false,(122439/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 33,[44],⟨areaIndex (2,5,9),false,(295623/1000000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (3,5,9),false,(149969/250000)⟩⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (3,4,5),false,(33007/62500)⟩⟩, .regular ⟨.polynomial 37,[31],⟨areaIndex (1,2,5),true,(189561/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[29],⟨areaIndex (2,4,5),false,(436497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 401, 416, 52, 375, 368],⟨areaIndex (1,8,9),false,(22573/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[375, 30, 417, 48, 38, 1],⟨areaIndex (2,5,8),false,(23391/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[18, 394, 61, 58, 17, 32, 390],⟨areaIndex (3,4,7),true,(132209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 395, 62, 59, 17, 399, 61],⟨areaIndex (3,7,9),true,(151071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[29, 0, 28, 423, 417, 390, 11],⟨areaIndex (5,7,8),true,(121631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[376, 33, 17, 421, 423, 54],⟨areaIndex (4,5,8),true,(94349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 3, 408, 410, 413, 402, 29],⟨areaIndex (2,7,9),true,(98313/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(98313/1000000)⟩, ⟨areaIndex (4,5,8),true,(94349/1000000)⟩, ⟨areaIndex (5,7,8),true,(121631/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(151071/1000000)⟩, ⟨areaIndex (3,4,7),true,(132209/1000000)⟩, ⟨areaIndex (2,5,8),false,(23391/40000)⟩,
   ⟨areaIndex (1,8,9),false,(22573/31250)⟩, ⟨areaIndex (2,4,5),false,(436497/500000)⟩, ⟨areaIndex (1,2,5),true,(189561/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(33007/62500)⟩, ⟨areaIndex (3,5,9),false,(149969/250000)⟩, ⟨areaIndex (2,5,9),false,(295623/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 25, 24, 407, 431, 420, 42],⟨areaIndex (0,5,7),true,(95489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 400, 35, 31, 57, 36],⟨areaIndex (4,7,9),true,(29001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 395, 397, 428, 55, 1],⟨areaIndex (0,7,8),true,(133231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[63, 5, 390, 4, 23, 36],⟨areaIndex (0,5,8),false,(511579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[64, 6, 391, 5, 398, 20, 7],⟨areaIndex (3,8,9),true,(7843/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[65, 7, 392, 6, 61, 3],⟨areaIndex (4,8,9),true,(37751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[343, 390, 4, 21, 436, 50, 47],⟨areaIndex (0,2,7),true,(42837/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[344, 391, 5, 22, 25, 15, 421],⟨areaIndex (1,2,7),true,(162113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[345, 392, 6, 23, 410, 47],⟨areaIndex (2,5,7),true,(1013/8000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[346, 393, 7, 24, 346],⟨areaIndex (4,5,7),false,(462129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[347, 24, 4, 11, 65, 441, 53],⟨areaIndex (0,1,8),true,(224299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[348, 25, 5, 12, 348],⟨areaIndex (5,8,9),false,(504033/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(504033/1000000)⟩, ⟨areaIndex (0,1,8),true,(224299/1000000)⟩, ⟨areaIndex (4,5,7),false,(462129/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(1013/8000)⟩, ⟨areaIndex (1,2,7),true,(162113/1000000)⟩, ⟨areaIndex (0,2,7),true,(42837/250000)⟩,
   ⟨areaIndex (4,8,9),true,(37751/200000)⟩, ⟨areaIndex (3,8,9),true,(7843/50000)⟩, ⟨areaIndex (0,5,8),false,(511579/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(133231/1000000)⟩, ⟨areaIndex (4,7,9),true,(29001/125000)⟩, ⟨areaIndex (0,5,7),true,(95489/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 64,[399, 37],⟨areaIndex (0,4,9),true,(704627/1000000)⟩⟩, .regular ⟨.polynomial 0,[400, 38],⟨areaIndex (4,5,9),true,(704627/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 437, 422],⟨areaIndex (0,1,4),true,(410299/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 12, 414],⟨areaIndex (0,2,8),true,(397579/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[439, 13, 403],⟨areaIndex (0,4,7),true,(319231/1000000)⟩⟩, .regular ⟨.polynomial 76,[395, 0, 15],⟨areaIndex (0,7,9),false,(164449/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 427, 44],⟨areaIndex (1,2,4),true,(219081/500000)⟩⟩, .regular ⟨.polynomial 65,[11, 426, 418],⟨areaIndex (1,2,8),true,(348113/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[431, 429, 24],⟨areaIndex (1,3,4),true,(318209/1000000)⟩⟩, .regular ⟨.polynomial 74,[429, 50, 22],⟨areaIndex (1,4,5),true,(401759/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 421, 24],⟨areaIndex (2,5,8),true,(42657/125000)⟩⟩, .regular ⟨.polynomial 75,[418, 416, 24],⟨areaIndex (3,4,5),true,(280349/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(280349/1000000)⟩, ⟨areaIndex (2,5,8),true,(42657/125000)⟩, ⟨areaIndex (1,4,5),true,(401759/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(318209/1000000)⟩, ⟨areaIndex (1,2,8),true,(348113/1000000)⟩, ⟨areaIndex (1,2,4),true,(219081/500000)⟩,
   ⟨areaIndex (0,7,9),false,(164449/500000)⟩, ⟨areaIndex (0,4,7),true,(319231/1000000)⟩, ⟨areaIndex (0,2,8),true,(397579/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(410299/1000000)⟩, ⟨areaIndex (4,5,9),true,(704627/1000000)⟩, ⟨areaIndex (0,4,9),true,(704627/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 47,[25, 411, 26],⟨areaIndex (4,5,7),true,(15449/50000)⟩⟩, .regular ⟨.polynomial 47,[15, 412, 27],⟨areaIndex (4,5,8),false,(123749/500000)⟩⟩,
   .regular ⟨.polynomial 48,[459, 451, 457, 456, 39],⟨areaIndex (0,2,5),true,(2683/25000)⟩⟩, .regular ⟨.polynomial 4,[460, 14, 12, 68, 408],⟨areaIndex (0,1,9),true,(120103/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[459, 15, 0, 453, 41],⟨areaIndex (0,5,9),true,(22493/200000)⟩⟩, .regular ⟨.polynomial 8,[462, 59, 459, 443, 406],⟨areaIndex (0,2,9),true,(98381/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[38, 433, 444, 434, 41],⟨areaIndex (1,2,3),true,(47623/250000)⟩⟩, .regular ⟨.polynomial 10,[39, 61, 445, 433, 408],⟨areaIndex (2,5,9),true,(114159/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[457, 26, 455, 18, 410],⟨areaIndex (4,5,8),true,(94399/1000000)⟩⟩, .regular ⟨.polynomial 50,[435, 427, 63, 9, 370],⟨areaIndex (2,3,4),true,(2543/20000)⟩⟩,
   .regular ⟨.polynomial 51,[436, 421, 60, 1, 24],⟨areaIndex (2,4,8),true,(177053/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 33, 21, 422, 25],⟨areaIndex (4,8,9),true,(189193/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(189193/1000000)⟩, ⟨areaIndex (2,4,8),true,(177053/1000000)⟩, ⟨areaIndex (2,3,4),true,(2543/20000)⟩,
   ⟨areaIndex (4,5,8),true,(94399/1000000)⟩, ⟨areaIndex (2,5,9),true,(114159/1000000)⟩, ⟨areaIndex (1,2,3),true,(47623/250000)⟩,
   ⟨areaIndex (0,2,9),true,(98381/1000000)⟩, ⟨areaIndex (0,5,9),true,(22493/200000)⟩, ⟨areaIndex (0,1,9),true,(120103/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(2683/25000)⟩, ⟨areaIndex (4,5,8),false,(123749/500000)⟩, ⟨areaIndex (4,5,7),true,(15449/50000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 53,[438, 420, 4, 11, 373],⟨areaIndex (2,5,7),true,(126807/1000000)⟩⟩, .regular ⟨.polynomial 77,[19, 27, 20, 421, 35],⟨areaIndex (0,5,7),false,(263579/500000)⟩⟩,
   .regular ⟨.polynomial 54,[416, 48, 9, 432, 24],⟨areaIndex (0,3,9),false,(734451/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 423, 10, 37, 376],⟨areaIndex (0,7,9),true,(291/2500)⟩⟩,
   .regular ⟨.polynomial 57,[443, 26, 8, 434, 50],⟨areaIndex (2,4,9),true,(63469/500000)⟩⟩, .regular ⟨.polynomial 67,[49, 464, 18, 26, 21, 466, 422],⟨areaIndex (1,5,8),true,(107773/500000)⟩⟩,
   .regular ⟨.polynomial 18,[469, 40, 41, 436, 468, 28, 420],⟨areaIndex (3,5,7),true,(109059/1000000)⟩⟩, .regular ⟨.polynomial 59,[470, 7, 436, 30, 463, 437, 380],⟨areaIndex (0,3,8),true,(7287/62500)⟩⟩,
   .regular ⟨.polynomial 20,[431, 12, 443, 30, 9, 428, 32],⟨areaIndex (2,4,7),true,(183743/1000000)⟩⟩, .regular ⟨.polynomial 22,[31, 444, 13, 432, 4, 47, 52],⟨areaIndex (7,8,9),true,(104911/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[27, 430, 24, 46, 54, 44, 53],⟨areaIndex (1,7,9),true,(142299/1000000)⟩⟩, .regular ⟨.polynomial 69,[428, 470, 12],⟨areaIndex (0,2,8),false,(152881/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(152881/250000)⟩, ⟨areaIndex (1,7,9),true,(142299/1000000)⟩, ⟨areaIndex (7,8,9),true,(104911/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(183743/1000000)⟩, ⟨areaIndex (0,3,8),true,(7287/62500)⟩, ⟨areaIndex (3,5,7),true,(109059/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(107773/500000)⟩, ⟨areaIndex (2,4,9),true,(63469/500000)⟩, ⟨areaIndex (0,7,9),true,(291/2500)⟩,
   ⟨areaIndex (0,3,9),false,(734451/1000000)⟩, ⟨areaIndex (0,5,7),false,(263579/500000)⟩, ⟨areaIndex (2,5,7),true,(126807/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 62,[4, 471, 443],⟨areaIndex (0,3,4),true,(4728/15625)⟩⟩, .regular ⟨.polynomial 26,[475, 9, 52],⟨areaIndex (0,3,9),true,(360471/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[473, 46, 24],⟨areaIndex (0,4,5),false,(666077/1000000)⟩⟩, .regular ⟨.polynomial 71,[48, 11, 5],⟨areaIndex (0,8,9),true,(177271/500000)⟩⟩,
   .regular ⟨.polynomial 27,[44, 461, 7],⟨areaIndex (1,2,4),true,(54857/125000)⟩⟩, .regular ⟨.polynomial 72,[448, 446, 20],⟨areaIndex (3,4,5),true,(280399/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 57, 438],⟨areaIndex (3,5,9),true,(35313/100000)⟩⟩, .regular ⟨.polynomial 73,[22, 442, 57],⟨areaIndex (4,5,7),true,(30903/100000)⟩⟩,
   .regular ⟨.polynomial 30,[58, 440, 10],⟨areaIndex (5,8,9),true,(159771/500000)⟩⟩, .regular ⟨.polynomial 31,[36],⟨areaIndex (0,1,4),false,(681791/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[43],⟨areaIndex (1,3,4),false,(589701/1000000)⟩⟩, .regular ⟨.polynomial 33,[45],⟨areaIndex (2,5,9),false,(295373/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(295373/1000000)⟩, ⟨areaIndex (1,3,4),false,(589701/1000000)⟩, ⟨areaIndex (0,1,4),false,(681791/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(159771/500000)⟩, ⟨areaIndex (4,5,7),true,(30903/100000)⟩, ⟨areaIndex (3,5,9),true,(35313/100000)⟩,
   ⟨areaIndex (3,4,5),true,(280399/1000000)⟩, ⟨areaIndex (1,2,4),true,(54857/125000)⟩, ⟨areaIndex (0,8,9),true,(177271/500000)⟩,
   ⟨areaIndex (0,4,5),false,(666077/1000000)⟩, ⟨areaIndex (0,3,9),true,(360471/1000000)⟩, ⟨areaIndex (0,3,4),true,(4728/15625)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 35,[6],⟨areaIndex (3,5,9),false,(299869/500000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (3,4,5),false,(527007/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31],⟨areaIndex (1,2,5),true,(47623/250000)⟩⟩, .regular ⟨.polynomial 39,[29],⟨areaIndex (2,4,5),false,(17457/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 472, 487, 53, 446, 439],⟨areaIndex (1,8,9),false,(361149/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[446, 30, 488, 49, 38, 1],⟨areaIndex (2,5,8),false,(583917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[18, 465, 63, 59, 17, 32, 461],⟨areaIndex (3,4,7),true,(66157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 466, 64, 60, 17, 470, 62],⟨areaIndex (3,7,9),true,(15157/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[29, 0, 28, 494, 488, 461, 11],⟨areaIndex (5,7,8),true,(24337/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[447, 33, 17, 492, 494, 55],⟨areaIndex (4,5,8),true,(18889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 3, 479, 481, 484, 473, 29],⟨areaIndex (2,7,9),true,(6147/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 25, 24, 478, 502, 491, 42],⟨areaIndex (0,5,7),true,(47753/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(47753/500000)⟩, ⟨areaIndex (2,7,9),true,(6147/62500)⟩, ⟨areaIndex (4,5,8),true,(18889/200000)⟩,
   ⟨areaIndex (5,7,8),true,(24337/200000)⟩, ⟨areaIndex (3,7,9),true,(15157/100000)⟩, ⟨areaIndex (3,4,7),true,(66157/500000)⟩,
   ⟨areaIndex (2,5,8),false,(583917/1000000)⟩, ⟨areaIndex (1,8,9),false,(361149/500000)⟩, ⟨areaIndex (2,4,5),false,(17457/20000)⟩,
   ⟨areaIndex (1,2,5),true,(47623/250000)⟩, ⟨areaIndex (3,4,5),false,(527007/1000000)⟩, ⟨areaIndex (3,5,9),false,(299869/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 471, 35, 31, 58, 36],⟨areaIndex (4,7,9),true,(46493/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 466, 468, 499, 56, 1],⟨areaIndex (0,7,8),true,(33341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[64, 5, 461, 4, 23, 36],⟨areaIndex (0,5,8),false,(125911/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[65, 6, 462, 5, 469, 20, 7],⟨areaIndex (3,8,9),true,(157319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[66, 7, 463, 6, 62, 3],⟨areaIndex (4,8,9),true,(189309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[414, 461, 4, 21, 507, 50, 47],⟨areaIndex (0,2,7),true,(171393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[415, 462, 5, 22, 25, 15, 492],⟨areaIndex (1,2,7),true,(32531/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[416, 463, 6, 23, 481, 47],⟨areaIndex (2,5,7),true,(63407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[417, 464, 7, 24, 417],⟨areaIndex (4,5,7),false,(57709/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[418, 24, 4, 11, 66, 512, 53],⟨areaIndex (0,1,8),true,(225061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[419, 25, 5, 12, 419],⟨areaIndex (5,8,9),false,(503383/1000000)⟩⟩, .regular ⟨.polynomial 64,[470, 37],⟨areaIndex (0,4,9),true,(704761/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(704761/1000000)⟩, ⟨areaIndex (5,8,9),false,(503383/1000000)⟩, ⟨areaIndex (0,1,8),true,(225061/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(57709/125000)⟩, ⟨areaIndex (2,5,7),true,(63407/500000)⟩, ⟨areaIndex (1,2,7),true,(32531/200000)⟩,
   ⟨areaIndex (0,2,7),true,(171393/1000000)⟩, ⟨areaIndex (4,8,9),true,(189309/1000000)⟩, ⟨areaIndex (3,8,9),true,(157319/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(125911/250000)⟩, ⟨areaIndex (0,7,8),true,(33341/250000)⟩, ⟨areaIndex (4,7,9),true,(46493/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 0,[471, 38],⟨areaIndex (4,5,9),true,(704761/1000000)⟩⟩, .regular ⟨.polynomial 40,[3, 508, 493],⟨areaIndex (0,1,4),true,(411061/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 12, 485],⟨areaIndex (0,2,8),true,(397757/1000000)⟩⟩, .regular ⟨.polynomial 42,[510, 13, 474],⟨areaIndex (0,4,7),true,(79841/250000)⟩⟩,
   .regular ⟨.polynomial 76,[466, 0, 15],⟨areaIndex (0,7,9),false,(82077/250000)⟩⟩, .regular ⟨.polynomial 43,[10, 498, 44],⟨areaIndex (1,2,4),true,(219699/500000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 497, 489],⟨areaIndex (1,2,8),true,(69731/200000)⟩⟩, .regular ⟨.polynomial 44,[502, 500, 24],⟨areaIndex (1,3,4),true,(159157/500000)⟩⟩,
   .regular ⟨.polynomial 74,[500, 50, 22],⟨areaIndex (1,4,5),true,(402991/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 492, 24],⟨areaIndex (2,5,8),true,(341499/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[489, 487, 24],⟨areaIndex (3,4,5),true,(56089/200000)⟩⟩, .regular ⟨.polynomial 47,[25, 482, 26],⟨areaIndex (4,5,7),true,(30913/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(30913/100000)⟩, ⟨areaIndex (3,4,5),true,(56089/200000)⟩, ⟨areaIndex (2,5,8),true,(341499/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(402991/1000000)⟩, ⟨areaIndex (1,3,4),true,(159157/500000)⟩, ⟨areaIndex (1,2,8),true,(69731/200000)⟩,
   ⟨areaIndex (1,2,4),true,(219699/500000)⟩, ⟨areaIndex (0,7,9),false,(82077/250000)⟩, ⟨areaIndex (0,4,7),true,(79841/250000)⟩,
   ⟨areaIndex (0,2,8),true,(397757/1000000)⟩, ⟨areaIndex (0,1,4),true,(411061/1000000)⟩, ⟨areaIndex (4,5,9),true,(704761/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 47,[15, 483, 27],⟨areaIndex (4,5,8),false,(246987/1000000)⟩⟩, .regular ⟨.polynomial 48,[530, 522, 528, 527, 39],⟨areaIndex (0,2,5),true,(107351/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[531, 14, 12, 68, 479],⟨areaIndex (0,1,9),true,(6011/50000)⟩⟩, .regular ⟨.polynomial 5,[530, 15, 0, 524, 41],⟨areaIndex (0,5,9),true,(112531/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[533, 59, 530, 514, 477],⟨areaIndex (0,2,9),true,(123/1250)⟩⟩, .regular ⟨.polynomial 66,[38, 504, 515, 505, 41],⟨areaIndex (1,2,3),true,(95473/500000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 61, 516, 504, 479],⟨areaIndex (2,5,9),true,(2287/20000)⟩⟩, .regular ⟨.polynomial 70,[528, 26, 526, 18, 481],⟨areaIndex (4,5,8),true,(11809/125000)⟩⟩,
   .regular ⟨.polynomial 50,[506, 498, 63, 9, 441],⟨areaIndex (2,3,4),true,(127221/1000000)⟩⟩, .regular ⟨.polynomial 51,[507, 492, 60, 1, 24],⟨areaIndex (2,4,8),true,(177399/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 33, 21, 493, 25],⟨areaIndex (4,8,9),true,(189537/1000000)⟩⟩, .regular ⟨.polynomial 53,[509, 491, 4, 11, 444],⟨areaIndex (2,5,7),true,(15863/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(15863/125000)⟩, ⟨areaIndex (4,8,9),true,(189537/1000000)⟩, ⟨areaIndex (2,4,8),true,(177399/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(127221/1000000)⟩, ⟨areaIndex (4,5,8),true,(11809/125000)⟩, ⟨areaIndex (2,5,9),true,(2287/20000)⟩,
   ⟨areaIndex (1,2,3),true,(95473/500000)⟩, ⟨areaIndex (0,2,9),true,(123/1250)⟩, ⟨areaIndex (0,5,9),true,(112531/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(6011/50000)⟩, ⟨areaIndex (0,2,5),true,(107351/1000000)⟩, ⟨areaIndex (4,5,8),false,(246987/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 77,[19, 27, 20, 492, 35],⟨areaIndex (0,5,7),false,(2097/4000)⟩⟩, .regular ⟨.polynomial 54,[487, 48, 9, 503, 24],⟨areaIndex (0,3,9),false,(734131/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 494, 10, 37, 447],⟨areaIndex (0,7,9),true,(116501/1000000)⟩⟩, .regular ⟨.polynomial 57,[514, 26, 8, 505, 50],⟨areaIndex (2,4,9),true,(127017/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[49, 535, 18, 26, 21, 537, 493],⟨areaIndex (1,5,8),true,(216109/1000000)⟩⟩, .regular ⟨.polynomial 18,[540, 40, 41, 507, 539, 28, 491],⟨areaIndex (3,5,7),true,(27281/250000)⟩⟩,
   .regular ⟨.polynomial 59,[541, 7, 507, 30, 534, 508, 451],⟨areaIndex (0,3,8),true,(14581/125000)⟩⟩, .regular ⟨.polynomial 20,[502, 12, 514, 30, 9, 499, 32],⟨areaIndex (2,4,7),true,(36821/200000)⟩⟩,
   .regular ⟨.polynomial 22,[31, 515, 13, 503, 4, 47, 52],⟨areaIndex (7,8,9),true,(104981/1000000)⟩⟩, .regular ⟨.polynomial 68,[27, 501, 24, 46, 54, 44, 53],⟨areaIndex (1,7,9),true,(71479/500000)⟩⟩,
   .regular ⟨.polynomial 69,[499, 541, 12],⟨areaIndex (0,2,8),false,(305589/500000)⟩⟩, .regular ⟨.polynomial 62,[4, 542, 514],⟨areaIndex (0,3,4),true,(37831/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(37831/125000)⟩, ⟨areaIndex (0,2,8),false,(305589/500000)⟩, ⟨areaIndex (1,7,9),true,(71479/500000)⟩,
   ⟨areaIndex (7,8,9),true,(104981/1000000)⟩, ⟨areaIndex (2,4,7),true,(36821/200000)⟩, ⟨areaIndex (0,3,8),true,(14581/125000)⟩,
   ⟨areaIndex (3,5,7),true,(27281/250000)⟩, ⟨areaIndex (1,5,8),true,(216109/1000000)⟩, ⟨areaIndex (2,4,9),true,(127017/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(116501/1000000)⟩, ⟨areaIndex (0,3,9),false,(734131/1000000)⟩, ⟨areaIndex (0,5,7),false,(2097/4000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 26,[546, 9, 52],⟨areaIndex (0,3,9),true,(361071/1000000)⟩⟩, .regular ⟨.polynomial 79,[544, 46, 24],⟨areaIndex (0,4,5),false,(657631/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[48, 11, 5],⟨areaIndex (0,8,9),true,(177423/500000)⟩⟩, .regular ⟨.polynomial 27,[44, 532, 7],⟨areaIndex (1,2,4),true,(5497/12500)⟩⟩,
   .regular ⟨.polynomial 72,[519, 517, 20],⟨areaIndex (3,4,5),true,(35059/125000)⟩⟩, .regular ⟨.polynomial 29,[11, 57, 509],⟨areaIndex (3,5,9),true,(176847/500000)⟩⟩,
   .regular ⟨.polynomial 73,[22, 513, 57],⟨areaIndex (4,5,7),true,(309157/1000000)⟩⟩, .regular ⟨.polynomial 30,[58, 511, 10],⟨areaIndex (5,8,9),true,(159833/500000)⟩⟩,
   .regular ⟨.polynomial 31,[36],⟨areaIndex (0,1,4),false,(340843/500000)⟩⟩, .regular ⟨.polynomial 31,[43],⟨areaIndex (1,3,4),false,(588939/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[45],⟨areaIndex (2,5,9),false,(295239/1000000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (3,5,9),false,(119933/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(119933/200000)⟩, ⟨areaIndex (2,5,9),false,(295239/1000000)⟩, ⟨areaIndex (1,3,4),false,(588939/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(340843/500000)⟩, ⟨areaIndex (5,8,9),true,(159833/500000)⟩, ⟨areaIndex (4,5,7),true,(309157/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(176847/500000)⟩, ⟨areaIndex (3,4,5),true,(35059/125000)⟩, ⟨areaIndex (1,2,4),true,(5497/12500)⟩,
   ⟨areaIndex (0,8,9),true,(177423/500000)⟩, ⟨areaIndex (0,4,5),false,(657631/1000000)⟩, ⟨areaIndex (0,3,9),true,(361071/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 35,[6],⟨areaIndex (3,4,5),false,(526443/1000000)⟩⟩, .regular ⟨.polynomial 37,[31],⟨areaIndex (1,2,5),true,(95473/500000)⟩⟩,
   .regular ⟨.polynomial 39,[29],⟨areaIndex (2,4,5),false,(872779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 543, 558, 53, 517, 510],⟨areaIndex (1,8,9),false,(722277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[517, 30, 559, 49, 38, 1],⟨areaIndex (2,5,8),false,(583477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[18, 536, 63, 59, 17, 32, 532],⟨areaIndex (3,4,7),true,(8273/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 537, 64, 60, 17, 541, 62],⟨areaIndex (3,7,9),true,(37957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[29, 0, 28, 565, 559, 532, 11],⟨areaIndex (5,7,8),true,(60857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[518, 33, 17, 563, 565, 55],⟨areaIndex (4,5,8),true,(2953/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 3, 550, 552, 555, 544, 29],⟨areaIndex (2,7,9),true,(98371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 25, 24, 549, 573, 562, 42],⟨areaIndex (0,5,7),true,(47757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 542, 35, 31, 58, 36],⟨areaIndex (4,7,9),true,(232701/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(232701/1000000)⟩, ⟨areaIndex (0,5,7),true,(47757/500000)⟩, ⟨areaIndex (2,7,9),true,(98371/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(2953/31250)⟩, ⟨areaIndex (5,7,8),true,(60857/500000)⟩, ⟨areaIndex (3,7,9),true,(37957/250000)⟩,
   ⟨areaIndex (3,4,7),true,(8273/62500)⟩, ⟨areaIndex (2,5,8),false,(583477/1000000)⟩, ⟨areaIndex (1,8,9),false,(722277/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(872779/1000000)⟩, ⟨areaIndex (1,2,5),true,(95473/500000)⟩, ⟨areaIndex (3,4,5),false,(526443/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 537, 539, 570, 56, 1],⟨areaIndex (0,7,8),true,(16679/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[64, 5, 532, 4, 23, 36],⟨areaIndex (0,5,8),false,(7779/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[65, 6, 533, 5, 540, 20, 7],⟨areaIndex (3,8,9),true,(31511/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[66, 7, 534, 6, 62, 3],⟨areaIndex (4,8,9),true,(189597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[485, 532, 4, 21, 578, 50, 47],⟨areaIndex (0,2,7),true,(21427/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[486, 533, 5, 22, 25, 15, 563],⟨areaIndex (1,2,7),true,(6517/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[487, 534, 6, 23, 552, 47],⟨areaIndex (2,5,7),true,(31727/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[488, 535, 7, 24, 488],⟨areaIndex (4,5,7),false,(115359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[489, 24, 4, 11, 66, 583, 53],⟨areaIndex (0,1,8),true,(56359/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[490, 25, 5, 12, 490],⟨areaIndex (5,8,9),false,(125761/250000)⟩⟩,
   .regular ⟨.polynomial 64,[541, 37],⟨areaIndex (0,4,9),true,(704831/1000000)⟩⟩, .regular ⟨.polynomial 0,[542, 38],⟨areaIndex (4,5,9),true,(704831/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(704831/1000000)⟩, ⟨areaIndex (0,4,9),true,(704831/1000000)⟩, ⟨areaIndex (5,8,9),false,(125761/250000)⟩,
   ⟨areaIndex (0,1,8),true,(56359/250000)⟩, ⟨areaIndex (4,5,7),false,(115359/250000)⟩, ⟨areaIndex (2,5,7),true,(31727/250000)⟩,
   ⟨areaIndex (1,2,7),true,(6517/40000)⟩, ⟨areaIndex (0,2,7),true,(21427/125000)⟩, ⟨areaIndex (4,8,9),true,(189597/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(31511/200000)⟩, ⟨areaIndex (0,5,8),false,(7779/15625)⟩, ⟨areaIndex (0,7,8),true,(16679/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 40,[3, 579, 564],⟨areaIndex (0,1,4),true,(102859/250000)⟩⟩, .regular ⟨.polynomial 41,[8, 12, 556],⟨areaIndex (0,2,8),true,(49731/125000)⟩⟩,
   .regular ⟨.polynomial 42,[581, 13, 545],⟨areaIndex (0,4,7),true,(39929/125000)⟩⟩, .regular ⟨.polynomial 76,[537, 0, 15],⟨areaIndex (0,7,9),false,(82001/250000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 569, 44],⟨areaIndex (1,2,4),true,(44003/100000)⟩⟩, .regular ⟨.polynomial 65,[11, 568, 560],⟨areaIndex (1,2,8),true,(13957/40000)⟩⟩,
   .regular ⟨.polynomial 44,[573, 571, 24],⟨areaIndex (1,3,4),true,(9949/31250)⟩⟩, .regular ⟨.polynomial 74,[571, 50, 22],⟨areaIndex (1,4,5),true,(80721/200000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 563, 24],⟨areaIndex (2,5,8),true,(170811/500000)⟩⟩, .regular ⟨.polynomial 75,[560, 558, 24],⟨areaIndex (3,4,5),true,(17531/62500)⟩⟩,
   .regular ⟨.polynomial 47,[25, 553, 26],⟨areaIndex (4,5,7),true,(30921/100000)⟩⟩, .regular ⟨.polynomial 47,[15, 554, 27],⟨areaIndex (4,5,8),false,(123361/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(123361/500000)⟩, ⟨areaIndex (4,5,7),true,(30921/100000)⟩, ⟨areaIndex (3,4,5),true,(17531/62500)⟩,
   ⟨areaIndex (2,5,8),true,(170811/500000)⟩, ⟨areaIndex (1,4,5),true,(80721/200000)⟩, ⟨areaIndex (1,3,4),true,(9949/31250)⟩,
   ⟨areaIndex (1,2,8),true,(13957/40000)⟩, ⟨areaIndex (1,2,4),true,(44003/100000)⟩, ⟨areaIndex (0,7,9),false,(82001/250000)⟩,
   ⟨areaIndex (0,4,7),true,(39929/125000)⟩, ⟨areaIndex (0,2,8),true,(49731/125000)⟩, ⟨areaIndex (0,1,4),true,(102859/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 48,[601, 593, 599, 598, 39],⟨areaIndex (0,2,5),true,(107367/1000000)⟩⟩, .regular ⟨.polynomial 4,[602, 14, 12, 68, 550],⟨areaIndex (0,1,9),true,(60139/500000)⟩⟩,
   .regular ⟨.polynomial 5,[601, 15, 0, 595, 41],⟨areaIndex (0,5,9),true,(56283/500000)⟩⟩, .regular ⟨.polynomial 8,[604, 59, 601, 585, 548],⟨areaIndex (0,2,9),true,(9841/100000)⟩⟩,
   .regular ⟨.polynomial 66,[38, 575, 586, 576, 41],⟨areaIndex (1,2,3),true,(23897/125000)⟩⟩, .regular ⟨.polynomial 10,[39, 61, 587, 575, 550],⟨areaIndex (2,5,9),true,(28611/250000)⟩⟩,
   .regular ⟨.polynomial 70,[599, 26, 597, 18, 552],⟨areaIndex (4,5,8),true,(9451/100000)⟩⟩, .regular ⟨.polynomial 50,[577, 569, 63, 9, 512],⟨areaIndex (2,3,4),true,(63629/500000)⟩⟩,
   .regular ⟨.polynomial 51,[578, 563, 60, 1, 24],⟨areaIndex (2,4,8),true,(177579/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 33, 21, 564, 25],⟨areaIndex (4,8,9),true,(47429/250000)⟩⟩,
   .regular ⟨.polynomial 53,[580, 562, 4, 11, 515],⟨areaIndex (2,5,7),true,(15869/125000)⟩⟩, .regular ⟨.polynomial 77,[19, 27, 20, 563, 35],⟨areaIndex (0,5,7),false,(130689/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(130689/250000)⟩, ⟨areaIndex (2,5,7),true,(15869/125000)⟩, ⟨areaIndex (4,8,9),true,(47429/250000)⟩,
   ⟨areaIndex (2,4,8),true,(177579/1000000)⟩, ⟨areaIndex (2,3,4),true,(63629/500000)⟩, ⟨areaIndex (4,5,8),true,(9451/100000)⟩,
   ⟨areaIndex (2,5,9),true,(28611/250000)⟩, ⟨areaIndex (1,2,3),true,(23897/125000)⟩, ⟨areaIndex (0,2,9),true,(9841/100000)⟩,
   ⟨areaIndex (0,5,9),true,(56283/500000)⟩, ⟨areaIndex (0,1,9),true,(60139/500000)⟩, ⟨areaIndex (0,2,5),true,(107367/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 54,[558, 48, 9, 574, 24],⟨areaIndex (0,3,9),false,(366981/500000)⟩⟩, .regular ⟨.polynomial 55,[26, 565, 10, 37, 518],⟨areaIndex (0,7,9),true,(116553/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[585, 26, 8, 576, 50],⟨areaIndex (2,4,9),true,(63529/500000)⟩⟩, .regular ⟨.polynomial 67,[49, 606, 18, 26, 21, 608, 564],⟨areaIndex (1,5,8),true,(216389/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[611, 40, 41, 578, 610, 28, 562],⟨areaIndex (3,5,7),true,(109157/1000000)⟩⟩, .regular ⟨.polynomial 59,[612, 7, 578, 30, 605, 579, 522],⟨areaIndex (0,3,8),true,(58339/500000)⟩⟩,
   .regular ⟨.polynomial 20,[573, 12, 585, 30, 9, 570, 32],⟨areaIndex (2,4,7),true,(46073/250000)⟩⟩, .regular ⟨.polynomial 22,[31, 586, 13, 574, 4, 47, 52],⟨areaIndex (7,8,9),true,(105017/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[27, 572, 24, 46, 54, 44, 53],⟨areaIndex (1,7,9),true,(17911/125000)⟩⟩, .regular ⟨.polynomial 69,[570, 612, 12],⟨areaIndex (0,2,8),false,(305499/500000)⟩⟩,
   .regular ⟨.polynomial 62,[4, 613, 585],⟨areaIndex (0,3,4),true,(151339/500000)⟩⟩, .regular ⟨.polynomial 26,[617, 9, 52],⟨areaIndex (0,3,9),true,(361381/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(361381/1000000)⟩, ⟨areaIndex (0,3,4),true,(151339/500000)⟩, ⟨areaIndex (0,2,8),false,(305499/500000)⟩,
   ⟨areaIndex (1,7,9),true,(17911/125000)⟩, ⟨areaIndex (7,8,9),true,(105017/1000000)⟩, ⟨areaIndex (2,4,7),true,(46073/250000)⟩,
   ⟨areaIndex (0,3,8),true,(58339/500000)⟩, ⟨areaIndex (3,5,7),true,(109157/1000000)⟩, ⟨areaIndex (1,5,8),true,(216389/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(63529/500000)⟩, ⟨areaIndex (0,7,9),true,(116553/1000000)⟩, ⟨areaIndex (0,3,9),false,(366981/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 79,[615, 46, 24],⟨areaIndex (0,4,5),false,(325789/500000)⟩⟩, .regular ⟨.polynomial 71,[48, 11, 5],⟨areaIndex (0,8,9),true,(177501/500000)⟩⟩,
   .regular ⟨.polynomial 27,[44, 603, 7],⟨areaIndex (1,2,4),true,(440217/1000000)⟩⟩, .regular ⟨.polynomial 72,[590, 588, 20],⟨areaIndex (3,4,5),true,(28051/100000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 57, 580],⟨areaIndex (3,5,9),true,(70797/200000)⟩⟩, .regular ⟨.polynomial 73,[22, 584, 57],⟨areaIndex (4,5,7),true,(38653/125000)⟩⟩,
   .regular ⟨.polynomial 30,[58, 582, 10],⟨areaIndex (5,8,9),true,(319731/1000000)⟩⟩, .regular ⟨.polynomial 31,[36],⟨areaIndex (0,1,4),false,(21301/31250)⟩⟩,
   .regular ⟨.polynomial 31,[43],⟨areaIndex (1,3,4),false,(147141/250000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (3,5,9),false,(599627/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[5],⟨areaIndex (3,4,5),false,(65769/125000)⟩⟩, .regular ⟨.polynomial 37,[30],⟨areaIndex (1,2,5),true,(23897/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(23897/125000)⟩, ⟨areaIndex (3,4,5),false,(65769/125000)⟩, ⟨areaIndex (3,5,9),false,(599627/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(147141/250000)⟩, ⟨areaIndex (0,1,4),false,(21301/31250)⟩, ⟨areaIndex (5,8,9),true,(319731/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38653/125000)⟩, ⟨areaIndex (3,5,9),true,(70797/200000)⟩, ⟨areaIndex (3,4,5),true,(28051/100000)⟩,
   ⟨areaIndex (1,2,4),true,(440217/1000000)⟩, ⟨areaIndex (0,8,9),true,(177501/500000)⟩, ⟨areaIndex (0,4,5),false,(325789/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 39,[28],⟨areaIndex (2,4,5),false,(436371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[5, 613, 628, 52, 587, 580],⟨areaIndex (1,8,9),false,(722267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[587, 29, 629, 48, 37, 1],⟨areaIndex (2,5,8),false,(36453/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[17, 606, 62, 58, 16, 31, 602],⟨areaIndex (3,4,7),true,(33099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 607, 63, 59, 16, 611, 61],⟨areaIndex (3,7,9),true,(151961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[28, 0, 27, 635, 629, 602, 10],⟨areaIndex (5,7,8),true,(1902/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[588, 32, 16, 633, 635, 54],⟨areaIndex (4,5,8),true,(47261/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[10, 3, 620, 622, 625, 614, 28],⟨areaIndex (2,7,9),true,(98381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[6, 24, 23, 619, 643, 632, 41],⟨areaIndex (0,5,7),true,(95519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 3, 612, 34, 30, 57, 35],⟨areaIndex (4,7,9),true,(232823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[11, 3, 607, 609, 640, 55, 1],⟨areaIndex (0,7,8),true,(33367/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[63, 5, 602, 4, 22, 35],⟨areaIndex (0,5,8),false,(123467/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(123467/250000)⟩, ⟨areaIndex (0,7,8),true,(33367/250000)⟩, ⟨areaIndex (4,7,9),true,(232823/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(95519/1000000)⟩, ⟨areaIndex (2,7,9),true,(98381/1000000)⟩, ⟨areaIndex (4,5,8),true,(47261/500000)⟩,
   ⟨areaIndex (5,7,8),true,(1902/15625)⟩, ⟨areaIndex (3,7,9),true,(151961/1000000)⟩, ⟨areaIndex (3,4,7),true,(33099/250000)⟩,
   ⟨areaIndex (2,5,8),false,(36453/62500)⟩, ⟨areaIndex (1,8,9),false,(722267/1000000)⟩, ⟨areaIndex (2,4,5),false,(436371/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[64, 6, 603, 5, 610, 19, 7],⟨areaIndex (3,8,9),true,(157677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[65, 7, 604, 6, 61, 3],⟨areaIndex (4,8,9),true,(189747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,1, false⟩,[555, 602, 4, 20, 61, 649, 48],⟨areaIndex (0,1,7),true,(141339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[556, 603, 5, 21, 649, 50, 47],⟨areaIndex (0,2,7),true,(42857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[557, 604, 6, 22, 645, 598],⟨areaIndex (0,4,7),false,(488311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[558, 605, 7, 23, 26, 17, 635],⟨areaIndex (1,2,7),true,(81531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[559, 606, 8, 24, 624, 48],⟨areaIndex (2,5,7),true,(63477/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[560, 607, 9, 25, 560],⟨areaIndex (4,5,7),false,(230657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[561, 25, 6, 13, 67, 655, 54],⟨areaIndex (0,1,8),true,(112811/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[562, 26, 7, 14, 562],⟨areaIndex (5,8,9),false,(125717/250000)⟩⟩,
   .regular ⟨.polynomial 64,[613, 38],⟨areaIndex (0,4,9),true,(704867/1000000)⟩⟩, .regular ⟨.polynomial 0,[614, 39],⟨areaIndex (4,5,9),true,(704867/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(704867/1000000)⟩, ⟨areaIndex (0,4,9),true,(704867/1000000)⟩, ⟨areaIndex (5,8,9),false,(125717/250000)⟩,
   ⟨areaIndex (0,1,8),true,(112811/500000)⟩, ⟨areaIndex (4,5,7),false,(230657/500000)⟩, ⟨areaIndex (2,5,7),true,(63477/500000)⟩,
   ⟨areaIndex (1,2,7),true,(81531/500000)⟩, ⟨areaIndex (0,4,7),false,(488311/1000000)⟩, ⟨areaIndex (0,2,7),true,(42857/250000)⟩,
   ⟨areaIndex (0,1,7),true,(141339/1000000)⟩, ⟨areaIndex (4,8,9),true,(189747/1000000)⟩, ⟨areaIndex (3,8,9),true,(157677/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 80,[9, 654, 639],⟨areaIndex (0,1,3),true,(327339/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 652, 637],⟨areaIndex (0,1,4),true,(205811/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 15, 629],⟨areaIndex (0,2,8),true,(49737/125000)⟩⟩, .regular ⟨.polynomial 42,[654, 16, 618],⟨areaIndex (0,4,7),true,(79867/250000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 655, 619],⟨areaIndex (0,7,8),false,(302311/1000000)⟩⟩, .regular ⟨.polynomial 76,[611, 1, 19],⟨areaIndex (0,7,9),false,(163923/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 643, 47],⟨areaIndex (1,2,4),true,(220177/500000)⟩⟩, .regular ⟨.polynomial 65,[13, 642, 634],⟨areaIndex (1,2,8),true,(174531/500000)⟩⟩,
   .regular ⟨.polynomial 44,[647, 645, 28],⟨areaIndex (1,3,4),true,(79599/250000)⟩⟩, .regular ⟨.polynomial 74,[645, 53, 26],⟨areaIndex (1,4,5),true,(403911/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 637, 28],⟨areaIndex (2,5,8),true,(170841/500000)⟩⟩, .regular ⟨.polynomial 75,[634, 632, 28],⟨areaIndex (3,4,5),true,(140261/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(140261/500000)⟩, ⟨areaIndex (2,5,8),true,(170841/500000)⟩, ⟨areaIndex (1,4,5),true,(403911/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(79599/250000)⟩, ⟨areaIndex (1,2,8),true,(174531/500000)⟩, ⟨areaIndex (1,2,4),true,(220177/500000)⟩,
   ⟨areaIndex (0,7,9),false,(163923/500000)⟩, ⟨areaIndex (0,7,8),false,(302311/1000000)⟩, ⟨areaIndex (0,4,7),true,(79867/250000)⟩,
   ⟨areaIndex (0,2,8),true,(49737/125000)⟩, ⟨areaIndex (0,1,4),true,(205811/500000)⟩, ⟨areaIndex (0,1,3),true,(327339/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 47,[29, 627, 30],⟨areaIndex (4,5,7),true,(1237/4000)⟩⟩, .regular ⟨.polynomial 48,[674, 666, 672, 671, 41],⟨areaIndex (0,2,5),true,(6711/62500)⟩⟩,
   .regular ⟨.polynomial 4,[675, 15, 12, 70, 623],⟨areaIndex (0,1,9),true,(120307/1000000)⟩⟩, .regular ⟨.polynomial 5,[674, 16, 0, 668, 43],⟨areaIndex (0,5,9),true,(14073/125000)⟩⟩,
   .regular ⟨.polynomial 8,[677, 61, 674, 658, 621],⟨areaIndex (0,2,9),true,(49207/500000)⟩⟩, .regular ⟨.polynomial 10,[41, 62, 659, 647, 622],⟨areaIndex (2,5,9),true,(28623/250000)⟩⟩,
   .regular ⟨.polynomial 70,[671, 28, 669, 18, 624],⟨areaIndex (4,5,8),true,(94529/1000000)⟩⟩, .regular ⟨.polynomial 50,[649, 641, 64, 7, 584],⟨areaIndex (2,3,4),true,(127277/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[650, 635, 61, 1, 24],⟨areaIndex (2,4,8),true,(22209/125000)⟩⟩, .regular ⟨.polynomial 52,[2, 35, 21, 636, 25],⟨areaIndex (4,8,9),true,(11863/62500)⟩⟩,
   .regular ⟨.polynomial 53,[652, 634, 4, 9, 587],⟨areaIndex (2,5,7),true,(126977/1000000)⟩⟩, .regular ⟨.polynomial 54,[629, 49, 7, 645, 23],⟨areaIndex (0,3,9),false,(5871/8000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(5871/8000)⟩, ⟨areaIndex (2,5,7),true,(126977/1000000)⟩, ⟨areaIndex (4,8,9),true,(11863/62500)⟩,
   ⟨areaIndex (2,4,8),true,(22209/125000)⟩, ⟨areaIndex (2,3,4),true,(127277/1000000)⟩, ⟨areaIndex (4,5,8),true,(94529/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(28623/250000)⟩, ⟨areaIndex (0,2,9),true,(49207/500000)⟩, ⟨areaIndex (0,5,9),true,(14073/125000)⟩,
   ⟨areaIndex (0,1,9),true,(120307/1000000)⟩, ⟨areaIndex (0,2,5),true,(6711/62500)⟩, ⟨areaIndex (4,5,7),true,(1237/4000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 55,[25, 636, 8, 38, 589],⟨areaIndex (0,7,9),true,(5829/50000)⟩⟩, .regular ⟨.polynomial 57,[656, 25, 7, 647, 51],⟨areaIndex (2,4,9),true,(127079/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[50, 677, 15, 24, 18, 679, 635],⟨areaIndex (1,5,8),true,(216527/1000000)⟩⟩, .regular ⟨.polynomial 18,[682, 41, 42, 649, 681, 27, 633],⟨areaIndex (3,5,7),true,(54587/500000)⟩⟩,
   .regular ⟨.polynomial 59,[683, 6, 649, 29, 676, 650, 593],⟨areaIndex (0,3,8),true,(116693/1000000)⟩⟩, .regular ⟨.polynomial 20,[644, 11, 656, 29, 8, 641, 31],⟨areaIndex (2,4,7),true,(18439/100000)⟩⟩,
   .regular ⟨.polynomial 22,[30, 657, 12, 645, 4, 48, 53],⟨areaIndex (7,8,9),true,(26259/250000)⟩⟩, .regular ⟨.polynomial 68,[24, 643, 21, 47, 55, 45, 54],⟨areaIndex (1,7,9),true,(4483/31250)⟩⟩,
   .regular ⟨.polynomial 81,[641, 28, 2],⟨areaIndex (0,2,7),false,(377719/1000000)⟩⟩, .regular ⟨.polynomial 69,[642, 684, 12],⟨areaIndex (0,2,8),false,(122181/200000)⟩⟩,
   .regular ⟨.polynomial 69,[643, 31, 685],⟨areaIndex (2,4,8),false,(390681/1000000)⟩⟩, .regular ⟨.polynomial 82,[1, 47, 24],⟨areaIndex (0,2,5),false,(763091/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,2,5),false,(763091/1000000)⟩, ⟨areaIndex (2,4,8),false,(390681/1000000)⟩, ⟨areaIndex (0,2,8),false,(122181/200000)⟩,
   ⟨areaIndex (0,2,7),false,(377719/1000000)⟩, ⟨areaIndex (1,7,9),true,(4483/31250)⟩, ⟨areaIndex (7,8,9),true,(26259/250000)⟩,
   ⟨areaIndex (2,4,7),true,(18439/100000)⟩, ⟨areaIndex (0,3,8),true,(116693/1000000)⟩, ⟨areaIndex (3,5,7),true,(54587/500000)⟩,
   ⟨areaIndex (1,5,8),true,(216527/1000000)⟩, ⟨areaIndex (2,4,9),true,(127079/1000000)⟩, ⟨areaIndex (0,7,9),true,(5829/50000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 62,[7, 687, 659],⟨areaIndex (0,3,4),true,(302693/1000000)⟩⟩, .regular ⟨.polynomial 26,[691, 12, 56],⟨areaIndex (0,3,9),true,(361541/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[689, 644, 16],⟨areaIndex (0,8,9),false,(597329/1000000)⟩⟩, .regular ⟨.polynomial 71,[52, 14, 8],⟨areaIndex (0,8,9),true,(88771/250000)⟩⟩,
   .regular ⟨.polynomial 27,[46, 677, 10],⟨areaIndex (1,2,4),true,(110113/250000)⟩⟩, .regular ⟨.polynomial 63,[677, 14, 22],⟨areaIndex (1,4,5),true,(50507/125000)⟩⟩,
   .regular ⟨.polynomial 84,[19, 669, 60],⟨areaIndex (2,5,8),true,(68341/200000)⟩⟩, .regular ⟨.polynomial 72,[666, 664, 24],⟨areaIndex (3,4,5),true,(280529/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 63, 656],⟨areaIndex (3,5,9),true,(70827/200000)⟩⟩, .regular ⟨.polynomial 73,[26, 660, 63],⟨areaIndex (4,5,7),true,(309257/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[64, 658, 15],⟨areaIndex (5,8,9),true,(79941/250000)⟩⟩, .regular ⟨.polynomial 85,[46],⟨areaIndex (0,3,4),false,(672661/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(672661/1000000)⟩, ⟨areaIndex (5,8,9),true,(79941/250000)⟩, ⟨areaIndex (4,5,7),true,(309257/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(70827/200000)⟩, ⟨areaIndex (3,4,5),true,(280529/1000000)⟩, ⟨areaIndex (2,5,8),true,(68341/200000)⟩,
   ⟨areaIndex (1,4,5),true,(50507/125000)⟩, ⟨areaIndex (1,2,4),true,(110113/250000)⟩, ⟨areaIndex (0,8,9),true,(88771/250000)⟩,
   ⟨areaIndex (0,8,9),false,(597329/1000000)⟩, ⟨areaIndex (0,3,9),true,(361541/1000000)⟩, ⟨areaIndex (0,3,4),true,(302693/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 31,[39],⟨areaIndex (0,1,4),false,(170401/250000)⟩⟩, .regular ⟨.polynomial 31,[47],⟨areaIndex (1,3,4),false,(294189/500000)⟩⟩,
   .regular ⟨.polynomial 33,[50],⟨areaIndex (2,5,9),false,(295133/1000000)⟩⟩, .regular ⟨.polynomial 34,[51],⟨areaIndex (3,4,9),false,(17527/100000)⟩⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (3,4,5),false,(263001/500000)⟩⟩, .regular ⟨.polynomial 39,[33],⟨areaIndex (2,4,5),false,(872723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[5, 690, 705, 57, 664, 657],⟨areaIndex (1,8,9),false,(722261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[664, 34, 706, 52, 41, 1],⟨areaIndex (2,5,8),false,(58313/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[22, 683, 69, 64, 42, 0],⟨areaIndex (2,5,7),false,(350613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[23, 684, 70, 65, 20, 37, 680],⟨areaIndex (3,4,7),true,(13241/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[24, 685, 71, 66, 20, 689, 69],⟨areaIndex (3,7,9),true,(15203/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[35, 0, 34, 713, 707, 680, 12],⟨areaIndex (5,7,8),true,(15217/125000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(15217/125000)⟩, ⟨areaIndex (3,7,9),true,(15203/100000)⟩, ⟨areaIndex (3,4,7),true,(13241/100000)⟩,
   ⟨areaIndex (2,5,7),false,(350613/1000000)⟩, ⟨areaIndex (2,5,8),false,(58313/100000)⟩, ⟨areaIndex (1,8,9),false,(722261/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(872723/1000000)⟩, ⟨areaIndex (3,4,5),false,(263001/500000)⟩, ⟨areaIndex (3,4,9),false,(17527/100000)⟩,
   ⟨areaIndex (2,5,9),false,(295133/1000000)⟩, ⟨areaIndex (1,3,4),false,(294189/500000)⟩, ⟨areaIndex (0,1,4),false,(170401/250000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,5,7, true⟩,[67, 675, 73, 711, 75, 64],⟨areaIndex (5,7,8),false,(133703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,5, false⟩,[667, 39, 21, 712, 714, 61],⟨areaIndex (4,5,8),true,(11817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[12, 4, 699, 701, 704, 693, 36],⟨areaIndex (2,7,9),true,(49193/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[8, 32, 31, 698, 722, 711, 47],⟨areaIndex (0,5,7),true,(95521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[8, 4, 691, 41, 38, 64, 42],⟨areaIndex (4,7,9),true,(116443/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[12, 3, 686, 688, 719, 61, 1],⟨areaIndex (0,7,8),true,(66743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[70, 6, 681, 4, 696, 36],⟨areaIndex (2,4,8),true,(35539/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[71, 7, 682, 5, 41, 49, 4],⟨areaIndex (2,8,9),true,(27301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[72, 8, 683, 6, 68, 3],⟨areaIndex (4,8,9),true,(2966/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[634, 681, 4, 23, 727, 55, 52],⟨areaIndex (0,2,7),true,(171433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,4, false⟩,[635, 682, 5, 24, 723, 676],⟨areaIndex (0,4,7),false,(488233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,9, false⟩,[636, 683, 6, 25, 72, 55],⟨areaIndex (0,7,9),true,(116589/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(116589/1000000)⟩, ⟨areaIndex (0,4,7),false,(488233/1000000)⟩, ⟨areaIndex (0,2,7),true,(171433/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(2966/15625)⟩, ⟨areaIndex (2,8,9),true,(27301/250000)⟩, ⟨areaIndex (2,4,8),true,(35539/200000)⟩,
   ⟨areaIndex (0,7,8),true,(66743/500000)⟩, ⟨areaIndex (4,7,9),true,(116443/500000)⟩, ⟨areaIndex (0,5,7),true,(95521/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(49193/500000)⟩, ⟨areaIndex (4,5,8),true,(11817/125000)⟩, ⟨areaIndex (5,7,8),false,(133703/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[637, 684, 7, 26, 18, 46],⟨areaIndex (2,4,7),false,(376801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[638, 685, 8, 27, 638],⟨areaIndex (5,7,9),false,(122497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[639, 27, 5, 12, 21, 22],⟨areaIndex (3,4,8),false,(135099/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[640, 28, 6, 13, 640],⟨areaIndex (5,8,9),false,(502777/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(502777/1000000)⟩, ⟨areaIndex (3,4,8),false,(135099/500000)⟩, ⟨areaIndex (5,7,9),false,(122497/500000)⟩,
   ⟨areaIndex (2,4,7),false,(376801/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),false,(170401/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,5),true,(6711/62500)⟩,
   ⟨areaIndex (0,2,5),false,(763091/1000000)⟩, ⟨areaIndex (0,2,7),true,(171433/1000000)⟩, ⟨areaIndex (0,2,7),false,(377719/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(122181/200000)⟩, ⟨areaIndex (0,2,9),true,(49207/500000)⟩, ⟨areaIndex (0,3,4),true,(302693/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(672661/1000000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(79867/250000)⟩, ⟨areaIndex (0,4,7),false,(488233/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(704867/1000000)⟩, ⟨areaIndex (0,5,9),true,(14073/125000)⟩, ⟨areaIndex (0,7,8),true,(66743/500000)⟩,
   ⟨areaIndex (0,7,8),false,(302311/1000000)⟩, ⟨areaIndex (0,7,9),true,(116589/1000000)⟩, ⟨areaIndex (0,7,9),false,(163923/500000)⟩,
   ⟨areaIndex (0,8,9),true,(88771/250000)⟩, ⟨areaIndex (0,8,9),false,(597329/1000000)⟩, ⟨areaIndex (1,2,4),true,(110113/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(79599/250000)⟩, ⟨areaIndex (1,3,4),false,(294189/500000)⟩,
   ⟨areaIndex (1,4,5),true,(50507/125000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(872723/1000000)⟩, ⟨areaIndex (2,4,7),true,(18439/100000)⟩,
   ⟨areaIndex (2,4,7),false,(376801/1000000)⟩, ⟨areaIndex (2,4,8),true,(35539/200000)⟩, ⟨areaIndex (2,4,8),false,(390681/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(127079/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),false,(350613/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(68341/200000)⟩, ⟨areaIndex (2,5,9),true,(28623/250000)⟩, ⟨areaIndex (2,5,9),false,(295133/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(49193/500000)⟩, ⟨areaIndex (2,8,9),true,(27301/250000)⟩,
   ⟨areaIndex (3,4,5),true,(280529/1000000)⟩, ⟨areaIndex (3,4,5),false,(263001/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),false,(135099/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(70827/200000)⟩,
   ⟨areaIndex (4,5,9),true,(704867/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(116443/500000)⟩, ⟨areaIndex (4,8,9),true,(2966/15625)⟩, ⟨areaIndex (5,7,8),true,(15217/125000)⟩,
   ⟨areaIndex (5,7,8),false,(133703/500000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),false,(122497/500000)⟩,
   ⟨areaIndex (5,8,9),true,(79941/250000)⟩, ⟨areaIndex (5,8,9),false,(502777/1000000)⟩, ⟨areaIndex (7,8,9),true,(26259/250000)⟩,
   ⟨areaIndex (7,8,9),false,(187287/1000000)⟩]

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
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hsub : exported.all (state56.contains) = true := by decide +kernel
  intro e he
  exact hb57 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmpmStage1
