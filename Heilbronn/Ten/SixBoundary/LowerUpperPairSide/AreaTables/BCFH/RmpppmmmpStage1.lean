module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30043/250000),(593759/1000000)), ((21139/200000),(105147/200000)), ((536399/1000000),(879341/1000000)), ((83193/200000),(889179/1000000)), ((536399/1000000),(879341/1000000)), ((526413/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((290509/1000000),(73067/100000)), ((53293/250000),(309457/500000)), ((97373/500000),(340453/500000)), ((34013/62500),(907/1000)), ((71/100),(1)), ((30043/250000),(579213/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(35669278423/62500000000)⟩, ⟨areaIndex (2,5,8),false,(138620704669/200000000000)⟩, ⟨areaIndex (2,4,5),false,(879341/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(940555726421/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(463601/1000000)⟩, ⟨areaIndex (1,5,9),false,(191104983607/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(879341/1000000)⟩, ⟨areaIndex (1,3,5),false,(197657354881/200000000000)⟩, ⟨areaIndex (1,3,4),false,(8939340133/12500000000)⟩,
   ⟨areaIndex (1,2,4),false,(386823/500000)⟩, ⟨areaIndex (0,5,9),false,(219957/250000)⟩, ⟨areaIndex (0,4,9),false,(219957/250000)⟩,
   ⟨areaIndex (0,4,5),false,(193417208337/250000000000)⟩, ⟨areaIndex (0,2,8),false,(38685797809/50000000000)⟩, ⟨areaIndex (0,2,5),false,(193417208337/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(879341/1000000)⟩, ⟨areaIndex (0,2,3),false,(42676695911/50000000000)⟩, ⟨areaIndex (0,1,4),false,(367845872477/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(26830721577/62500000000)⟩, ⟨areaIndex (2,3,4),true,(120659/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(536399/1000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(615052973/3906250000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (35669278423/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (138620704669/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (879341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (940555726421/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (463601/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191104983607/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (879341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197657354881/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (8939340133/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (386823/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (219957/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (219957/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (193417208337/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (38685797809/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (193417208337/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (879341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (42676695911/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (367845872477/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (26830721577/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (120659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (536399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (615052973/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 7 0 2 4 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 5 8 2 3 4 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (4,5,8,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (0,4,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,2,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,8) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 7 2 3 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 0 3 4 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 8 2 3 5 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 7 2 3 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 7 3 4 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,4,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 30, 21],⟨areaIndex (2,4,8),false,(507341/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 50, 59, 55, 18],⟨areaIndex (0,2,5),true,(4123/40000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 35, 0, 47, 17],⟨areaIndex (1,2,5),true,(53051/500000)⟩⟩, .regular ⟨.polynomial 3,[40, 32, 37, 36, 6],⟨areaIndex (2,4,9),true,(26103/250000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 32, 36, 35, 5],⟨areaIndex (2,4,7),true,(52799/500000)⟩⟩, .regular ⟨.polynomial 5,[59, 26, 53, 38, 17],⟨areaIndex (2,4,8),true,(147901/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 39, 55, 3, 12],⟨areaIndex (0,2,5),true,(53531/500000)⟩⟩, .regular ⟨.polynomial 7,[59, 28, 55, 37, 6],⟨areaIndex (0,5,8),true,(51143/500000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 65, 57, 52, 1, 47, 23],⟨areaIndex (1,5,7),true,(28557/250000)⟩⟩, .regular ⟨.polynomial 9,[34, 39, 5, 33, 43, 30, 13],⟨areaIndex (5,8,9),true,(95569/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 2, 31],⟨areaIndex (0,4,5),true,(144143/500000)⟩⟩, .regular ⟨.polynomial 11,[32, 31, 1],⟨areaIndex (4,5,9),true,(281569/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(281569/1000000)⟩, ⟨areaIndex (0,4,5),true,(144143/500000)⟩, ⟨areaIndex (5,8,9),true,(95569/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(28557/250000)⟩, ⟨areaIndex (0,5,8),true,(51143/500000)⟩, ⟨areaIndex (0,2,5),true,(53531/500000)⟩,
   ⟨areaIndex (2,4,8),true,(147901/1000000)⟩, ⟨areaIndex (2,4,7),true,(52799/500000)⟩, ⟨areaIndex (2,4,9),true,(26103/250000)⟩,
   ⟨areaIndex (1,2,5),true,(53051/500000)⟩, ⟨areaIndex (0,2,5),true,(4123/40000)⟩, ⟨areaIndex (2,4,8),false,(507341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 13,[42],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩,
   .support 14 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [36, 14] ⟨areaIndex (3,5,7),true,(15419/125000)⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (0,2,5),true,(144143/500000)⟩⟩,
   .regular ⟨.polynomial 16,[43],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 17,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[34, 53, 69, 71, 7, 51, 45],⟨areaIndex (4,5,7),true,(325229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[35, 54, 70, 72, 67, 13, 45],⟨areaIndex (4,7,8),true,(98981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 55, 71, 73, 12, 50, 44],⟨areaIndex (5,7,8),true,(57139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[34, 49, 68, 74, 71, 55, 44],⟨areaIndex (3,7,9),true,(115357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[34, 43, 14, 70, 37, 36],⟨areaIndex (0,2,8),false,(760937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[35, 44, 15, 71, 34, 33],⟨areaIndex (0,8,9),false,(774067/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(774067/1000000)⟩, ⟨areaIndex (0,2,8),false,(760937/1000000)⟩, ⟨areaIndex (3,7,9),true,(115357/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(57139/500000)⟩, ⟨areaIndex (4,7,8),true,(98981/1000000)⟩, ⟨areaIndex (4,5,7),true,(325229/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(144143/500000)⟩,
   ⟨areaIndex (3,5,7),true,(15419/125000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[36, 45, 16, 72, 81, 63, 15],⟨areaIndex (1,7,8),true,(95551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[37, 46, 17, 73, 9, 27],⟨areaIndex (2,5,8),false,(633283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 44, 72, 73, 87, 69, 68],⟨areaIndex (1,2,7),true,(57673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[36, 22, 66, 0, 83, 79, 75],⟨areaIndex (0,7,8),true,(115359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[35, 13, 19, 68, 70, 62, 57],⟨areaIndex (2,7,9),true,(110503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[34, 48, 67, 20, 70, 56, 54],⟨areaIndex (3,4,7),true,(64603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 15, 61, 65, 91, 90, 88],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[33, 52, 61, 25, 15, 20],⟨areaIndex (0,5,8),true,(121957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 11, 60, 63, 65, 26],⟨areaIndex (2,4,7),true,(30909/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 12, 61, 64, 29, 21, 53],⟨areaIndex (4,7,9),true,(122751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[34, 55, 58, 60, 94, 93, 92],⟨areaIndex (0,1,8),true,(33453/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[35, 56, 59, 61, 90, 89, 19],⟨areaIndex (0,2,8),true,(322457/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(322457/1000000)⟩, ⟨areaIndex (0,1,8),true,(33453/250000)⟩, ⟨areaIndex (4,7,9),true,(122751/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(30909/250000)⟩, ⟨areaIndex (0,5,8),true,(121957/1000000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(64603/500000)⟩, ⟨areaIndex (2,7,9),true,(110503/1000000)⟩, ⟨areaIndex (0,7,8),true,(115359/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(57673/500000)⟩, ⟨areaIndex (2,5,8),false,(633283/1000000)⟩, ⟨areaIndex (1,7,8),true,(95551/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[36, 57, 60, 62, 14, 2, 55],⟨areaIndex (7,8,9),true,(101491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 27, 57, 58, 48, 47],⟨areaIndex (0,8,9),false,(383171/500000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [98, 46] ⟨areaIndex (0,1,4),true,(42781/250000)⟩, .regular ⟨.polynomial 19,[67, 19],⟨areaIndex (2,4,5),true,(698831/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 91, 80],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 21,[92, 87, 19],⟨areaIndex (0,3,9),true,(301357/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[90, 10, 63],⟨areaIndex (0,4,5),true,(307957/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 18, 71],⟨areaIndex (1,2,8),true,(303897/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[84, 83, 14],⟨areaIndex (1,3,4),true,(157603/500000)⟩⟩, .regular ⟨.polynomial 25,[76, 73, 24],⟨areaIndex (2,5,8),true,(150139/500000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 17, 65],⟨areaIndex (2,5,9),true,(296503/1000000)⟩⟩, .regular ⟨.polynomial 27,[101, 78, 31, 14, 49],⟨areaIndex (0,2,7),true,(97263/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(97263/1000000)⟩, ⟨areaIndex (2,5,9),true,(296503/1000000)⟩, ⟨areaIndex (2,5,8),true,(150139/500000)⟩,
   ⟨areaIndex (1,3,4),true,(157603/500000)⟩, ⟨areaIndex (1,2,8),true,(303897/1000000)⟩, ⟨areaIndex (0,4,5),true,(307957/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(301357/1000000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (2,4,5),true,(698831/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(42781/250000)⟩, ⟨areaIndex (0,8,9),false,(383171/500000)⟩, ⟨areaIndex (7,8,9),true,(101491/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[85, 1, 82, 8, 31],⟨areaIndex (2,4,9),true,(1747/12500)⟩⟩, .regular ⟨.polynomial 4,[9, 77, 43, 80, 23],⟨areaIndex (2,4,7),true,(24869/200000)⟩⟩,
   .regular ⟨.polynomial 28,[86, 75, 84, 77, 32],⟨areaIndex (3,5,9),true,(43053/200000)⟩⟩, .regular ⟨.polynomial 29,[105, 78, 8, 88, 53],⟨areaIndex (0,3,4),true,(106223/500000)⟩⟩,
   .regular ⟨.polynomial 5,[106, 73, 100, 12, 64],⟨areaIndex (2,4,8),true,(74241/500000)⟩⟩, .regular ⟨.polynomial 30,[13, 78, 4, 80, 39],⟨areaIndex (2,3,4),true,(72111/500000)⟩⟩,
   .regular ⟨.polynomial 31,[38, 75, 11, 8, 56],⟨areaIndex (0,5,8),true,(2713/20000)⟩⟩, .regular ⟨.polynomial 8,[15, 24, 12, 28, 39, 94, 70],⟨areaIndex (1,5,7),true,(8193/50000)⟩⟩,
   .regular ⟨.polynomial 32,[81, 29, 7, 96, 90, 95, 38],⟨areaIndex (1,7,9),true,(26449/250000)⟩⟩, .regular ⟨.polynomial 33,[5, 88, 27, 41, 108, 17, 40],⟨areaIndex (0,4,7),true,(33841/200000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 5, 11, 84, 92, 79, 41],⟨areaIndex (4,8,9),true,(23643/250000)⟩⟩, .regular ⟨.polynomial 35,[5, 78, 84, 90, 93, 40, 46],⟨areaIndex (3,5,7),true,(8547/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(8547/50000)⟩, ⟨areaIndex (4,8,9),true,(23643/250000)⟩, ⟨areaIndex (0,4,7),true,(33841/200000)⟩,
   ⟨areaIndex (1,7,9),true,(26449/250000)⟩, ⟨areaIndex (1,5,7),true,(8193/50000)⟩, ⟨areaIndex (0,5,8),true,(2713/20000)⟩,
   ⟨areaIndex (2,3,4),true,(72111/500000)⟩, ⟨areaIndex (2,4,8),true,(74241/500000)⟩, ⟨areaIndex (0,3,4),true,(106223/500000)⟩,
   ⟨areaIndex (3,5,9),true,(43053/200000)⟩, ⟨areaIndex (2,4,7),true,(24869/200000)⟩, ⟨areaIndex (2,4,9),true,(1747/12500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[85, 14, 11, 84, 94, 81, 42],⟨areaIndex (5,8,9),true,(162001/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 80, 88, 32, 21, 39, 44],⟨areaIndex (4,7,9),true,(173173/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 113, 97],⟨areaIndex (0,2,3),true,(283263/1000000)⟩⟩, .regular ⟨.polynomial 10,[111, 8, 84],⟨areaIndex (0,4,5),true,(6433/20000)⟩⟩,
   .regular ⟨.polynomial 12,[24],⟨areaIndex (2,4,9),false,(301169/1000000)⟩⟩, .regular ⟨.polynomial 13,[18],⟨areaIndex (4,5,9),false,(703497/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(6433/20000)⟩⟩, .regular ⟨.polynomial 17,[13],⟨areaIndex (2,4,5),false,(427889/500000)⟩⟩,
   .regular ⟨.polynomial 17,[28],⟨areaIndex (2,3,4),false,(301169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[85, 104, 120, 21, 5, 29, 96],⟨areaIndex (4,5,7),true,(329391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[86, 105, 121, 22, 118, 17, 96],⟨areaIndex (4,7,8),true,(19809/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[87, 106, 122, 23, 16, 25, 95],⟨areaIndex (5,7,8),true,(120231/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(120231/1000000)⟩, ⟨areaIndex (4,7,8),true,(19809/200000)⟩, ⟨areaIndex (4,5,7),true,(329391/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(301169/1000000)⟩, ⟨areaIndex (2,4,5),false,(427889/500000)⟩, ⟨areaIndex (0,2,5),true,(6433/20000)⟩,
   ⟨areaIndex (4,5,9),false,(703497/1000000)⟩, ⟨areaIndex (2,4,9),false,(301169/1000000)⟩, ⟨areaIndex (0,4,5),true,(6433/20000)⟩,
   ⟨areaIndex (0,2,3),true,(283263/1000000)⟩, ⟨areaIndex (4,7,9),true,(173173/1000000)⟩, ⟨areaIndex (5,8,9),true,(162001/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[87, 22, 14, 24, 30, 106, 97],⟨areaIndex (3,7,9),true,(122463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[85, 94, 18, 121, 42, 112, 17],⟨areaIndex (1,7,8),true,(104401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[86, 95, 19, 122, 7, 6],⟨areaIndex (2,5,8),false,(305687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[87, 96, 20, 123, 33, 100, 24],⟨areaIndex (3,8,9),true,(66371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 39, 122, 48, 137, 32, 118],⟨areaIndex (1,2,7),true,(118593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[86, 27, 116, 0, 42, 41, 125],⟨areaIndex (0,7,8),true,(63571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[85, 18, 22, 118, 120, 112, 31],⟨areaIndex (2,7,9),true,(2243/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[84, 98, 22, 23, 34, 106, 104],⟨areaIndex (3,4,7),true,(6761/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[63, 20, 111, 115, 141, 39, 138],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 102, 35, 28, 14, 17],⟨areaIndex (0,5,8),true,(18477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 10, 110, 113, 42, 29],⟨areaIndex (2,4,7),true,(12889/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[83, 104, 107, 109, 42, 44, 141],⟨areaIndex (0,1,8),true,(139949/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(139949/1000000)⟩, ⟨areaIndex (2,4,7),true,(12889/100000)⟩, ⟨areaIndex (0,5,8),true,(18477/125000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (3,4,7),true,(6761/50000)⟩, ⟨areaIndex (2,7,9),true,(2243/20000)⟩,
   ⟨areaIndex (0,7,8),true,(63571/500000)⟩, ⟨areaIndex (1,2,7),true,(118593/1000000)⟩, ⟨areaIndex (3,8,9),true,(66371/500000)⟩,
   ⟨areaIndex (2,5,8),false,(305687/500000)⟩, ⟨areaIndex (1,7,8),true,(104401/1000000)⟩, ⟨areaIndex (3,7,9),true,(122463/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[84, 105, 108, 110, 21, 138, 17],⟨areaIndex (0,2,8),true,(20673/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[85, 106, 109, 111, 12, 23, 104],⟨areaIndex (7,8,9),true,(22173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[20, 25, 27, 107, 97, 96],⟨areaIndex (0,8,9),false,(381759/500000)⟩⟩, .support 18 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [46, 95] ⟨areaIndex (0,1,4),true,(185839/1000000)⟩,
   .regular ⟨.polynomial 19,[116, 17],⟨areaIndex (2,4,5),true,(139779/200000)⟩⟩, .regular ⟨.polynomial 20,[8, 140, 129],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩,
   .regular ⟨.polynomial 21,[141, 136, 17],⟨areaIndex (0,3,9),true,(308463/1000000)⟩⟩, .regular ⟨.polynomial 22,[139, 9, 112],⟨areaIndex (0,4,5),true,(41727/125000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 18, 120],⟨areaIndex (1,2,8),true,(157997/500000)⟩⟩, .regular ⟨.polynomial 24,[133, 132, 13],⟨areaIndex (1,3,4),true,(16061/50000)⟩⟩,
   .regular ⟨.polynomial 25,[125, 122, 22],⟨areaIndex (2,5,8),true,(306231/1000000)⟩⟩, .regular ⟨.polynomial 26,[126, 16, 114],⟨areaIndex (2,5,9),true,(5963/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(5963/20000)⟩, ⟨areaIndex (2,5,8),true,(306231/1000000)⟩, ⟨areaIndex (1,3,4),true,(16061/50000)⟩,
   ⟨areaIndex (1,2,8),true,(157997/500000)⟩, ⟨areaIndex (0,4,5),true,(41727/125000)⟩, ⟨areaIndex (0,3,9),true,(308463/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (2,4,5),true,(139779/200000)⟩, ⟨areaIndex (0,1,4),true,(185839/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(381759/500000)⟩, ⟨areaIndex (7,8,9),true,(22173/200000)⟩, ⟨areaIndex (0,2,8),true,(20673/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[111, 79, 29, 42, 7],⟨areaIndex (0,2,3),false,(840779/1000000)⟩⟩, .regular ⟨.polynomial 27,[151, 128, 30, 14, 29],⟨areaIndex (0,2,7),true,(6671/62500)⟩⟩,
   .regular ⟨.polynomial 3,[44, 2, 132, 9, 81],⟨areaIndex (2,4,9),true,(149787/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 127, 46, 130, 24],⟨areaIndex (2,4,7),true,(128899/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[136, 125, 134, 127, 31],⟨areaIndex (3,5,9),true,(109359/500000)⟩⟩, .regular ⟨.polynomial 29,[155, 128, 9, 47, 33],⟨areaIndex (0,3,4),true,(231133/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[156, 123, 150, 13, 114],⟨areaIndex (2,4,8),true,(14849/100000)⟩⟩, .regular ⟨.polynomial 30,[14, 128, 4, 130, 37],⟨areaIndex (2,3,4),true,(30359/200000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 125, 12, 9, 36],⟨areaIndex (0,5,8),true,(154407/1000000)⟩⟩, .regular ⟨.polynomial 8,[16, 24, 13, 28, 38, 144, 120],⟨areaIndex (1,5,7),true,(87241/500000)⟩⟩,
   .regular ⟨.polynomial 32,[131, 29, 7, 146, 140, 145, 37],⟨areaIndex (1,7,9),true,(13949/125000)⟩⟩, .regular ⟨.polynomial 33,[5, 138, 27, 40, 158, 18, 90],⟨areaIndex (0,4,7),true,(36057/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(36057/200000)⟩, ⟨areaIndex (1,7,9),true,(13949/125000)⟩, ⟨areaIndex (1,5,7),true,(87241/500000)⟩,
   ⟨areaIndex (0,5,8),true,(154407/1000000)⟩, ⟨areaIndex (2,3,4),true,(30359/200000)⟩, ⟨areaIndex (2,4,8),true,(14849/100000)⟩,
   ⟨areaIndex (0,3,4),true,(231133/1000000)⟩, ⟨areaIndex (3,5,9),true,(109359/500000)⟩, ⟨areaIndex (2,4,7),true,(128899/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(149787/1000000)⟩, ⟨areaIndex (0,2,7),true,(6671/62500)⟩, ⟨areaIndex (0,2,3),false,(840779/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[135, 29, 7, 8, 133, 139, 42],⟨areaIndex (2,3,7),true,(48423/500000)⟩⟩, .regular ⟨.polynomial 34,[8, 6, 13, 135, 143, 130, 92],⟨areaIndex (4,8,9),true,(47749/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 129, 135, 141, 144, 40, 45],⟨areaIndex (3,5,7),true,(88653/500000)⟩⟩, .regular ⟨.polynomial 9,[136, 16, 12, 135, 145, 132, 42],⟨areaIndex (5,8,9),true,(84767/500000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 131, 139, 33, 23, 39, 95],⟨areaIndex (4,7,9),true,(36337/200000)⟩⟩, .regular ⟨.polynomial 37,[15, 164, 4],⟨areaIndex (0,2,3),true,(148291/500000)⟩⟩,
   .regular ⟨.polynomial 10,[162, 9, 135],⟨areaIndex (0,4,5),true,(340407/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 161, 2],⟨areaIndex (0,4,9),true,(45497/100000)⟩⟩,
   .regular ⟨.polynomial 11,[137, 6, 4],⟨areaIndex (4,5,9),true,(22377/62500)⟩⟩, .regular ⟨.polynomial 12,[28],⟨areaIndex (2,4,9),false,(60221/200000)⟩⟩,
   .regular ⟨.polynomial 13,[22],⟨areaIndex (4,5,9),false,(14037/20000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (0,2,5),true,(340407/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(340407/1000000)⟩, ⟨areaIndex (4,5,9),false,(14037/20000)⟩, ⟨areaIndex (2,4,9),false,(60221/200000)⟩,
   ⟨areaIndex (4,5,9),true,(22377/62500)⟩, ⟨areaIndex (0,4,9),true,(45497/100000)⟩, ⟨areaIndex (0,4,5),true,(340407/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(148291/500000)⟩, ⟨areaIndex (4,7,9),true,(36337/200000)⟩, ⟨areaIndex (5,8,9),true,(84767/500000)⟩,
   ⟨areaIndex (3,5,7),true,(88653/500000)⟩, ⟨areaIndex (4,8,9),true,(47749/500000)⟩, ⟨areaIndex (2,3,7),true,(48423/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[16],⟨areaIndex (2,4,5),false,(169641/200000)⟩⟩, .regular ⟨.polynomial 17,[32],⟨areaIndex (2,3,4),false,(60221/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[25, 13, 173, 24, 7, 33, 149],⟨areaIndex (4,5,7),true,(166259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[26, 14, 174, 25, 171, 20, 149],⟨areaIndex (4,7,8),true,(99137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 15, 175, 26, 19, 29, 148],⟨areaIndex (5,7,8),true,(123659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[102, 153, 47, 27, 34, 159, 49],⟨areaIndex (3,7,9),true,(124907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[138, 147, 21, 174, 45, 165, 20],⟨areaIndex (1,7,8),true,(2121/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[139, 148, 22, 175, 7, 6],⟨areaIndex (2,5,8),false,(603367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[140, 149, 23, 176, 37, 153, 27],⟨areaIndex (3,8,9),true,(33503/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[141, 150, 24, 177, 13, 12],⟨areaIndex (4,8,9),true,(1527/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[43, 44, 176, 52, 191, 37, 172],⟨areaIndex (1,2,7),true,(120161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[140, 31, 170, 0, 47, 46, 179],⟨areaIndex (0,7,8),true,(32351/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(32351/250000)⟩, ⟨areaIndex (1,2,7),true,(120161/1000000)⟩, ⟨areaIndex (4,8,9),true,(1527/15625)⟩,
   ⟨areaIndex (3,8,9),true,(33503/250000)⟩, ⟨areaIndex (2,5,8),false,(603367/1000000)⟩, ⟨areaIndex (1,7,8),true,(2121/20000)⟩,
   ⟨areaIndex (3,7,9),true,(124907/1000000)⟩, ⟨areaIndex (5,7,8),true,(123659/1000000)⟩, ⟨areaIndex (4,7,8),true,(99137/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(166259/500000)⟩, ⟨areaIndex (2,3,4),false,(60221/200000)⟩, ⟨areaIndex (2,4,5),false,(169641/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[139, 21, 26, 172, 174, 166, 36],⟨areaIndex (2,7,9),true,(22461/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[138, 152, 26, 27, 39, 160, 158],⟨areaIndex (3,4,7),true,(68467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[117, 23, 165, 25, 195, 44, 192],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 156, 40, 32, 15, 20],⟨areaIndex (0,5,8),true,(160221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 11, 164, 167, 47, 33],⟨areaIndex (2,4,7),true,(130611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[137, 158, 161, 163, 47, 49, 195],⟨areaIndex (0,1,8),true,(35713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[138, 159, 162, 164, 24, 192, 18],⟨areaIndex (0,2,8),true,(171401/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[139, 160, 163, 165, 13, 26, 158],⟨areaIndex (7,8,9),true,(112651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[21, 28, 10, 161, 151, 150],⟨areaIndex (0,8,9),false,(152649/200000)⟩⟩, .support 18 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [51, 149] ⟨areaIndex (0,1,4),true,(187737/1000000)⟩,
   .regular ⟨.polynomial 19,[170, 18],⟨areaIndex (2,4,5),true,(698987/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 194, 183],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (2,4,5),true,(698987/1000000)⟩, ⟨areaIndex (0,1,4),true,(187737/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(152649/200000)⟩, ⟨areaIndex (7,8,9),true,(112651/1000000)⟩, ⟨areaIndex (0,2,8),true,(171401/500000)⟩,
   ⟨areaIndex (0,1,8),true,(35713/250000)⟩, ⟨areaIndex (2,4,7),true,(130611/1000000)⟩, ⟨areaIndex (0,5,8),true,(160221/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (3,4,7),true,(68467/500000)⟩, ⟨areaIndex (2,7,9),true,(22461/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[195, 190, 18],⟨areaIndex (0,3,9),true,(310907/1000000)⟩⟩, .regular ⟨.polynomial 22,[193, 9, 166],⟨areaIndex (0,4,5),true,(346221/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 19, 174],⟨areaIndex (1,2,8),true,(319211/1000000)⟩⟩, .regular ⟨.polynomial 24,[187, 186, 13],⟨areaIndex (1,3,4),true,(161467/500000)⟩⟩,
   .regular ⟨.polynomial 25,[179, 176, 23],⟨areaIndex (2,5,8),true,(309659/1000000)⟩⟩, .regular ⟨.polynomial 26,[180, 16, 168],⟨areaIndex (2,5,9),true,(59661/200000)⟩⟩,
   .regular ⟨.polynomial 41,[171, 20, 38],⟨areaIndex (4,5,9),true,(180131/500000)⟩⟩, .regular ⟨.polynomial 38,[166, 134, 31, 47, 8],⟨areaIndex (0,2,3),false,(83311/100000)⟩⟩,
   .regular ⟨.polynomial 27,[206, 183, 32, 15, 31],⟨areaIndex (0,2,7),true,(11123/100000)⟩⟩, .regular ⟨.polynomial 3,[49, 3, 187, 10, 136],⟨areaIndex (2,4,9),true,(152963/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 182, 51, 185, 26],⟨areaIndex (2,4,7),true,(209/1600)⟩⟩, .regular ⟨.polynomial 28,[191, 180, 189, 182, 33],⟨areaIndex (3,5,9),true,(54691/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(54691/250000)⟩, ⟨areaIndex (2,4,7),true,(209/1600)⟩, ⟨areaIndex (2,4,9),true,(152963/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(11123/100000)⟩, ⟨areaIndex (0,2,3),false,(83311/100000)⟩, ⟨areaIndex (4,5,9),true,(180131/500000)⟩,
   ⟨areaIndex (2,5,9),true,(59661/200000)⟩, ⟨areaIndex (2,5,8),true,(309659/1000000)⟩, ⟨areaIndex (1,3,4),true,(161467/500000)⟩,
   ⟨areaIndex (1,2,8),true,(319211/1000000)⟩, ⟨areaIndex (0,4,5),true,(346221/1000000)⟩, ⟨areaIndex (0,3,9),true,(310907/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[210, 183, 10, 52, 35],⟨areaIndex (0,3,4),true,(238397/1000000)⟩⟩, .regular ⟨.polynomial 5,[211, 178, 205, 14, 169],⟨areaIndex (2,4,8),true,(148501/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[206, 7, 42, 179, 170],⟨areaIndex (4,8,9),true,(24499/250000)⟩⟩, .regular ⟨.polynomial 30,[16, 184, 5, 186, 40],⟨areaIndex (2,3,4),true,(76713/500000)⟩⟩,
   .regular ⟨.polynomial 31,[40, 181, 14, 11, 39],⟨areaIndex (0,5,8),true,(4093/25000)⟩⟩, .regular ⟨.polynomial 8,[18, 26, 15, 30, 41, 200, 176],⟨areaIndex (1,5,7),true,(35817/200000)⟩⟩,
   .regular ⟨.polynomial 32,[187, 31, 8, 202, 196, 201, 40],⟨areaIndex (1,7,9),true,(113081/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 194, 29, 43, 214, 20, 146],⟨areaIndex (0,4,7),true,(185561/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[191, 31, 8, 9, 189, 195, 45],⟨areaIndex (2,3,7),true,(48841/500000)⟩⟩, .regular ⟨.polynomial 35,[5, 184, 190, 196, 199, 42, 47],⟨areaIndex (3,5,7),true,(89407/500000)⟩⟩,
   .regular ⟨.polynomial 9,[191, 17, 12, 190, 200, 187, 44],⟨areaIndex (5,8,9),true,(17161/100000)⟩⟩, .regular ⟨.polynomial 36,[7, 186, 194, 34, 24, 41, 150],⟨areaIndex (4,7,9),true,(184341/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(184341/1000000)⟩, ⟨areaIndex (5,8,9),true,(17161/100000)⟩, ⟨areaIndex (3,5,7),true,(89407/500000)⟩,
   ⟨areaIndex (2,3,7),true,(48841/500000)⟩, ⟨areaIndex (0,4,7),true,(185561/1000000)⟩, ⟨areaIndex (1,7,9),true,(113081/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(35817/200000)⟩, ⟨areaIndex (0,5,8),true,(4093/25000)⟩, ⟨areaIndex (2,3,4),true,(76713/500000)⟩,
   ⟨areaIndex (4,8,9),true,(24499/250000)⟩, ⟨areaIndex (2,4,8),true,(148501/1000000)⟩, ⟨areaIndex (0,3,4),true,(238397/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[15, 219, 3],⟨areaIndex (0,2,3),true,(37739/125000)⟩⟩, .regular ⟨.polynomial 10,[217, 8, 190],⟨areaIndex (0,4,5),true,(8743/25000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 216, 2],⟨areaIndex (0,4,9),true,(231451/500000)⟩⟩, .regular ⟨.polynomial 11,[192, 12, 4],⟨areaIndex (4,5,9),true,(181303/500000)⟩⟩,
   .regular ⟨.polynomial 12,[29],⟨areaIndex (2,4,9),false,(301013/1000000)⟩⟩, .regular ⟨.polynomial 13,[23],⟨areaIndex (4,5,9),false,(140339/200000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (0,2,5),true,(8743/25000)⟩⟩, .regular ⟨.polynomial 17,[15],⟨areaIndex (2,4,5),false,(423287/500000)⟩⟩,
   .regular ⟨.polynomial 17,[33],⟨areaIndex (2,3,4),false,(301013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[25, 12, 228, 24, 7, 34, 204],⟨areaIndex (4,5,7),true,(13367/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[26, 13, 229, 25, 226, 20, 204],⟨areaIndex (4,7,8),true,(19839/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 14, 230, 26, 18, 30, 203],⟨areaIndex (5,7,8),true,(125477/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(125477/1000000)⟩, ⟨areaIndex (4,7,8),true,(19839/200000)⟩, ⟨areaIndex (4,5,7),true,(13367/40000)⟩,
   ⟨areaIndex (2,3,4),false,(301013/1000000)⟩, ⟨areaIndex (2,4,5),false,(423287/500000)⟩, ⟨areaIndex (0,2,5),true,(8743/25000)⟩,
   ⟨areaIndex (4,5,9),false,(140339/200000)⟩, ⟨areaIndex (2,4,9),false,(301013/1000000)⟩, ⟨areaIndex (4,5,9),true,(181303/500000)⟩,
   ⟨areaIndex (0,4,9),true,(231451/500000)⟩, ⟨areaIndex (0,4,5),true,(8743/25000)⟩, ⟨areaIndex (0,2,3),true,(37739/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[157, 208, 48, 27, 35, 214, 51],⟨areaIndex (3,7,9),true,(125627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[193, 202, 20, 229, 46, 220, 19],⟨areaIndex (1,7,8),true,(106651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[194, 203, 21, 230, 13, 22, 218],⟨areaIndex (2,3,8),true,(40887/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[195, 204, 22, 231, 8, 7],⟨areaIndex (2,5,8),false,(601009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[196, 205, 23, 232, 39, 209, 28],⟨areaIndex (3,8,9),true,(134311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[197, 206, 24, 233, 14, 13],⟨areaIndex (4,8,9),true,(99231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[45, 46, 232, 54, 247, 39, 228],⟨areaIndex (1,2,7),true,(120563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[196, 32, 226, 0, 49, 48, 235],⟨areaIndex (0,7,8),true,(26289/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[195, 22, 26, 228, 230, 222, 38],⟨areaIndex (2,7,9),true,(112319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[194, 208, 26, 27, 41, 216, 214],⟨areaIndex (3,4,7),true,(137391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[173, 24, 221, 25, 251, 46, 248],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[15, 212, 42, 33, 16, 21],⟨areaIndex (0,5,8),true,(83169/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(83169/500000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩, ⟨areaIndex (3,4,7),true,(137391/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(112319/1000000)⟩, ⟨areaIndex (0,7,8),true,(26289/200000)⟩, ⟨areaIndex (1,2,7),true,(120563/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(99231/1000000)⟩, ⟨areaIndex (3,8,9),true,(134311/1000000)⟩, ⟨areaIndex (2,5,8),false,(601009/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(40887/200000)⟩, ⟨areaIndex (1,7,8),true,(106651/1000000)⟩, ⟨areaIndex (3,7,9),true,(125627/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 12, 220, 223, 228, 9],⟨areaIndex (2,3,7),true,(49031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 221, 224, 50, 35],⟨areaIndex (2,4,7),true,(6557/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[194, 215, 218, 220, 50, 52, 252],⟨areaIndex (0,1,8),true,(71613/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[195, 216, 219, 221, 26, 249, 20],⟨areaIndex (0,2,8),true,(347913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[196, 217, 220, 222, 15, 28, 215],⟨areaIndex (7,8,9),true,(113201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 30, 11, 218, 208, 207],⟨areaIndex (0,8,9),false,(763219/1000000)⟩⟩,
   .support 18 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [54, 206] ⟨areaIndex (0,1,4),true,(93991/500000)⟩, .regular ⟨.polynomial 19,[227, 20],⟨areaIndex (2,4,5),true,(139809/200000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 251, 240],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 21,[252, 247, 20],⟨areaIndex (0,3,9),true,(311627/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[250, 10, 223],⟨areaIndex (0,4,5),true,(176169/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 21, 231],⟨areaIndex (1,2,8),true,(160107/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(160107/500000)⟩, ⟨areaIndex (0,4,5),true,(176169/500000)⟩, ⟨areaIndex (0,3,9),true,(311627/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(38317/125000)⟩, ⟨areaIndex (2,4,5),true,(139809/200000)⟩, ⟨areaIndex (0,1,4),true,(93991/500000)⟩,
   ⟨areaIndex (0,8,9),false,(763219/1000000)⟩, ⟨areaIndex (7,8,9),true,(113201/1000000)⟩, ⟨areaIndex (0,2,8),true,(347913/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(71613/500000)⟩, ⟨areaIndex (2,4,7),true,(6557/50000)⟩, ⟨areaIndex (2,3,7),true,(49031/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[235, 232, 24],⟨areaIndex (2,5,8),true,(311477/1000000)⟩⟩, .regular ⟨.polynomial 26,[236, 16, 224],⟨areaIndex (2,5,9),true,(298319/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[227, 20, 39],⟨areaIndex (4,5,9),true,(363841/1000000)⟩⟩, .regular ⟨.polynomial 38,[222, 190, 32, 47, 7],⟨areaIndex (0,2,3),false,(830203/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[262, 239, 33, 14, 32],⟨areaIndex (0,2,7),true,(113099/1000000)⟩⟩, .regular ⟨.polynomial 3,[49, 3, 243, 9, 192],⟨areaIndex (2,4,9),true,(153649/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 238, 52, 241, 26],⟨areaIndex (2,4,7),true,(131149/1000000)⟩⟩, .regular ⟨.polynomial 28,[247, 236, 245, 238, 34],⟨areaIndex (3,5,9),true,(218831/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[266, 239, 9, 52, 36],⟨areaIndex (0,3,4),true,(30079/125000)⟩⟩, .regular ⟨.polynomial 5,[267, 234, 261, 13, 225],⟨areaIndex (2,4,8),true,(37127/250000)⟩⟩,
   .regular ⟨.polynomial 42,[262, 7, 43, 235, 226],⟨areaIndex (4,8,9),true,(99379/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 240, 5, 242, 41],⟨areaIndex (2,3,4),true,(7687/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(7687/50000)⟩, ⟨areaIndex (4,8,9),true,(99379/1000000)⟩, ⟨areaIndex (2,4,8),true,(37127/250000)⟩,
   ⟨areaIndex (0,3,4),true,(30079/125000)⟩, ⟨areaIndex (3,5,9),true,(218831/1000000)⟩, ⟨areaIndex (2,4,7),true,(131149/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(153649/1000000)⟩, ⟨areaIndex (0,2,7),true,(113099/1000000)⟩, ⟨areaIndex (0,2,3),false,(830203/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(363841/1000000)⟩, ⟨areaIndex (2,5,9),true,(298319/1000000)⟩, ⟨areaIndex (2,5,8),true,(311477/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[41, 237, 13, 11, 40],⟨areaIndex (0,5,8),true,(42013/250000)⟩⟩, .regular ⟨.polynomial 8,[17, 26, 14, 30, 42, 256, 232],⟨areaIndex (1,5,7),true,(45279/250000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 249, 28, 43, 269, 18, 201],⟨areaIndex (0,4,7),true,(187847/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 238, 244, 250, 253, 41, 46],⟨areaIndex (3,5,7),true,(179477/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[245, 15, 10, 244, 254, 241, 43],⟨areaIndex (5,8,9),true,(43109/250000)⟩⟩, .regular ⟨.polynomial 36,[5, 240, 248, 32, 21, 40, 204],⟨areaIndex (4,7,9),true,(37019/200000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 273, 29],⟨areaIndex (0,2,3),true,(304161/1000000)⟩⟩, .regular ⟨.polynomial 10,[271, 6, 244],⟨areaIndex (0,4,5),true,(88513/250000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 270, 2],⟨areaIndex (0,4,9),true,(232971/500000)⟩⟩, .regular ⟨.polynomial 11,[246, 10, 4],⟨areaIndex (4,5,9),true,(72963/200000)⟩⟩,
   .regular ⟨.polynomial 12,[26],⟨areaIndex (2,4,9),false,(60191/200000)⟩⟩, .regular ⟨.polynomial 13,[21],⟨areaIndex (4,5,9),false,(701681/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(701681/1000000)⟩, ⟨areaIndex (2,4,9),false,(60191/200000)⟩, ⟨areaIndex (4,5,9),true,(72963/200000)⟩,
   ⟨areaIndex (0,4,9),true,(232971/500000)⟩, ⟨areaIndex (0,4,5),true,(88513/250000)⟩, ⟨areaIndex (0,2,3),true,(304161/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(37019/200000)⟩, ⟨areaIndex (5,8,9),true,(43109/250000)⟩, ⟨areaIndex (3,5,7),true,(179477/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(187847/1000000)⟩, ⟨areaIndex (1,5,7),true,(45279/250000)⟩, ⟨areaIndex (0,5,8),true,(42013/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[4],⟨areaIndex (0,2,5),true,(88513/250000)⟩⟩, .regular ⟨.polynomial 17,[13],⟨areaIndex (2,4,5),false,(42313/50000)⟩⟩,
   .regular ⟨.polynomial 17,[30],⟨areaIndex (2,3,4),false,(60191/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[23, 38, 282, 22, 7, 31, 258],⟨areaIndex (4,5,7),true,(167459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[24, 39, 283, 23, 280, 18, 258],⟨areaIndex (4,7,8),true,(49609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 40, 284, 24, 16, 28, 257],⟨areaIndex (5,7,8),true,(63169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[211, 262, 46, 25, 32, 268, 49],⟨areaIndex (3,7,9),true,(6293/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[247, 256, 18, 283, 44, 274, 17],⟨areaIndex (1,7,8),true,(53451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[248, 257, 19, 284, 13, 20, 272],⟨areaIndex (2,3,8),true,(12809/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[249, 258, 20, 285, 8, 7],⟨areaIndex (2,5,8),false,(600249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[250, 259, 21, 286, 36, 263, 26],⟨areaIndex (3,8,9),true,(67203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[251, 260, 22, 287, 14, 13],⟨areaIndex (4,8,9),true,(49931/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(49931/500000)⟩, ⟨areaIndex (3,8,9),true,(67203/500000)⟩, ⟨areaIndex (2,5,8),false,(600249/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(12809/62500)⟩, ⟨areaIndex (1,7,8),true,(53451/500000)⟩, ⟨areaIndex (3,7,9),true,(6293/50000)⟩,
   ⟨areaIndex (5,7,8),true,(63169/500000)⟩, ⟨areaIndex (4,7,8),true,(49609/500000)⟩, ⟨areaIndex (4,5,7),true,(167459/500000)⟩,
   ⟨areaIndex (2,3,4),false,(60191/200000)⟩, ⟨areaIndex (2,4,5),false,(42313/50000)⟩, ⟨areaIndex (0,2,5),true,(88513/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 43, 286, 52, 301, 36, 282],⟨areaIndex (1,2,7),true,(60343/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[250, 30, 280, 0, 46, 45, 289],⟨areaIndex (0,7,8),true,(132157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[249, 22, 24, 282, 284, 276, 36],⟨areaIndex (2,7,9),true,(351/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[226, 23, 274, 50, 304, 42, 301],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 265, 39, 30, 15, 20],⟨areaIndex (0,5,8),true,(84611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 11, 273, 276, 281, 8],⟨areaIndex (2,3,7),true,(19653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 12, 274, 277, 46, 32],⟨areaIndex (2,4,7),true,(32829/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[247, 268, 271, 273, 46, 48, 305],⟨areaIndex (0,1,8),true,(71637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[248, 269, 272, 274, 25, 302, 19],⟨areaIndex (0,2,8),true,(70027/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[249, 270, 273, 275, 14, 27, 268],⟨areaIndex (7,8,9),true,(56681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[22, 29, 10, 271, 261, 260],⟨areaIndex (0,8,9),false,(763217/1000000)⟩⟩, .support 18 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [50, 259] ⟨areaIndex (0,1,4),true,(188013/1000000)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(188013/1000000)⟩, ⟨areaIndex (0,8,9),false,(763217/1000000)⟩, ⟨areaIndex (7,8,9),true,(56681/500000)⟩,
   ⟨areaIndex (0,2,8),true,(70027/200000)⟩, ⟨areaIndex (0,1,8),true,(71637/500000)⟩, ⟨areaIndex (2,4,7),true,(32829/250000)⟩,
   ⟨areaIndex (2,3,7),true,(19653/200000)⟩, ⟨areaIndex (0,5,8),true,(84611/500000)⟩, ⟨areaIndex (0,1,7),true,(120543/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(351/3125)⟩, ⟨areaIndex (0,7,8),true,(132157/1000000)⟩, ⟨areaIndex (1,2,7),true,(60343/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[280, 19],⟨areaIndex (2,4,5),true,(174767/250000)⟩⟩, .regular ⟨.polynomial 20,[9, 304, 293],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[305, 300, 19],⟨areaIndex (0,3,9),true,(15593/50000)⟩⟩, .regular ⟨.polynomial 22,[303, 10, 276],⟨areaIndex (0,4,5),true,(177611/500000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 20, 284],⟨areaIndex (1,2,8),true,(80147/250000)⟩⟩, .regular ⟨.polynomial 25,[288, 285, 23],⟨areaIndex (2,5,8),true,(156169/500000)⟩⟩,
   .regular ⟨.polynomial 26,[289, 15, 277],⟨areaIndex (2,5,9),true,(3729/12500)⟩⟩, .regular ⟨.polynomial 38,[274, 242, 30, 43, 6],⟨areaIndex (0,2,3),false,(414533/500000)⟩⟩,
   .regular ⟨.polynomial 27,[314, 291, 31, 13, 30],⟨areaIndex (0,2,7),true,(56943/500000)⟩⟩, .regular ⟨.polynomial 3,[45, 2, 295, 8, 244],⟨areaIndex (2,4,9),true,(76891/500000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 290, 48, 293, 24],⟨areaIndex (2,4,7),true,(131319/1000000)⟩⟩, .regular ⟨.polynomial 28,[299, 288, 297, 290, 32],⟨areaIndex (3,5,9),true,(218873/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(218873/1000000)⟩, ⟨areaIndex (2,4,7),true,(131319/1000000)⟩, ⟨areaIndex (2,4,9),true,(76891/500000)⟩,
   ⟨areaIndex (0,2,7),true,(56943/500000)⟩, ⟨areaIndex (0,2,3),false,(414533/500000)⟩, ⟨areaIndex (2,5,9),true,(3729/12500)⟩,
   ⟨areaIndex (2,5,8),true,(156169/500000)⟩, ⟨areaIndex (1,2,8),true,(80147/250000)⟩, ⟨areaIndex (0,4,5),true,(177611/500000)⟩,
   ⟨areaIndex (0,3,9),true,(15593/50000)⟩, ⟨areaIndex (0,1,3),true,(306543/1000000)⟩, ⟨areaIndex (2,4,5),true,(174767/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 5,[318, 285, 312, 11, 276],⟨areaIndex (2,4,8),true,(148511/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 290, 3, 292, 37],⟨areaIndex (2,3,4),true,(153799/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[37, 287, 10, 8, 36],⟨areaIndex (0,5,8),true,(85007/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 23, 11, 26, 38, 306, 282],⟨areaIndex (1,5,7),true,(45507/250000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 287, 293, 299, 302, 36, 41],⟨areaIndex (3,5,7),true,(2247/12500)⟩⟩, .regular ⟨.polynomial 36,[3, 288, 296, 26, 16, 34, 252],⟨areaIndex (4,7,9),true,(185333/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 321, 24],⟨areaIndex (0,2,3),true,(305151/1000000)⟩⟩, .regular ⟨.polynomial 10,[319, 4, 292],⟨areaIndex (0,4,5),true,(178007/500000)⟩⟩,
   .regular ⟨.polynomial 13,[13],⟨areaIndex (4,5,9),false,(8771/12500)⟩⟩, .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(178007/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8],⟨areaIndex (2,4,5),false,(846201/1000000)⟩⟩, .regular ⟨.polynomial 17,[22],⟨areaIndex (2,3,4),false,(75233/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(75233/250000)⟩, ⟨areaIndex (2,4,5),false,(846201/1000000)⟩, ⟨areaIndex (0,2,5),true,(178007/500000)⟩,
   ⟨areaIndex (4,5,9),false,(8771/12500)⟩, ⟨areaIndex (0,4,5),true,(178007/500000)⟩, ⟨areaIndex (0,2,3),true,(305151/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(185333/1000000)⟩, ⟨areaIndex (3,5,7),true,(2247/12500)⟩, ⟨areaIndex (1,5,7),true,(45507/250000)⟩,
   ⟨areaIndex (0,5,8),true,(85007/500000)⟩, ⟨areaIndex (2,3,4),true,(153799/1000000)⟩, ⟨areaIndex (2,4,8),true,(148511/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[16, 30, 327, 15, 324, 11, 302],⟨areaIndex (4,7,8),true,(49613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[17, 31, 328, 16, 10, 19, 301],⟨areaIndex (5,7,8),true,(31683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[255, 306, 36, 17, 23, 312, 39],⟨areaIndex (3,7,9),true,(25189/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[291, 300, 12, 327, 35, 318, 11],⟨areaIndex (1,7,8),true,(26753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[292, 301, 13, 328, 9, 14, 316],⟨areaIndex (2,3,8),true,(51277/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[293, 302, 14, 329, 7, 6],⟨areaIndex (2,5,8),false,(599969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[294, 303, 15, 330, 27, 307, 18],⟨areaIndex (3,8,9),true,(134439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[32, 33, 329, 41, 344, 26, 325],⟨areaIndex (1,2,7),true,(30183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[293, 21, 323, 0, 36, 35, 332],⟨areaIndex (0,7,8),true,(132443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[292, 16, 17, 325, 327, 319, 26],⟨areaIndex (2,7,9),true,(112321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[269, 17, 317, 40, 347, 32, 344],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 308, 29, 22, 13, 15],⟨areaIndex (0,5,8),true,(170533/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(170533/1000000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩, ⟨areaIndex (2,7,9),true,(112321/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(132443/1000000)⟩, ⟨areaIndex (1,2,7),true,(30183/250000)⟩, ⟨areaIndex (3,8,9),true,(134439/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(599969/1000000)⟩, ⟨areaIndex (2,3,8),true,(51277/250000)⟩, ⟨areaIndex (1,7,8),true,(26753/250000)⟩,
   ⟨areaIndex (3,7,9),true,(25189/200000)⟩, ⟨areaIndex (5,7,8),true,(31683/250000)⟩, ⟨areaIndex (4,7,8),true,(49613/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 10, 316, 319, 324, 7],⟨areaIndex (2,3,7),true,(98337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 11, 317, 320, 36, 24],⟨areaIndex (2,4,7),true,(131381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[290, 311, 314, 316, 36, 38, 348],⟨areaIndex (0,1,8),true,(1791/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[291, 312, 315, 317, 20, 345, 17],⟨areaIndex (0,2,8),true,(175561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[292, 313, 316, 318, 13, 22, 311],⟨areaIndex (7,8,9),true,(56707/500000)⟩⟩, .support 18 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [39, 301] ⟨areaIndex (0,1,4),true,(94009/500000)⟩,
   .regular ⟨.polynomial 19,[322, 17],⟨areaIndex (2,4,5),true,(174769/250000)⟩⟩, .regular ⟨.polynomial 20,[8, 346, 335],⟨areaIndex (0,1,3),true,(19159/62500)⟩⟩,
   .regular ⟨.polynomial 21,[347, 342, 17],⟨areaIndex (0,3,9),true,(62389/200000)⟩⟩, .regular ⟨.polynomial 22,[345, 9, 318],⟨areaIndex (0,4,5),true,(356533/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 18, 326],⟨areaIndex (1,2,8),true,(40093/125000)⟩⟩, .regular ⟨.polynomial 25,[330, 327, 21],⟨areaIndex (2,5,8),true,(78183/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(78183/250000)⟩, ⟨areaIndex (1,2,8),true,(40093/125000)⟩, ⟨areaIndex (0,4,5),true,(356533/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(62389/200000)⟩, ⟨areaIndex (0,1,3),true,(19159/62500)⟩, ⟨areaIndex (2,4,5),true,(174769/250000)⟩,
   ⟨areaIndex (0,1,4),true,(94009/500000)⟩, ⟨areaIndex (7,8,9),true,(56707/500000)⟩, ⟨areaIndex (0,2,8),true,(175561/500000)⟩,
   ⟨areaIndex (0,1,8),true,(1791/12500)⟩, ⟨areaIndex (2,4,7),true,(131381/1000000)⟩, ⟨areaIndex (2,3,7),true,(98337/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[331, 14, 319],⟨areaIndex (2,5,9),true,(298321/1000000)⟩⟩, .regular ⟨.polynomial 38,[316, 284, 27, 35, 6],⟨areaIndex (0,2,3),false,(165719/200000)⟩⟩,
   .regular ⟨.polynomial 27,[356, 333, 28, 12, 27],⟨areaIndex (0,2,7),true,(57113/500000)⟩⟩, .regular ⟨.polynomial 3,[37, 2, 337, 8, 286],⟨areaIndex (2,4,9),true,(153807/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 332, 39, 335, 22],⟨areaIndex (2,4,7),true,(65691/500000)⟩⟩, .regular ⟨.polynomial 28,[341, 330, 339, 332, 29],⟨areaIndex (3,5,9),true,(21889/100000)⟩⟩,
   .regular ⟨.polynomial 5,[360, 327, 354, 11, 318],⟨areaIndex (2,4,8),true,(4641/31250)⟩⟩, .regular ⟨.polynomial 30,[12, 332, 3, 334, 34],⟨areaIndex (2,3,4),true,(153811/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 329, 10, 8, 33],⟨areaIndex (0,5,8),true,(170891/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 22, 11, 25, 35, 348, 324],⟨areaIndex (1,5,7),true,(45609/250000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 329, 337, 24, 15, 31, 293],⟨areaIndex (4,7,9),true,(185419/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 362, 22],⟨areaIndex (0,2,3),true,(305563/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(305563/1000000)⟩, ⟨areaIndex (4,7,9),true,(185419/1000000)⟩, ⟨areaIndex (1,5,7),true,(45609/250000)⟩,
   ⟨areaIndex (0,5,8),true,(170891/1000000)⟩, ⟨areaIndex (2,3,4),true,(153811/1000000)⟩, ⟨areaIndex (2,4,8),true,(4641/31250)⟩,
   ⟨areaIndex (3,5,9),true,(21889/100000)⟩, ⟨areaIndex (2,4,7),true,(65691/500000)⟩, ⟨areaIndex (2,4,9),true,(153807/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(57113/500000)⟩, ⟨areaIndex (0,2,3),false,(165719/200000)⟩, ⟨areaIndex (2,5,9),true,(298321/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 10,[360, 3, 333],⟨areaIndex (0,4,5),true,(356891/1000000)⟩⟩, .regular ⟨.polynomial 13,[12],⟨areaIndex (4,5,9),false,(701679/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(356891/1000000)⟩⟩, .regular ⟨.polynomial 17,[7],⟨areaIndex (2,4,5),false,(846189/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21],⟨areaIndex (2,3,4),false,(75231/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[15, 28, 368, 14, 365, 10, 343],⟨areaIndex (4,7,8),true,(9923/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 29, 369, 15, 9, 18, 342],⟨areaIndex (5,7,8),true,(63453/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[296, 347, 34, 16, 22, 353, 36],⟨areaIndex (3,7,9),true,(125979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[332, 341, 11, 368, 33, 359, 10],⟨areaIndex (1,7,8),true,(107061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[333, 342, 12, 369, 9, 13, 357],⟨areaIndex (2,3,8),true,(205167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[334, 343, 13, 370, 7, 6],⟨areaIndex (2,5,8),false,(299927/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[335, 344, 14, 371, 26, 348, 17],⟨areaIndex (3,8,9),true,(134451/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(134451/1000000)⟩, ⟨areaIndex (2,5,8),false,(299927/500000)⟩, ⟨areaIndex (2,3,8),true,(205167/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(107061/1000000)⟩, ⟨areaIndex (3,7,9),true,(125979/1000000)⟩, ⟨areaIndex (5,7,8),true,(63453/500000)⟩,
   ⟨areaIndex (4,7,8),true,(9923/100000)⟩, ⟨areaIndex (2,3,4),false,(75231/250000)⟩, ⟨areaIndex (2,4,5),false,(846189/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(356891/1000000)⟩, ⟨areaIndex (4,5,9),false,(701679/1000000)⟩, ⟨areaIndex (0,4,5),true,(356891/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[73, 31, 370, 39, 385, 25, 366],⟨areaIndex (1,2,7),true,(120751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[334, 20, 364, 0, 34, 33, 373],⟨areaIndex (0,7,8),true,(132567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 347, 26, 19, 11, 13],⟨areaIndex (0,5,8),true,(85561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 8, 355, 358, 363, 5],⟨areaIndex (2,3,7),true,(19673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 9, 356, 359, 33, 21],⟨areaIndex (2,4,7),true,(8213/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[329, 350, 353, 355, 33, 35, 387],⟨areaIndex (0,1,8),true,(143281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[330, 351, 354, 356, 18, 384, 15],⟨areaIndex (0,2,8),true,(351543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[331, 352, 355, 357, 11, 20, 350],⟨areaIndex (7,8,9),true,(56717/500000)⟩⟩,
   .regular ⟨.polynomial 19,[360, 14],⟨areaIndex (2,4,5),true,(17477/25000)⟩⟩, .regular ⟨.polynomial 21,[384, 379, 13],⟨areaIndex (0,3,9),true,(311979/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[382, 7, 355],⟨areaIndex (0,4,5),true,(178561/500000)⟩⟩, .regular ⟨.polynomial 23,[10, 14, 363],⟨areaIndex (1,2,8),true,(80203/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(80203/250000)⟩, ⟨areaIndex (0,4,5),true,(178561/500000)⟩, ⟨areaIndex (0,3,9),true,(311979/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(17477/25000)⟩, ⟨areaIndex (7,8,9),true,(56717/500000)⟩, ⟨areaIndex (0,2,8),true,(351543/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(143281/1000000)⟩, ⟨areaIndex (2,4,7),true,(8213/62500)⟩, ⟨areaIndex (2,3,7),true,(19673/200000)⟩,
   ⟨areaIndex (0,5,8),true,(85561/500000)⟩, ⟨areaIndex (0,7,8),true,(132567/1000000)⟩, ⟨areaIndex (1,2,7),true,(120751/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 25,[367, 364, 17],⟨areaIndex (2,5,8),true,(156453/500000)⟩⟩, .regular ⟨.polynomial 38,[352, 320, 22, 29, 4],⟨areaIndex (0,2,3),false,(828391/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[392, 369, 23, 9, 22],⟨areaIndex (0,2,7),true,(183/1600)⟩⟩, .regular ⟨.polynomial 3,[31, 38, 373, 6, 322],⟨areaIndex (2,4,9),true,(153813/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[376, 365, 374, 367, 23],⟨areaIndex (3,5,9),true,(13681/62500)⟩⟩, .regular ⟨.polynomial 30,[8, 366, 1, 368, 27],⟨areaIndex (2,3,4),true,(76907/500000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 363, 7, 5, 26],⟨areaIndex (0,5,8),true,(171281/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 56, 8, 18, 28, 382, 358],⟨areaIndex (1,5,7),true,(91309/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 363, 371, 58, 11, 24, 327],⟨areaIndex (4,7,9),true,(185453/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 396, 17],⟨areaIndex (0,2,3),true,(15287/50000)⟩⟩,
   .regular ⟨.polynomial 10,[394, 3, 367],⟨areaIndex (0,4,5),true,(357281/1000000)⟩⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (0,2,5),true,(357281/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(357281/1000000)⟩, ⟨areaIndex (0,4,5),true,(357281/1000000)⟩, ⟨areaIndex (0,2,3),true,(15287/50000)⟩,
   ⟨areaIndex (4,7,9),true,(185453/1000000)⟩, ⟨areaIndex (1,5,7),true,(91309/500000)⟩, ⟨areaIndex (0,5,8),true,(171281/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(76907/500000)⟩, ⟨areaIndex (3,5,9),true,(13681/62500)⟩, ⟨areaIndex (2,4,9),true,(153813/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(183/1600)⟩, ⟨areaIndex (0,2,3),false,(828391/1000000)⟩, ⟨areaIndex (2,5,8),true,(156453/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 17,[6],⟨areaIndex (2,4,5),false,(423093/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[11, 21, 400, 10, 397, 42, 375],⟨areaIndex (4,7,8),true,(3101/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 22, 401, 11, 7, 13, 374],⟨areaIndex (5,7,8),true,(126983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[328, 379, 25, 12, 17, 385, 27],⟨areaIndex (3,7,9),true,(125993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[364, 373, 9, 400, 65, 391, 8],⟨areaIndex (1,7,8),true,(107083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[365, 374, 10, 401, 7, 11, 389],⟨areaIndex (2,3,8),true,(20519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[366, 375, 11, 402, 6, 5],⟨areaIndex (2,5,8),false,(119961/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[367, 376, 12, 403, 21, 380, 14],⟨areaIndex (3,8,9),true,(16807/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[105, 24, 402, 30, 417, 20, 398],⟨areaIndex (1,2,7),true,(120759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[366, 28, 396, 0, 27, 26, 405],⟨areaIndex (0,7,8),true,(132619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 379, 21, 51, 10, 11],⟨areaIndex (0,5,8),true,(171383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 8, 387, 390, 395, 5],⟨areaIndex (2,3,7),true,(12297/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(12297/125000)⟩, ⟨areaIndex (0,5,8),true,(171383/1000000)⟩, ⟨areaIndex (0,7,8),true,(132619/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(120759/1000000)⟩, ⟨areaIndex (3,8,9),true,(16807/125000)⟩, ⟨areaIndex (2,5,8),false,(119961/200000)⟩,
   ⟨areaIndex (2,3,8),true,(20519/100000)⟩, ⟨areaIndex (1,7,8),true,(107083/1000000)⟩, ⟨areaIndex (3,7,9),true,(125993/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(126983/1000000)⟩, ⟨areaIndex (4,7,8),true,(3101/31250)⟩, ⟨areaIndex (2,4,5),false,(423093/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 9, 388, 391, 27, 53],⟨areaIndex (2,4,7),true,(131419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[361, 382, 385, 387, 9, 16, 380],⟨areaIndex (7,8,9),true,(56721/500000)⟩⟩,
   .regular ⟨.polynomial 19,[390, 12],⟨areaIndex (2,4,5),true,(349541/500000)⟩⟩, .regular ⟨.polynomial 21,[414, 409, 11],⟨areaIndex (0,3,9),true,(311993/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[412, 5, 385],⟨areaIndex (0,4,5),true,(357383/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 12, 393],⟨areaIndex (1,2,8),true,(160421/500000)⟩⟩,
   .regular ⟨.polynomial 25,[397, 394, 15],⟨areaIndex (2,5,8),true,(312983/1000000)⟩⟩, .regular ⟨.polynomial 38,[382, 350, 19, 25, 4],⟨areaIndex (0,2,3),false,(828301/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[422, 399, 20, 7, 19],⟨areaIndex (0,2,7),true,(114441/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 390, 4, 2, 20],⟨areaIndex (0,5,8),true,(171453/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 83, 5, 13, 22, 409, 385],⟨areaIndex (1,5,7),true,(91349/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 422, 11],⟨areaIndex (0,2,3),true,(305817/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(305817/1000000)⟩, ⟨areaIndex (1,5,7),true,(91349/500000)⟩, ⟨areaIndex (0,5,8),true,(171453/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(114441/1000000)⟩, ⟨areaIndex (0,2,3),false,(828301/1000000)⟩, ⟨areaIndex (2,5,8),true,(312983/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(160421/500000)⟩, ⟨areaIndex (0,4,5),true,(357383/1000000)⟩, ⟨areaIndex (0,3,9),true,(311993/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(349541/500000)⟩, ⟨areaIndex (7,8,9),true,(56721/500000)⟩, ⟨areaIndex (2,4,7),true,(131419/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 10,[420, 2, 393],⟨areaIndex (0,4,5),true,(357453/1000000)⟩⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (0,2,5),true,(357453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[6, 14, 425, 5, 4, 7, 398],⟨areaIndex (5,7,8),true,(15877/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[352, 403, 17, 6, 11, 409, 19],⟨areaIndex (3,7,9),true,(125999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[388, 397, 6, 424, 89, 415, 5],⟨areaIndex (1,7,8),true,(107093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[389, 398, 7, 425, 5, 35, 413],⟨areaIndex (2,3,8),true,(205199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[390, 399, 8, 426, 4, 29],⟨areaIndex (2,5,8),false,(74973/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[128, 17, 425, 21, 440, 13, 421],⟨areaIndex (1,2,7),true,(120763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[31, 401, 13, 73, 6, 7],⟨areaIndex (0,5,8),true,(85749/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 6, 409, 412, 417, 3],⟨areaIndex (2,3,7),true,(98381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 7, 410, 413, 19, 75],⟨areaIndex (2,4,7),true,(4107/31250)⟩⟩, .regular ⟨.polynomial 21,[434, 429, 7],⟨areaIndex (0,3,9),true,(311999/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(311999/1000000)⟩, ⟨areaIndex (2,4,7),true,(4107/31250)⟩, ⟨areaIndex (2,3,7),true,(98381/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(85749/500000)⟩, ⟨areaIndex (1,2,7),true,(120763/1000000)⟩, ⟨areaIndex (2,5,8),false,(74973/125000)⟩,
   ⟨areaIndex (2,3,8),true,(205199/1000000)⟩, ⟨areaIndex (1,7,8),true,(107093/1000000)⟩, ⟨areaIndex (3,7,9),true,(125999/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(15877/125000)⟩, ⟨areaIndex (0,2,5),true,(357453/1000000)⟩, ⟨areaIndex (0,4,5),true,(357453/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 22,[432, 3, 405],⟨areaIndex (0,4,5),true,(178749/500000)⟩⟩, .regular ⟨.polynomial 23,[5, 8, 413],⟨areaIndex (1,2,8),true,(40107/125000)⟩⟩,
   .regular ⟨.polynomial 25,[417, 414, 11],⟨areaIndex (2,5,8),true,(39127/125000)⟩⟩, .regular ⟨.polynomial 38,[402, 370, 13, 45, 24],⟨areaIndex (0,2,3),false,(828263/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[442, 419, 14, 5, 39],⟨areaIndex (0,2,7),true,(11447/100000)⟩⟩, .regular ⟨.polynomial 31,[15, 410, 4, 2, 40],⟨areaIndex (0,5,8),true,(171529/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[438, 0, 411],⟨areaIndex (0,4,5),true,(357529/1000000)⟩⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (0,2,5),true,(357529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[4, 10, 443, 3, 1, 29, 419],⟨areaIndex (4,5,7),true,(67099/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[44, 414, 6, 86, 1, 2],⟨areaIndex (0,5,8),true,(171549/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(171549/1000000)⟩, ⟨areaIndex (4,5,7),true,(67099/200000)⟩, ⟨areaIndex (0,2,5),true,(357529/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(357529/1000000)⟩, ⟨areaIndex (0,5,8),true,(171529/1000000)⟩, ⟨areaIndex (0,2,7),true,(11447/100000)⟩,
   ⟨areaIndex (0,2,3),false,(828263/1000000)⟩, ⟨areaIndex (2,5,8),true,(39127/125000)⟩, ⟨areaIndex (1,2,8),true,(40107/125000)⟩,
   ⟨areaIndex (0,4,5),true,(178749/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(357529/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(311999/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(171549/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(40107/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(349541/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(67099/200000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmpStage1
