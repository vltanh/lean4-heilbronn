module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmphStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(634993/1000000)), ((21139/200000),(529089/1000000)), ((123679/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((123679/250000),(881577/1000000)), ((48487/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((318147/1000000),(711733/1000000)), ((15353/50000),(655971/1000000)), ((154273/1000000),(17069/25000)), ((558089/1000000),(907/1000)), ((71/100),(1)), ((840139/2000000),(180069/250000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(1144513260777/2000000000000)⟩, ⟨areaIndex (4,5,7),false,(30543998319/50000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(238497853/250000000)⟩, ⟨areaIndex (2,3,4),false,(126321/250000)⟩, ⟨areaIndex (1,4,9),false,(1461778286081/2000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(146497175947/200000000000)⟩, ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩,
   ⟨areaIndex (0,4,9),false,(365810020573/500000000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(91706325371/125000000000)⟩, ⟨areaIndex (0,2,8),false,(775759536929/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(84824987363/200000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(29431961227/100000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(116809844427/500000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(123679/250000)⟩,
   ⟨areaIndex (0,2,3),true,(33293674629/125000000000)⟩, ⟨areaIndex (0,1,9),true,(46733222407/400000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(152324224123/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (1144513260777/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (30543998319/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (238497853/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (126321/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (1461778286081/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (146497175947/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (365810020573/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (91706325371/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (775759536929/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (84824987363/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (29431961227/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (116809844427/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (123679/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (33293674629/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (46733222407/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (152324224123/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 4 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 0 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 7 0 2 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1159861/2000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1159861/2000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-1),[(2,4,5),(2,5,9)]), ((-105741/100000),[(2,4,5)]), ((105741/100000),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 2 9 3 4 5 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[(2,4,5),(3,4,5)]), ((-20164/15625),[(2,4,5)]), ((20164/15625),[(2,3,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 5) (b := 2)
        (c := 9) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 5) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-1),[(2,4,5),(2,5,9)]), ((-2824478739223/2000000000000),[(2,4,5)]), ((2824478739223/2000000000000),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      have hl := UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at hl
      rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hl
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hl
      have hu := box_seed hbox hs (4,5,9) true false
          [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (1144513260777/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
      have hg : (243486739223/2000000000000) ≤ sarea (W 2) (W 9) (W 5) - sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [hl,hu]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (243486739223/2000000000000)) h0 h1 h2 (by norm_num) (fun _ => hg)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation30 : Relation := .fan (0,3,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,3,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 7 2 3 4 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 1 4 0 2 7 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 1 7 2 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 3 5 0 1 4 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 2 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 5 8 2 3 4 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 7 8 2 4 5 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,3,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,3,4,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,7,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,4,5,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,5,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (4,5,7,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (4,5,8,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (2,4,5,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (3,4,5) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 21],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 35, 22],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[59, 52, 58, 53, 14],⟨areaIndex (0,2,7),true,(3859/40000)⟩⟩, .regular ⟨.polynomial 2,[41, 34, 39, 38, 6],⟨areaIndex (2,4,9),true,(6393/62500)⟩⟩,
   .regular ⟨.polynomial 3,[39, 34, 38, 37, 2],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 4,[42, 30, 41, 33, 9],⟨areaIndex (3,5,9),true,(129413/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[62, 27, 55, 41, 16],⟨areaIndex (2,4,8),true,(71239/500000)⟩⟩, .regular ⟨.polynomial 6,[42, 32, 3, 35, 7],⟨areaIndex (2,3,4),true,(81327/500000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 24, 2, 30, 8],⟨areaIndex (3,5,7),true,(27109/250000)⟩⟩, .regular ⟨.polynomial 8,[64, 30, 58, 41, 8],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 61, 32, 73, 50, 62, 22],⟨areaIndex (1,5,7),true,(1627/12500)⟩⟩, .regular ⟨.polynomial 10,[63, 51, 2, 73, 62, 52, 18],⟨areaIndex (0,5,7),true,(95341/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(95341/1000000)⟩, ⟨areaIndex (1,5,7),true,(1627/12500)⟩, ⟨areaIndex (0,5,8),true,(101837/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(27109/250000)⟩, ⟨areaIndex (2,3,4),true,(81327/500000)⟩, ⟨areaIndex (2,4,8),true,(71239/500000)⟩,
   ⟨areaIndex (3,5,9),true,(129413/1000000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,9),true,(6393/62500)⟩,
   ⟨areaIndex (0,2,7),true,(3859/40000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[68, 35, 8, 63, 66, 39, 21],⟨areaIndex (2,3,7),true,(6599/62500)⟩⟩, .regular ⟨.polynomial 12,[5, 29, 41, 42, 48, 36, 16],⟨areaIndex (4,7,9),true,(110709/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[63, 4, 35],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 14,[65, 62, 1],⟨areaIndex (0,4,9),true,(296709/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 63, 32],⟨areaIndex (0,5,9),true,(281341/1000000)⟩⟩, .regular ⟨.polynomial 16,[62, 57, 12],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[58, 57, 4],⟨areaIndex (1,4,9),true,(296709/1000000)⟩⟩, .regular ⟨.polynomial 18,[54],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[40],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 20,[46],⟨areaIndex (4,5,9),false,(486931/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[50],⟨areaIndex (3,5,9),false,(300931/1000000)⟩⟩, .regular ⟨.polynomial 21,[17],⟨areaIndex (3,4,5),false,(225259/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(225259/500000)⟩, ⟨areaIndex (3,5,9),false,(300931/1000000)⟩, ⟨areaIndex (4,5,9),false,(486931/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,4,9),true,(296709/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(291223/1000000)⟩, ⟨areaIndex (0,5,9),true,(281341/1000000)⟩, ⟨areaIndex (0,4,9),true,(296709/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (4,7,9),true,(110709/1000000)⟩, ⟨areaIndex (2,3,7),true,(6599/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 22 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (105741/100000)⟩ [59, 2] ⟨areaIndex (2,5,9),true,(315499/1000000)⟩, .support 23 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [10, 26] ⟨areaIndex (0,5,7),true,(28989/250000)⟩,
   .support 24 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [48, 2] ⟨areaIndex (3,5,7),true,(156131/1000000)⟩, .regular ⟨.polynomial 25,[12],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[56],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[21],⟨areaIndex (2,4,5),false,(418673/500000)⟩⟩,
   .regular ⟨.polynomial 27,[65],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[44, 61, 79, 28, 84, 23, 57],⟨areaIndex (3,4,7),true,(1932/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[45, 62, 80, 29, 16, 28, 50],⟨areaIndex (4,7,9),true,(59267/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[45, 1, 83, 84, 91, 75, 14],⟨areaIndex (1,7,9),true,(122839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[45, 7, 8, 85, 88, 70, 9],⟨areaIndex (2,7,9),true,(28291/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[45, 56, 25, 84, 50, 49],⟨areaIndex (0,2,8),false,(763247/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(763247/1000000)⟩, ⟨areaIndex (2,7,9),true,(28291/200000)⟩, ⟨areaIndex (1,7,9),true,(122839/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(59267/500000)⟩, ⟨areaIndex (3,4,7),true,(1932/15625)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(418673/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(156131/1000000)⟩, ⟨areaIndex (0,5,7),true,(28989/250000)⟩, ⟨areaIndex (2,5,9),true,(315499/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[46, 57, 26, 85, 96, 76, 25],⟨areaIndex (1,7,8),true,(97453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[46, 4, 84, 87, 101, 19, 81],⟨areaIndex (1,2,7),true,(118197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,9, true⟩,[46, 68, 1, 0, 19, 34, 56],⟨areaIndex (4,7,9),true,(121207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[44, 0, 5, 79, 100, 24, 22],⟨areaIndex (0,5,7),true,(14971/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[45, 1, 6, 80, 99, 89, 86],⟨areaIndex (0,7,8),true,(116667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 14, 74, 28, 105, 104, 102],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[12, 63, 74, 35, 12],⟨areaIndex (2,5,8),false,(150467/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 64, 75, 36, 79, 68, 37],⟨areaIndex (3,8,9),true,(19839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 61, 74, 77, 79, 37],⟨areaIndex (2,4,7),true,(129251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 62, 75, 78, 81, 39, 1],⟨areaIndex (3,7,9),true,(99583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[3, 63, 76, 79, 42, 66, 64],⟨areaIndex (4,7,9),true,(4927/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[26, 63, 12, 80, 39, 75, 72],⟨areaIndex (3,4,7),true,(34619/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(34619/250000)⟩, ⟨areaIndex (4,7,9),true,(4927/40000)⟩, ⟨areaIndex (3,7,9),true,(99583/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(129251/1000000)⟩, ⟨areaIndex (3,8,9),true,(19839/200000)⟩, ⟨areaIndex (2,5,8),false,(150467/250000)⟩,
   ⟨areaIndex (0,1,7),true,(100501/1000000)⟩, ⟨areaIndex (0,7,8),true,(116667/1000000)⟩, ⟨areaIndex (0,5,7),true,(14971/100000)⟩,
   ⟨areaIndex (4,7,9),true,(121207/1000000)⟩, ⟨areaIndex (1,2,7),true,(118197/1000000)⟩, ⟨areaIndex (1,7,8),true,(97453/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[24, 69, 72, 74, 111, 110, 109],⟨areaIndex (0,1,8),true,(29313/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[25, 70, 73, 75, 74, 27],⟨areaIndex (4,8,9),false,(2667/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[26, 71, 74, 76, 4, 3, 66],⟨areaIndex (7,8,9),true,(100587/1000000)⟩⟩, .support 28 ⟨areaIndex (2,4,5), areaIndex (3,4,5), areaIndex (2,3,5), (20164/15625)⟩ [86, 27] ⟨areaIndex (2,3,5),true,(451721/1000000)⟩,
   .support 29 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (2824478739223/2000000000000)⟩ [87, 30] ⟨areaIndex (2,5,9),true,(42137/100000)⟩, .regular ⟨.polynomial 30,[104, 103, 5],⟨areaIndex (0,3,4),true,(81119/250000)⟩⟩,
   .regular ⟨.polynomial 31,[105, 14, 27],⟨areaIndex (0,3,5),true,(398841/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 102, 4],⟨areaIndex (0,8,9),true,(155127/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 96, 11],⟨areaIndex (1,2,4),true,(10639/31250)⟩⟩, .regular ⟨.polynomial 34,[100, 97, 9],⟨areaIndex (1,3,4),true,(81119/250000)⟩⟩,
   .regular ⟨.polynomial 35,[114, 94, 112, 50, 38],⟨areaIndex (0,2,3),true,(54907/200000)⟩⟩, .regular ⟨.polynomial 36,[115, 92, 31, 14, 29],⟨areaIndex (0,2,7),true,(159/1600)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(159/1600)⟩, ⟨areaIndex (0,2,3),true,(54907/200000)⟩, ⟨areaIndex (1,3,4),true,(81119/250000)⟩,
   ⟨areaIndex (1,2,4),true,(10639/31250)⟩, ⟨areaIndex (0,8,9),true,(155127/500000)⟩, ⟨areaIndex (0,3,5),true,(398841/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(81119/250000)⟩, ⟨areaIndex (2,5,9),true,(42137/100000)⟩, ⟨areaIndex (2,3,5),true,(451721/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(100587/1000000)⟩, ⟨areaIndex (4,8,9),false,(2667/10000)⟩, ⟨areaIndex (0,1,8),true,(29313/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[3, 96, 104, 52, 40],⟨areaIndex (1,2,3),true,(152903/1000000)⟩⟩, .regular ⟨.polynomial 2,[53, 8, 97, 96, 32],⟨areaIndex (2,4,9),true,(2884/15625)⟩⟩,
   .regular ⟨.polynomial 38,[3, 87, 8, 98, 31],⟨areaIndex (0,3,9),true,(45513/250000)⟩⟩, .regular ⟨.polynomial 39,[2, 88, 5, 99, 32],⟨areaIndex (1,3,9),true,(29017/200000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 89, 100, 92, 33],⟨areaIndex (3,5,9),true,(222081/1000000)⟩⟩, .regular ⟨.polynomial 4,[34, 42, 101, 93, 90],⟨areaIndex (2,3,5),false,(711161/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[94, 20, 91, 39, 43],⟨areaIndex (3,4,7),true,(4393/31250)⟩⟩, .regular ⟨.polynomial 6,[102, 92, 5, 95, 45],⟨areaIndex (2,3,4),true,(119153/500000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 46, 103, 93, 96],⟨areaIndex (2,4,9),false,(302721/1000000)⟩⟩, .regular ⟨.polynomial 41,[104, 4, 16, 97, 3],⟨areaIndex (4,5,9),true,(23877/62500)⟩⟩,
   .regular ⟨.polynomial 42,[102, 5, 17, 94, 4],⟨areaIndex (5,8,9),true,(142229/1000000)⟩⟩, .regular ⟨.polynomial 43,[106, 0, 18, 92, 49],⟨areaIndex (2,5,8),true,(28319/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(28319/100000)⟩, ⟨areaIndex (5,8,9),true,(142229/1000000)⟩, ⟨areaIndex (4,5,9),true,(23877/62500)⟩,
   ⟨areaIndex (2,4,9),false,(302721/1000000)⟩, ⟨areaIndex (2,3,4),true,(119153/500000)⟩, ⟨areaIndex (3,4,7),true,(4393/31250)⟩,
   ⟨areaIndex (2,3,5),false,(711161/1000000)⟩, ⟨areaIndex (3,5,9),true,(222081/1000000)⟩, ⟨areaIndex (1,3,9),true,(29017/200000)⟩,
   ⟨areaIndex (0,3,9),true,(45513/250000)⟩, ⟨areaIndex (2,4,9),true,(2884/15625)⟩, ⟨areaIndex (1,2,3),true,(152903/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 7,[100, 88, 7, 94, 50],⟨areaIndex (3,5,7),true,(180533/1000000)⟩⟩, .regular ⟨.polynomial 44,[95, 2, 94, 89, 51],⟨areaIndex (5,7,8),true,(12407/125000)⟩⟩,
   .regular ⟨.polynomial 45,[123, 3, 18, 95, 24],⟨areaIndex (0,5,8),true,(157783/1000000)⟩⟩, .regular ⟨.polynomial 46,[111, 5, 22, 100, 52],⟨areaIndex (2,4,9),true,(62071/250000)⟩⟩,
   .regular ⟨.polynomial 46,[112, 6, 23, 101, 7],⟨areaIndex (3,5,9),true,(49363/200000)⟩⟩, .regular ⟨.polynomial 46,[8, 54, 113, 7, 102],⟨areaIndex (2,5,9),false,(298759/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 55, 114, 8, 25],⟨areaIndex (3,4,9),false,(65939/500000)⟩⟩, .regular ⟨.polynomial 47,[104, 19, 3, 130, 115, 129, 48],⟨areaIndex (0,7,9),true,(5357/40000)⟩⟩,
   .regular ⟨.polynomial 48,[45, 142, 0, 23, 134, 120, 85],⟨areaIndex (0,2,7),true,(121589/1000000)⟩⟩, .regular ⟨.polynomial 49,[106, 43, 5, 124, 117, 121, 50],⟨areaIndex (1,7,9),true,(69823/500000)⟩⟩,
   .regular ⟨.polynomial 50,[144, 9, 122, 27, 40, 110, 88],⟨areaIndex (0,4,7),true,(93551/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 76, 30, 109, 119, 104, 17],⟨areaIndex (4,8,9),true,(116713/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(116713/1000000)⟩, ⟨areaIndex (0,4,7),true,(93551/1000000)⟩, ⟨areaIndex (1,7,9),true,(69823/500000)⟩,
   ⟨areaIndex (0,2,7),true,(121589/1000000)⟩, ⟨areaIndex (0,7,9),true,(5357/40000)⟩, ⟨areaIndex (3,4,9),false,(65939/500000)⟩,
   ⟨areaIndex (2,5,9),false,(298759/500000)⟩, ⟨areaIndex (3,5,9),true,(49363/200000)⟩, ⟨areaIndex (2,4,9),true,(62071/250000)⟩,
   ⟨areaIndex (0,5,8),true,(157783/1000000)⟩, ⟨areaIndex (5,7,8),true,(12407/125000)⟩, ⟨areaIndex (3,5,7),true,(180533/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[109, 12, 8, 108, 120, 105, 53],⟨areaIndex (5,8,9),true,(189791/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 115, 32, 104, 9, 11, 55],⟨areaIndex (7,8,9),true,(5933/50000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 102, 114, 51, 121, 40, 20],⟨areaIndex (4,7,9),true,(91919/500000)⟩⟩, .regular ⟨.polynomial 54,[138, 4, 20],⟨areaIndex (0,3,4),true,(327127/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[25, 97, 9],⟨areaIndex (0,3,4),false,(681447/1000000)⟩⟩, .regular ⟨.polynomial 56,[48, 9, 3],⟨areaIndex (0,8,9),true,(92313/250000)⟩⟩,
   .regular ⟨.polynomial 17,[130, 8, 3],⟨areaIndex (1,4,9),true,(104121/250000)⟩⟩, .regular ⟨.polynomial 57,[126, 15, 69],⟨areaIndex (2,5,9),true,(455353/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[125, 122, 18],⟨areaIndex (2,5,8),true,(35657/125000)⟩⟩, .regular ⟨.polynomial 59,[114, 112, 19],⟨areaIndex (4,5,7),true,(35657/125000)⟩⟩,
   .regular ⟨.polynomial 60,[115, 10, 9],⟨areaIndex (4,5,9),true,(24969/62500)⟩⟩, .regular ⟨.polynomial 18,[19],⟨areaIndex (2,4,5),false,(187929/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(187929/250000)⟩, ⟨areaIndex (4,5,9),true,(24969/62500)⟩, ⟨areaIndex (4,5,7),true,(35657/125000)⟩,
   ⟨areaIndex (2,5,8),true,(35657/125000)⟩, ⟨areaIndex (2,5,9),true,(455353/1000000)⟩, ⟨areaIndex (1,4,9),true,(104121/250000)⟩,
   ⟨areaIndex (0,8,9),true,(92313/250000)⟩, ⟨areaIndex (0,3,4),false,(681447/1000000)⟩, ⟨areaIndex (0,3,4),true,(327127/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(91919/500000)⟩, ⟨areaIndex (7,8,9),true,(5933/50000)⟩, ⟨areaIndex (5,8,9),true,(189791/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,5),false,(83279/250000)⟩⟩, .support 24 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [3, 0] ⟨areaIndex (3,5,7),true,(192369/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[62, 128, 57, 17, 10, 30, 124],⟨areaIndex (3,4,7),true,(71869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[10, 0, 16, 150, 157, 35, 8],⟨areaIndex (1,7,9),true,(80803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[111, 2, 60, 151, 154, 136, 8],⟨areaIndex (2,7,9),true,(162023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[111, 122, 26, 150, 155, 25, 9],⟨areaIndex (2,8,9),true,(131589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[107, 15, 2, 142, 53, 151, 12],⟨areaIndex (0,7,8),true,(537/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[7, 124, 10, 96, 7],⟨areaIndex (2,5,8),false,(258119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 125, 11, 97, 140, 129, 27],⟨areaIndex (3,8,9),true,(122153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 31, 135, 138, 140, 98],⟨areaIndex (2,4,7),true,(150691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 32, 136, 139, 142, 29, 1],⟨areaIndex (3,7,9),true,(125961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[3, 33, 137, 140, 31, 12, 23],⟨areaIndex (4,7,9),true,(96477/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(96477/500000)⟩, ⟨areaIndex (3,7,9),true,(125961/1000000)⟩, ⟨areaIndex (2,4,7),true,(150691/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(122153/1000000)⟩, ⟨areaIndex (2,5,8),false,(258119/500000)⟩, ⟨areaIndex (0,7,8),true,(537/4000)⟩,
   ⟨areaIndex (2,8,9),true,(131589/500000)⟩, ⟨areaIndex (2,7,9),true,(162023/1000000)⟩, ⟨areaIndex (1,7,9),true,(80803/500000)⟩,
   ⟨areaIndex (3,4,7),true,(71869/500000)⟩, ⟨areaIndex (3,5,7),true,(192369/1000000)⟩, ⟨areaIndex (3,4,5),false,(83279/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[30, 124, 7, 141, 12, 86],⟨areaIndex (4,5,7),false,(506669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[12, 130, 133, 135, 41, 13],⟨areaIndex (2,4,8),false,(53091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[13, 131, 134, 136, 135, 88],⟨areaIndex (4,8,9),false,(189083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,7, false⟩,[14, 132, 135, 137, 13, 17],⟨areaIndex (5,7,8),true,(4167/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[15, 133, 136, 138, 5, 4, 128],⟨areaIndex (7,8,9),true,(130107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[4, 1, 132, 134, 148, 7],⟨areaIndex (2,4,8),true,(38761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[92, 29, 30, 135, 149, 22],⟨areaIndex (2,5,8),true,(357469/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 35, 2],⟨areaIndex (0,8,9),true,(199141/500000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 2, 137],⟨areaIndex (2,5,8),false,(62959/125000)⟩⟩, .regular ⟨.polynomial 2,[49, 25, 153, 152, 48],⟨areaIndex (2,3,5),true,(285833/500000)⟩⟩,
   .regular ⟨.polynomial 3,[153, 148, 4, 151, 1],⟨areaIndex (2,4,7),true,(15677/100000)⟩⟩, .regular ⟨.polynomial 4,[1, 144, 155, 147, 88],⟨areaIndex (3,5,9),true,(51707/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(51707/200000)⟩, ⟨areaIndex (2,4,7),true,(15677/100000)⟩, ⟨areaIndex (2,3,5),true,(285833/500000)⟩,
   ⟨areaIndex (2,5,8),false,(62959/125000)⟩, ⟨areaIndex (0,8,9),true,(199141/500000)⟩, ⟨areaIndex (2,5,8),true,(357469/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(38761/250000)⟩, ⟨areaIndex (7,8,9),true,(130107/1000000)⟩, ⟨areaIndex (5,7,8),true,(4167/31250)⟩,
   ⟨areaIndex (4,8,9),false,(189083/1000000)⟩, ⟨areaIndex (2,4,8),false,(53091/200000)⟩, ⟨areaIndex (4,5,7),false,(506669/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[155, 145, 44, 148, 98],⟨areaIndex (2,3,4),true,(274809/1000000)⟩⟩, .regular ⟨.polynomial 6,[156, 146, 45, 149, 90],⟨areaIndex (4,5,9),true,(218649/500000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 147, 46, 148, 91],⟨areaIndex (4,8,9),true,(6129/50000)⟩⟩, .regular ⟨.polynomial 62,[158, 142, 4, 144, 14],⟨areaIndex (2,4,8),true,(488/3125)⟩⟩,
   .regular ⟨.polynomial 63,[148, 2, 4, 145, 27],⟨areaIndex (5,8,9),true,(24283/125000)⟩⟩, .regular ⟨.polynomial 45,[174, 0, 9, 146, 14],⟨areaIndex (0,5,8),true,(145721/500000)⟩⟩,
   .regular ⟨.polynomial 64,[156, 3, 24, 145, 16],⟨areaIndex (7,8,9),true,(135147/1000000)⟩⟩, .regular ⟨.polynomial 65,[148, 0, 146, 2, 16],⟨areaIndex (5,7,8),true,(162019/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[164, 6, 36, 153, 105],⟨areaIndex (2,4,9),true,(55173/200000)⟩⟩, .regular ⟨.polynomial 46,[165, 7, 37, 154, 60],⟨areaIndex (3,5,9),true,(137117/500000)⟩⟩,
   .regular ⟨.polynomial 46,[61, 107, 166, 8, 155],⟨areaIndex (2,5,9),false,(135563/250000)⟩⟩, .regular ⟨.polynomial 51,[1, 7, 39, 157, 167, 152, 65],⟨areaIndex (4,8,9),true,(65963/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(65963/500000)⟩, ⟨areaIndex (2,5,9),false,(135563/250000)⟩, ⟨areaIndex (3,5,9),true,(137117/500000)⟩,
   ⟨areaIndex (2,4,9),true,(55173/200000)⟩, ⟨areaIndex (5,7,8),true,(162019/1000000)⟩, ⟨areaIndex (7,8,9),true,(135147/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(145721/500000)⟩, ⟨areaIndex (5,8,9),true,(24283/125000)⟩, ⟨areaIndex (2,4,8),true,(488/3125)⟩,
   ⟨areaIndex (4,8,9),true,(6129/50000)⟩, ⟨areaIndex (4,5,9),true,(218649/500000)⟩, ⟨areaIndex (2,3,4),true,(274809/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 52,[157, 17, 3, 156, 168, 153, 101],⟨areaIndex (5,8,9),true,(55187/250000)⟩⟩, .regular ⟨.polynomial 13,[182, 7, 154],⟨areaIndex (0,4,5),true,(238721/500000)⟩⟩,
   .regular ⟨.polynomial 66,[38, 15, 167],⟨areaIndex (4,5,7),false,(250973/500000)⟩⟩, .regular ⟨.polynomial 57,[170, 6, 113],⟨areaIndex (2,5,9),true,(241467/500000)⟩⟩,
   .regular ⟨.polynomial 59,[157, 155, 8],⟨areaIndex (4,5,7),true,(348019/1000000)⟩⟩, .regular ⟨.polynomial 60,[158, 5, 4],⟨areaIndex (4,5,9),true,(222837/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (2,4,5),false,(144827/200000)⟩⟩, .regular ⟨.polynomial 21,[9],⟨areaIndex (3,4,5),false,(305697/1000000)⟩⟩,
   .support 23 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [6, 5] ⟨areaIndex (0,5,7),true,(243179/1000000)⟩, .support 24 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [4, 1] ⟨areaIndex (3,5,7),true,(122011/500000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[153, 0, 1, 193, 196, 178, 6],⟨areaIndex (2,7,9),true,(173189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 164, 28, 19, 4],⟨areaIndex (2,5,8),false,(18999/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(18999/40000)⟩, ⟨areaIndex (2,7,9),true,(173189/1000000)⟩, ⟨areaIndex (3,5,7),true,(122011/500000)⟩,
   ⟨areaIndex (0,5,7),true,(243179/1000000)⟩, ⟨areaIndex (3,4,5),false,(305697/1000000)⟩, ⟨areaIndex (2,4,5),false,(144827/200000)⟩,
   ⟨areaIndex (4,5,9),true,(222837/500000)⟩, ⟨areaIndex (4,5,7),true,(348019/1000000)⟩, ⟨areaIndex (2,5,9),true,(241467/500000)⟩,
   ⟨areaIndex (4,5,7),false,(250973/500000)⟩, ⟨areaIndex (0,4,5),true,(238721/500000)⟩, ⟨areaIndex (5,8,9),true,(55187/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[5, 165, 29, 20, 23, 172],⟨areaIndex (3,4,8),true,(95459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[1, 17, 175, 178, 16, 7, 13],⟨areaIndex (4,7,9),true,(30307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[15, 162, 3, 179, 7, 124],⟨areaIndex (4,5,7),false,(452173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,7, false⟩,[7, 168, 171, 2, 5, 10],⟨areaIndex (5,7,8),true,(11257/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[1, 0, 167, 169, 10, 2],⟨areaIndex (4,8,9),true,(14153/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[127, 16, 0, 170, 177, 174],⟨areaIndex (3,4,8),true,(19771/200000)⟩⟩,
   .regular ⟨.polynomial 67,[0, 174, 171],⟨areaIndex (3,4,5),true,(56971/200000)⟩⟩, .regular ⟨.polynomial 2,[30, 15, 187, 186, 82],⟨areaIndex (2,3,5),true,(651611/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 177, 188, 1, 121],⟨areaIndex (3,5,9),true,(71153/250000)⟩⟩, .regular ⟨.polynomial 4,[122, 130, 189, 2, 178],⟨areaIndex (2,3,5),false,(352653/500000)⟩⟩,
   .regular ⟨.polynomial 6,[123, 132, 189, 179, 3],⟨areaIndex (2,4,9),false,(148249/500000)⟩⟩, .regular ⟨.polynomial 41,[190, 2, 19, 4, 1],⟨areaIndex (4,5,9),true,(237547/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(237547/500000)⟩, ⟨areaIndex (2,4,9),false,(148249/500000)⟩, ⟨areaIndex (2,3,5),false,(352653/500000)⟩,
   ⟨areaIndex (3,5,9),true,(71153/250000)⟩, ⟨areaIndex (2,3,5),true,(651611/1000000)⟩, ⟨areaIndex (3,4,5),true,(56971/200000)⟩,
   ⟨areaIndex (3,4,8),true,(19771/200000)⟩, ⟨areaIndex (4,8,9),true,(14153/100000)⟩, ⟨areaIndex (5,7,8),true,(11257/62500)⟩,
   ⟨areaIndex (4,5,7),false,(452173/1000000)⟩, ⟨areaIndex (4,7,9),true,(30307/125000)⟩, ⟨areaIndex (3,4,8),true,(95459/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[2, 134, 20, 5, 191],⟨areaIndex (3,5,9),false,(148321/500000)⟩⟩, .regular ⟨.polynomial 46,[193, 1, 21, 182, 0],⟨areaIndex (2,4,9),true,(6007/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(6007/20000)⟩, ⟨areaIndex (3,5,9),false,(148321/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 3)
    (index := areaIndex (2,4,9)) (low := (6007/20000))
    (high := (148249/500000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmphStage0
