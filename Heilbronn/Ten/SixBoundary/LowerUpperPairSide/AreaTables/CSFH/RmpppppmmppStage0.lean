module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(32739/50000)), ((21139/200000),(290301/500000)), ((478257/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((478257/1000000),(881577/1000000)), ((465083/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((54019/200000),(788577/1000000)), ((5989/31250),(20851/31250)), ((21133/200000),(290259/500000)), ((213563/500000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(121213/200000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(162319565741/200000000000)⟩, ⟨areaIndex (2,4,9),false,(521743/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(955522099/1000000000)⟩, ⟨areaIndex (2,3,4),false,(521743/1000000)⟩, ⟨areaIndex (1,5,9),false,(38334521607/40000000000)⟩,
   ⟨areaIndex (1,4,9),false,(424824300497/500000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,9),false,(126296342049/200000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(43856567547/50000000000)⟩, ⟨areaIndex (0,1,9),false,(25985242723/40000000000)⟩, ⟨areaIndex (0,1,5),false,(255504651237/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(37680434259/200000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(75175699503/500000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (162319565741/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (521743/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955522099/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (521743/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38334521607/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (424824300497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (126296342049/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43856567547/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (25985242723/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (255504651237/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (37680434259/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (75175699503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,5,9) 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 7 1 2 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 8 1 2 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 9 2 5 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 3 4 5 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 8 0 5 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 8 1 5 7 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 9 0 1 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 9 1 2 3 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 9 1 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 8 0 2 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 8 1 2 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,7,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,3,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,3,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,5,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (3,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (4,5,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,1,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (0,4,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,8,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,4,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (4,5,7) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 0 7 2 3 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 0 7 3 4 5 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 0 8 3 4 5 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 7 3 4 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 2 9 0 1 3 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 8 0 4 7 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 5 8 2 3 4 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 7 8 3 4 5 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,2,3,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,3,5,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,4,8,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,5,8,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (2,3,5,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (3,4,5,9)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (3,4,8,9)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (5,7,8,9)

def clause84 : Clause := [(relation84.index facts false).getD []]

def terms85 : SignedPoly := [((1),[(0,3,9),(0,8,9)]), ((1023/1000),[(0,3,9)]), ((1023/1000),[(3,8,9)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 8) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hbox hs,
   clause52_holds S hbox hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   clause85_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 51, 20],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 54, 20],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 42, 37],⟨areaIndex (3,5,7),false,(769523/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 40, 38],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 39, 35],⟨areaIndex (5,7,9),false,(312799/500000)⟩⟩, .regular ⟨.polynomial 5,[5, 39, 24],⟨areaIndex (2,8,9),false,(312799/500000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 58, 66, 63, 22],⟨areaIndex (0,2,5),true,(22533/200000)⟩⟩, .regular ⟨.polynomial 7,[70, 50, 67, 54, 16],⟨areaIndex (0,1,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 41, 1, 55, 20],⟨areaIndex (1,2,5),true,(118799/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 48, 56, 50, 9],⟨areaIndex (1,2,3),true,(93137/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 43, 49, 48, 13],⟨areaIndex (2,4,9),true,(153557/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 42, 44, 43, 5],⟨areaIndex (2,5,7),true,(116993/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(116993/1000000)⟩, ⟨areaIndex (2,4,9),true,(153557/1000000)⟩, ⟨areaIndex (1,2,3),true,(93137/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(118799/1000000)⟩, ⟨areaIndex (0,1,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,5),true,(22533/200000)⟩,
   ⟨areaIndex (2,8,9),false,(312799/500000)⟩, ⟨areaIndex (5,7,9),false,(312799/500000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(769523/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 40, 51, 42, 16],⟨areaIndex (3,5,9),true,(140281/1000000)⟩⟩, .regular ⟨.polynomial 13,[73, 46, 65, 4, 18],⟨areaIndex (0,2,5),true,(76687/500000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 34, 66, 2, 14],⟨areaIndex (0,5,7),true,(30553/200000)⟩⟩, .regular ⟨.polynomial 15,[0, 34, 67, 36, 10],⟨areaIndex (0,5,8),true,(62939/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 36, 59, 4, 16],⟨areaIndex (1,5,7),true,(1761/12500)⟩⟩, .regular ⟨.polynomial 17,[0, 36, 60, 38, 12],⟨areaIndex (1,5,8),true,(124111/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 39, 6, 45, 15],⟨areaIndex (2,5,8),true,(98011/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 38, 0, 6, 19],⟨areaIndex (3,5,8),true,(19293/200000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 41, 8, 44, 16],⟨areaIndex (2,5,8),true,(108431/1000000)⟩⟩, .regular ⟨.polynomial 21,[59, 40, 0, 44, 21],⟨areaIndex (4,5,8),true,(20939/200000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 41, 55, 43, 17],⟨areaIndex (2,5,8),true,(1507/12500)⟩⟩, .regular ⟨.polynomial 23,[15, 56, 75, 70, 28],⟨areaIndex (0,2,9),true,(16957/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(16957/125000)⟩, ⟨areaIndex (2,5,8),true,(1507/12500)⟩, ⟨areaIndex (4,5,8),true,(20939/200000)⟩,
   ⟨areaIndex (2,5,8),true,(108431/1000000)⟩, ⟨areaIndex (3,5,8),true,(19293/200000)⟩, ⟨areaIndex (2,5,8),true,(98011/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(124111/1000000)⟩, ⟨areaIndex (1,5,7),true,(1761/12500)⟩, ⟨areaIndex (0,5,8),true,(62939/500000)⟩,
   ⟨areaIndex (0,5,7),true,(30553/200000)⟩, ⟨areaIndex (0,2,5),true,(76687/500000)⟩, ⟨areaIndex (3,5,9),true,(140281/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[16, 44, 75, 67, 34],⟨areaIndex (1,7,9),true,(51617/500000)⟩⟩, .regular ⟨.polynomial 25,[1, 45, 76, 58, 35],⟨areaIndex (2,7,9),true,(58167/500000)⟩⟩,
   .regular ⟨.polynomial 26,[81, 46, 77, 13, 36],⟨areaIndex (3,7,9),true,(3227/31250)⟩⟩, .regular ⟨.polynomial 27,[74, 14, 70, 66, 27],⟨areaIndex (1,3,9),true,(95599/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[67, 51, 61, 56, 29],⟨areaIndex (3,5,9),true,(157287/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 80, 62, 88, 76, 14, 34],⟨areaIndex (0,2,7),true,(46849/500000)⟩⟩,
   .regular ⟨.polynomial 30,[80, 14, 68, 88, 21, 84, 37],⟨areaIndex (0,2,8),true,(62791/500000)⟩⟩, .regular ⟨.polynomial 31,[52, 7, 63, 83, 8, 82, 29],⟨areaIndex (2,5,7),true,(127309/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[57, 4, 52, 78, 55, 77, 40],⟨areaIndex (4,7,9),true,(24649/200000)⟩⟩, .regular ⟨.polynomial 33,[53, 2, 84, 10, 85, 65, 27],⟨areaIndex (0,5,7),true,(22137/125000)⟩⟩,
   .regular ⟨.polynomial 34,[54, 82, 9, 11, 77, 66, 28],⟨areaIndex (1,5,7),true,(82269/500000)⟩⟩, .regular ⟨.polynomial 35,[96, 55, 79, 87, 94, 58, 40],⟨areaIndex (0,4,7),true,(129399/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(129399/1000000)⟩, ⟨areaIndex (1,5,7),true,(82269/500000)⟩, ⟨areaIndex (0,5,7),true,(22137/125000)⟩,
   ⟨areaIndex (4,7,9),true,(24649/200000)⟩, ⟨areaIndex (2,5,7),true,(127309/1000000)⟩, ⟨areaIndex (0,2,8),true,(62791/500000)⟩,
   ⟨areaIndex (0,2,7),true,(46849/500000)⟩, ⟨areaIndex (3,5,9),true,(157287/1000000)⟩, ⟨areaIndex (1,3,9),true,(95599/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3227/31250)⟩, ⟨areaIndex (2,7,9),true,(58167/500000)⟩, ⟨areaIndex (1,7,9),true,(51617/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[26, 56, 81, 69, 85, 7, 41],⟨areaIndex (2,3,7),true,(109723/1000000)⟩⟩, .regular ⟨.polynomial 37,[83, 57, 81, 8, 82, 60, 42],⟨areaIndex (3,4,7),true,(7173/62500)⟩⟩,
   .regular ⟨.polynomial 38,[24, 56, 90, 70, 14, 59, 38],⟨areaIndex (0,7,8),true,(28161/250000)⟩⟩, .regular ⟨.polynomial 39,[30, 57, 82, 71, 86, 60, 39],⟨areaIndex (1,7,8),true,(51897/500000)⟩⟩,
   .regular ⟨.polynomial 40,[96, 91, 13],⟨areaIndex (0,3,9),true,(18079/62500)⟩⟩, .regular ⟨.polynomial 41,[95, 25, 19],⟨areaIndex (0,4,5),true,(323573/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 93, 9],⟨areaIndex (0,4,9),true,(86411/250000)⟩⟩, .regular ⟨.polynomial 43,[4, 94, 61],⟨areaIndex (0,8,9),true,(74661/250000)⟩⟩,
   .regular ⟨.polynomial 44,[89, 88, 6],⟨areaIndex (1,3,4),true,(9399/31250)⟩⟩, .regular ⟨.polynomial 45,[5, 20, 63],⟨areaIndex (1,8,9),true,(75007/250000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 78, 72],⟨areaIndex (2,3,8),true,(295723/1000000)⟩⟩, .regular ⟨.polynomial 47,[24, 47, 66],⟨areaIndex (2,8,9),false,(299019/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(299019/500000)⟩, ⟨areaIndex (2,3,8),true,(295723/1000000)⟩, ⟨areaIndex (1,8,9),true,(75007/250000)⟩,
   ⟨areaIndex (1,3,4),true,(9399/31250)⟩, ⟨areaIndex (0,8,9),true,(74661/250000)⟩, ⟨areaIndex (0,4,9),true,(86411/250000)⟩,
   ⟨areaIndex (0,4,5),true,(323573/1000000)⟩, ⟨areaIndex (0,3,9),true,(18079/62500)⟩, ⟨areaIndex (1,7,8),true,(51897/500000)⟩,
   ⟨areaIndex (0,7,8),true,(28161/250000)⟩, ⟨areaIndex (3,4,7),true,(7173/62500)⟩, ⟨areaIndex (2,3,7),true,(109723/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[80, 22, 66],⟨areaIndex (2,8,9),true,(151167/500000)⟩⟩, .regular ⟨.polynomial 49,[29, 75, 70],⟨areaIndex (3,5,7),true,(56493/200000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 72, 71],⟨areaIndex (4,5,7),true,(58139/200000)⟩⟩, .regular ⟨.polynomial 51,[89],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 51,[41],⟨areaIndex (2,4,5),false,(846443/1000000)⟩⟩, .regular ⟨.polynomial 52,[86],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 53,[12],⟨areaIndex (0,2,5),true,(323573/1000000)⟩⟩, .regular ⟨.polynomial 54,[85],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 55,[94],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[72, 20, 113, 27, 111, 93, 86],⟨areaIndex (4,7,8),true,(112721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[72, 95, 22, 28, 17, 97, 86],⟨areaIndex (3,7,9),true,(14213/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[70, 37, 43, 113, 115, 21, 9],⟨areaIndex (3,7,8),true,(2981/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(2981/25000)⟩, ⟨areaIndex (3,7,9),true,(14213/125000)⟩, ⟨areaIndex (4,7,8),true,(112721/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(323573/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(846443/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,7),true,(58139/200000)⟩, ⟨areaIndex (3,5,7),true,(56493/200000)⟩, ⟨areaIndex (2,8,9),true,(151167/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[70, 80, 111, 26, 5, 60],⟨areaIndex (2,5,7),false,(91499/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[71, 81, 112, 27, 18, 84],⟨areaIndex (4,7,9),true,(5179/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[70, 12, 27, 107, 109, 101, 95],⟨areaIndex (2,7,9),true,(149447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[69, 1, 38, 107, 121, 117, 19],⟨areaIndex (0,7,8),true,(115509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[69, 83, 18, 46, 19, 94, 92],⟨areaIndex (3,4,8),true,(113161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 45, 42, 18, 128, 127, 125],⟨areaIndex (0,1,8),true,(117723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 46, 43, 19, 10],⟨areaIndex (2,3,8),false,(27599/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[11, 47, 44, 20, 15, 95, 13],⟨areaIndex (4,8,9),false,(50593/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 8, 100, 31, 131, 130, 2],⟨areaIndex (0,1,7),true,(61001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[2, 9, 101, 32, 17, 97, 1],⟨areaIndex (4,7,9),false,(121893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[17, 19, 38, 107, 14, 100],⟨areaIndex (3,5,7),false,(328471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[71, 91, 8, 39, 71],⟨areaIndex (5,7,9),false,(267421/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(267421/500000)⟩, ⟨areaIndex (3,5,7),false,(328471/500000)⟩, ⟨areaIndex (4,7,9),false,(121893/500000)⟩,
   ⟨areaIndex (0,1,7),true,(61001/500000)⟩, ⟨areaIndex (4,8,9),false,(50593/200000)⟩, ⟨areaIndex (2,3,8),false,(27599/40000)⟩,
   ⟨areaIndex (0,1,8),true,(117723/1000000)⟩, ⟨areaIndex (3,4,8),true,(113161/1000000)⟩, ⟨areaIndex (0,7,8),true,(115509/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(149447/1000000)⟩, ⟨areaIndex (4,7,9),true,(5179/40000)⟩, ⟨areaIndex (2,5,7),false,(91499/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[72, 91, 23, 49, 17, 124],⟨areaIndex (0,5,8),true,(140169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[73, 92, 24, 50, 114, 44],⟨areaIndex (3,5,8),true,(102889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[74, 93, 25, 51, 112, 97],⟨areaIndex (4,5,8),true,(107511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[27, 93, 12, 107, 20, 2, 127],⟨areaIndex (0,5,7),true,(50963/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[28, 94, 13, 108, 53, 109],⟨areaIndex (2,5,7),true,(2761/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, false⟩,[6, 98, 17, 3, 105, 23, 7],⟨areaIndex (4,8,9),false,(59943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[6, 96, 97, 99, 2, 130],⟨areaIndex (0,5,8),true,(82491/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 97, 98, 100, 2, 112],⟨areaIndex (2,5,8),true,(144679/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 101],⟨areaIndex (0,5,9),true,(715359/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 137, 126],⟨areaIndex (0,1,3),true,(154001/500000)⟩⟩,
   .regular ⟨.polynomial 58,[138, 133, 23],⟨areaIndex (0,3,9),true,(37463/125000)⟩⟩, .regular ⟨.polynomial 59,[137, 4, 8],⟨areaIndex (0,4,5),true,(365493/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(365493/1000000)⟩, ⟨areaIndex (0,3,9),true,(37463/125000)⟩, ⟨areaIndex (0,1,3),true,(154001/500000)⟩,
   ⟨areaIndex (0,5,9),true,(715359/1000000)⟩, ⟨areaIndex (2,5,8),true,(144679/1000000)⟩, ⟨areaIndex (0,5,8),true,(82491/500000)⟩,
   ⟨areaIndex (4,8,9),false,(59943/250000)⟩, ⟨areaIndex (2,5,7),true,(2761/20000)⟩, ⟨areaIndex (0,5,7),true,(50963/200000)⟩,
   ⟨areaIndex (4,5,8),true,(107511/1000000)⟩, ⟨areaIndex (3,5,8),true,(102889/1000000)⟩, ⟨areaIndex (0,5,8),true,(140169/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 1,[94, 5, 103],⟨areaIndex (0,8,9),false,(124431/200000)⟩⟩, .regular ⟨.polynomial 60,[21, 136, 103],⟨areaIndex (0,8,9),true,(301509/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[123, 118, 28],⟨areaIndex (2,4,8),true,(298721/1000000)⟩⟩, .regular ⟨.polynomial 4,[87, 10, 24],⟨areaIndex (5,7,9),false,(524101/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[88, 8, 107],⟨areaIndex (2,8,9),false,(573919/1000000)⟩⟩, .regular ⟨.polynomial 62,[14, 31, 110],⟨areaIndex (4,5,7),true,(19577/62500)⟩⟩,
   .regular ⟨.polynomial 6,[153, 9, 150, 66, 103],⟨areaIndex (0,1,9),true,(51001/500000)⟩⟩, .regular ⟨.polynomial 10,[133, 124, 130, 129, 35],⟨areaIndex (2,4,9),true,(40443/250000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 29, 125, 124, 3],⟨areaIndex (2,5,7),true,(37533/250000)⟩⟩, .regular ⟨.polynomial 12,[134, 121, 132, 123, 36],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 63,[132, 122, 2, 124, 40],⟨areaIndex (2,3,4),true,(260087/1000000)⟩⟩, .regular ⟨.polynomial 63,[133, 123, 3, 125, 38],⟨areaIndex (4,5,9),true,(260087/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(260087/1000000)⟩, ⟨areaIndex (2,3,4),true,(260087/1000000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (2,5,7),true,(37533/250000)⟩, ⟨areaIndex (2,4,9),true,(40443/250000)⟩, ⟨areaIndex (0,1,9),true,(51001/500000)⟩,
   ⟨areaIndex (4,5,7),true,(19577/62500)⟩, ⟨areaIndex (2,8,9),false,(573919/1000000)⟩, ⟨areaIndex (5,7,9),false,(524101/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(298721/1000000)⟩, ⟨areaIndex (0,8,9),true,(301509/1000000)⟩, ⟨areaIndex (0,8,9),false,(124431/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[12, 2, 15, 126, 42],⟨areaIndex (0,3,5),true,(503101/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 116, 16, 118, 9],⟨areaIndex (0,5,8),true,(86077/500000)⟩⟩,
   .regular ⟨.polynomial 65,[136, 4, 131, 128, 44],⟨areaIndex (2,3,5),true,(753389/1000000)⟩⟩, .regular ⟨.polynomial 65,[43, 45, 132, 129, 137],⟨areaIndex (3,5,9),false,(306917/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[138, 119, 20, 4, 100],⟨areaIndex (4,5,8),true,(1967/15625)⟩⟩, .regular ⟨.polynomial 22,[8, 120, 134, 122, 13],⟨areaIndex (2,5,8),true,(37447/250000)⟩⟩,
   .regular ⟨.polynomial 66,[66, 122, 153, 12, 32],⟨areaIndex (0,5,7),true,(133791/500000)⟩⟩, .regular ⟨.polynomial 67,[135, 123, 40, 124, 42],⟨areaIndex (7,8,9),true,(27217/250000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 137, 23, 151, 109],⟨areaIndex (0,2,9),true,(143283/1000000)⟩⟩, .regular ⟨.polynomial 68,[22, 9, 24, 133, 5],⟨areaIndex (0,4,9),true,(235369/500000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 126, 157, 12, 116],⟨areaIndex (3,7,9),true,(60139/500000)⟩⟩, .regular ⟨.polynomial 28,[146, 11, 140, 135, 7],⟨areaIndex (2,4,9),true,(289101/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(289101/1000000)⟩, ⟨areaIndex (3,7,9),true,(60139/500000)⟩, ⟨areaIndex (0,4,9),true,(235369/500000)⟩,
   ⟨areaIndex (0,2,9),true,(143283/1000000)⟩, ⟨areaIndex (7,8,9),true,(27217/250000)⟩, ⟨areaIndex (0,5,7),true,(133791/500000)⟩,
   ⟨areaIndex (2,5,8),true,(37447/250000)⟩, ⟨areaIndex (4,5,8),true,(1967/15625)⟩, ⟨areaIndex (3,5,9),false,(306917/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(753389/1000000)⟩, ⟨areaIndex (0,5,8),true,(86077/500000)⟩, ⟨areaIndex (0,3,5),true,(503101/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[147, 12, 141, 136, 56],⟨areaIndex (3,5,9),true,(289967/1000000)⟩⟩, .regular ⟨.polynomial 28,[57, 9, 142, 137, 13],⟨areaIndex (2,3,9),false,(56471/500000)⟩⟩,
   .regular ⟨.polynomial 28,[58, 10, 149, 14, 138],⟨areaIndex (2,5,9),false,(749769/1000000)⟩⟩, .regular ⟨.polynomial 28,[59, 11, 150, 15, 144],⟨areaIndex (3,4,9),false,(50237/500000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 163, 145, 168, 2, 111, 12],⟨areaIndex (0,2,7),true,(251589/1000000)⟩⟩, .regular ⟨.polynomial 70,[143, 164, 17, 169, 141, 10, 13],⟨areaIndex (0,4,7),true,(188071/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[144, 28, 5, 168, 142, 16, 60],⟨areaIndex (0,3,8),true,(232083/1000000)⟩⟩, .regular ⟨.polynomial 31,[136, 10, 147, 34, 13, 166, 30],⟨areaIndex (2,5,7),true,(7537/50000)⟩⟩,
   .regular ⟨.polynomial 72,[146, 53, 7, 153, 144, 0, 62],⟨areaIndex (2,3,7),true,(1121/6250)⟩⟩, .regular ⟨.polynomial 73,[35, 150, 20, 164, 134, 7, 125],⟨areaIndex (0,2,9),true,(5121/25000)⟩⟩,
   .regular ⟨.polynomial 74,[4, 137, 169, 17, 12, 139, 48],⟨areaIndex (0,5,8),true,(299347/1000000)⟩⟩, .regular ⟨.polynomial 75,[24, 138, 147, 17, 158, 18, 67],⟨areaIndex (3,5,8),true,(162829/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(162829/1000000)⟩, ⟨areaIndex (0,5,8),true,(299347/1000000)⟩, ⟨areaIndex (0,2,9),true,(5121/25000)⟩,
   ⟨areaIndex (2,3,7),true,(1121/6250)⟩, ⟨areaIndex (2,5,7),true,(7537/50000)⟩, ⟨areaIndex (0,3,8),true,(232083/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(188071/1000000)⟩, ⟨areaIndex (0,2,7),true,(251589/1000000)⟩, ⟨areaIndex (3,4,9),false,(50237/500000)⟩,
   ⟨areaIndex (2,5,9),false,(749769/1000000)⟩, ⟨areaIndex (2,3,9),false,(56471/500000)⟩, ⟨areaIndex (3,5,9),true,(289967/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[65, 16, 39, 152, 2, 141, 9],⟨areaIndex (0,7,8),true,(161123/1000000)⟩⟩, .regular ⟨.polynomial 76,[151, 17, 12, 63, 149, 142, 67],⟨areaIndex (3,7,8),true,(84083/500000)⟩⟩,
   .regular ⟨.polynomial 77,[9, 178, 5],⟨areaIndex (0,2,3),true,(523949/1000000)⟩⟩, .regular ⟨.polynomial 78,[8, 4, 3],⟨areaIndex (0,3,5),true,(694259/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[178, 5, 23],⟨areaIndex (0,4,5),true,(103647/200000)⟩⟩, .regular ⟨.polynomial 79,[179, 19, 47],⟨areaIndex (0,8,9),true,(161983/500000)⟩⟩,
   .regular ⟨.polynomial 80,[7, 136, 145],⟨areaIndex (0,8,9),false,(48779/100000)⟩⟩, .regular ⟨.polynomial 80,[8, 1, 146],⟨areaIndex (0,5,9),true,(716313/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 179, 24],⟨areaIndex (0,8,9),true,(362991/1000000)⟩⟩, .regular ⟨.polynomial 81,[19, 162, 20],⟨areaIndex (2,3,5),true,(34841/40000)⟩⟩,
   .regular ⟨.polynomial 82,[160, 18, 21],⟨areaIndex (4,5,9),true,(282493/1000000)⟩⟩, .regular ⟨.polynomial 83,[66, 19, 53],⟨areaIndex (3,8,9),false,(45417/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(45417/200000)⟩, ⟨areaIndex (4,5,9),true,(282493/1000000)⟩, ⟨areaIndex (2,3,5),true,(34841/40000)⟩,
   ⟨areaIndex (0,8,9),true,(362991/1000000)⟩, ⟨areaIndex (0,5,9),true,(716313/1000000)⟩, ⟨areaIndex (0,8,9),false,(48779/100000)⟩,
   ⟨areaIndex (0,8,9),true,(161983/500000)⟩, ⟨areaIndex (0,4,5),true,(103647/200000)⟩, ⟨areaIndex (0,3,5),true,(694259/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(523949/1000000)⟩, ⟨areaIndex (3,7,8),true,(84083/500000)⟩, ⟨areaIndex (0,7,8),true,(161123/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[12, 10, 153],⟨areaIndex (3,5,7),true,(84799/200000)⟩⟩, .regular ⟨.polynomial 84,[154, 152, 29],⟨areaIndex (5,7,9),true,(73717/250000)⟩⟩,
   .regular ⟨.polynomial 51,[26],⟨areaIndex (2,4,5),false,(710899/1000000)⟩⟩, .regular ⟨.polynomial 52,[4],⟨areaIndex (2,5,9),false,(717507/1000000)⟩⟩,
   .support 85 ⟨areaIndex (0,3,9), areaIndex (0,8,9), areaIndex (3,8,9), (1023/1000)⟩ [4, 9] ⟨areaIndex (0,3,9),false,(434051/1000000)⟩, .regular ⟨.polynomial 53,[12],⟨areaIndex (0,2,5),true,(103647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,5, true⟩,[1, 31, 189, 194, 14, 10],⟨areaIndex (0,5,7),true,(302229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,3, false⟩,[149, 5, 190, 0, 16, 9, 29],⟨areaIndex (2,3,7),true,(204403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,5, false⟩,[150, 6, 191, 1, 2, 4],⟨areaIndex (2,5,7),false,(227687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,3, true⟩,[151, 160, 12, 22, 156, 85, 180],⟨areaIndex (2,3,8),false,(56373/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[152, 161, 13, 23, 17, 11],⟨areaIndex (4,5,8),true,(150839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[87, 10, 27, 3, 181, 173],⟨areaIndex (4,5,7),true,(8497/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(8497/25000)⟩, ⟨areaIndex (4,5,8),true,(150839/1000000)⟩, ⟨areaIndex (2,3,8),false,(56373/100000)⟩,
   ⟨areaIndex (2,5,7),false,(227687/1000000)⟩, ⟨areaIndex (2,3,7),true,(204403/1000000)⟩, ⟨areaIndex (0,5,7),true,(302229/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(103647/200000)⟩, ⟨areaIndex (0,3,9),false,(434051/1000000)⟩, ⟨areaIndex (2,5,9),false,(717507/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(710899/1000000)⟩, ⟨areaIndex (5,7,9),true,(73717/250000)⟩, ⟨areaIndex (3,5,7),true,(84799/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 22, 176, 4, 14, 42],⟨areaIndex (2,5,7),true,(99003/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 1, 0, 182, 89, 175],⟨areaIndex (3,5,7),false,(509817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, false⟩,[11, 3, 44, 59, 38, 179],⟨areaIndex (2,8,9),true,(176267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 166, 0, 45, 17, 38],⟨areaIndex (3,5,8),true,(21679/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, true⟩,[2, 169, 26, 0, 8, 7],⟨areaIndex (2,7,8),false,(71411/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(71411/1000000)⟩, ⟨areaIndex (3,5,8),true,(21679/125000)⟩, ⟨areaIndex (2,8,9),true,(176267/500000)⟩,
   ⟨areaIndex (3,5,7),false,(509817/1000000)⟩, ⟨areaIndex (2,5,7),true,(99003/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  exact false_of_endpoints (l := 181) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (71411/1000000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmppStage0
