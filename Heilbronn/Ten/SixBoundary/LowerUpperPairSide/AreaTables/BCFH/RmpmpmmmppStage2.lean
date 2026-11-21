module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmpmmmpp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmppStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(345037/500000)), ((21139/200000),(516959/1000000)), ((470313/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((445137/1000000),(881577/1000000)), ((429789/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((270949/1000000),(11497/15625)), ((212863/1000000),(667273/1000000)), ((21133/200000),(734901/1000000)), ((512629/1000000),(907/1000)), ((710747/1000000),(1)), ((119863/1000000),(472953/1000000))]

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
  [⟨areaIndex (4,5,9),false,(421717316651/500000000000)⟩, ⟨areaIndex (3,4,5),false,(9099967507/15625000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(956260891/1000000000)⟩, ⟨areaIndex (1,5,9),false,(188858753467/200000000000)⟩, ⟨areaIndex (1,4,9),false,(426809231777/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(374165522013/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(440655486151/500000000000)⟩, ⟨areaIndex (0,1,9),false,(133425079181/200000000000)⟩, ⟨areaIndex (0,1,4),false,(192143100433/250000000000)⟩,
   ⟨areaIndex (0,1,2),false,(133853998817/250000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(6525032493/15625000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(6603789981/15625000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (421717316651/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (9099967507/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956260891/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (188858753467/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (426809231777/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (374165522013/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440655486151/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (133425079181/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (192143100433/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (133853998817/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (6525032493/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (6603789981/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms33 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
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

def relation45 : Relation := .fan (1,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,4,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,5,8) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,5,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (4,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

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

def relation60 : Relation := .fan (4,5,9) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 7 3 5 8 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 7 9 2 3 4 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (0,1,3) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 5 0 3 4 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 3 8 2 4 5 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,2,3,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,2,4,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (1,5,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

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
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 59, 35],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 61, 55],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 61, 22],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[74, 64, 71, 69, 20],⟨areaIndex (0,2,5),true,(95229/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[75, 62, 73, 69, 18],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[71, 59, 70, 65, 15],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 62, 68, 67, 16],⟨areaIndex (0,3,5),true,(58961/500000)⟩⟩, .regular ⟨.polynomial 7,[78, 43, 3, 60, 21],⟨areaIndex (1,2,5),true,(103349/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 42, 74, 58, 15],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 9,[49, 40, 46, 45, 12],⟨areaIndex (2,4,9),true,(20409/200000)⟩⟩,
   .regular ⟨.polynomial 10,[76, 54, 69, 63, 27],⟨areaIndex (2,4,8),true,(14717/125000)⟩⟩, .regular ⟨.polynomial 11,[70, 54, 69, 55, 28],⟨areaIndex (4,8,9),true,(14717/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(14717/125000)⟩, ⟨areaIndex (2,4,8),true,(14717/125000)⟩, ⟨areaIndex (2,4,9),true,(20409/200000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(103349/1000000)⟩, ⟨areaIndex (0,3,5),true,(58961/500000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (0,2,5),true,(95229/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (4,7,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[72, 31, 66, 35, 10],⟨areaIndex (0,5,7),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 72, 45, 82, 64, 74, 27],⟨areaIndex (1,5,8),true,(16079/125000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 5, 44, 72, 3, 68, 11],⟨areaIndex (2,4,7),true,(60697/500000)⟩⟩, .regular ⟨.polynomial 15,[75, 44, 69, 4, 73, 45, 14],⟨areaIndex (4,7,9),true,(145833/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[85, 41, 60, 9, 75, 64, 17],⟨areaIndex (0,1,8),true,(130871/1000000)⟩⟩, .regular ⟨.polynomial 17,[78, 41, 73, 44, 75, 42, 17],⟨areaIndex (0,3,8),true,(5877/50000)⟩⟩,
   .regular ⟨.polynomial 18,[82, 37, 44, 5, 80, 41, 28],⟨areaIndex (3,5,7),true,(128713/1000000)⟩⟩, .regular ⟨.polynomial 19,[45, 76, 77, 44, 81, 41, 32],⟨areaIndex (5,8,9),true,(66239/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 75, 78, 50, 11, 41, 34],⟨areaIndex (7,8,9),true,(11741/125000)⟩⟩, .regular ⟨.polynomial 21,[4, 80, 65],⟨areaIndex (0,1,4),true,(316871/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 77, 52],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 23,[5, 82, 50],⟨areaIndex (0,3,4),true,(15177/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(15177/50000)⟩, ⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(316871/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(11741/125000)⟩, ⟨areaIndex (5,8,9),true,(66239/500000)⟩, ⟨areaIndex (3,5,7),true,(128713/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(5877/50000)⟩, ⟨areaIndex (0,1,8),true,(130871/1000000)⟩, ⟨areaIndex (4,7,9),true,(145833/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(60697/500000)⟩, ⟨areaIndex (1,5,8),true,(16079/125000)⟩, ⟨areaIndex (0,5,7),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[11, 78, 43],⟨areaIndex (0,5,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 25,[77, 70, 10],⟨areaIndex (1,2,4),true,(153697/500000)⟩⟩,
   .regular ⟨.polynomial 26,[70, 12, 48],⟨areaIndex (1,4,5),true,(39329/125000)⟩⟩, .regular ⟨.polynomial 27,[72, 68, 11],⟨areaIndex (1,4,9),true,(331833/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[50, 16, 8],⟨areaIndex (4,5,9),true,(171607/500000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (0,1,3),false,(34823/50000)⟩⟩,
   .regular ⟨.polynomial 29,[100],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 30,[80],⟨areaIndex (0,1,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (1,3,4),false,(683129/1000000)⟩⟩, .regular ⟨.polynomial 31,[69],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (2,5,9),false,(328393/500000)⟩⟩, .regular ⟨.polynomial 32,[66],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,5,9),false,(328393/500000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (1,3,4),false,(683129/1000000)⟩, ⟨areaIndex (0,1,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(34823/50000)⟩, ⟨areaIndex (4,5,9),true,(171607/500000)⟩, ⟨areaIndex (1,4,9),true,(331833/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(39329/125000)⟩, ⟨areaIndex (1,2,4),true,(153697/500000)⟩, ⟨areaIndex (0,5,9),true,(144063/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[64],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩, .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [12, 2] ⟨areaIndex (0,2,5),true,(103143/1000000)⟩,
   .regular ⟨.polynomial 35,[66],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 36,[75],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[10, 87, 103, 107, 8, 9],⟨areaIndex (0,4,7),false,(156181/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[9, 85, 100, 24, 112, 55],⟨areaIndex (0,2,8),false,(642157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[10, 86, 101, 25, 37, 52],⟨areaIndex (0,8,9),false,(159961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[11, 87, 102, 26, 59, 48],⟨areaIndex (1,8,9),false,(359729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[12, 88, 103, 27, 110, 18],⟨areaIndex (2,4,8),true,(129167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[13, 89, 104, 28, 7, 37, 47],⟨areaIndex (2,5,8),false,(313759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[14, 90, 105, 29, 104, 18],⟨areaIndex (4,8,9),true,(132319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[62, 85, 110, 41, 104, 79, 72],⟨areaIndex (5,7,8),true,(112627/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(112627/1000000)⟩, ⟨areaIndex (4,8,9),true,(132319/1000000)⟩, ⟨areaIndex (2,5,8),false,(313759/500000)⟩,
   ⟨areaIndex (2,4,8),true,(129167/1000000)⟩, ⟨areaIndex (1,8,9),false,(359729/500000)⟩, ⟨areaIndex (0,8,9),false,(159961/250000)⟩,
   ⟨areaIndex (0,2,8),false,(642157/1000000)⟩, ⟨areaIndex (0,4,7),false,(156181/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(103143/1000000)⟩, ⟨areaIndex (3,5,9),false,(601137/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[62, 3, 107, 25, 110, 85, 74],⟨areaIndex (3,8,9),true,(30063/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 79, 104, 43, 111, 86, 0],⟨areaIndex (3,7,9),true,(1243/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 80, 105, 44, 108, 40, 3],⟨areaIndex (4,7,9),true,(192621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[10, 72, 106, 110, 113, 77, 1],⟨areaIndex (3,8,9),true,(31337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[62, 1, 106, 112, 62],⟨areaIndex (0,4,7),false,(148629/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[62, 72, 107, 40, 29, 81, 79],⟨areaIndex (3,4,7),true,(1349/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[11, 33, 108, 109, 125, 105, 104],⟨areaIndex (1,2,7),true,(60017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[22, 1, 100, 102, 103, 28],⟨areaIndex (1,5,7),true,(100371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[62, 37, 0, 103, 106, 93, 87],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[61, 76, 98, 1, 103, 82, 5],⟨areaIndex (3,7,8),true,(28689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[14, 37, 99, 100, 126, 115, 33],⟨areaIndex (0,5,7),true,(59111/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[20, 40, 92, 97, 130, 129, 127],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (0,5,7),true,(59111/500000)⟩, ⟨areaIndex (3,7,8),true,(28689/250000)⟩,
   ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (1,5,7),true,(100371/1000000)⟩, ⟨areaIndex (1,2,7),true,(60017/500000)⟩,
   ⟨areaIndex (3,4,7),true,(1349/10000)⟩, ⟨areaIndex (0,4,7),false,(148629/250000)⟩, ⟨areaIndex (3,8,9),true,(31337/250000)⟩,
   ⟨areaIndex (4,7,9),true,(192621/1000000)⟩, ⟨areaIndex (3,7,9),true,(1243/10000)⟩, ⟨areaIndex (3,8,9),true,(30063/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[62, 82, 92, 15, 131, 38, 128],⟨areaIndex (0,1,8),true,(3277/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 13, 91, 94, 97, 16],⟨areaIndex (2,4,7),true,(24399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[63, 84, 87, 89, 125, 122, 3],⟨areaIndex (0,7,8),true,(15841/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[64, 85, 88, 90, 13, 12, 82],⟨areaIndex (7,8,9),true,(56953/500000)⟩⟩,
   .regular ⟨.polynomial 37,[85, 0],⟨areaIndex (0,4,9),true,(178439/250000)⟩⟩, .regular ⟨.polynomial 38,[4, 124, 109],⟨areaIndex (0,1,4),true,(6997/20000)⟩⟩,
   .regular ⟨.polynomial 39,[129, 120, 16],⟨areaIndex (0,3,9),true,(3103/10000)⟩⟩, .regular ⟨.polynomial 40,[126, 4, 88],⟨areaIndex (0,4,7),true,(39091/125000)⟩⟩,
   .regular ⟨.polynomial 1,[78, 0, 122],⟨areaIndex (4,7,9),false,(474409/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 123, 88],⟨areaIndex (0,5,9),true,(152111/500000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 115, 8],⟨areaIndex (1,2,4),true,(335029/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 113, 101],⟨areaIndex (1,2,8),true,(153017/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(153017/500000)⟩, ⟨areaIndex (1,2,4),true,(335029/1000000)⟩, ⟨areaIndex (0,5,9),true,(152111/500000)⟩,
   ⟨areaIndex (4,7,9),false,(474409/1000000)⟩, ⟨areaIndex (0,4,7),true,(39091/125000)⟩, ⟨areaIndex (0,3,9),true,(3103/10000)⟩,
   ⟨areaIndex (0,1,4),true,(6997/20000)⟩, ⟨areaIndex (0,4,9),true,(178439/250000)⟩, ⟨areaIndex (7,8,9),true,(56953/500000)⟩,
   ⟨areaIndex (0,7,8),true,(15841/125000)⟩, ⟨areaIndex (2,4,7),true,(24399/200000)⟩, ⟨areaIndex (0,1,8),true,(3277/20000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[119, 117, 18],⟨areaIndex (1,3,4),true,(3209/10000)⟩⟩, .regular ⟨.polynomial 45,[120, 115, 15],⟨areaIndex (1,3,8),true,(75189/250000)⟩⟩,
   .regular ⟨.polynomial 46,[119, 115, 23],⟨areaIndex (1,4,9),true,(378621/1000000)⟩⟩, .regular ⟨.polynomial 47,[108, 105, 27],⟨areaIndex (2,5,8),true,(298627/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[109, 19, 95],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩, .regular ⟨.polynomial 49,[99, 98, 29],⟨areaIndex (4,5,7),true,(298627/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[149, 13, 12, 69, 92],⟨areaIndex (0,1,9),true,(112731/1000000)⟩⟩, .regular ⟨.polynomial 5,[145, 133, 70, 11, 89],⟨areaIndex (0,2,7),true,(106849/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[120, 3, 117, 116, 41],⟨areaIndex (2,4,9),true,(138211/1000000)⟩⟩, .regular ⟨.polynomial 10,[147, 125, 140, 10, 49],⟨areaIndex (2,4,8),true,(132731/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[141, 31, 17, 103, 29],⟨areaIndex (4,8,9),true,(17723/125000)⟩⟩, .regular ⟨.polynomial 51,[119, 109, 2, 111, 47],⟨areaIndex (2,3,4),true,(142999/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(142999/1000000)⟩, ⟨areaIndex (4,8,9),true,(17723/125000)⟩, ⟨areaIndex (2,4,8),true,(132731/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(138211/1000000)⟩, ⟨areaIndex (0,2,7),true,(106849/1000000)⟩, ⟨areaIndex (0,1,9),true,(112731/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(298627/1000000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (2,5,8),true,(298627/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(378621/1000000)⟩, ⟨areaIndex (1,3,8),true,(75189/250000)⟩, ⟨areaIndex (1,3,4),true,(3209/10000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[16, 103, 138, 6, 15],⟨areaIndex (0,5,7),true,(23969/200000)⟩⟩, .regular ⟨.polynomial 52,[6, 4, 20, 135, 90],⟨areaIndex (0,2,9),true,(48007/500000)⟩⟩,
   .regular ⟨.polynomial 53,[136, 112, 11, 123, 52],⟨areaIndex (1,3,9),true,(28667/200000)⟩⟩, .regular ⟨.polynomial 14,[108, 1, 117, 22, 5, 141, 44],⟨areaIndex (2,4,7),true,(13699/100000)⟩⟩,
   .regular ⟨.polynomial 54,[124, 28, 149, 33, 50, 133, 102],⟨areaIndex (1,5,7),true,(115641/1000000)⟩⟩, .regular ⟨.polynomial 55,[115, 34, 8, 136, 126, 134, 49],⟨areaIndex (1,7,9),true,(427/4000)⟩⟩,
   .regular ⟨.polynomial 56,[66, 33, 116, 10, 23, 2, 100],⟨areaIndex (2,3,7),true,(19537/200000)⟩⟩, .regular ⟨.polynomial 17,[152, 39, 21, 118, 26, 116, 55],⟨areaIndex (0,3,8),true,(73737/500000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 111, 118, 125, 129, 14, 58],⟨areaIndex (3,5,7),true,(40621/250000)⟩⟩, .regular ⟨.polynomial 58,[119, 17, 12, 118, 130, 115, 53],⟨areaIndex (5,8,9),true,(161029/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 153, 121],⟨areaIndex (0,3,4),true,(166737/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 149, 114],⟨areaIndex (0,5,9),true,(61169/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(61169/200000)⟩, ⟨areaIndex (0,3,4),true,(166737/500000)⟩, ⟨areaIndex (5,8,9),true,(161029/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(40621/250000)⟩, ⟨areaIndex (0,3,8),true,(73737/500000)⟩, ⟨areaIndex (2,3,7),true,(19537/200000)⟩,
   ⟨areaIndex (1,7,9),true,(427/4000)⟩, ⟨areaIndex (1,5,7),true,(115641/1000000)⟩, ⟨areaIndex (2,4,7),true,(13699/100000)⟩,
   ⟨areaIndex (1,3,9),true,(28667/200000)⟩, ⟨areaIndex (0,2,9),true,(48007/500000)⟩, ⟨areaIndex (0,5,7),true,(23969/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[41, 141, 8],⟨areaIndex (1,2,4),true,(43753/125000)⟩⟩, .regular ⟨.polynomial 27,[142, 7, 46],⟨areaIndex (1,4,9),true,(392371/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[120, 15, 4],⟨areaIndex (4,5,9),true,(395813/1000000)⟩⟩, .regular ⟨.polynomial 30,[26],⟨areaIndex (0,1,4),false,(6791/10000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(604187/1000000)⟩⟩, .regular ⟨.polynomial 32,[24],⟨areaIndex (4,5,9),false,(703531/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 1] ⟨areaIndex (0,2,5),true,(125211/1000000)⟩, .regular ⟨.polynomial 36,[19],⟨areaIndex (2,4,5),false,(857001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 148, 163, 43, 175, 118],⟨areaIndex (0,2,8),false,(125477/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 149, 164, 44, 26, 115],⟨areaIndex (0,8,9),false,(623637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[6, 150, 165, 45, 122, 111],⟨areaIndex (1,8,9),false,(35559/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[7, 151, 166, 46, 173, 10],⟨areaIndex (2,4,8),true,(71487/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(71487/500000)⟩, ⟨areaIndex (1,8,9),false,(35559/50000)⟩, ⟨areaIndex (0,8,9),false,(623637/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(125477/200000)⟩, ⟨areaIndex (2,4,5),false,(857001/1000000)⟩, ⟨areaIndex (0,2,5),true,(125211/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(703531/1000000)⟩, ⟨areaIndex (2,5,9),false,(604187/1000000)⟩, ⟨areaIndex (0,1,4),false,(6791/10000)⟩,
   ⟨areaIndex (4,5,9),true,(395813/1000000)⟩, ⟨areaIndex (1,4,9),true,(392371/1000000)⟩, ⟨areaIndex (1,2,4),true,(43753/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 152, 167, 47, 41, 21, 134],⟨areaIndex (3,8,9),true,(129651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 153, 168, 48, 44, 11],⟨areaIndex (4,8,9),true,(151479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[125, 19, 173, 30, 167, 34, 135],⟨areaIndex (5,7,8),true,(57349/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[6, 141, 48, 31, 16, 27, 138],⟨areaIndex (3,4,7),true,(69373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 142, 49, 32, 45, 149, 3],⟨areaIndex (3,7,9),true,(131453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 143, 50, 33, 48, 32, 3],⟨areaIndex (4,7,9),true,(112893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[61, 135, 51, 173, 47, 140, 1],⟨areaIndex (3,8,9),true,(133007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[125, 1, 169, 47, 125],⟨areaIndex (0,4,7),false,(561351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 52, 170, 53, 187, 44, 166],⟨areaIndex (1,2,7),true,(3899/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[123, 24, 28, 164, 167, 154, 40],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[122, 137, 28, 29, 44, 143, 3],⟨areaIndex (3,7,8),true,(2959/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[12, 55, 29, 161, 187, 176, 23],⟨areaIndex (0,5,7),true,(120833/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(120833/1000000)⟩, ⟨areaIndex (3,7,8),true,(2959/25000)⟩, ⟨areaIndex (2,7,9),true,(11211/100000)⟩,
   ⟨areaIndex (1,2,7),true,(3899/31250)⟩, ⟨areaIndex (0,4,7),false,(561351/1000000)⟩, ⟨areaIndex (3,8,9),true,(133007/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(112893/500000)⟩, ⟨areaIndex (3,7,9),true,(131453/1000000)⟩, ⟨areaIndex (3,4,7),true,(69373/500000)⟩,
   ⟨areaIndex (5,7,8),true,(57349/500000)⟩, ⟨areaIndex (4,8,9),true,(151479/1000000)⟩, ⟨areaIndex (3,8,9),true,(129651/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[16, 42, 153, 32, 191, 54, 188],⟨areaIndex (0,1,7),true,(15109/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[17, 143, 45, 13, 192, 55, 189],⟨areaIndex (0,1,8),true,(73/400)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[123, 144, 147, 149, 185, 54, 2],⟨areaIndex (0,7,8),true,(132531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[124, 145, 148, 150, 10, 9, 142],⟨areaIndex (7,8,9),true,(15043/125000)⟩⟩,
   .regular ⟨.polynomial 37,[145, 0],⟨areaIndex (0,4,9),true,(360097/500000)⟩⟩, .regular ⟨.polynomial 38,[3, 184, 169],⟨areaIndex (0,1,4),true,(737/2000)⟩⟩,
   .regular ⟨.polynomial 39,[189, 180, 13],⟨areaIndex (0,3,9),true,(317453/1000000)⟩⟩, .regular ⟨.polynomial 40,[186, 4, 148],⟨areaIndex (0,4,7),true,(318531/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[138, 0, 182],⟨areaIndex (4,7,9),false,(234303/500000)⟩⟩, .regular ⟨.polynomial 41,[9, 183, 148],⟨areaIndex (0,5,9),true,(306833/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 175, 42],⟨areaIndex (1,2,4),true,(177379/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 173, 161],⟨areaIndex (1,2,8),true,(19423/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(19423/62500)⟩, ⟨areaIndex (1,2,4),true,(177379/500000)⟩, ⟨areaIndex (0,5,9),true,(306833/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(234303/500000)⟩, ⟨areaIndex (0,4,7),true,(318531/1000000)⟩, ⟨areaIndex (0,3,9),true,(317453/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(737/2000)⟩, ⟨areaIndex (0,4,9),true,(360097/500000)⟩, ⟨areaIndex (7,8,9),true,(15043/125000)⟩,
   ⟨areaIndex (0,7,8),true,(132531/1000000)⟩, ⟨areaIndex (0,1,8),true,(73/400)⟩, ⟨areaIndex (0,1,7),true,(15109/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 44,[179, 177, 20],⟨areaIndex (1,3,4),true,(162373/500000)⟩⟩, .regular ⟨.polynomial 45,[180, 175, 14],⟨areaIndex (1,3,8),true,(7609/25000)⟩⟩,
   .regular ⟨.polynomial 46,[179, 44, 20],⟨areaIndex (1,4,9),true,(6649/15625)⟩⟩, .regular ⟨.polynomial 47,[168, 165, 24],⟨areaIndex (2,5,8),true,(150349/500000)⟩⟩,
   .regular ⟨.polynomial 48,[169, 18, 155],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩, .regular ⟨.polynomial 49,[159, 158, 26],⟨areaIndex (4,5,7),true,(150349/500000)⟩⟩,
   .regular ⟨.polynomial 4,[209, 13, 12, 52, 152],⟨areaIndex (0,1,9),true,(116109/1000000)⟩⟩, .regular ⟨.polynomial 5,[205, 193, 53, 11, 149],⟨areaIndex (0,2,7),true,(1351/12500)⟩⟩,
   .regular ⟨.polynomial 8,[211, 59, 206, 190, 147],⟨areaIndex (0,2,9),true,(99751/1000000)⟩⟩, .regular ⟨.polynomial 9,[57, 4, 178, 177, 102],⟨areaIndex (2,4,9),true,(74321/500000)⟩⟩,
   .regular ⟨.polynomial 10,[208, 186, 201, 11, 42],⟨areaIndex (2,4,8),true,(143623/1000000)⟩⟩, .regular ⟨.polynomial 11,[202, 8, 18, 187, 43],⟨areaIndex (4,8,9),true,(156903/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(156903/1000000)⟩, ⟨areaIndex (2,4,8),true,(143623/1000000)⟩, ⟨areaIndex (2,4,9),true,(74321/500000)⟩,
   ⟨areaIndex (0,2,9),true,(99751/1000000)⟩, ⟨areaIndex (0,2,7),true,(1351/12500)⟩, ⟨areaIndex (0,1,9),true,(116109/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(150349/500000)⟩, ⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (2,5,8),true,(150349/500000)⟩,
   ⟨areaIndex (1,4,9),true,(6649/15625)⟩, ⟨areaIndex (1,3,8),true,(7609/25000)⟩, ⟨areaIndex (1,3,4),true,(162373/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 51,[180, 170, 2, 172, 42],⟨areaIndex (2,3,4),true,(150687/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 164, 199, 7, 16],⟨areaIndex (0,5,7),true,(30723/250000)⟩⟩,
   .regular ⟨.polynomial 14,[167, 5, 176, 21, 3, 200, 40],⟨areaIndex (2,4,7),true,(35923/250000)⟩⟩, .regular ⟨.polynomial 54,[183, 26, 208, 30, 44, 192, 161],⟨areaIndex (1,5,7),true,(30381/250000)⟩⟩,
   .regular ⟨.polynomial 55,[174, 31, 6, 195, 185, 193, 108],⟨areaIndex (1,7,9),true,(111359/1000000)⟩⟩, .regular ⟨.polynomial 56,[54, 31, 175, 9, 22, 2, 159],⟨areaIndex (2,3,7),true,(4229/40000)⟩⟩,
   .regular ⟨.polynomial 17,[211, 35, 20, 177, 25, 175, 48],⟨areaIndex (0,3,8),true,(30669/200000)⟩⟩, .regular ⟨.polynomial 57,[6, 170, 177, 184, 188, 13, 117],⟨areaIndex (3,5,7),true,(3309/20000)⟩⟩,
   .regular ⟨.polynomial 58,[178, 16, 10, 177, 189, 174, 112],⟨areaIndex (5,8,9),true,(41207/250000)⟩⟩, .regular ⟨.polynomial 59,[167, 58, 113],⟨areaIndex (0,2,3),false,(854103/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 213, 181],⟨areaIndex (0,3,4),true,(67869/200000)⟩⟩, .regular ⟨.polynomial 24,[9, 209, 174],⟨areaIndex (0,5,9),true,(77223/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(77223/250000)⟩, ⟨areaIndex (0,3,4),true,(67869/200000)⟩, ⟨areaIndex (0,2,3),false,(854103/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(41207/250000)⟩, ⟨areaIndex (3,5,7),true,(3309/20000)⟩, ⟨areaIndex (0,3,8),true,(30669/200000)⟩,
   ⟨areaIndex (2,3,7),true,(4229/40000)⟩, ⟨areaIndex (1,7,9),true,(111359/1000000)⟩, ⟨areaIndex (1,5,7),true,(30381/250000)⟩,
   ⟨areaIndex (2,4,7),true,(35923/250000)⟩, ⟨areaIndex (0,5,7),true,(30723/250000)⟩, ⟨areaIndex (2,3,4),true,(150687/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[39, 201, 9],⟨areaIndex (1,2,4),true,(18073/50000)⟩⟩, .regular ⟨.polynomial 27,[202, 8, 43],⟨areaIndex (1,4,9),true,(86029/200000)⟩⟩,
   .regular ⟨.polynomial 28,[180, 14, 5],⟨areaIndex (4,5,9),true,(414731/1000000)⟩⟩, .regular ⟨.polynomial 30,[26],⟨areaIndex (0,1,4),false,(337627/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(585269/1000000)⟩⟩, .regular ⟨.polynomial 32,[24],⟨areaIndex (4,5,9),false,(70189/100000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 1] ⟨areaIndex (0,2,5),true,(132171/1000000)⟩, .regular ⟨.polynomial 36,[18],⟨areaIndex (2,4,5),false,(849313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 208, 223, 42, 235, 178],⟨areaIndex (0,2,8),false,(625937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 209, 224, 43, 26, 175],⟨areaIndex (0,8,9),false,(621711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 210, 225, 44, 232, 9],⟨areaIndex (2,4,8),true,(36341/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[7, 211, 226, 45, 42, 9],⟨areaIndex (4,8,9),true,(158431/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(158431/1000000)⟩, ⟨areaIndex (2,4,8),true,(36341/250000)⟩, ⟨areaIndex (0,8,9),false,(621711/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(625937/1000000)⟩, ⟨areaIndex (2,4,5),false,(849313/1000000)⟩, ⟨areaIndex (0,2,5),true,(132171/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(70189/100000)⟩, ⟨areaIndex (2,5,9),false,(585269/1000000)⟩, ⟨areaIndex (0,1,4),false,(337627/500000)⟩,
   ⟨areaIndex (4,5,9),true,(414731/1000000)⟩, ⟨areaIndex (1,4,9),true,(86029/200000)⟩, ⟨areaIndex (1,2,4),true,(18073/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[14, 18, 231, 28, 225, 32, 193],⟨areaIndex (5,7,8),true,(23123/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[4, 199, 46, 29, 14, 24, 196],⟨areaIndex (3,4,7),true,(28363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 200, 47, 30, 43, 207, 55],⟨areaIndex (3,7,9),true,(16657/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[6, 201, 48, 31, 46, 29, 3],⟨areaIndex (4,7,9),true,(235251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[56, 193, 49, 231, 45, 198, 1],⟨areaIndex (3,8,9),true,(68427/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[57, 194, 50, 232, 17, 11, 192],⟨areaIndex (5,8,9),false,(201371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[184, 2, 228, 46, 184],⟨areaIndex (0,4,7),false,(275943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 51, 229, 52, 246, 43, 225],⟨areaIndex (1,2,7),true,(5023/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[182, 24, 28, 223, 226, 213, 39],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[181, 196, 28, 29, 43, 202, 4],⟨areaIndex (3,7,8),true,(119459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 40, 211, 31, 249, 52, 246],⟨areaIndex (0,1,7),true,(123167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 201, 43, 12, 250, 53, 247],⟨areaIndex (0,1,8),true,(9527/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(9527/50000)⟩, ⟨areaIndex (0,1,7),true,(123167/1000000)⟩, ⟨areaIndex (3,7,8),true,(119459/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14033/125000)⟩, ⟨areaIndex (1,2,7),true,(5023/40000)⟩, ⟨areaIndex (0,4,7),false,(275943/500000)⟩,
   ⟨areaIndex (5,8,9),false,(201371/500000)⟩, ⟨areaIndex (3,8,9),true,(68427/500000)⟩, ⟨areaIndex (4,7,9),true,(235251/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(16657/125000)⟩, ⟨areaIndex (3,4,7),true,(28363/200000)⟩, ⟨areaIndex (5,7,8),true,(23123/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[181, 202, 205, 207, 243, 52, 34],⟨areaIndex (0,7,8),true,(133787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[182, 203, 206, 208, 10, 9, 200],⟨areaIndex (7,8,9),true,(122143/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[203, 0],⟨areaIndex (0,4,9),true,(721993/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 242, 227],⟨areaIndex (0,1,4),true,(18827/50000)⟩⟩,
   .regular ⟨.polynomial 39,[247, 238, 13],⟨areaIndex (0,3,9),true,(39907/125000)⟩⟩, .regular ⟨.polynomial 40,[244, 4, 206],⟨areaIndex (0,4,7),true,(319787/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[196, 0, 240],⟨areaIndex (4,7,9),false,(9347/20000)⟩⟩, .regular ⟨.polynomial 42,[11, 232, 40],⟨areaIndex (1,2,4),true,(362267/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 230, 218],⟨areaIndex (1,2,8),true,(12463/40000)⟩⟩, .regular ⟨.polynomial 44,[236, 234, 19],⟨areaIndex (1,3,4),true,(65563/200000)⟩⟩,
   .regular ⟨.polynomial 45,[237, 232, 12],⟨areaIndex (1,3,8),true,(305459/1000000)⟩⟩, .regular ⟨.polynomial 47,[224, 221, 22],⟨areaIndex (2,5,8),true,(60323/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(60323/200000)⟩, ⟨areaIndex (1,3,8),true,(305459/1000000)⟩, ⟨areaIndex (1,3,4),true,(65563/200000)⟩,
   ⟨areaIndex (1,2,8),true,(12463/40000)⟩, ⟨areaIndex (1,2,4),true,(362267/1000000)⟩, ⟨areaIndex (4,7,9),false,(9347/20000)⟩,
   ⟨areaIndex (0,4,7),true,(319787/1000000)⟩, ⟨areaIndex (0,3,9),true,(39907/125000)⟩, ⟨areaIndex (0,1,4),true,(18827/50000)⟩,
   ⟨areaIndex (0,4,9),true,(721993/1000000)⟩, ⟨areaIndex (7,8,9),true,(122143/1000000)⟩, ⟨areaIndex (0,7,8),true,(133787/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[225, 15, 211],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩, .regular ⟨.polynomial 49,[215, 214, 24],⟨areaIndex (4,5,7),true,(60323/200000)⟩⟩,
   .regular ⟨.polynomial 60,[216, 26, 41],⟨areaIndex (4,5,9),true,(416259/1000000)⟩⟩, .regular ⟨.polynomial 4,[266, 12, 11, 54, 209],⟨areaIndex (0,1,9),true,(11877/100000)⟩⟩,
   .regular ⟨.polynomial 5,[262, 250, 55, 10, 206],⟨areaIndex (0,2,7),true,(4383/40000)⟩⟩, .regular ⟨.polynomial 8,[268, 55, 263, 247, 204],⟨areaIndex (0,2,9),true,(50501/500000)⟩⟩,
   .regular ⟨.polynomial 9,[53, 5, 235, 234, 159],⟨areaIndex (2,4,9),true,(151853/1000000)⟩⟩, .regular ⟨.polynomial 10,[265, 243, 258, 11, 39],⟨areaIndex (2,4,8),true,(5819/40000)⟩⟩,
   .regular ⟨.polynomial 50,[259, 28, 17, 221, 25],⟨areaIndex (4,8,9),true,(40327/250000)⟩⟩, .regular ⟨.polynomial 51,[237, 227, 2, 229, 39],⟨areaIndex (2,3,4),true,(30463/200000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 221, 256, 8, 15],⟨areaIndex (0,5,7),true,(24731/200000)⟩⟩, .regular ⟨.polynomial 61,[240, 8, 10, 229, 169],⟨areaIndex (3,5,9),true,(108579/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(108579/500000)⟩, ⟨areaIndex (0,5,7),true,(24731/200000)⟩, ⟨areaIndex (2,3,4),true,(30463/200000)⟩,
   ⟨areaIndex (4,8,9),true,(40327/250000)⟩, ⟨areaIndex (2,4,8),true,(5819/40000)⟩, ⟨areaIndex (2,4,9),true,(151853/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(50501/500000)⟩, ⟨areaIndex (0,2,7),true,(4383/40000)⟩, ⟨areaIndex (0,1,9),true,(11877/100000)⟩,
   ⟨areaIndex (4,5,9),true,(416259/1000000)⟩, ⟨areaIndex (4,5,7),true,(60323/200000)⟩, ⟨areaIndex (2,5,9),true,(37283/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[225, 6, 234, 21, 4, 258, 38],⟨areaIndex (2,4,7),true,(14487/100000)⟩⟩, .regular ⟨.polynomial 54,[241, 26, 266, 29, 42, 250, 219],⟨areaIndex (1,5,7),true,(2483/20000)⟩⟩,
   .regular ⟨.polynomial 55,[232, 30, 7, 253, 243, 251, 166],⟨areaIndex (1,7,9),true,(112581/1000000)⟩⟩, .regular ⟨.polynomial 62,[232, 30, 34, 240, 3, 237, 33],⟨areaIndex (2,3,7),true,(107671/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[269, 35, 52, 235, 25, 233, 46],⟨areaIndex (0,3,8),true,(38681/250000)⟩⟩, .regular ⟨.polynomial 57,[7, 228, 235, 242, 246, 15, 175],⟨areaIndex (3,5,7),true,(166223/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[236, 18, 11, 235, 247, 232, 170],⟨areaIndex (5,8,9),true,(166083/1000000)⟩⟩, .regular ⟨.polynomial 59,[225, 56, 171],⟨areaIndex (0,2,3),false,(106029/125000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 271, 239],⟨areaIndex (0,3,4),true,(85181/250000)⟩⟩, .regular ⟨.polynomial 24,[10, 267, 232],⟨areaIndex (0,5,9),true,(61931/200000)⟩⟩,
   .regular ⟨.polynomial 25,[38, 259, 9],⟨areaIndex (1,2,4),true,(72689/200000)⟩⟩, .regular ⟨.polynomial 28,[237, 14, 4],⟨areaIndex (4,5,9),true,(420391/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(420391/1000000)⟩, ⟨areaIndex (1,2,4),true,(72689/200000)⟩, ⟨areaIndex (0,5,9),true,(61931/200000)⟩,
   ⟨areaIndex (0,3,4),true,(85181/250000)⟩, ⟨areaIndex (0,2,3),false,(106029/125000)⟩, ⟨areaIndex (5,8,9),true,(166083/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(166223/1000000)⟩, ⟨areaIndex (0,3,8),true,(38681/250000)⟩, ⟨areaIndex (2,3,7),true,(107671/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(112581/1000000)⟩, ⟨areaIndex (1,5,7),true,(2483/20000)⟩, ⟨areaIndex (2,4,7),true,(14487/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[26],⟨areaIndex (0,1,4),false,(134437/200000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(579609/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[25],⟨areaIndex (4,5,9),false,(87717/125000)⟩⟩, .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [5, 1] ⟨areaIndex (0,2,5),true,(134211/1000000)⟩,
   .regular ⟨.polynomial 36,[18],⟨areaIndex (2,4,5),false,(169537/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 265, 280, 41, 292, 235],⟨areaIndex (0,2,8),false,(62477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 266, 281, 42, 26, 232],⟨areaIndex (0,8,9),false,(620163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 267, 282, 43, 289, 8],⟨areaIndex (2,4,8),true,(73151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 16, 287, 27, 281, 32, 249],⟨areaIndex (5,7,8),true,(3621/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 255, 44, 28, 12, 23, 252],⟨areaIndex (3,4,7),true,(8911/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 256, 45, 29, 41, 263, 53],⟨areaIndex (3,7,9),true,(13437/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 257, 46, 30, 44, 28, 26],⟨areaIndex (4,7,9),true,(238379/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(238379/1000000)⟩, ⟨areaIndex (3,7,9),true,(13437/100000)⟩, ⟨areaIndex (3,4,7),true,(8911/62500)⟩,
   ⟨areaIndex (5,7,8),true,(3621/31250)⟩, ⟨areaIndex (2,4,8),true,(73151/500000)⟩, ⟨areaIndex (0,8,9),false,(620163/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(62477/100000)⟩, ⟨areaIndex (2,4,5),false,(169537/200000)⟩, ⟨areaIndex (0,2,5),true,(134211/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(87717/125000)⟩, ⟨areaIndex (2,5,9),false,(579609/1000000)⟩, ⟨areaIndex (0,1,4),false,(134437/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[53, 249, 47, 287, 43, 254, 1],⟨areaIndex (3,8,9),true,(69049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[54, 250, 48, 288, 46, 1],⟨areaIndex (4,8,9),true,(32367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[55, 251, 49, 289, 16, 11, 249],⟨areaIndex (5,8,9),false,(397381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[241, 3, 285, 45, 241],⟨areaIndex (0,4,7),false,(274379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 50, 286, 51, 303, 43, 282],⟨areaIndex (1,2,7),true,(125777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[239, 23, 27, 280, 283, 270, 40],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[238, 253, 27, 28, 43, 259, 5],⟨areaIndex (3,7,8),true,(119853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 41, 268, 30, 306, 51, 303],⟨areaIndex (0,1,7),true,(124107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 258, 44, 12, 307, 52, 304],⟨areaIndex (0,1,8),true,(96943/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[238, 259, 262, 264, 300, 51, 34],⟨areaIndex (0,7,8),true,(134109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[239, 260, 263, 265, 11, 10, 257],⟨areaIndex (7,8,9),true,(6141/50000)⟩⟩, .regular ⟨.polynomial 37,[260, 0],⟨areaIndex (0,4,9),true,(72267/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(72267/100000)⟩, ⟨areaIndex (7,8,9),true,(6141/50000)⟩, ⟨areaIndex (0,7,8),true,(134109/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(96943/500000)⟩, ⟨areaIndex (0,1,7),true,(124107/1000000)⟩, ⟨areaIndex (3,7,8),true,(119853/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(112279/1000000)⟩, ⟨areaIndex (1,2,7),true,(125777/1000000)⟩, ⟨areaIndex (0,4,7),false,(274379/500000)⟩,
   ⟨areaIndex (5,8,9),false,(397381/1000000)⟩, ⟨areaIndex (4,8,9),true,(32367/200000)⟩, ⟨areaIndex (3,8,9),true,(69049/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[3, 299, 284],⟨areaIndex (0,1,4),true,(189943/500000)⟩⟩, .regular ⟨.polynomial 39,[304, 295, 14],⟨areaIndex (0,3,9),true,(32037/100000)⟩⟩,
   .regular ⟨.polynomial 40,[301, 4, 263],⟨areaIndex (0,4,7),true,(320109/1000000)⟩⟩, .regular ⟨.polynomial 1,[253, 0, 297],⟨areaIndex (4,7,9),false,(116757/250000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 289, 39],⟨areaIndex (1,2,4),true,(363647/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 287, 275],⟨areaIndex (1,2,8),true,(311777/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[293, 291, 20],⟨areaIndex (1,3,4),true,(5134/15625)⟩⟩, .regular ⟨.polynomial 45,[294, 289, 12],⟨areaIndex (1,3,8),true,(305853/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[281, 278, 23],⟨areaIndex (2,5,8),true,(18867/62500)⟩⟩, .regular ⟨.polynomial 48,[282, 15, 268],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[272, 271, 25],⟨areaIndex (4,5,7),true,(18867/62500)⟩⟩, .regular ⟨.polynomial 60,[273, 21, 40],⟨areaIndex (4,5,9),true,(210459/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(210459/500000)⟩, ⟨areaIndex (4,5,7),true,(18867/62500)⟩, ⟨areaIndex (2,5,9),true,(298279/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(18867/62500)⟩, ⟨areaIndex (1,3,8),true,(305853/1000000)⟩, ⟨areaIndex (1,3,4),true,(5134/15625)⟩,
   ⟨areaIndex (1,2,8),true,(311777/1000000)⟩, ⟨areaIndex (1,2,4),true,(363647/1000000)⟩, ⟨areaIndex (4,7,9),false,(116757/250000)⟩,
   ⟨areaIndex (0,4,7),true,(320109/1000000)⟩, ⟨areaIndex (0,3,9),true,(32037/100000)⟩, ⟨areaIndex (0,1,4),true,(189943/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 4,[323, 12, 11, 54, 266],⟨areaIndex (0,1,9),true,(119759/1000000)⟩⟩, .regular ⟨.polynomial 5,[319, 307, 55, 10, 263],⟨areaIndex (0,2,7),true,(55033/500000)⟩⟩,
   .regular ⟨.polynomial 8,[325, 55, 320, 304, 261],⟨areaIndex (0,2,9),true,(50693/500000)⟩⟩, .regular ⟨.polynomial 9,[53, 5, 292, 291, 216],⟨areaIndex (2,4,9),true,(15253/100000)⟩⟩,
   .regular ⟨.polynomial 10,[322, 300, 315, 11, 39],⟨areaIndex (2,4,8),true,(14633/100000)⟩⟩, .regular ⟨.polynomial 50,[316, 29, 17, 278, 25],⟨areaIndex (4,8,9),true,(20359/125000)⟩⟩,
   .regular ⟨.polynomial 51,[294, 284, 2, 286, 39],⟨areaIndex (2,3,4),true,(76309/500000)⟩⟩, .regular ⟨.polynomial 12,[16, 278, 313, 8, 15],⟨areaIndex (0,5,7),true,(7741/62500)⟩⟩,
   .regular ⟨.polynomial 61,[297, 8, 10, 286, 226],⟨areaIndex (3,5,9),true,(218579/1000000)⟩⟩, .regular ⟨.polynomial 14,[282, 6, 291, 21, 4, 315, 38],⟨areaIndex (2,4,7),true,(145519/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[298, 26, 323, 29, 42, 307, 276],⟨areaIndex (1,5,7),true,(125127/1000000)⟩⟩, .regular ⟨.polynomial 55,[289, 30, 7, 310, 300, 308, 223],⟨areaIndex (1,7,9),true,(7053/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(7053/62500)⟩, ⟨areaIndex (1,5,7),true,(125127/1000000)⟩, ⟨areaIndex (2,4,7),true,(145519/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(218579/1000000)⟩, ⟨areaIndex (0,5,7),true,(7741/62500)⟩, ⟨areaIndex (2,3,4),true,(76309/500000)⟩,
   ⟨areaIndex (4,8,9),true,(20359/125000)⟩, ⟨areaIndex (2,4,8),true,(14633/100000)⟩, ⟨areaIndex (2,4,9),true,(15253/100000)⟩,
   ⟨areaIndex (0,2,9),true,(50693/500000)⟩, ⟨areaIndex (0,2,7),true,(55033/500000)⟩, ⟨areaIndex (0,1,9),true,(119759/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 62,[289, 30, 35, 297, 3, 294, 33],⟨areaIndex (2,3,7),true,(439/4000)⟩⟩, .regular ⟨.polynomial 17,[326, 36, 51, 292, 25, 290, 46],⟨areaIndex (0,3,8),true,(77557/500000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 285, 292, 299, 303, 15, 232],⟨areaIndex (3,5,7),true,(83197/500000)⟩⟩, .regular ⟨.polynomial 58,[293, 18, 11, 292, 304, 289, 227],⟨areaIndex (5,8,9),true,(166367/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[282, 55, 228],⟨areaIndex (0,2,3),false,(846853/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 328, 296],⟨areaIndex (0,3,4),true,(170557/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 324, 289],⟨areaIndex (0,5,9),true,(9683/31250)⟩⟩, .regular ⟨.polynomial 25,[38, 316, 9],⟨areaIndex (1,2,4),true,(45537/125000)⟩⟩,
   .regular ⟨.polynomial 28,[294, 14, 4],⟨areaIndex (4,5,9),true,(422239/1000000)⟩⟩, .regular ⟨.polynomial 30,[26],⟨areaIndex (0,1,4),false,(10491/15625)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(577761/1000000)⟩⟩, .regular ⟨.polynomial 32,[25],⟨areaIndex (4,5,9),false,(701721/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(701721/1000000)⟩, ⟨areaIndex (2,5,9),false,(577761/1000000)⟩, ⟨areaIndex (0,1,4),false,(10491/15625)⟩,
   ⟨areaIndex (4,5,9),true,(422239/1000000)⟩, ⟨areaIndex (1,2,4),true,(45537/125000)⟩, ⟨areaIndex (0,5,9),true,(9683/31250)⟩,
   ⟨areaIndex (0,3,4),true,(170557/500000)⟩, ⟨areaIndex (0,2,3),false,(846853/1000000)⟩, ⟨areaIndex (5,8,9),true,(166367/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(83197/500000)⟩, ⟨areaIndex (0,3,8),true,(77557/500000)⟩, ⟨areaIndex (2,3,7),true,(439/4000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [5, 1] ⟨areaIndex (0,2,5),true,(67429/500000)⟩, .regular ⟨.polynomial 36,[18],⟨areaIndex (2,4,5),false,(423691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 322, 337, 41, 349, 292],⟨areaIndex (0,2,8),false,(624479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 323, 338, 42, 26, 289],⟨areaIndex (0,8,9),false,(619731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 324, 339, 43, 346, 8],⟨areaIndex (2,4,8),true,(73293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 16, 344, 27, 338, 32, 306],⟨areaIndex (5,7,8),true,(115937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 312, 44, 28, 12, 23, 309],⟨areaIndex (3,4,7),true,(142753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 313, 45, 29, 41, 320, 54],⟨areaIndex (3,7,9),true,(134809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 314, 46, 30, 44, 28, 26],⟨areaIndex (4,7,9),true,(11963/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[53, 306, 47, 344, 43, 311, 1],⟨areaIndex (3,8,9),true,(69309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[54, 307, 48, 345, 46, 1],⟨areaIndex (4,8,9),true,(163021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[55, 308, 49, 346, 16, 11, 306],⟨areaIndex (5,8,9),false,(197801/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(197801/500000)⟩, ⟨areaIndex (4,8,9),true,(163021/1000000)⟩, ⟨areaIndex (3,8,9),true,(69309/500000)⟩,
   ⟨areaIndex (4,7,9),true,(11963/50000)⟩, ⟨areaIndex (3,7,9),true,(134809/1000000)⟩, ⟨areaIndex (3,4,7),true,(142753/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(115937/1000000)⟩, ⟨areaIndex (2,4,8),true,(73293/500000)⟩, ⟨areaIndex (0,8,9),false,(619731/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(624479/1000000)⟩, ⟨areaIndex (2,4,5),false,(423691/500000)⟩, ⟨areaIndex (0,2,5),true,(67429/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[298, 3, 342, 45, 298],⟨areaIndex (0,4,7),false,(547877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 50, 343, 51, 360, 43, 339],⟨areaIndex (1,2,7),true,(12583/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[296, 23, 27, 337, 340, 327, 40],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[295, 310, 27, 28, 43, 316, 5],⟨areaIndex (3,7,8),true,(120007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[14, 41, 325, 30, 363, 51, 360],⟨areaIndex (0,1,7),true,(24897/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 315, 44, 12, 364, 52, 361],⟨areaIndex (0,1,8),true,(122/625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[295, 316, 319, 321, 357, 51, 34],⟨areaIndex (0,7,8),true,(134193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[296, 317, 320, 322, 11, 10, 314],⟨areaIndex (7,8,9),true,(123031/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[317, 0],⟨areaIndex (0,4,9),true,(722881/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 356, 341],⟨areaIndex (0,1,4),true,(953/2500)⟩⟩,
   .regular ⟨.polynomial 39,[361, 352, 14],⟨areaIndex (0,3,9),true,(320809/1000000)⟩⟩, .regular ⟨.polynomial 40,[358, 4, 320],⟨areaIndex (0,4,7),true,(320193/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(320193/1000000)⟩, ⟨areaIndex (0,3,9),true,(320809/1000000)⟩, ⟨areaIndex (0,1,4),true,(953/2500)⟩,
   ⟨areaIndex (0,4,9),true,(722881/1000000)⟩, ⟨areaIndex (7,8,9),true,(123031/1000000)⟩, ⟨areaIndex (0,7,8),true,(134193/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(122/625)⟩, ⟨areaIndex (0,1,7),true,(24897/200000)⟩, ⟨areaIndex (3,7,8),true,(120007/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(2807/25000)⟩, ⟨areaIndex (1,2,7),true,(12583/100000)⟩, ⟨areaIndex (0,4,7),false,(547877/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 1,[310, 0, 354],⟨areaIndex (4,7,9),false,(7296/15625)⟩⟩, .regular ⟨.polynomial 42,[11, 346, 39],⟨areaIndex (1,2,4),true,(364349/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 344, 332],⟨areaIndex (1,2,8),true,(31183/100000)⟩⟩, .regular ⟨.polynomial 44,[350, 348, 20],⟨areaIndex (1,3,4),true,(328753/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[351, 346, 12],⟨areaIndex (1,3,8),true,(306007/1000000)⟩⟩, .regular ⟨.polynomial 47,[338, 335, 23],⟨areaIndex (2,5,8),true,(301937/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[339, 15, 325],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩, .regular ⟨.polynomial 49,[329, 328, 25],⟨areaIndex (4,5,7),true,(301937/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[330, 21, 40],⟨areaIndex (4,5,9),true,(105597/250000)⟩⟩, .regular ⟨.polynomial 4,[380, 12, 11, 54, 323],⟨areaIndex (0,1,9),true,(60049/500000)⟩⟩,
   .regular ⟨.polynomial 5,[376, 364, 55, 10, 320],⟨areaIndex (0,2,7),true,(22043/200000)⟩⟩, .regular ⟨.polynomial 8,[382, 55, 377, 361, 318],⟨areaIndex (0,2,9),true,(25367/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(25367/250000)⟩, ⟨areaIndex (0,2,7),true,(22043/200000)⟩, ⟨areaIndex (0,1,9),true,(60049/500000)⟩,
   ⟨areaIndex (4,5,9),true,(105597/250000)⟩, ⟨areaIndex (4,5,7),true,(301937/1000000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩,
   ⟨areaIndex (2,5,8),true,(301937/1000000)⟩, ⟨areaIndex (1,3,8),true,(306007/1000000)⟩, ⟨areaIndex (1,3,4),true,(328753/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(31183/100000)⟩, ⟨areaIndex (1,2,4),true,(364349/1000000)⟩, ⟨areaIndex (4,7,9),false,(7296/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 9,[53, 5, 349, 348, 273],⟨areaIndex (2,4,9),true,(30531/200000)⟩⟩, .regular ⟨.polynomial 10,[379, 357, 372, 11, 39],⟨areaIndex (2,4,8),true,(146593/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[373, 29, 17, 335, 25],⟨areaIndex (4,8,9),true,(163319/1000000)⟩⟩, .regular ⟨.polynomial 51,[351, 341, 2, 343, 39],⟨areaIndex (2,3,4),true,(152671/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 335, 370, 8, 15],⟨areaIndex (0,5,7),true,(123907/1000000)⟩⟩, .regular ⟨.polynomial 61,[354, 8, 10, 343, 283],⟨areaIndex (3,5,9),true,(109513/500000)⟩⟩,
   .regular ⟨.polynomial 14,[339, 6, 348, 21, 4, 372, 38],⟨areaIndex (2,4,7),true,(18213/125000)⟩⟩, .regular ⟨.polynomial 54,[355, 26, 380, 29, 42, 364, 333],⟨areaIndex (1,5,7),true,(62749/500000)⟩⟩,
   .regular ⟨.polynomial 55,[346, 30, 7, 367, 357, 365, 280],⟨areaIndex (1,7,9),true,(56451/500000)⟩⟩, .regular ⟨.polynomial 62,[346, 30, 35, 354, 3, 351, 33],⟨areaIndex (2,3,7),true,(110471/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[383, 36, 51, 349, 25, 347, 46],⟨areaIndex (0,3,8),true,(155241/1000000)⟩⟩, .regular ⟨.polynomial 58,[349, 17, 10, 348, 360, 345, 283],⟨areaIndex (5,8,9),true,(6657/40000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(6657/40000)⟩, ⟨areaIndex (0,3,8),true,(155241/1000000)⟩, ⟨areaIndex (2,3,7),true,(110471/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(56451/500000)⟩, ⟨areaIndex (1,5,7),true,(62749/500000)⟩, ⟨areaIndex (2,4,7),true,(18213/125000)⟩,
   ⟨areaIndex (3,5,9),true,(109513/500000)⟩, ⟨areaIndex (0,5,7),true,(123907/1000000)⟩, ⟨areaIndex (2,3,4),true,(152671/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(163319/1000000)⟩, ⟨areaIndex (2,4,8),true,(146593/1000000)⟩, ⟨areaIndex (2,4,9),true,(30531/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 59,[338, 54, 284],⟨areaIndex (0,2,3),false,(846463/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 384, 352],⟨areaIndex (0,3,4),true,(341241/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 380, 345],⟨areaIndex (0,5,9),true,(309907/1000000)⟩⟩, .regular ⟨.polynomial 25,[37, 372, 8],⟨areaIndex (1,2,4),true,(182267/500000)⟩⟩,
   .regular ⟨.polynomial 28,[350, 13, 4],⟨areaIndex (4,5,9),true,(52843/125000)⟩⟩, .regular ⟨.polynomial 30,[25],⟨areaIndex (0,1,4),false,(671247/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(72157/125000)⟩⟩, .regular ⟨.polynomial 32,[24],⟨areaIndex (4,5,9),false,(17543/25000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [5, 1] ⟨areaIndex (0,2,5),true,(135033/1000000)⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (2,4,5),false,(847329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[4, 378, 393, 40, 405, 348],⟨areaIndex (0,2,8),false,(624411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[5, 379, 394, 41, 25, 345],⟨areaIndex (0,8,9),false,(19363/31250)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(19363/31250)⟩, ⟨areaIndex (0,2,8),false,(624411/1000000)⟩, ⟨areaIndex (2,4,5),false,(847329/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(135033/1000000)⟩, ⟨areaIndex (4,5,9),false,(17543/25000)⟩, ⟨areaIndex (2,5,9),false,(72157/125000)⟩,
   ⟨areaIndex (0,1,4),false,(671247/1000000)⟩, ⟨areaIndex (4,5,9),true,(52843/125000)⟩, ⟨areaIndex (1,2,4),true,(182267/500000)⟩,
   ⟨areaIndex (0,5,9),true,(309907/1000000)⟩, ⟨areaIndex (0,3,4),true,(341241/1000000)⟩, ⟨areaIndex (0,2,3),false,(846463/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 380, 395, 42, 402, 8],⟨areaIndex (2,4,8),true,(146657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[12, 15, 400, 26, 394, 31, 362],⟨areaIndex (5,7,8),true,(23191/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 368, 43, 27, 12, 22, 365],⟨areaIndex (3,4,7),true,(142797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 369, 44, 28, 40, 376, 53],⟨areaIndex (3,7,9),true,(67491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 370, 45, 29, 43, 27, 25],⟨areaIndex (4,7,9),true,(119733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[52, 362, 46, 400, 42, 367, 1],⟨areaIndex (3,8,9),true,(27759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[53, 363, 47, 401, 45, 1],⟨areaIndex (4,8,9),true,(81677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[54, 364, 48, 402, 16, 11, 362],⟨areaIndex (5,8,9),false,(3951/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[354, 3, 398, 44, 354],⟨areaIndex (0,4,7),false,(547671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 49, 399, 50, 416, 42, 395],⟨areaIndex (1,2,7),true,(31461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[350, 365, 25, 26, 41, 371, 4],⟨areaIndex (3,7,8),true,(1876/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 39, 380, 28, 418, 49, 415],⟨areaIndex (0,1,7),true,(124631/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(124631/1000000)⟩, ⟨areaIndex (3,7,8),true,(1876/15625)⟩, ⟨areaIndex (1,2,7),true,(31461/250000)⟩,
   ⟨areaIndex (0,4,7),false,(547671/1000000)⟩, ⟨areaIndex (5,8,9),false,(3951/10000)⟩, ⟨areaIndex (4,8,9),true,(81677/500000)⟩,
   ⟨areaIndex (3,8,9),true,(27759/200000)⟩, ⟨areaIndex (4,7,9),true,(119733/500000)⟩, ⟨areaIndex (3,7,9),true,(67491/500000)⟩,
   ⟨areaIndex (3,4,7),true,(142797/1000000)⟩, ⟨areaIndex (5,7,8),true,(23191/200000)⟩, ⟨areaIndex (2,4,8),true,(146657/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 370, 42, 11, 419, 50, 416],⟨areaIndex (0,1,8),true,(195697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[350, 371, 374, 376, 412, 49, 32],⟨areaIndex (0,7,8),true,(67107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[351, 372, 375, 377, 10, 9, 369],⟨areaIndex (7,8,9),true,(30773/250000)⟩⟩, .regular ⟨.polynomial 37,[372, 0],⟨areaIndex (0,4,9),true,(361471/500000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 411, 396],⟨areaIndex (0,1,4),true,(381697/1000000)⟩⟩, .regular ⟨.polynomial 39,[416, 407, 13],⟨areaIndex (0,3,9),true,(160491/500000)⟩⟩,
   .regular ⟨.polynomial 40,[413, 4, 375],⟨areaIndex (0,4,7),true,(160107/500000)⟩⟩, .regular ⟨.polynomial 1,[365, 0, 409],⟨areaIndex (4,7,9),false,(466923/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 401, 37],⟨areaIndex (1,2,4),true,(91137/250000)⟩⟩, .regular ⟨.polynomial 43,[11, 399, 387],⟨areaIndex (1,2,8),true,(77961/250000)⟩⟩,
   .regular ⟨.polynomial 44,[405, 403, 19],⟨areaIndex (1,3,4),true,(328797/1000000)⟩⟩, .regular ⟨.polynomial 45,[406, 401, 12],⟨areaIndex (1,3,8),true,(19129/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(19129/62500)⟩, ⟨areaIndex (1,3,4),true,(328797/1000000)⟩, ⟨areaIndex (1,2,8),true,(77961/250000)⟩,
   ⟨areaIndex (1,2,4),true,(91137/250000)⟩, ⟨areaIndex (4,7,9),false,(466923/1000000)⟩, ⟨areaIndex (0,4,7),true,(160107/500000)⟩,
   ⟨areaIndex (0,3,9),true,(160491/500000)⟩, ⟨areaIndex (0,1,4),true,(381697/1000000)⟩, ⟨areaIndex (0,4,9),true,(361471/500000)⟩,
   ⟨areaIndex (7,8,9),true,(30773/250000)⟩, ⟨areaIndex (0,7,8),true,(67107/500000)⟩, ⟨areaIndex (0,1,8),true,(195697/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[393, 390, 22],⟨areaIndex (2,5,8),true,(60391/200000)⟩⟩, .regular ⟨.polynomial 49,[383, 382, 23],⟨areaIndex (4,5,7),true,(60391/200000)⟩⟩,
   .regular ⟨.polynomial 60,[384, 19, 38],⟨areaIndex (4,5,9),true,(422779/1000000)⟩⟩, .regular ⟨.polynomial 4,[434, 11, 10, 51, 377],⟨areaIndex (0,1,9),true,(120197/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[430, 418, 52, 9, 374],⟨areaIndex (0,2,7),true,(13781/125000)⟩⟩, .regular ⟨.polynomial 8,[436, 52, 431, 415, 372],⟨areaIndex (0,2,9),true,(101483/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[50, 59, 403, 402, 327],⟨areaIndex (2,4,9),true,(152677/1000000)⟩⟩, .regular ⟨.polynomial 10,[433, 411, 426, 10, 37],⟨areaIndex (2,4,8),true,(146659/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[427, 27, 16, 389, 23],⟨areaIndex (4,8,9),true,(81713/500000)⟩⟩, .regular ⟨.polynomial 51,[405, 395, 2, 397, 37],⟨areaIndex (2,3,4),true,(3817/25000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 389, 424, 8, 14],⟨areaIndex (0,5,7),true,(123921/1000000)⟩⟩, .regular ⟨.polynomial 61,[408, 8, 64, 397, 337],⟨areaIndex (3,5,9),true,(43829/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(43829/200000)⟩, ⟨areaIndex (0,5,7),true,(123921/1000000)⟩, ⟨areaIndex (2,3,4),true,(3817/25000)⟩,
   ⟨areaIndex (4,8,9),true,(81713/500000)⟩, ⟨areaIndex (2,4,8),true,(146659/1000000)⟩, ⟨areaIndex (2,4,9),true,(152677/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(101483/1000000)⟩, ⟨areaIndex (0,2,7),true,(13781/125000)⟩, ⟨areaIndex (0,1,9),true,(120197/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(422779/1000000)⟩, ⟨areaIndex (4,5,7),true,(60391/200000)⟩, ⟨areaIndex (2,5,8),true,(60391/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 14,[393, 6, 402, 20, 4, 426, 36],⟨areaIndex (2,4,7),true,(18219/125000)⟩⟩, .regular ⟨.polynomial 54,[409, 25, 434, 27, 40, 418, 387],⟨areaIndex (1,5,7),true,(125633/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[400, 28, 7, 421, 411, 419, 334],⟨areaIndex (1,7,9),true,(112913/1000000)⟩⟩, .regular ⟨.polynomial 62,[400, 84, 33, 408, 3, 405, 31],⟨areaIndex (2,3,7),true,(55341/500000)⟩⟩,
   .regular ⟨.polynomial 17,[437, 34, 49, 403, 24, 401, 44],⟨areaIndex (0,3,8),true,(155279/1000000)⟩⟩, .regular ⟨.polynomial 58,[403, 16, 10, 402, 414, 399, 337],⟨areaIndex (5,8,9),true,(166437/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[392, 52, 338],⟨areaIndex (0,2,3),false,(13224/15625)⟩⟩, .regular ⟨.polynomial 23,[2, 438, 406],⟨areaIndex (0,3,4),true,(341279/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 434, 399],⟨areaIndex (0,5,9),true,(309921/1000000)⟩⟩, .regular ⟨.polynomial 25,[35, 426, 8],⟨areaIndex (1,2,4),true,(91149/250000)⟩⟩,
   .regular ⟨.polynomial 28,[404, 13, 4],⟨areaIndex (4,5,9),true,(422863/1000000)⟩⟩, .regular ⟨.polynomial 30,[24],⟨areaIndex (0,1,4),false,(671203/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(671203/1000000)⟩, ⟨areaIndex (4,5,9),true,(422863/1000000)⟩, ⟨areaIndex (1,2,4),true,(91149/250000)⟩,
   ⟨areaIndex (0,5,9),true,(309921/1000000)⟩, ⟨areaIndex (0,3,4),true,(341279/1000000)⟩, ⟨areaIndex (0,2,3),false,(13224/15625)⟩,
   ⟨areaIndex (5,8,9),true,(166437/1000000)⟩, ⟨areaIndex (0,3,8),true,(155279/1000000)⟩, ⟨areaIndex (2,3,7),true,(55341/500000)⟩,
   ⟨areaIndex (1,7,9),true,(112913/1000000)⟩, ⟨areaIndex (1,5,7),true,(125633/1000000)⟩, ⟨areaIndex (2,4,7),true,(18219/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(577137/1000000)⟩⟩, .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [4, 0] ⟨areaIndex (0,2,5),true,(5403/40000)⟩,
   .regular ⟨.polynomial 36,[16],⟨areaIndex (2,4,5),false,(21183/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[3, 431, 446, 38, 458, 401],⟨areaIndex (0,2,8),false,(312197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[4, 432, 447, 39, 24, 398],⟨areaIndex (0,8,9),false,(123917/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 433, 448, 40, 455, 7],⟨areaIndex (2,4,8),true,(36669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[11, 14, 453, 25, 447, 29, 415],⟨areaIndex (5,7,8),true,(115961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 421, 41, 26, 11, 21, 418],⟨areaIndex (3,4,7),true,(17851/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 422, 42, 27, 38, 429, 50],⟨areaIndex (3,7,9),true,(67521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 423, 43, 28, 41, 26, 24],⟨areaIndex (4,7,9),true,(29939/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[49, 415, 44, 453, 40, 420, 1],⟨areaIndex (3,8,9),true,(34713/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[50, 416, 45, 454, 43, 1],⟨areaIndex (4,8,9),true,(81717/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(81717/500000)⟩, ⟨areaIndex (3,8,9),true,(34713/250000)⟩, ⟨areaIndex (4,7,9),true,(29939/125000)⟩,
   ⟨areaIndex (3,7,9),true,(67521/500000)⟩, ⟨areaIndex (3,4,7),true,(17851/125000)⟩, ⟨areaIndex (5,7,8),true,(115961/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(36669/250000)⟩, ⟨areaIndex (0,8,9),false,(123917/200000)⟩, ⟨areaIndex (0,2,8),false,(312197/500000)⟩,
   ⟨areaIndex (2,4,5),false,(21183/25000)⟩, ⟨areaIndex (0,2,5),true,(5403/40000)⟩, ⟨areaIndex (2,5,9),false,(577137/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[51, 417, 46, 455, 15, 64, 415],⟨areaIndex (5,8,9),false,(197491/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[407, 3, 451, 42, 407],⟨areaIndex (0,4,7),false,(4381/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 47, 452, 48, 469, 40, 448],⟨areaIndex (1,2,7),true,(15731/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[403, 418, 24, 25, 39, 424, 4],⟨areaIndex (3,7,8),true,(30021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 38, 433, 27, 471, 47, 468],⟨areaIndex (0,1,7),true,(62343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 423, 40, 11, 472, 48, 469],⟨areaIndex (0,1,8),true,(195881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[403, 424, 427, 429, 465, 47, 31],⟨areaIndex (0,7,8),true,(6711/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[404, 425, 428, 430, 10, 9, 422],⟨areaIndex (7,8,9),true,(123109/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[425, 0],⟨areaIndex (0,4,9),true,(722959/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 464, 449],⟨areaIndex (0,1,4),true,(381881/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[469, 460, 13],⟨areaIndex (0,3,9),true,(160521/500000)⟩⟩, .regular ⟨.polynomial 40,[466, 4, 428],⟨areaIndex (0,4,7),true,(16011/50000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(16011/50000)⟩, ⟨areaIndex (0,3,9),true,(160521/500000)⟩, ⟨areaIndex (0,1,4),true,(381881/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(722959/1000000)⟩, ⟨areaIndex (7,8,9),true,(123109/1000000)⟩, ⟨areaIndex (0,7,8),true,(6711/50000)⟩,
   ⟨areaIndex (0,1,8),true,(195881/1000000)⟩, ⟨areaIndex (0,1,7),true,(62343/500000)⟩, ⟨areaIndex (3,7,8),true,(30021/250000)⟩,
   ⟨areaIndex (1,2,7),true,(15731/125000)⟩, ⟨areaIndex (0,4,7),false,(4381/8000)⟩, ⟨areaIndex (5,8,9),false,(197491/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 1,[418, 0, 462],⟨areaIndex (4,7,9),false,(466917/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 451, 439],⟨areaIndex (1,2,8),true,(38981/125000)⟩⟩,
   .regular ⟨.polynomial 44,[457, 455, 18],⟨areaIndex (1,3,4),true,(41101/125000)⟩⟩, .regular ⟨.polynomial 45,[458, 453, 11],⟨areaIndex (1,3,8),true,(76521/250000)⟩⟩,
   .regular ⟨.polynomial 47,[445, 442, 21],⟨areaIndex (2,5,8),true,(301961/1000000)⟩⟩, .regular ⟨.polynomial 49,[435, 434, 22],⟨areaIndex (4,5,7),true,(301961/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[436, 18, 36],⟨areaIndex (4,5,9),true,(422871/1000000)⟩⟩, .regular ⟨.polynomial 4,[486, 10, 9, 49, 429],⟨areaIndex (0,1,9),true,(120227/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[482, 470, 50, 8, 426],⟨areaIndex (0,2,7),true,(55127/500000)⟩⟩, .regular ⟨.polynomial 8,[488, 50, 483, 467, 424],⟨areaIndex (0,2,9),true,(20297/200000)⟩⟩,
   .regular ⟨.polynomial 9,[48, 111, 455, 454, 379],⟨areaIndex (2,4,9),true,(152681/1000000)⟩⟩, .regular ⟨.polynomial 50,[478, 25, 14, 440, 21],⟨areaIndex (4,8,9),true,(3269/20000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(3269/20000)⟩, ⟨areaIndex (2,4,9),true,(152681/1000000)⟩, ⟨areaIndex (0,2,9),true,(20297/200000)⟩,
   ⟨areaIndex (0,2,7),true,(55127/500000)⟩, ⟨areaIndex (0,1,9),true,(120227/1000000)⟩, ⟨areaIndex (4,5,9),true,(422871/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(301961/1000000)⟩, ⟨areaIndex (2,5,8),true,(301961/1000000)⟩, ⟨areaIndex (1,3,8),true,(76521/250000)⟩,
   ⟨areaIndex (1,3,4),true,(41101/125000)⟩, ⟨areaIndex (1,2,8),true,(38981/125000)⟩, ⟨areaIndex (4,7,9),false,(466917/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 51,[456, 446, 1, 448, 88],⟨areaIndex (2,3,4),true,(152681/1000000)⟩⟩, .regular ⟨.polynomial 51,[381, 89, 2, 449, 457],⟨areaIndex (3,4,9),false,(31003/125000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 441, 476, 8, 13],⟨areaIndex (0,5,7),true,(4957/40000)⟩⟩, .regular ⟨.polynomial 61,[460, 8, 116, 449, 389],⟨areaIndex (3,5,9),true,(219173/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[445, 6, 454, 19, 34, 478, 35],⟨areaIndex (2,4,7),true,(29153/200000)⟩⟩, .regular ⟨.polynomial 54,[461, 24, 486, 26, 39, 470, 439],⟨areaIndex (1,5,7),true,(125681/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[452, 27, 7, 473, 463, 471, 386],⟨areaIndex (1,7,9),true,(22583/200000)⟩⟩, .regular ⟨.polynomial 62,[452, 136, 32, 460, 3, 457, 30],⟨areaIndex (2,3,7),true,(22147/200000)⟩⟩,
   .regular ⟨.polynomial 17,[489, 33, 47, 455, 23, 453, 96],⟨areaIndex (0,3,8),true,(155291/1000000)⟩⟩, .regular ⟨.polynomial 57,[8, 448, 455, 462, 466, 15, 395],⟨areaIndex (3,5,7),true,(4161/25000)⟩⟩,
   .regular ⟨.polynomial 58,[456, 17, 11, 455, 467, 452, 390],⟨areaIndex (5,8,9),true,(4161/25000)⟩⟩, .regular ⟨.polynomial 59,[445, 51, 391],⟨areaIndex (0,2,3),false,(423149/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(423149/500000)⟩, ⟨areaIndex (5,8,9),true,(4161/25000)⟩, ⟨areaIndex (3,5,7),true,(4161/25000)⟩,
   ⟨areaIndex (0,3,8),true,(155291/1000000)⟩, ⟨areaIndex (2,3,7),true,(22147/200000)⟩, ⟨areaIndex (1,7,9),true,(22583/200000)⟩,
   ⟨areaIndex (1,5,7),true,(125681/1000000)⟩, ⟨areaIndex (2,4,7),true,(29153/200000)⟩, ⟨areaIndex (3,5,9),true,(219173/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(4957/40000)⟩, ⟨areaIndex (3,4,9),false,(31003/125000)⟩, ⟨areaIndex (2,3,4),true,(152681/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 23,[3, 491, 459],⟨areaIndex (0,3,4),true,(341291/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 487, 452],⟨areaIndex (0,5,9),true,(12397/40000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 479, 9],⟨areaIndex (1,2,4),true,(364613/1000000)⟩⟩, .regular ⟨.polynomial 28,[457, 15, 4],⟨areaIndex (4,5,9),true,(42289/100000)⟩⟩,
   .regular ⟨.polynomial 30,[25],⟨areaIndex (0,1,4),false,(83899/125000)⟩⟩, .regular ⟨.polynomial 31,[18],⟨areaIndex (2,4,5),false,(847319/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (2,5,9),false,(57711/100000)⟩⟩, .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [5, 0] ⟨areaIndex (0,2,5),true,(27017/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[3, 484, 499, 38, 511, 454],⟨areaIndex (0,2,8),false,(62439/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[4, 485, 500, 39, 25, 451],⟨areaIndex (0,8,9),false,(77447/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 486, 501, 40, 508, 7],⟨areaIndex (2,4,8),true,(3667/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[11, 15, 506, 26, 500, 30, 468],⟨areaIndex (5,7,8),true,(57981/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(57981/500000)⟩, ⟨areaIndex (2,4,8),true,(3667/25000)⟩, ⟨areaIndex (0,8,9),false,(77447/125000)⟩,
   ⟨areaIndex (0,2,8),false,(62439/100000)⟩, ⟨areaIndex (0,2,5),true,(27017/200000)⟩, ⟨areaIndex (2,5,9),false,(57711/100000)⟩,
   ⟨areaIndex (2,4,5),false,(847319/1000000)⟩, ⟨areaIndex (0,1,4),false,(83899/125000)⟩, ⟨areaIndex (4,5,9),true,(42289/100000)⟩,
   ⟨areaIndex (1,2,4),true,(364613/1000000)⟩, ⟨areaIndex (0,5,9),true,(12397/40000)⟩, ⟨areaIndex (0,3,4),true,(341291/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 474, 41, 27, 11, 23, 471],⟨areaIndex (3,4,7),true,(14281/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 475, 42, 28, 38, 482, 50],⟨areaIndex (3,7,9),true,(67531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[5, 476, 43, 29, 41, 27, 26],⟨areaIndex (4,7,9),true,(119761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[49, 468, 44, 506, 40, 473, 1],⟨areaIndex (3,8,9),true,(13887/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[50, 469, 45, 507, 43, 1],⟨areaIndex (4,8,9),true,(40863/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[51, 470, 46, 508, 15, 117, 468],⟨areaIndex (5,8,9),false,(98739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[460, 3, 504, 42, 516, 32],⟨areaIndex (0,2,7),true,(22051/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[461, 4, 505, 43, 461],⟨areaIndex (0,4,7),false,(109523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 48, 506, 49, 523, 42, 502],⟨areaIndex (1,2,7),true,(125849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[457, 472, 26, 27, 41, 478, 5],⟨areaIndex (3,7,8),true,(12009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[16, 40, 487, 29, 525, 48, 522],⟨areaIndex (0,1,7),true,(62353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 41, 488, 30, 415, 456],⟨areaIndex (3,4,7),false,(16799/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(16799/40000)⟩, ⟨areaIndex (0,1,7),true,(62353/500000)⟩, ⟨areaIndex (3,7,8),true,(12009/100000)⟩,
   ⟨areaIndex (1,2,7),true,(125849/1000000)⟩, ⟨areaIndex (0,4,7),false,(109523/200000)⟩, ⟨areaIndex (0,2,7),true,(22051/200000)⟩,
   ⟨areaIndex (5,8,9),false,(98739/250000)⟩, ⟨areaIndex (4,8,9),true,(40863/250000)⟩, ⟨areaIndex (3,8,9),true,(13887/100000)⟩,
   ⟨areaIndex (4,7,9),true,(119761/500000)⟩, ⟨areaIndex (3,7,9),true,(67531/500000)⟩, ⟨areaIndex (3,4,7),true,(14281/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[18, 478, 43, 13, 527, 50, 524],⟨areaIndex (0,1,8),true,(195949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[458, 479, 482, 484, 520, 49, 34],⟨areaIndex (0,7,8),true,(134221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[459, 480, 483, 485, 12, 11, 477],⟨areaIndex (7,8,9),true,(123113/1000000)⟩⟩, .regular ⟨.polynomial 37,[480, 0],⟨areaIndex (0,4,9),true,(722963/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 519, 504],⟨areaIndex (0,1,4),true,(381949/1000000)⟩⟩, .regular ⟨.polynomial 39,[524, 515, 15],⟨areaIndex (0,3,9),true,(160531/500000)⟩⟩,
   .regular ⟨.polynomial 40,[521, 4, 483],⟨areaIndex (0,4,7),true,(320221/1000000)⟩⟩, .regular ⟨.polynomial 1,[473, 0, 517],⟨areaIndex (4,7,9),false,(116729/250000)⟩⟩,
   .regular ⟨.polynomial 44,[511, 509, 19],⟨areaIndex (1,3,4),true,(32881/100000)⟩⟩, .regular ⟨.polynomial 45,[512, 507, 11],⟨areaIndex (1,3,8),true,(30609/100000)⟩⟩,
   .regular ⟨.polynomial 47,[499, 496, 22],⟨areaIndex (2,5,8),true,(150981/500000)⟩⟩, .regular ⟨.polynomial 49,[489, 488, 23],⟨areaIndex (4,5,7),true,(150981/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(150981/500000)⟩, ⟨areaIndex (2,5,8),true,(150981/500000)⟩, ⟨areaIndex (1,3,8),true,(30609/100000)⟩,
   ⟨areaIndex (1,3,4),true,(32881/100000)⟩, ⟨areaIndex (4,7,9),false,(116729/250000)⟩, ⟨areaIndex (0,4,7),true,(320221/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(160531/500000)⟩, ⟨areaIndex (0,1,4),true,(381949/1000000)⟩, ⟨areaIndex (0,4,9),true,(722963/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(123113/1000000)⟩, ⟨areaIndex (0,7,8),true,(134221/1000000)⟩, ⟨areaIndex (0,1,8),true,(195949/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 60,[490, 19, 37],⟨areaIndex (4,5,9),true,(105723/250000)⟩⟩, .regular ⟨.polynomial 8,[540, 50, 535, 519, 476],⟨areaIndex (0,2,9),true,(50743/500000)⟩⟩,
   .regular ⟨.polynomial 9,[431, 436, 49, 163, 506],⟨areaIndex (2,3,9),false,(252283/1000000)⟩⟩, .regular ⟨.polynomial 50,[530, 24, 11, 492, 19],⟨areaIndex (4,8,9),true,(2554/15625)⟩⟩,
   .regular ⟨.polynomial 61,[509, 3, 165, 498, 438],⟨areaIndex (3,5,9),true,(219179/1000000)⟩⟩, .regular ⟨.polynomial 14,[494, 3, 503, 13, 30, 527, 31],⟨areaIndex (2,4,7),true,(145769/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[510, 19, 535, 21, 34, 519, 488],⟨areaIndex (1,5,7),true,(62849/500000)⟩⟩, .regular ⟨.polynomial 62,[500, 184, 27, 508, 2, 505, 25],⟨areaIndex (2,3,7),true,(27687/250000)⟩⟩,
   .regular ⟨.polynomial 17,[537, 28, 42, 503, 16, 501, 144],⟨areaIndex (0,3,8),true,(77647/500000)⟩⟩, .regular ⟨.polynomial 63,[438, 13, 56, 496, 505, 186, 513],⟨areaIndex (3,7,9),false,(419483/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[492, 45, 438],⟨areaIndex (0,2,3),false,(423143/500000)⟩⟩, .regular ⟨.polynomial 23,[2, 538, 506],⟨areaIndex (0,3,4),true,(170647/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(170647/500000)⟩, ⟨areaIndex (0,2,3),false,(423143/500000)⟩, ⟨areaIndex (3,7,9),false,(419483/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(77647/500000)⟩, ⟨areaIndex (2,3,7),true,(27687/250000)⟩, ⟨areaIndex (1,5,7),true,(62849/500000)⟩,
   ⟨areaIndex (2,4,7),true,(145769/1000000)⟩, ⟨areaIndex (3,5,9),true,(219179/1000000)⟩, ⟨areaIndex (4,8,9),true,(2554/15625)⟩,
   ⟨areaIndex (2,3,9),false,(252283/1000000)⟩, ⟨areaIndex (0,2,9),true,(50743/500000)⟩, ⟨areaIndex (4,5,9),true,(105723/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 25,[27, 525, 6],⟨areaIndex (1,2,4),true,(182309/500000)⟩⟩, .regular ⟨.polynomial 28,[503, 9, 50],⟨areaIndex (4,5,9),true,(26431/62500)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (0,1,3),false,(329353/500000)⟩⟩, .regular ⟨.polynomial 30,[18],⟨areaIndex (0,1,4),false,(67119/100000)⟩⟩,
   .regular ⟨.polynomial 30,[23],⟨areaIndex (1,3,4),false,(618051/1000000)⟩⟩, .regular ⟨.polynomial 32,[3],⟨areaIndex (2,5,9),false,(36069/62500)⟩⟩,
   .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [52, 0] ⟨areaIndex (0,2,5),true,(135087/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[3, 531, 546, 30, 558, 501],⟨areaIndex (0,2,8),false,(624389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[4, 532, 547, 31, 554, 7],⟨areaIndex (2,4,8),true,(146681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[10, 13, 552, 38, 546, 22, 514],⟨areaIndex (5,7,8),true,(115963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[2, 520, 32, 39, 10, 69, 517],⟨areaIndex (3,4,7),true,(142811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 521, 33, 40, 29, 528, 43],⟨areaIndex (3,7,9),true,(33767/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(33767/250000)⟩, ⟨areaIndex (3,4,7),true,(142811/1000000)⟩, ⟨areaIndex (5,7,8),true,(115963/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(146681/1000000)⟩, ⟨areaIndex (0,2,8),false,(624389/1000000)⟩, ⟨areaIndex (0,2,5),true,(135087/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(36069/62500)⟩, ⟨areaIndex (1,3,4),false,(618051/1000000)⟩, ⟨areaIndex (0,1,4),false,(67119/100000)⟩,
   ⟨areaIndex (0,1,3),false,(329353/500000)⟩, ⟨areaIndex (4,5,9),true,(26431/62500)⟩, ⟨areaIndex (1,2,4),true,(182309/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[4, 522, 34, 41, 32, 73, 20],⟨areaIndex (4,7,9),true,(59881/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[41, 514, 35, 552, 31, 519, 1],⟨areaIndex (3,8,9),true,(1111/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[42, 515, 36, 553, 60, 162, 513],⟨areaIndex (5,8,9),false,(7899/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[505, 2, 549, 32, 505],⟨areaIndex (0,4,7),false,(547613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, true⟩,[506, 3, 550, 33, 510, 77],⟨areaIndex (2,4,7),false,(41213/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[12, 6, 542, 544, 14, 17],⟨areaIndex (0,3,7),false,(102279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[502, 517, 71, 23, 32, 523, 4],⟨areaIndex (3,7,8),true,(120093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[61, 31, 532, 25, 570, 38, 567],⟨areaIndex (0,1,7),true,(62357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[62, 522, 33, 11, 571, 39, 568],⟨areaIndex (0,1,8),true,(195973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[63, 523, 34, 12, 461, 502],⟨areaIndex (3,4,8),false,(34451/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[64, 524, 35, 13, 468, 170],⟨areaIndex (4,8,9),false,(408213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[504, 525, 528, 530, 41, 43, 69],⟨areaIndex (0,8,9),true,(377659/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(377659/1000000)⟩, ⟨areaIndex (4,8,9),false,(408213/1000000)⟩, ⟨areaIndex (3,4,8),false,(34451/100000)⟩,
   ⟨areaIndex (0,1,8),true,(195973/1000000)⟩, ⟨areaIndex (0,1,7),true,(62357/500000)⟩, ⟨areaIndex (3,7,8),true,(120093/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(102279/250000)⟩, ⟨areaIndex (2,4,7),false,(41213/100000)⟩, ⟨areaIndex (0,4,7),false,(547613/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(7899/20000)⟩, ⟨areaIndex (3,8,9),true,(1111/8000)⟩, ⟨areaIndex (4,7,9),true,(59881/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[505, 526, 529, 531, 12, 11, 523],⟨areaIndex (7,8,9),true,(24623/200000)⟩⟩, .regular ⟨.polynomial 37,[526, 0],⟨areaIndex (0,4,9),true,(144593/200000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 569, 553],⟨areaIndex (0,1,3),true,(155357/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 566, 551],⟨areaIndex (0,1,4),true,(381973/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[571, 562, 16],⟨areaIndex (0,3,9),true,(80267/250000)⟩⟩, .regular ⟨.polynomial 40,[13, 568, 530],⟨areaIndex (0,7,8),false,(361613/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[557, 555, 19],⟨areaIndex (1,3,4),true,(328811/1000000)⟩⟩, .regular ⟨.polynomial 45,[558, 553, 12],⟨areaIndex (1,3,8),true,(306093/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[557, 85, 19],⟨areaIndex (1,4,9),true,(445439/1000000)⟩⟩, .regular ⟨.polynomial 47,[546, 543, 23],⟨areaIndex (2,5,8),true,(301963/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[536, 535, 24],⟨areaIndex (4,5,7),true,(301963/1000000)⟩⟩, .regular ⟨.polynomial 6,[35, 81, 6, 576, 525],⟨areaIndex (0,3,5),true,(77053/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(77053/500000)⟩, ⟨areaIndex (4,5,7),true,(301963/1000000)⟩, ⟨areaIndex (2,5,8),true,(301963/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(445439/1000000)⟩, ⟨areaIndex (1,3,8),true,(306093/1000000)⟩, ⟨areaIndex (1,3,4),true,(328811/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(361613/1000000)⟩, ⟨areaIndex (0,3,9),true,(80267/250000)⟩, ⟨areaIndex (0,1,4),true,(381973/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(155357/500000)⟩, ⟨areaIndex (0,4,9),true,(144593/200000)⟩, ⟨areaIndex (7,8,9),true,(24623/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 65,[35, 553, 566, 95, 482],⟨areaIndex (1,2,3),true,(78609/500000)⟩⟩, .regular ⟨.polynomial 50,[576, 24, 11, 538, 21],⟨areaIndex (4,8,9),true,(163457/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[55, 537, 572, 3, 54],⟨areaIndex (0,5,7),true,(61963/500000)⟩⟩, .regular ⟨.polynomial 53,[569, 545, 6, 556, 485],⟨areaIndex (1,3,9),true,(163643/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[557, 38, 213, 546, 486],⟨areaIndex (3,5,9),true,(10959/50000)⟩⟩, .regular ⟨.polynomial 54,[557, 21, 582, 68, 34, 566, 535],⟨areaIndex (1,5,7),true,(15713/125000)⟩⟩,
   .regular ⟨.polynomial 66,[532, 483, 42, 215, 548, 35, 558],⟨areaIndex (0,3,9),false,(749589/1000000)⟩⟩, .regular ⟨.polynomial 62,[548, 232, 29, 556, 2, 553, 28],⟨areaIndex (2,3,7),true,(110751/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[585, 30, 90, 551, 18, 549, 192],⟨areaIndex (0,3,8),true,(31059/200000)⟩⟩, .regular ⟨.polynomial 67,[561, 31, 218, 552, 106, 550, 193],⟨areaIndex (2,3,8),true,(197113/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[540, 46, 486],⟨areaIndex (0,2,3),false,(846283/1000000)⟩⟩, .regular ⟨.polynomial 68,[76, 590, 3],⟨areaIndex (0,2,3),true,(157003/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(157003/500000)⟩, ⟨areaIndex (0,2,3),false,(846283/1000000)⟩, ⟨areaIndex (2,3,8),true,(197113/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(31059/200000)⟩, ⟨areaIndex (2,3,7),true,(110751/1000000)⟩, ⟨areaIndex (0,3,9),false,(749589/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(15713/125000)⟩, ⟨areaIndex (3,5,9),true,(10959/50000)⟩, ⟨areaIndex (1,3,9),true,(163643/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(61963/500000)⟩, ⟨areaIndex (4,8,9),true,(163457/1000000)⟩, ⟨areaIndex (1,2,3),true,(78609/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 69,[542, 22, 494],⟨areaIndex (0,2,9),false,(116153/250000)⟩⟩, .regular ⟨.polynomial 23,[4, 588, 556],⟨areaIndex (0,3,4),true,(68259/200000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 584, 549],⟨areaIndex (0,5,9),true,(154963/500000)⟩⟩, .regular ⟨.polynomial 70,[9, 104, 550],⟨areaIndex (1,5,9),true,(331619/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[554, 14, 101],⟨areaIndex (4,5,9),true,(422897/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (0,1,3),false,(131741/200000)⟩⟩,
   .regular ⟨.polynomial 29,[27],⟨areaIndex (0,3,4),false,(344643/500000)⟩⟩, .regular ⟨.polynomial 30,[24],⟨areaIndex (0,1,4),false,(671189/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[28],⟨areaIndex (1,3,4),false,(618027/1000000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (2,5,9),false,(577103/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [7, 0] ⟨areaIndex (0,2,5),true,(8443/62500)⟩, .regular ⟨.polynomial 71,[22],⟨areaIndex (1,2,5),true,(78609/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(78609/500000)⟩, ⟨areaIndex (0,2,5),true,(8443/62500)⟩, ⟨areaIndex (2,5,9),false,(577103/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(618027/1000000)⟩, ⟨areaIndex (0,1,4),false,(671189/1000000)⟩, ⟨areaIndex (0,3,4),false,(344643/500000)⟩,
   ⟨areaIndex (0,1,3),false,(131741/200000)⟩, ⟨areaIndex (4,5,9),true,(422897/1000000)⟩, ⟨areaIndex (1,5,9),true,(331619/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(154963/500000)⟩, ⟨areaIndex (0,3,4),true,(68259/200000)⟩, ⟨areaIndex (0,2,9),false,(116153/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 584, 599, 39, 4],⟨areaIndex (0,1,8),false,(485189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 585, 600, 40, 607, 60],⟨areaIndex (2,4,8),true,(73341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 586, 601, 41, 3, 2, 104],⟨areaIndex (2,5,8),false,(71501/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[557, 69, 80, 92, 14, 509],⟨areaIndex (2,7,9),false,(69003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[56, 574, 86, 93, 35, 581, 50],⟨areaIndex (3,7,9),true,(13507/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[57, 575, 87, 94, 39, 126, 27],⟨areaIndex (4,7,9),true,(9581/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, true⟩,[50, 567, 88, 605, 11, 609],⟨areaIndex (0,3,8),false,(109843/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,7, false⟩,[51, 568, 89, 606, 49, 91],⟨areaIndex (3,7,8),false,(43351/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[52, 569, 90, 607, 39, 574, 3],⟨areaIndex (3,8,9),true,(34719/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[53, 570, 91, 608, 18, 217, 568],⟨areaIndex (5,8,9),false,(394949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[560, 4, 604, 87, 560],⟨areaIndex (0,4,7),false,(136903/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,4,8, true⟩,[561, 5, 605, 88, 610, 48],⟨areaIndex (4,7,8),false,(228677/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(228677/1000000)⟩, ⟨areaIndex (0,4,7),false,(136903/250000)⟩, ⟨areaIndex (5,8,9),false,(394949/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(34719/250000)⟩, ⟨areaIndex (3,7,8),false,(43351/125000)⟩, ⟨areaIndex (0,3,8),false,(109843/250000)⟩,
   ⟨areaIndex (4,7,9),true,(9581/40000)⟩, ⟨areaIndex (3,7,9),true,(13507/100000)⟩, ⟨areaIndex (2,7,9),false,(69003/250000)⟩,
   ⟨areaIndex (2,5,8),false,(71501/125000)⟩, ⟨areaIndex (2,4,8),true,(73341/500000)⟩, ⟨areaIndex (0,1,8),false,(485189/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[562, 34, 48, 611, 18, 15, 32],⟨areaIndex (1,3,8),false,(554357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, true⟩,[563, 35, 49, 612, 567, 134],⟨areaIndex (2,4,8),false,(78803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[17, 63, 599, 601, 20, 24],⟨areaIndex (0,3,7),false,(81821/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, false⟩,[2, 56, 597, 602, 18, 599],⟨areaIndex (1,4,7),false,(182429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[118, 578, 42, 14, 627, 48, 624],⟨areaIndex (0,1,8),true,(97991/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, false⟩,[119, 579, 43, 15, 86, 135, 520],⟨areaIndex (3,8,9),false,(437007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, false⟩,[120, 580, 44, 16, 524, 226],⟨areaIndex (4,8,9),false,(102053/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,9, false⟩,[16, 69, 589, 592, 21, 128],⟨areaIndex (5,7,9),false,(181193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[561, 582, 585, 587, 623, 97, 41],⟨areaIndex (0,7,8),true,(67111/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(67111/500000)⟩, ⟨areaIndex (5,7,9),false,(181193/500000)⟩, ⟨areaIndex (4,8,9),false,(102053/250000)⟩,
   ⟨areaIndex (3,8,9),false,(437007/1000000)⟩, ⟨areaIndex (0,1,8),true,(97991/500000)⟩, ⟨areaIndex (1,4,7),false,(182429/500000)⟩,
   ⟨areaIndex (0,3,7),false,(81821/200000)⟩, ⟨areaIndex (2,4,8),false,(78803/200000)⟩, ⟨areaIndex (1,3,8),false,(554357/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(133853998817/250000000000)⟩, ⟨areaIndex (0,1,4),true,(381973/1000000)⟩, ⟨areaIndex (0,1,8),true,(97991/500000)⟩,
   ⟨areaIndex (0,1,8),false,(485189/1000000)⟩, ⟨areaIndex (0,2,3),true,(157003/500000)⟩, ⟨areaIndex (0,2,3),false,(846283/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,7),true,(22051/200000)⟩,
   ⟨areaIndex (0,2,9),true,(50743/500000)⟩, ⟨areaIndex (0,2,9),false,(116153/250000)⟩, ⟨areaIndex (0,3,5),true,(77053/500000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),false,(81821/200000)⟩,
   ⟨areaIndex (0,3,8),true,(31059/200000)⟩, ⟨areaIndex (0,3,8),false,(109843/250000)⟩, ⟨areaIndex (0,3,9),true,(80267/250000)⟩,
   ⟨areaIndex (0,3,9),false,(749589/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(320221/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(136903/250000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(144593/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(61963/500000)⟩, ⟨areaIndex (0,5,9),true,(154963/500000)⟩,
   ⟨areaIndex (0,7,8),true,(67111/500000)⟩, ⟨areaIndex (0,7,8),false,(361613/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(182309/500000)⟩, ⟨areaIndex (1,2,5),true,(78609/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(306093/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(182429/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(331619/1000000)⟩, ⟨areaIndex (1,5,9),false,(188858753467/200000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(152681/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),true,(6525032493/15625000000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,7),true,(110751/1000000)⟩, ⟨areaIndex (2,3,8),true,(197113/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(847319/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(145769/1000000)⟩, ⟨areaIndex (2,4,7),false,(41213/100000)⟩, ⟨areaIndex (2,4,8),true,(73341/500000)⟩,
   ⟨areaIndex (2,4,8),false,(78803/200000)⟩, ⟨areaIndex (2,4,9),true,(152681/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(301963/1000000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩,
   ⟨areaIndex (2,5,9),false,(577103/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩,
   ⟨areaIndex (2,7,9),false,(69003/250000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(9099967507/15625000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(34451/100000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(4161/25000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(120093/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(43351/125000)⟩, ⟨areaIndex (3,7,9),true,(13507/100000)⟩, ⟨areaIndex (3,7,9),false,(419483/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(34719/250000)⟩, ⟨areaIndex (3,8,9),false,(437007/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(422897/1000000)⟩, ⟨areaIndex (4,5,9),false,(17543/25000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(228677/1000000)⟩, ⟨areaIndex (4,8,9),true,(163457/1000000)⟩, ⟨areaIndex (4,8,9),false,(102053/250000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),false,(181193/500000)⟩, ⟨areaIndex (5,8,9),true,(4161/25000)⟩,
   ⟨areaIndex (5,8,9),false,(394949/1000000)⟩]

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
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmmmppStage2
