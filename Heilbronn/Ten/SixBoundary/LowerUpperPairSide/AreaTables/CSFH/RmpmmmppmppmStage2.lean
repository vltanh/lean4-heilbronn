module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmppmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(649337/1000000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((66991/200000),(164657/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((116383/250000),(881851/1000000)), ((7727/50000),(322443/500000)), ((21133/200000),(686311/1000000)), ((439737/1000000),(448587/500000)), ((755699/1000000),(1)), ((119863/1000000),(586817/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(105174884529/250000000000)⟩, ⟨areaIndex (3,5,9),false,(809856993/1000000000)⟩, ⟨areaIndex (2,7,9),false,(357667875013/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(817878436809/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(310660574287/500000000000)⟩, ⟨areaIndex (2,3,9),false,(440185114551/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(327601777/500000000)⟩, ⟨areaIndex (1,5,9),false,(191265724563/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(43341260431/50000000000)⟩, ⟨areaIndex (1,4,5),false,(164657/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,9),false,(227650373797/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(71728254891/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(15544490549/25000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(218647486501/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(876486774551/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(3213644743/5000000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(675703917831/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(376513129893/500000000000)⟩, ⟨areaIndex (0,1,2),false,(251904445117/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(66991/200000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(10043880559/100000000000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(186031429993/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (105174884529/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (809856993/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (357667875013/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (817878436809/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (310660574287/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (440185114551/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959007739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (327601777/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191265724563/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (43341260431/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (164657/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (227650373797/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (71728254891/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (15544490549/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (218647486501/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (876486774551/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (3213644743/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (675703917831/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (376513129893/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (251904445117/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (66991/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (10043880559/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (186031429993/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 0 7 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 7 0 1 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 7 1 2 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 8 1 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 2 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,7,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,9)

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

def terms30 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,8,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 7 0 1 4 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 9 0 1 4 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 8 1 2 3 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def relation56 : Relation := .fan (0,2,4) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (2,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 7 1 3 4 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,2,4,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 4 3 5 8 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,5,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation64 : Relation := .six 1 8 2 3 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,2,3,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,4,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hbox hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hs,
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[27, 69, 58],⟨areaIndex (0,1,8),false,(61213/125000)⟩⟩, .regular ⟨.polynomial 1,[18, 70, 35],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[19, 71, 66],⟨areaIndex (4,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 2,[59, 58, 35],⟨areaIndex (1,5,9),true,(143219/500000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 55, 53],⟨areaIndex (3,4,7),false,(117301/250000)⟩⟩, .regular ⟨.polynomial 4,[83, 73, 81, 78, 28],⟨areaIndex (0,1,9),true,(12933/125000)⟩⟩,
   .regular ⟨.polynomial 5,[80, 70, 79, 75, 23],⟨areaIndex (0,2,8),true,(127769/1000000)⟩⟩, .regular ⟨.polynomial 6,[85, 68, 82, 70, 35],⟨areaIndex (1,2,5),true,(54653/500000)⟩⟩,
   .regular ⟨.polynomial 7,[60, 57, 59, 58, 15],⟨areaIndex (2,5,7),true,(2921/20000)⟩⟩, .regular ⟨.polynomial 8,[78, 66, 77, 67, 36],⟨areaIndex (4,8,9),true,(66959/500000)⟩⟩,
   .regular ⟨.polynomial 9,[71, 41, 6, 50, 11],⟨areaIndex (1,5,8),true,(10249/100000)⟩⟩, .regular ⟨.polynomial 10,[80, 65, 75, 69, 8],⟨areaIndex (0,1,8),true,(51063/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(51063/500000)⟩, ⟨areaIndex (1,5,8),true,(10249/100000)⟩, ⟨areaIndex (4,8,9),true,(66959/500000)⟩,
   ⟨areaIndex (2,5,7),true,(2921/20000)⟩, ⟨areaIndex (1,2,5),true,(54653/500000)⟩, ⟨areaIndex (0,2,8),true,(127769/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(12933/125000)⟩, ⟨areaIndex (3,4,7),false,(117301/250000)⟩, ⟨areaIndex (1,5,9),true,(143219/500000)⟩,
   ⟨areaIndex (4,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,1,8),false,(61213/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6, 59, 80, 74, 21],⟨areaIndex (0,2,9),true,(107759/1000000)⟩⟩, .regular ⟨.polynomial 12,[81, 43, 78, 3, 11],⟨areaIndex (4,7,9),true,(110923/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[46, 88, 79, 64, 80, 63, 18],⟨areaIndex (0,5,7),true,(36897/250000)⟩⟩, .regular ⟨.polynomial 14,[45, 89, 79, 64, 80, 63, 19],⟨areaIndex (0,7,8),true,(27843/250000)⟩⟩,
   .regular ⟨.polynomial 15,[92, 54, 84, 76, 10, 60, 25],⟨areaIndex (0,3,7),true,(115491/1000000)⟩⟩, .regular ⟨.polynomial 16,[80, 54, 78, 66, 9, 61, 23],⟨areaIndex (1,4,7),true,(150541/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[81, 54, 70, 76, 10, 61, 30],⟨areaIndex (2,4,8),true,(101653/1000000)⟩⟩, .regular ⟨.polynomial 18,[72, 51, 68, 58, 70, 54, 22],⟨areaIndex (3,4,7),true,(47587/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 89, 78],⟨areaIndex (0,1,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 20,[4, 86, 59],⟨areaIndex (0,3,9),true,(301491/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 87, 54],⟨areaIndex (0,5,9),true,(83397/250000)⟩⟩, .regular ⟨.polynomial 22,[7, 88, 53],⟨areaIndex (0,8,9),true,(74343/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(74343/250000)⟩, ⟨areaIndex (0,5,9),true,(83397/250000)⟩, ⟨areaIndex (0,3,9),true,(301491/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(144063/500000)⟩, ⟨areaIndex (3,4,7),true,(47587/500000)⟩, ⟨areaIndex (2,4,8),true,(101653/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(150541/1000000)⟩, ⟨areaIndex (0,3,7),true,(115491/1000000)⟩, ⟨areaIndex (0,7,8),true,(27843/250000)⟩,
   ⟨areaIndex (0,5,7),true,(36897/250000)⟩, ⟨areaIndex (4,7,9),true,(110923/1000000)⟩, ⟨areaIndex (0,2,9),true,(107759/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[82, 13, 60],⟨areaIndex (1,4,5),true,(28849/100000)⟩⟩, .regular ⟨.polynomial 24,[7, 80, 11],⟨areaIndex (1,4,9),true,(11077/31250)⟩⟩,
   .regular ⟨.polynomial 25,[77, 75, 6],⟨areaIndex (2,3,4),true,(140587/500000)⟩⟩, .regular ⟨.polynomial 26,[76, 73, 13],⟨areaIndex (2,4,9),true,(296923/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 74, 60],⟨areaIndex (2,5,9),true,(6641/20000)⟩⟩, .regular ⟨.polynomial 28,[65, 19, 60],⟨areaIndex (4,5,9),true,(159959/500000)⟩⟩,
   .regular ⟨.polynomial 29,[102],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,4,5),false,(703077/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (2,5,9),false,(340041/500000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(13359/20000)⟩⟩,
   .regular ⟨.polynomial 32,[79],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 33,[98],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(13359/20000)⟩,
   ⟨areaIndex (2,5,9),false,(340041/500000)⟩, ⟨areaIndex (2,4,5),false,(703077/1000000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (4,5,9),true,(159959/500000)⟩, ⟨areaIndex (2,5,9),true,(6641/20000)⟩, ⟨areaIndex (2,4,9),true,(296923/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(140587/500000)⟩, ⟨areaIndex (1,4,9),true,(11077/31250)⟩, ⟨areaIndex (1,4,5),true,(28849/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[81],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 34,[89],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[65, 96, 107, 26, 116, 61],⟨areaIndex (0,2,8),false,(621043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[66, 97, 108, 27, 33, 56],⟨areaIndex (0,8,9),false,(623623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[67, 98, 109, 28, 69, 55],⟨areaIndex (1,2,8),false,(19739/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[68, 99, 110, 29, 66, 50],⟨areaIndex (1,8,9),false,(358339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[69, 100, 111, 30, 20, 101, 84],⟨areaIndex (3,8,9),true,(29459/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[70, 101, 112, 31, 111, 17],⟨areaIndex (4,8,9),true,(9019/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[67, 25, 113, 37, 65, 48],⟨areaIndex (2,8,9),false,(138899/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[63, 83, 110, 28, 123, 108, 107],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[63, 2, 22, 115, 25, 40],⟨areaIndex (0,1,8),true,(108281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[7, 77, 112, 31, 119, 90, 89],⟨areaIndex (3,4,7),true,(120737/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(120737/1000000)⟩, ⟨areaIndex (0,1,8),true,(108281/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (2,8,9),false,(138899/250000)⟩, ⟨areaIndex (4,8,9),true,(9019/62500)⟩, ⟨areaIndex (3,8,9),true,(29459/200000)⟩,
   ⟨areaIndex (1,8,9),false,(358339/500000)⟩, ⟨areaIndex (1,2,8),false,(19739/31250)⟩, ⟨areaIndex (0,8,9),false,(623623/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(621043/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[8, 78, 113, 32, 116, 4],⟨areaIndex (4,7,9),true,(25003/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[60, 87, 104, 109, 124, 120, 26],⟨areaIndex (0,5,7),true,(74679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[61, 88, 105, 110, 3, 120, 26],⟨areaIndex (0,7,8),true,(122019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[62, 89, 106, 111, 109, 94, 7],⟨areaIndex (4,7,8),true,(99777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[62, 88, 41, 110, 6, 101, 43],⟨areaIndex (2,7,8),true,(50737/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[63, 89, 42, 111, 113, 5, 94],⟨areaIndex (3,7,8),true,(117463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[61, 6, 103, 105, 132, 131, 33],⟨areaIndex (0,1,7),true,(131803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[62, 7, 104, 106, 19, 116, 30],⟨areaIndex (1,5,7),true,(32677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[63, 8, 105, 107, 19, 101],⟨areaIndex (3,5,7),false,(3977/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[64, 9, 106, 108, 25, 19],⟨areaIndex (4,5,7),false,(546921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[13, 88, 104, 5, 31, 101, 100],⟨areaIndex (3,4,7),true,(62249/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 92, 5, 99, 122, 23, 13],⟨areaIndex (1,2,8),true,(84613/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(84613/500000)⟩, ⟨areaIndex (3,4,7),true,(62249/500000)⟩, ⟨areaIndex (4,5,7),false,(546921/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(3977/6250)⟩, ⟨areaIndex (1,5,7),true,(32677/100000)⟩, ⟨areaIndex (0,1,7),true,(131803/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(117463/1000000)⟩, ⟨areaIndex (2,7,8),true,(50737/500000)⟩, ⟨areaIndex (4,7,8),true,(99777/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(122019/1000000)⟩, ⟨areaIndex (0,5,7),true,(74679/500000)⟩, ⟨areaIndex (4,7,9),true,(25003/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 93, 6, 100, 121, 4],⟨areaIndex (1,5,8),true,(27267/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 94, 9, 97, 40, 136, 6],⟨areaIndex (0,1,8),true,(132777/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 92],⟨areaIndex (0,4,9),true,(699627/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 96],⟨areaIndex (2,3,5),true,(175331/250000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 133, 122],⟨areaIndex (0,1,4),true,(318777/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 130, 97],⟨areaIndex (0,5,9),true,(167679/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 131, 96],⟨areaIndex (0,8,9),true,(308019/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 127, 118],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 40,[126, 7, 104],⟨areaIndex (1,4,5),true,(64467/200000)⟩⟩, .regular ⟨.polynomial 41,[51, 124, 20],⟨areaIndex (1,4,9),true,(92139/250000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 125, 102],⟨areaIndex (1,5,9),true,(51277/100000)⟩⟩, .regular ⟨.polynomial 3,[122, 120, 12],⟨areaIndex (2,3,4),true,(155249/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(155249/500000)⟩, ⟨areaIndex (1,5,9),true,(51277/100000)⟩, ⟨areaIndex (1,4,9),true,(92139/250000)⟩,
   ⟨areaIndex (1,4,5),true,(64467/200000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(308019/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(167679/500000)⟩, ⟨areaIndex (0,1,4),true,(318777/1000000)⟩, ⟨areaIndex (2,3,5),true,(175331/250000)⟩,
   ⟨areaIndex (0,4,9),true,(699627/1000000)⟩, ⟨areaIndex (0,1,8),true,(132777/1000000)⟩, ⟨areaIndex (1,5,8),true,(27267/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[121, 118, 23],⟨areaIndex (2,4,9),true,(62203/200000)⟩⟩, .regular ⟨.polynomial 43,[113, 19, 106],⟨areaIndex (3,5,7),true,(303463/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[114, 31, 105],⟨areaIndex (3,5,9),true,(66659/200000)⟩⟩, .regular ⟨.polynomial 45,[111, 23, 108],⟨areaIndex (4,5,7),true,(285777/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[112, 32, 107],⟨areaIndex (4,5,9),true,(5161/15625)⟩⟩, .regular ⟨.polynomial 4,[155, 14, 12, 64, 100],⟨areaIndex (0,1,9),true,(14209/125000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 127, 129, 128, 85],⟨areaIndex (2,5,7),true,(14709/100000)⟩⟩, .regular ⟨.polynomial 8,[148, 9, 16, 137, 106],⟨areaIndex (4,8,9),true,(73509/500000)⟩⟩,
   .regular ⟨.polynomial 47,[155, 16, 151, 44, 92],⟨areaIndex (0,2,5),true,(36121/250000)⟩⟩, .regular ⟨.polynomial 48,[17, 114, 2, 121, 24],⟨areaIndex (2,5,8),true,(61999/500000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 9, 19, 144, 91],⟨areaIndex (0,2,9),true,(57923/500000)⟩⟩, .regular ⟨.polynomial 12,[20, 113, 148, 3, 43],⟨areaIndex (4,7,9),true,(63129/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(63129/500000)⟩, ⟨areaIndex (0,2,9),true,(57923/500000)⟩, ⟨areaIndex (2,5,8),true,(61999/500000)⟩,
   ⟨areaIndex (0,2,5),true,(36121/250000)⟩, ⟨areaIndex (4,8,9),true,(73509/500000)⟩, ⟨areaIndex (2,5,7),true,(14709/100000)⟩,
   ⟨areaIndex (0,1,9),true,(14209/125000)⟩, ⟨areaIndex (4,5,9),true,(5161/15625)⟩, ⟨areaIndex (4,5,7),true,(285777/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(66659/200000)⟩, ⟨areaIndex (3,5,7),true,(303463/1000000)⟩, ⟨areaIndex (2,4,9),true,(62203/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[116, 158, 149, 134, 18, 133, 88],⟨areaIndex (0,5,7),true,(156023/1000000)⟩⟩, .regular ⟨.polynomial 49,[20, 131, 22, 39, 7, 134, 94],⟨areaIndex (0,2,7),true,(69597/500000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 124, 23, 146, 8, 27, 95],⟨areaIndex (0,3,7),true,(31397/250000)⟩⟩, .regular ⟨.polynomial 16,[19, 11, 148, 136, 51, 28, 50],⟨areaIndex (1,4,7),true,(19527/100000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 124, 24, 146, 52, 131, 100],⟨areaIndex (2,4,8),true,(120343/1000000)⟩⟩, .regular ⟨.polynomial 50,[24, 120, 147, 23, 158, 18, 55],⟨areaIndex (0,1,8),true,(16247/100000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 122, 139, 15, 141, 13, 57],⟨areaIndex (3,4,7),true,(66603/500000)⟩⟩, .regular ⟨.polynomial 51,[23, 124, 152, 38, 55, 37, 54],⟨areaIndex (1,7,8),true,(67399/500000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 161, 150],⟨areaIndex (0,1,4),true,(34847/100000)⟩⟩, .regular ⟨.polynomial 20,[6, 158, 131],⟨areaIndex (0,3,9),true,(77897/250000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 159, 126],⟨areaIndex (0,5,9),true,(342023/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 150, 11],⟨areaIndex (1,4,9),true,(6477/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(6477/15625)⟩, ⟨areaIndex (0,5,9),true,(342023/1000000)⟩, ⟨areaIndex (0,3,9),true,(77897/250000)⟩,
   ⟨areaIndex (0,1,4),true,(34847/100000)⟩, ⟨areaIndex (1,7,8),true,(67399/500000)⟩, ⟨areaIndex (3,4,7),true,(66603/500000)⟩,
   ⟨areaIndex (0,1,8),true,(16247/100000)⟩, ⟨areaIndex (2,4,8),true,(120343/1000000)⟩, ⟨areaIndex (1,4,7),true,(19527/100000)⟩,
   ⟨areaIndex (0,3,7),true,(31397/250000)⟩, ⟨areaIndex (0,2,7),true,(69597/500000)⟩, ⟨areaIndex (0,5,7),true,(156023/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 52,[4, 151, 126],⟨areaIndex (1,8,9),true,(160399/500000)⟩⟩, .regular ⟨.polynomial 25,[148, 146, 6],⟨areaIndex (2,3,4),true,(159603/500000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 16, 134],⟨areaIndex (2,4,5),true,(337341/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 145, 131],⟨areaIndex (2,5,9),true,(33309/100000)⟩⟩,
   .regular ⟨.polynomial 28,[136, 20, 131],⟨areaIndex (4,5,9),true,(166509/500000)⟩⟩, .regular ⟨.polynomial 54,[8],⟨areaIndex (1,3,4),false,(65153/100000)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(333491/500000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (4,5,9),false,(66691/100000)⟩⟩,
   .regular ⟨.polynomial 33,[36],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 34,[41],⟨areaIndex (3,4,5),false,(74669/250000)⟩⟩,
   .regular ⟨.polynomial 55,[8],⟨areaIndex (2,4,5),false,(340397/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[134, 165, 176, 17, 29, 124],⟨areaIndex (0,8,9),false,(311109/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(311109/500000)⟩, ⟨areaIndex (2,4,5),false,(340397/500000)⟩, ⟨areaIndex (3,4,5),false,(74669/250000)⟩,
   ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (4,5,9),false,(66691/100000)⟩, ⟨areaIndex (2,5,9),false,(333491/500000)⟩,
   ⟨areaIndex (1,3,4),false,(65153/100000)⟩, ⟨areaIndex (4,5,9),true,(166509/500000)⟩, ⟨areaIndex (2,5,9),true,(33309/100000)⟩,
   ⟨areaIndex (2,4,5),true,(337341/1000000)⟩, ⟨areaIndex (2,3,4),true,(159603/500000)⟩, ⟨areaIndex (1,8,9),true,(160399/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[135, 166, 177, 18, 22, 62, 157],⟨areaIndex (2,7,8),true,(51191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[136, 167, 178, 19, 15, 168, 151],⟨areaIndex (3,8,9),true,(29737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[137, 168, 179, 20, 47, 14],⟨areaIndex (4,8,9),true,(30669/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[129, 149, 176, 24, 189, 43, 173],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 142, 177, 61, 49, 1],⟨areaIndex (4,7,9),true,(127489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[124, 151, 168, 173, 23, 183, 46],⟨areaIndex (0,7,8),true,(16323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[125, 152, 169, 174, 172, 157, 3],⟨areaIndex (4,7,8),true,(25243/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[125, 151, 54, 173, 175, 24, 41],⟨areaIndex (3,7,8),true,(15429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[123, 25, 165, 167, 11, 177, 47],⟨areaIndex (1,5,7),true,(34731/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[124, 26, 166, 168, 53, 18],⟨areaIndex (2,5,7),true,(36857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[125, 27, 167, 169, 11, 12],⟨areaIndex (4,5,7),false,(132481/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[123, 6, 165, 168, 59, 177, 22],⟨areaIndex (1,7,8),true,(142737/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(142737/1000000)⟩, ⟨areaIndex (4,5,7),false,(132481/250000)⟩, ⟨areaIndex (2,5,7),true,(36857/250000)⟩,
   ⟨areaIndex (1,5,7),true,(34731/100000)⟩, ⟨areaIndex (3,7,8),true,(15429/125000)⟩, ⟨areaIndex (4,7,8),true,(25243/250000)⟩,
   ⟨areaIndex (0,7,8),true,(16323/125000)⟩, ⟨areaIndex (4,7,9),true,(127489/1000000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩,
   ⟨areaIndex (4,8,9),true,(30669/200000)⟩, ⟨areaIndex (3,8,9),true,(29737/200000)⟩, ⟨areaIndex (2,7,8),true,(51191/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[63, 153, 4, 160, 52, 15, 8],⟨areaIndex (1,2,8),true,(179953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[64, 154, 5, 161, 182, 4],⟨areaIndex (1,5,8),true,(139337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[65, 155, 6, 162, 58, 4],⟨areaIndex (2,5,8),true,(124047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 156, 8, 159, 197, 42, 37],⟨areaIndex (0,2,8),true,(181069/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 154],⟨areaIndex (0,4,9),true,(350411/500000)⟩⟩, .regular ⟨.polynomial 36,[16, 158],⟨areaIndex (2,3,5),true,(87779/125000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 195, 37],⟨areaIndex (0,2,4),true,(98603/250000)⟩⟩, .regular ⟨.polynomial 38,[13, 192, 157],⟨areaIndex (0,8,9),true,(39573/125000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 188, 179],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 40,[187, 7, 165],⟨areaIndex (1,4,5),true,(325337/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[42, 185, 17],⟨areaIndex (1,4,9),true,(415759/1000000)⟩⟩, .regular ⟨.polynomial 2,[14, 186, 163],⟨areaIndex (1,5,9),true,(53331/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(53331/100000)⟩, ⟨areaIndex (1,4,9),true,(415759/1000000)⟩, ⟨areaIndex (1,4,5),true,(325337/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,8,9),true,(39573/125000)⟩, ⟨areaIndex (0,2,4),true,(98603/250000)⟩,
   ⟨areaIndex (2,3,5),true,(87779/125000)⟩, ⟨areaIndex (0,4,9),true,(350411/500000)⟩, ⟨areaIndex (0,2,8),true,(181069/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(124047/1000000)⟩, ⟨areaIndex (1,5,8),true,(139337/1000000)⟩, ⟨areaIndex (1,2,8),true,(179953/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 57,[12, 187, 162],⟨areaIndex (1,8,9),true,(328737/1000000)⟩⟩, .regular ⟨.polynomial 58,[44, 10, 169],⟨areaIndex (2,4,5),true,(33739/100000)⟩⟩,
   .regular ⟨.polynomial 42,[183, 180, 21],⟨areaIndex (2,4,9),true,(313489/1000000)⟩⟩, .regular ⟨.polynomial 43,[175, 19, 168],⟨areaIndex (3,5,7),true,(38679/125000)⟩⟩,
   .regular ⟨.polynomial 44,[176, 26, 167],⟨areaIndex (3,5,9),true,(66937/200000)⟩⟩, .regular ⟨.polynomial 45,[173, 22, 170],⟨areaIndex (4,5,7),true,(71743/250000)⟩⟩,
   .regular ⟨.polynomial 46,[174, 27, 169],⟨areaIndex (4,5,9),true,(67869/200000)⟩⟩, .regular ⟨.polynomial 4,[217, 14, 46, 56, 162],⟨areaIndex (0,1,9),true,(120679/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[209, 9, 15, 198, 167],⟨areaIndex (4,8,9),true,(153679/1000000)⟩⟩, .regular ⟨.polynomial 47,[216, 15, 212, 36, 153],⟨areaIndex (0,2,5),true,(150761/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 7, 17, 204, 151],⟨areaIndex (0,2,9),true,(118833/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 173, 208, 2, 35],⟨areaIndex (4,7,9),true,(63859/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(63859/500000)⟩, ⟨areaIndex (0,2,9),true,(118833/1000000)⟩, ⟨areaIndex (0,2,5),true,(150761/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(153679/1000000)⟩, ⟨areaIndex (0,1,9),true,(120679/1000000)⟩, ⟨areaIndex (4,5,9),true,(67869/200000)⟩,
   ⟨areaIndex (4,5,7),true,(71743/250000)⟩, ⟨areaIndex (3,5,9),true,(66937/200000)⟩, ⟨areaIndex (3,5,7),true,(38679/125000)⟩,
   ⟨areaIndex (2,4,9),true,(313489/1000000)⟩, ⟨areaIndex (2,4,5),true,(33739/100000)⟩, ⟨areaIndex (1,8,9),true,(328737/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[176, 17, 209, 10, 49, 193, 148],⟨areaIndex (0,5,7),true,(160731/1000000)⟩⟩, .regular ⟨.polynomial 49,[52, 191, 20, 33, 5, 194, 154],⟨areaIndex (0,2,7),true,(14539/100000)⟩⟩,
   .regular ⟨.polynomial 59,[191, 34, 16, 197, 207, 195, 44],⟨areaIndex (2,5,7),true,(14973/100000)⟩⟩, .regular ⟨.polynomial 15,[54, 185, 22, 207, 7, 56, 156],⟨areaIndex (0,3,7),true,(131121/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 10, 209, 197, 43, 57, 111],⟨areaIndex (1,4,7),true,(101197/500000)⟩⟩, .regular ⟨.polynomial 17,[20, 185, 23, 207, 44, 192, 161],⟨areaIndex (2,4,8),true,(7671/62500)⟩⟩,
   .regular ⟨.polynomial 50,[57, 181, 208, 55, 219, 18, 46],⟨areaIndex (0,1,8),true,(85329/500000)⟩⟩, .regular ⟨.polynomial 18,[53, 183, 200, 14, 202, 12, 48],⟨areaIndex (3,4,7),true,(13849/100000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 221, 210],⟨areaIndex (0,1,4),true,(178329/500000)⟩⟩, .regular ⟨.polynomial 60,[29, 222, 3],⟨areaIndex (0,2,4),true,(79361/200000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 219, 192],⟨areaIndex (0,3,9),true,(317121/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 220, 187],⟨areaIndex (0,5,9),true,(346731/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(346731/1000000)⟩, ⟨areaIndex (0,3,9),true,(317121/1000000)⟩, ⟨areaIndex (0,2,4),true,(79361/200000)⟩,
   ⟨areaIndex (0,1,4),true,(178329/500000)⟩, ⟨areaIndex (3,4,7),true,(13849/100000)⟩, ⟨areaIndex (0,1,8),true,(85329/500000)⟩,
   ⟨areaIndex (2,4,8),true,(7671/62500)⟩, ⟨areaIndex (1,4,7),true,(101197/500000)⟩, ⟨areaIndex (0,3,7),true,(131121/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(14973/100000)⟩, ⟨areaIndex (0,2,7),true,(14539/100000)⟩, ⟨areaIndex (0,5,7),true,(160731/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 24,[7, 211, 12],⟨areaIndex (1,4,9),true,(52889/125000)⟩⟩, .regular ⟨.polynomial 25,[208, 206, 5],⟨areaIndex (2,3,4),true,(32449/100000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 204, 190],⟨areaIndex (2,5,9),true,(33573/100000)⟩⟩, .regular ⟨.polynomial 28,[195, 18, 190],⟨areaIndex (4,5,9),true,(339679/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7],⟨areaIndex (1,3,4),false,(321671/500000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(660321/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (4,5,9),false,(66427/100000)⟩⟩, .regular ⟨.polynomial 33,[34],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 34,[38],⟨areaIndex (3,4,5),false,(37221/125000)⟩⟩, .regular ⟨.polynomial 55,[7],⟨areaIndex (2,4,5),false,(67551/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[193, 224, 235, 15, 26, 183],⟨areaIndex (0,8,9),false,(310627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[194, 225, 236, 16, 21, 55, 216],⟨areaIndex (2,7,8),true,(12949/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(12949/125000)⟩, ⟨areaIndex (0,8,9),false,(310627/500000)⟩, ⟨areaIndex (2,4,5),false,(67551/100000)⟩,
   ⟨areaIndex (3,4,5),false,(37221/125000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩, ⟨areaIndex (4,5,9),false,(66427/100000)⟩,
   ⟨areaIndex (2,5,9),false,(660321/1000000)⟩, ⟨areaIndex (1,3,4),false,(321671/500000)⟩, ⟨areaIndex (4,5,9),true,(339679/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(33573/100000)⟩, ⟨areaIndex (2,3,4),true,(32449/100000)⟩, ⟨areaIndex (1,4,9),true,(52889/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[195, 226, 237, 17, 13, 227, 210],⟨areaIndex (3,8,9),true,(74723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[196, 227, 238, 18, 44, 12],⟨areaIndex (4,8,9),true,(154691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[188, 208, 235, 22, 248, 41, 232],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 201, 236, 57, 46, 1],⟨areaIndex (4,7,9),true,(128067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[183, 210, 227, 232, 21, 242, 44],⟨areaIndex (0,7,8),true,(66399/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[184, 211, 228, 233, 231, 216, 3],⟨areaIndex (4,7,8),true,(2023/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[184, 210, 52, 232, 234, 22, 38],⟨areaIndex (3,7,8),true,(125147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[182, 23, 224, 226, 11, 236, 45],⟨areaIndex (1,5,7),true,(87399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[183, 24, 225, 227, 10, 11],⟨areaIndex (4,5,7),false,(526011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[181, 5, 223, 226, 56, 235, 44],⟨areaIndex (1,7,8),true,(4569/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[121, 211, 3, 218, 49, 14, 7],⟨areaIndex (1,2,8),true,(181539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[122, 212, 4, 219, 240, 3],⟨areaIndex (1,5,8),true,(17459/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(17459/125000)⟩, ⟨areaIndex (1,2,8),true,(181539/1000000)⟩, ⟨areaIndex (1,7,8),true,(4569/31250)⟩,
   ⟨areaIndex (4,5,7),false,(526011/1000000)⟩, ⟨areaIndex (1,5,7),true,(87399/250000)⟩, ⟨areaIndex (3,7,8),true,(125147/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2023/20000)⟩, ⟨areaIndex (0,7,8),true,(66399/500000)⟩, ⟨areaIndex (4,7,9),true,(128067/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (4,8,9),true,(154691/1000000)⟩, ⟨areaIndex (3,8,9),true,(74723/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[123, 213, 5, 220, 54, 33],⟨areaIndex (2,5,8),true,(31129/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 214, 7, 217, 27, 39, 35],⟨areaIndex (0,2,8),true,(190873/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 212],⟨areaIndex (0,4,9),true,(701/1000)⟩⟩, .regular ⟨.polynomial 36,[15, 216],⟨areaIndex (2,3,5),true,(351721/500000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 253, 34],⟨areaIndex (0,2,4),true,(406609/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 250, 215],⟨areaIndex (0,8,9),true,(159399/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 246, 237],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 40,[245, 7, 223],⟨areaIndex (1,4,5),true,(40709/125000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 243, 16],⟨areaIndex (1,4,9),true,(423461/1000000)⟩⟩, .regular ⟨.polynomial 2,[13, 244, 221],⟨areaIndex (1,5,9),true,(133899/250000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 245, 220],⟨areaIndex (1,8,9),true,(20763/62500)⟩⟩, .regular ⟨.polynomial 58,[41, 10, 227],⟨areaIndex (2,4,5),true,(85063/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(85063/250000)⟩, ⟨areaIndex (1,8,9),true,(20763/62500)⟩, ⟨areaIndex (1,5,9),true,(133899/250000)⟩,
   ⟨areaIndex (1,4,9),true,(423461/1000000)⟩, ⟨areaIndex (1,4,5),true,(40709/125000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(159399/500000)⟩, ⟨areaIndex (0,2,4),true,(406609/1000000)⟩, ⟨areaIndex (2,3,5),true,(351721/500000)⟩,
   ⟨areaIndex (0,4,9),true,(701/1000)⟩, ⟨areaIndex (0,2,8),true,(190873/1000000)⟩, ⟨areaIndex (2,5,8),true,(31129/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[241, 238, 20],⟨areaIndex (2,4,9),true,(314067/1000000)⟩⟩, .regular ⟨.polynomial 43,[233, 18, 226],⟨areaIndex (3,5,7),true,(311147/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[234, 25, 225],⟨areaIndex (3,5,9),true,(167723/500000)⟩⟩, .regular ⟨.polynomial 45,[231, 21, 228],⟨areaIndex (4,5,7),true,(5743/20000)⟩⟩,
   .regular ⟨.polynomial 46,[232, 26, 227],⟨areaIndex (4,5,9),true,(340691/1000000)⟩⟩, .regular ⟨.polynomial 4,[275, 14, 44, 54, 220],⟨areaIndex (0,1,9),true,(123001/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[267, 9, 15, 256, 225],⟨areaIndex (4,8,9),true,(38691/250000)⟩⟩, .regular ⟨.polynomial 47,[274, 15, 270, 35, 211],⟨areaIndex (0,2,5),true,(75803/500000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 7, 17, 262, 209],⟨areaIndex (0,2,9),true,(59887/500000)⟩⟩, .regular ⟨.polynomial 12,[18, 231, 266, 2, 34],⟨areaIndex (4,7,9),true,(25621/200000)⟩⟩,
   .regular ⟨.polynomial 13,[234, 17, 267, 10, 46, 251, 206],⟨areaIndex (0,5,7),true,(163689/1000000)⟩⟩, .regular ⟨.polynomial 49,[50, 249, 20, 32, 5, 252, 212],⟨areaIndex (0,2,7),true,(14679/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(14679/100000)⟩, ⟨areaIndex (0,5,7),true,(163689/1000000)⟩, ⟨areaIndex (4,7,9),true,(25621/200000)⟩,
   ⟨areaIndex (0,2,9),true,(59887/500000)⟩, ⟨areaIndex (0,2,5),true,(75803/500000)⟩, ⟨areaIndex (4,8,9),true,(38691/250000)⟩,
   ⟨areaIndex (0,1,9),true,(123001/1000000)⟩, ⟨areaIndex (4,5,9),true,(340691/1000000)⟩, ⟨areaIndex (4,5,7),true,(5743/20000)⟩,
   ⟨areaIndex (3,5,9),true,(167723/500000)⟩, ⟨areaIndex (3,5,7),true,(311147/1000000)⟩, ⟨areaIndex (2,4,9),true,(314067/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 59,[249, 33, 16, 255, 265, 253, 43],⟨areaIndex (2,5,7),true,(151729/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 243, 22, 265, 7, 53, 214],⟨areaIndex (0,3,7),true,(213/1600)⟩⟩,
   .regular ⟨.polynomial 16,[19, 10, 267, 255, 42, 54, 169],⟨areaIndex (1,4,7),true,(204701/1000000)⟩⟩, .regular ⟨.polynomial 17,[20, 243, 23, 265, 43, 250, 219],⟨areaIndex (2,4,8),true,(123123/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[55, 239, 266, 52, 277, 18, 45],⟨areaIndex (0,1,8),true,(86731/500000)⟩⟩, .regular ⟨.polynomial 18,[51, 241, 258, 14, 260, 12, 47],⟨areaIndex (3,4,7),true,(2202/15625)⟩⟩,
   .regular ⟨.polynomial 19,[1, 279, 268],⟨areaIndex (0,1,4),true,(179731/500000)⟩⟩, .regular ⟨.polynomial 60,[29, 280, 3],⟨areaIndex (0,2,4),true,(101749/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 277, 250],⟨areaIndex (0,3,9),true,(2553/8000)⟩⟩, .regular ⟨.polynomial 21,[10, 278, 245],⟨areaIndex (0,5,9),true,(349689/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 269, 12],⟨areaIndex (1,4,9),true,(212903/500000)⟩⟩, .regular ⟨.polynomial 25,[266, 264, 5],⟨areaIndex (2,3,4),true,(20433/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(20433/62500)⟩, ⟨areaIndex (1,4,9),true,(212903/500000)⟩, ⟨areaIndex (0,5,9),true,(349689/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(2553/8000)⟩, ⟨areaIndex (0,2,4),true,(101749/250000)⟩, ⟨areaIndex (0,1,4),true,(179731/500000)⟩,
   ⟨areaIndex (3,4,7),true,(2202/15625)⟩, ⟨areaIndex (0,1,8),true,(86731/500000)⟩, ⟨areaIndex (2,4,8),true,(123123/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(204701/1000000)⟩, ⟨areaIndex (0,3,7),true,(213/1600)⟩, ⟨areaIndex (2,5,7),true,(151729/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[11, 262, 248],⟨areaIndex (2,5,9),true,(337729/1000000)⟩⟩, .regular ⟨.polynomial 28,[253, 18, 248],⟨areaIndex (4,5,9),true,(85191/250000)⟩⟩,
   .regular ⟨.polynomial 54,[7],⟨areaIndex (1,3,4),false,(320269/500000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(164809/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (4,5,9),false,(662271/1000000)⟩⟩, .regular ⟨.polynomial 33,[34],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[38],⟨areaIndex (3,4,5),false,(148279/500000)⟩⟩, .regular ⟨.polynomial 55,[7],⟨areaIndex (2,4,5),false,(42067/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[251, 282, 293, 15, 26, 241],⟨areaIndex (0,8,9),false,(310467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[252, 283, 294, 16, 21, 54, 274],⟨areaIndex (2,7,8),true,(103827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[253, 284, 295, 17, 13, 285, 268],⟨areaIndex (3,8,9),true,(74861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[254, 285, 296, 18, 44, 12],⟨areaIndex (4,8,9),true,(155087/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(155087/1000000)⟩, ⟨areaIndex (3,8,9),true,(74861/500000)⟩, ⟨areaIndex (2,7,8),true,(103827/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(310467/500000)⟩, ⟨areaIndex (2,4,5),false,(42067/62500)⟩, ⟨areaIndex (3,4,5),false,(148279/500000)⟩,
   ⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (4,5,9),false,(662271/1000000)⟩, ⟨areaIndex (2,5,9),false,(164809/250000)⟩,
   ⟨areaIndex (1,3,4),false,(320269/500000)⟩, ⟨areaIndex (4,5,9),true,(85191/250000)⟩, ⟨areaIndex (2,5,9),true,(337729/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[246, 266, 293, 22, 306, 41, 290],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[4, 259, 294, 56, 46, 1],⟨areaIndex (4,7,9),true,(128219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[241, 268, 285, 290, 21, 300, 44],⟨areaIndex (0,7,8),true,(133461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[242, 269, 286, 291, 289, 274, 3],⟨areaIndex (4,7,8),true,(50601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[242, 268, 52, 290, 292, 22, 38],⟨areaIndex (3,7,8),true,(125773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[240, 23, 282, 284, 11, 294, 45],⟨areaIndex (1,5,7),true,(43733/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[241, 24, 283, 285, 10, 11],⟨areaIndex (4,5,7),false,(262047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[239, 5, 281, 284, 56, 293, 44],⟨areaIndex (1,7,8),true,(36769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[179, 269, 3, 276, 49, 14, 7],⟨areaIndex (1,2,8),true,(181851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[180, 270, 4, 277, 298, 3],⟨areaIndex (1,5,8),true,(139711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[181, 271, 5, 278, 54, 33],⟨areaIndex (2,5,8),true,(24997/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 272, 7, 275, 27, 39, 35],⟨areaIndex (0,2,8),true,(193893/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(193893/1000000)⟩, ⟨areaIndex (2,5,8),true,(24997/200000)⟩, ⟨areaIndex (1,5,8),true,(139711/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(181851/1000000)⟩, ⟨areaIndex (1,7,8),true,(36769/250000)⟩, ⟨areaIndex (4,5,7),false,(262047/500000)⟩,
   ⟨areaIndex (1,5,7),true,(43733/125000)⟩, ⟨areaIndex (3,7,8),true,(125773/1000000)⟩, ⟨areaIndex (4,7,8),true,(50601/500000)⟩,
   ⟨areaIndex (0,7,8),true,(133461/1000000)⟩, ⟨areaIndex (4,7,9),true,(128219/1000000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[8, 270],⟨areaIndex (0,4,9),true,(175263/250000)⟩⟩, .regular ⟨.polynomial 36,[15, 274],⟨areaIndex (2,3,5),true,(703677/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 311, 34],⟨areaIndex (0,2,4),true,(12813/31250)⟩⟩, .regular ⟨.polynomial 38,[12, 308, 273],⟨areaIndex (0,8,9),true,(319461/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 304, 295],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 40,[303, 7, 281],⟨areaIndex (1,4,5),true,(325711/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 301, 16],⟨areaIndex (1,4,9),true,(1331/3125)⟩⟩, .regular ⟨.polynomial 2,[13, 302, 279],⟨areaIndex (1,5,9),true,(66983/125000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 303, 278],⟨areaIndex (1,8,9),true,(83269/250000)⟩⟩, .regular ⟨.polynomial 58,[41, 10, 285],⟨areaIndex (2,4,5),true,(85277/250000)⟩⟩,
   .regular ⟨.polynomial 42,[299, 296, 20],⟨areaIndex (2,4,9),true,(314219/1000000)⟩⟩, .regular ⟨.polynomial 43,[291, 18, 284],⟨areaIndex (3,5,7),true,(311773/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(311773/1000000)⟩, ⟨areaIndex (2,4,9),true,(314219/1000000)⟩, ⟨areaIndex (2,4,5),true,(85277/250000)⟩,
   ⟨areaIndex (1,8,9),true,(83269/250000)⟩, ⟨areaIndex (1,5,9),true,(66983/125000)⟩, ⟨areaIndex (1,4,9),true,(1331/3125)⟩,
   ⟨areaIndex (1,4,5),true,(325711/1000000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(319461/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(12813/31250)⟩, ⟨areaIndex (2,3,5),true,(703677/1000000)⟩, ⟨areaIndex (0,4,9),true,(175263/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[292, 25, 283],⟨areaIndex (3,5,9),true,(167861/500000)⟩⟩, .regular ⟨.polynomial 45,[289, 21, 286],⟨areaIndex (4,5,7),true,(143601/500000)⟩⟩,
   .regular ⟨.polynomial 46,[290, 26, 285],⟨areaIndex (4,5,9),true,(341087/1000000)⟩⟩, .regular ⟨.polynomial 4,[333, 14, 44, 54, 278],⟨areaIndex (0,1,9),true,(61887/500000)⟩⟩,
   .regular ⟨.polynomial 8,[325, 9, 15, 314, 283],⟨areaIndex (4,8,9),true,(155109/1000000)⟩⟩, .regular ⟨.polynomial 47,[332, 15, 328, 35, 269],⟨areaIndex (0,2,5),true,(30343/200000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 7, 17, 320, 267],⟨areaIndex (0,2,9),true,(120081/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 289, 324, 2, 34],⟨areaIndex (4,7,9),true,(12823/100000)⟩⟩,
   .regular ⟨.polynomial 13,[292, 17, 325, 10, 46, 309, 264],⟨areaIndex (0,5,7),true,(16477/100000)⟩⟩, .regular ⟨.polynomial 61,[301, 10, 292, 45, 8, 53, 37],⟨areaIndex (3,8,9),true,(150001/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[51, 308, 21, 33, 6, 311, 271],⟨areaIndex (0,2,7),true,(14721/100000)⟩⟩, .regular ⟨.polynomial 59,[308, 34, 17, 314, 324, 312, 44],⟨areaIndex (2,5,7),true,(38101/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(38101/250000)⟩, ⟨areaIndex (0,2,7),true,(14721/100000)⟩, ⟨areaIndex (3,8,9),true,(150001/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(16477/100000)⟩, ⟨areaIndex (4,7,9),true,(12823/100000)⟩, ⟨areaIndex (0,2,9),true,(120081/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(30343/200000)⟩, ⟨areaIndex (4,8,9),true,(155109/1000000)⟩, ⟨areaIndex (0,1,9),true,(61887/500000)⟩,
   ⟨areaIndex (4,5,9),true,(341087/1000000)⟩, ⟨areaIndex (4,5,7),true,(143601/500000)⟩, ⟨areaIndex (3,5,9),true,(167861/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[53, 302, 23, 324, 8, 54, 273],⟨areaIndex (0,3,7),true,(133903/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 11, 326, 314, 43, 55, 228],⟨areaIndex (1,4,7),true,(205593/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 302, 24, 324, 44, 309, 278],⟨areaIndex (2,4,8),true,(123177/1000000)⟩⟩, .regular ⟨.polynomial 50,[56, 298, 325, 53, 336, 19, 46],⟨areaIndex (0,1,8),true,(10927/62500)⟩⟩,
   .regular ⟨.polynomial 18,[52, 300, 317, 15, 319, 13, 48],⟨areaIndex (3,4,7),true,(141599/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 338, 327],⟨areaIndex (0,1,4),true,(5638/15625)⟩⟩,
   .regular ⟨.polynomial 60,[30, 339, 3],⟨areaIndex (0,2,4),true,(41007/100000)⟩⟩, .regular ⟨.polynomial 21,[10, 336, 303],⟨areaIndex (0,5,9),true,(35077/100000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 327, 12],⟨areaIndex (1,4,9),true,(426823/1000000)⟩⟩, .regular ⟨.polynomial 25,[324, 322, 4],⟨areaIndex (2,3,4),true,(327599/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 320, 306],⟨areaIndex (2,5,9),true,(84601/250000)⟩⟩, .regular ⟨.polynomial 62,[315, 13, 306],⟨areaIndex (3,5,9),true,(336001/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(336001/1000000)⟩, ⟨areaIndex (2,5,9),true,(84601/250000)⟩, ⟨areaIndex (2,3,4),true,(327599/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(426823/1000000)⟩, ⟨areaIndex (0,5,9),true,(35077/100000)⟩, ⟨areaIndex (0,2,4),true,(41007/100000)⟩,
   ⟨areaIndex (0,1,4),true,(5638/15625)⟩, ⟨areaIndex (3,4,7),true,(141599/1000000)⟩, ⟨areaIndex (0,1,8),true,(10927/62500)⟩,
   ⟨areaIndex (2,4,8),true,(123177/1000000)⟩, ⟨areaIndex (1,4,7),true,(205593/1000000)⟩, ⟨areaIndex (0,3,7),true,(133903/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[312, 19, 307],⟨areaIndex (4,5,9),true,(341109/1000000)⟩⟩, .regular ⟨.polynomial 54,[7],⟨areaIndex (1,3,4),false,(9987/15625)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(658891/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(165399/250000)⟩⟩,
   .regular ⟨.polynomial 33,[35],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 34,[39],⟨areaIndex (3,4,5),false,(296323/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8],⟨areaIndex (2,4,5),false,(672401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[310, 341, 352, 15, 27, 300],⟨areaIndex (0,8,9),false,(155207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[311, 342, 353, 16, 21, 55, 333],⟨areaIndex (2,7,8),true,(10389/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[312, 343, 354, 17, 44, 12],⟨areaIndex (4,8,9),true,(77617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[304, 324, 351, 21, 364, 41, 348],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 317, 352, 56, 46, 1],⟨areaIndex (4,7,9),true,(128271/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(128271/1000000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (4,8,9),true,(77617/500000)⟩,
   ⟨areaIndex (2,7,8),true,(10389/100000)⟩, ⟨areaIndex (0,8,9),false,(155207/250000)⟩, ⟨areaIndex (2,4,5),false,(672401/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(296323/1000000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩, ⟨areaIndex (4,5,9),false,(165399/250000)⟩,
   ⟨areaIndex (2,5,9),false,(658891/1000000)⟩, ⟨areaIndex (1,3,4),false,(9987/15625)⟩, ⟨areaIndex (4,5,9),true,(341109/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[299, 326, 343, 348, 20, 358, 44],⟨areaIndex (0,7,8),true,(133729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[300, 327, 344, 349, 347, 332, 3],⟨areaIndex (4,7,8),true,(101221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[300, 326, 52, 348, 350, 21, 38],⟨areaIndex (3,7,8),true,(3149/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[298, 22, 340, 342, 10, 352, 45],⟨areaIndex (1,5,7),true,(69979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[299, 23, 341, 343, 9, 10],⟨areaIndex (4,5,7),false,(26179/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[297, 5, 339, 342, 56, 351, 44],⟨areaIndex (1,7,8),true,(73639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[237, 327, 3, 334, 49, 13, 7],⟨areaIndex (1,2,8),true,(1137/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[238, 328, 4, 335, 356, 3],⟨areaIndex (1,5,8),true,(27943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[239, 329, 5, 336, 54, 32],⟨areaIndex (2,5,8),true,(62559/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 330, 7, 333, 26, 39, 34],⟨areaIndex (0,2,8),true,(19477/100000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 328],⟨areaIndex (0,4,9),true,(701071/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 332],⟨areaIndex (2,3,5),true,(35187/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(35187/50000)⟩, ⟨areaIndex (0,4,9),true,(701071/1000000)⟩, ⟨areaIndex (0,2,8),true,(19477/100000)⟩,
   ⟨areaIndex (2,5,8),true,(62559/500000)⟩, ⟨areaIndex (1,5,8),true,(27943/200000)⟩, ⟨areaIndex (1,2,8),true,(1137/6250)⟩,
   ⟨areaIndex (1,7,8),true,(73639/500000)⟩, ⟨areaIndex (4,5,7),false,(26179/50000)⟩, ⟨areaIndex (1,5,7),true,(69979/200000)⟩,
   ⟨areaIndex (3,7,8),true,(3149/25000)⟩, ⟨areaIndex (4,7,8),true,(101221/1000000)⟩, ⟨areaIndex (0,7,8),true,(133729/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 56,[2, 369, 33],⟨areaIndex (0,2,4),true,(410947/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 366, 331],⟨areaIndex (0,8,9),true,(319729/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 362, 353],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 40,[361, 7, 339],⟨areaIndex (1,4,5),true,(65143/200000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 359, 16],⟨areaIndex (1,4,9),true,(26679/62500)⟩⟩, .regular ⟨.polynomial 2,[13, 360, 337],⟨areaIndex (1,5,9),true,(107179/200000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 361, 336],⟨areaIndex (1,8,9),true,(166639/500000)⟩⟩, .regular ⟨.polynomial 58,[40, 10, 343],⟨areaIndex (2,4,5),true,(68259/200000)⟩⟩,
   .regular ⟨.polynomial 42,[357, 354, 20],⟨areaIndex (2,4,9),true,(314271/1000000)⟩⟩, .regular ⟨.polynomial 43,[349, 18, 342],⟨areaIndex (3,5,7),true,(7799/25000)⟩⟩,
   .regular ⟨.polynomial 45,[346, 20, 343],⟨areaIndex (4,5,7),true,(287221/1000000)⟩⟩, .regular ⟨.polynomial 46,[347, 25, 342],⟨areaIndex (4,5,9),true,(170617/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(170617/500000)⟩, ⟨areaIndex (4,5,7),true,(287221/1000000)⟩, ⟨areaIndex (3,5,7),true,(7799/25000)⟩,
   ⟨areaIndex (2,4,9),true,(314271/1000000)⟩, ⟨areaIndex (2,4,5),true,(68259/200000)⟩, ⟨areaIndex (1,8,9),true,(166639/500000)⟩,
   ⟨areaIndex (1,5,9),true,(107179/200000)⟩, ⟨areaIndex (1,4,9),true,(26679/62500)⟩, ⟨areaIndex (1,4,5),true,(65143/200000)⟩,
   ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(319729/1000000)⟩, ⟨areaIndex (0,2,4),true,(410947/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 4,[390, 13, 42, 53, 335],⟨areaIndex (0,1,9),true,(12409/100000)⟩⟩, .regular ⟨.polynomial 8,[382, 8, 14, 371, 340],⟨areaIndex (4,8,9),true,(77621/500000)⟩⟩,
   .regular ⟨.polynomial 47,[389, 14, 385, 33, 326],⟨areaIndex (0,2,5),true,(151731/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 6, 16, 377, 324],⟨areaIndex (0,2,9),true,(24041/200000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 346, 381, 2, 32],⟨areaIndex (4,7,9),true,(5131/40000)⟩⟩, .regular ⟨.polynomial 13,[349, 16, 382, 9, 45, 366, 321],⟨areaIndex (0,5,7),true,(165099/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[358, 9, 349, 44, 42, 51, 35],⟨areaIndex (3,8,9),true,(150329/1000000)⟩⟩, .regular ⟨.polynomial 49,[49, 365, 20, 32, 6, 368, 328],⟨areaIndex (0,2,7),true,(36849/250000)⟩⟩,
   .regular ⟨.polynomial 59,[365, 33, 16, 371, 381, 369, 42],⟨areaIndex (2,5,7),true,(38183/250000)⟩⟩, .regular ⟨.polynomial 15,[51, 359, 22, 381, 8, 52, 330],⟨areaIndex (0,3,7),true,(671/5000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 11, 383, 371, 41, 53, 285],⟨areaIndex (1,4,7),true,(25729/125000)⟩⟩, .regular ⟨.polynomial 17,[20, 359, 23, 381, 42, 366, 335],⟨areaIndex (2,4,8),true,(123187/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(123187/1000000)⟩, ⟨areaIndex (1,4,7),true,(25729/125000)⟩, ⟨areaIndex (0,3,7),true,(671/5000)⟩,
   ⟨areaIndex (2,5,7),true,(38183/250000)⟩, ⟨areaIndex (0,2,7),true,(36849/250000)⟩, ⟨areaIndex (3,8,9),true,(150329/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(165099/1000000)⟩, ⟨areaIndex (4,7,9),true,(5131/40000)⟩, ⟨areaIndex (0,2,9),true,(24041/200000)⟩,
   ⟨areaIndex (0,2,5),true,(151731/1000000)⟩, ⟨areaIndex (4,8,9),true,(77621/500000)⟩, ⟨areaIndex (0,1,9),true,(12409/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[54, 355, 382, 52, 393, 18, 44],⟨areaIndex (0,1,8),true,(175359/1000000)⟩⟩, .regular ⟨.polynomial 18,[51, 357, 374, 49, 376, 13, 46],⟨areaIndex (3,4,7),true,(35457/250000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 395, 384],⟨areaIndex (0,1,4),true,(361359/1000000)⟩⟩, .regular ⟨.polynomial 60,[29, 396, 3],⟨areaIndex (0,2,4),true,(410957/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 393, 360],⟨areaIndex (0,5,9),true,(351099/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 384, 12],⟨areaIndex (1,4,9),true,(427107/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[381, 379, 4],⟨areaIndex (2,3,4),true,(81957/250000)⟩⟩, .regular ⟨.polynomial 27,[10, 377, 363],⟨areaIndex (2,5,9),true,(84683/250000)⟩⟩,
   .regular ⟨.polynomial 62,[372, 13, 363],⟨areaIndex (3,5,9),true,(336329/1000000)⟩⟩, .regular ⟨.polynomial 28,[369, 19, 364],⟨areaIndex (4,5,9),true,(170621/500000)⟩⟩,
   .regular ⟨.polynomial 54,[7],⟨areaIndex (1,3,4),false,(638641/1000000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(329379/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(329379/500000)⟩, ⟨areaIndex (1,3,4),false,(638641/1000000)⟩, ⟨areaIndex (4,5,9),true,(170621/500000)⟩,
   ⟨areaIndex (3,5,9),true,(336329/1000000)⟩, ⟨areaIndex (2,5,9),true,(84683/250000)⟩, ⟨areaIndex (2,3,4),true,(81957/250000)⟩,
   ⟨areaIndex (1,4,9),true,(427107/1000000)⟩, ⟨areaIndex (0,5,9),true,(351099/1000000)⟩, ⟨areaIndex (0,2,4),true,(410957/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(361359/1000000)⟩, ⟨areaIndex (3,4,7),true,(35457/250000)⟩, ⟨areaIndex (0,1,8),true,(175359/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(165317/250000)⟩⟩, .regular ⟨.polynomial 33,[34],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[38],⟨areaIndex (3,4,5),false,(14813/50000)⟩⟩, .regular ⟨.polynomial 55,[8],⟨areaIndex (2,4,5),false,(168043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[367, 398, 409, 15, 27, 357],⟨areaIndex (0,8,9),false,(38799/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[368, 399, 410, 16, 21, 54, 390],⟨areaIndex (2,7,8),true,(25979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[369, 400, 411, 17, 43, 12],⟨areaIndex (4,8,9),true,(6211/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[361, 381, 408, 21, 421, 40, 405],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 374, 409, 55, 45, 1],⟨areaIndex (4,7,9),true,(128289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[356, 383, 400, 405, 20, 415, 43],⟨areaIndex (0,7,8),true,(66917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[357, 384, 401, 406, 404, 389, 3],⟨areaIndex (4,7,8),true,(101227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[357, 383, 51, 405, 407, 21, 37],⟨areaIndex (3,7,8),true,(6301/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(6301/50000)⟩, ⟨areaIndex (4,7,8),true,(101227/1000000)⟩, ⟨areaIndex (0,7,8),true,(66917/500000)⟩,
   ⟨areaIndex (4,7,9),true,(128289/1000000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (4,8,9),true,(6211/40000)⟩,
   ⟨areaIndex (2,7,8),true,(25979/250000)⟩, ⟨areaIndex (0,8,9),false,(38799/62500)⟩, ⟨areaIndex (2,4,5),false,(168043/250000)⟩,
   ⟨areaIndex (3,4,5),false,(14813/50000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (4,5,9),false,(165317/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[355, 22, 397, 399, 10, 409, 44],⟨areaIndex (1,5,7),true,(174949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[356, 23, 398, 400, 9, 10],⟨areaIndex (4,5,7),false,(523407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[354, 5, 396, 399, 55, 408, 43],⟨areaIndex (1,7,8),true,(5893/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[294, 384, 3, 391, 48, 13, 7],⟨areaIndex (1,2,8),true,(9097/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[295, 385, 4, 392, 413, 3],⟨areaIndex (1,5,8),true,(34929/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[296, 386, 5, 393, 53, 32],⟨areaIndex (2,5,8),true,(5007/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 387, 7, 390, 26, 39, 34],⟨areaIndex (0,2,8),true,(24383/125000)⟩⟩, .regular ⟨.polynomial 35,[8, 385],⟨areaIndex (0,4,9),true,(701077/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 389],⟨areaIndex (2,3,5),true,(351883/500000)⟩⟩, .regular ⟨.polynomial 56,[2, 426, 33],⟨areaIndex (0,2,4),true,(411251/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 423, 388],⟨areaIndex (0,8,9),true,(159917/500000)⟩⟩, .regular ⟨.polynomial 39,[15, 419, 410],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,8,9),true,(159917/500000)⟩, ⟨areaIndex (0,2,4),true,(411251/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(351883/500000)⟩, ⟨areaIndex (0,4,9),true,(701077/1000000)⟩, ⟨areaIndex (0,2,8),true,(24383/125000)⟩,
   ⟨areaIndex (2,5,8),true,(5007/40000)⟩, ⟨areaIndex (1,5,8),true,(34929/250000)⟩, ⟨areaIndex (1,2,8),true,(9097/50000)⟩,
   ⟨areaIndex (1,7,8),true,(5893/40000)⟩, ⟨areaIndex (4,5,7),false,(523407/1000000)⟩, ⟨areaIndex (1,5,7),true,(174949/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 40,[418, 7, 396],⟨areaIndex (1,4,5),true,(81429/250000)⟩⟩, .regular ⟨.polynomial 41,[38, 416, 16],⟨areaIndex (1,4,9),true,(427121/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 417, 394],⟨areaIndex (1,5,9),true,(267949/500000)⟩⟩, .regular ⟨.polynomial 57,[12, 418, 393],⟨areaIndex (1,8,9),true,(13333/40000)⟩⟩,
   .regular ⟨.polynomial 58,[40, 10, 400],⟨areaIndex (2,4,5),true,(170681/500000)⟩⟩, .regular ⟨.polynomial 42,[414, 411, 20],⟨areaIndex (2,4,9),true,(314289/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[406, 18, 399],⟨areaIndex (3,5,7),true,(15601/50000)⟩⟩, .regular ⟨.polynomial 45,[403, 20, 400],⟨areaIndex (4,5,7),true,(287227/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[404, 25, 399],⟨areaIndex (4,5,9),true,(13651/40000)⟩⟩, .regular ⟨.polynomial 4,[447, 13, 42, 53, 392],⟨areaIndex (0,1,9),true,(24843/200000)⟩⟩,
   .regular ⟨.polynomial 8,[439, 8, 14, 428, 397],⟨areaIndex (4,8,9),true,(77639/500000)⟩⟩, .regular ⟨.polynomial 47,[446, 14, 442, 33, 383],⟨areaIndex (0,2,5),true,(30347/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(30347/200000)⟩, ⟨areaIndex (4,8,9),true,(77639/500000)⟩, ⟨areaIndex (0,1,9),true,(24843/200000)⟩,
   ⟨areaIndex (4,5,9),true,(13651/40000)⟩, ⟨areaIndex (4,5,7),true,(287227/1000000)⟩, ⟨areaIndex (3,5,7),true,(15601/50000)⟩,
   ⟨areaIndex (2,4,9),true,(314289/1000000)⟩, ⟨areaIndex (2,4,5),true,(170681/500000)⟩, ⟨areaIndex (1,8,9),true,(13333/40000)⟩,
   ⟨areaIndex (1,5,9),true,(267949/500000)⟩, ⟨areaIndex (1,4,9),true,(427121/1000000)⟩, ⟨areaIndex (1,4,5),true,(81429/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 11,[2, 6, 16, 434, 381],⟨areaIndex (0,2,9),true,(60127/500000)⟩⟩, .regular ⟨.polynomial 12,[17, 403, 438, 2, 32],⟨areaIndex (4,7,9),true,(128291/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[406, 16, 439, 9, 45, 423, 378],⟨areaIndex (0,5,7),true,(41301/250000)⟩⟩, .regular ⟨.polynomial 61,[415, 9, 406, 44, 42, 51, 35],⟨areaIndex (3,8,9),true,(150479/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[49, 422, 20, 32, 6, 425, 385],⟨areaIndex (0,2,7),true,(36867/250000)⟩⟩, .regular ⟨.polynomial 59,[422, 33, 16, 428, 438, 426, 42],⟨areaIndex (2,5,7),true,(76429/500000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 10, 439, 427, 40, 52, 341],⟨areaIndex (1,4,7),true,(205911/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 415, 22, 437, 41, 422, 391],⟨areaIndex (2,4,8),true,(12319/100000)⟩⟩,
   .regular ⟨.polynomial 50,[53, 411, 438, 51, 449, 17, 43],⟨areaIndex (0,1,8),true,(175567/1000000)⟩⟩, .regular ⟨.polynomial 18,[50, 413, 430, 48, 432, 12, 45],⟨areaIndex (3,4,7),true,(141941/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 451, 440],⟨areaIndex (0,1,4),true,(361567/1000000)⟩⟩, .regular ⟨.polynomial 60,[28, 452, 3],⟨areaIndex (0,2,4),true,(205627/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(205627/500000)⟩, ⟨areaIndex (0,1,4),true,(361567/1000000)⟩, ⟨areaIndex (3,4,7),true,(141941/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(175567/1000000)⟩, ⟨areaIndex (2,4,8),true,(12319/100000)⟩, ⟨areaIndex (1,4,7),true,(205911/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(76429/500000)⟩, ⟨areaIndex (0,2,7),true,(36867/250000)⟩, ⟨areaIndex (3,8,9),true,(150479/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(41301/250000)⟩, ⟨areaIndex (4,7,9),true,(128291/1000000)⟩, ⟨areaIndex (0,2,9),true,(60127/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 21,[9, 449, 416],⟨areaIndex (0,5,9),true,(87801/250000)⟩⟩, .regular ⟨.polynomial 24,[6, 440, 11],⟨areaIndex (1,4,9),true,(213601/500000)⟩⟩,
   .regular ⟨.polynomial 25,[437, 435, 4],⟨areaIndex (2,3,4),true,(327941/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 433, 419],⟨areaIndex (2,5,9),true,(169429/500000)⟩⟩,
   .regular ⟨.polynomial 62,[428, 12, 419],⟨areaIndex (3,5,9),true,(336479/1000000)⟩⟩, .regular ⟨.polynomial 28,[425, 18, 420],⟨areaIndex (4,5,9),true,(170639/500000)⟩⟩,
   .regular ⟨.polynomial 54,[7],⟨areaIndex (1,3,4),false,(638433/1000000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(329361/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(330571/500000)⟩⟩, .regular ⟨.polynomial 33,[33],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 34,[37],⟨areaIndex (3,4,5),false,(148117/500000)⟩⟩, .regular ⟨.polynomial 55,[8],⟨areaIndex (2,4,5),false,(672059/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(672059/1000000)⟩, ⟨areaIndex (3,4,5),false,(148117/500000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩,
   ⟨areaIndex (4,5,9),false,(330571/500000)⟩, ⟨areaIndex (2,5,9),false,(329361/500000)⟩, ⟨areaIndex (1,3,4),false,(638433/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(170639/500000)⟩, ⟨areaIndex (3,5,9),true,(336479/1000000)⟩, ⟨areaIndex (2,5,9),true,(169429/500000)⟩,
   ⟨areaIndex (2,3,4),true,(327941/1000000)⟩, ⟨areaIndex (1,4,9),true,(213601/500000)⟩, ⟨areaIndex (0,5,9),true,(87801/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[423, 454, 465, 15, 26, 413],⟨areaIndex (0,8,9),false,(620767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[424, 455, 466, 16, 20, 53, 446],⟨areaIndex (2,7,8),true,(51963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[425, 456, 467, 17, 42, 12],⟨areaIndex (4,8,9),true,(155289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 429, 464, 53, 43, 0],⟨areaIndex (4,7,9),true,(16037/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[411, 438, 455, 460, 19, 470, 41],⟨areaIndex (0,7,8),true,(33469/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[412, 439, 456, 461, 459, 444, 2],⟨areaIndex (4,7,8),true,(101229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[412, 438, 49, 460, 462, 20, 35],⟨areaIndex (3,7,8),true,(63023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[410, 21, 452, 454, 9, 464, 42],⟨areaIndex (1,5,7),true,(349899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[411, 22, 453, 455, 8, 9],⟨areaIndex (4,5,7),false,(261661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[409, 5, 451, 454, 53, 463, 41],⟨areaIndex (1,7,8),true,(147337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[349, 439, 3, 446, 46, 12, 62],⟨areaIndex (1,2,8),true,(45487/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[350, 440, 4, 447, 50, 29],⟨areaIndex (2,5,8),true,(62599/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(62599/500000)⟩, ⟨areaIndex (1,2,8),true,(45487/250000)⟩, ⟨areaIndex (1,7,8),true,(147337/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(261661/500000)⟩, ⟨areaIndex (1,5,7),true,(349899/1000000)⟩, ⟨areaIndex (3,7,8),true,(63023/500000)⟩,
   ⟨areaIndex (4,7,8),true,(101229/1000000)⟩, ⟨areaIndex (0,7,8),true,(33469/250000)⟩, ⟨areaIndex (4,7,9),true,(16037/125000)⟩,
   ⟨areaIndex (4,8,9),true,(155289/1000000)⟩, ⟨areaIndex (2,7,8),true,(51963/500000)⟩, ⟨areaIndex (0,8,9),false,(620767/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 441, 6, 444, 24, 36, 31],⟨areaIndex (0,2,8),true,(195171/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 439],⟨areaIndex (0,4,9),true,(701079/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 443],⟨areaIndex (2,3,5),true,(21993/31250)⟩⟩, .regular ⟨.polynomial 56,[2, 480, 31],⟨areaIndex (0,2,4),true,(411361/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 477, 442],⟨areaIndex (0,8,9),true,(79969/250000)⟩⟩, .regular ⟨.polynomial 41,[34, 468, 13],⟨areaIndex (1,4,9),true,(427207/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 469, 446],⟨areaIndex (1,5,9),true,(535899/1000000)⟩⟩, .regular ⟨.polynomial 57,[9, 470, 445],⟨areaIndex (1,8,9),true,(333337/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[36, 8, 452],⟨areaIndex (2,4,5),true,(85347/250000)⟩⟩, .regular ⟨.polynomial 42,[466, 463, 17],⟨areaIndex (2,4,9),true,(39287/125000)⟩⟩,
   .regular ⟨.polynomial 43,[458, 15, 451],⟨areaIndex (3,5,7),true,(156023/500000)⟩⟩, .regular ⟨.polynomial 45,[455, 17, 452],⟨areaIndex (4,5,7),true,(287229/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(287229/1000000)⟩, ⟨areaIndex (3,5,7),true,(156023/500000)⟩, ⟨areaIndex (2,4,9),true,(39287/125000)⟩,
   ⟨areaIndex (2,4,5),true,(85347/250000)⟩, ⟨areaIndex (1,8,9),true,(333337/1000000)⟩, ⟨areaIndex (1,5,9),true,(535899/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(427207/1000000)⟩, ⟨areaIndex (0,8,9),true,(79969/250000)⟩, ⟨areaIndex (0,2,4),true,(411361/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(21993/31250)⟩, ⟨areaIndex (0,4,9),true,(701079/1000000)⟩, ⟨areaIndex (0,2,8),true,(195171/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 46,[456, 21, 451],⟨areaIndex (4,5,9),true,(341289/1000000)⟩⟩, .regular ⟨.polynomial 4,[499, 11, 38, 48, 444],⟨areaIndex (0,1,9),true,(15533/125000)⟩⟩,
   .regular ⟨.polynomial 8,[491, 8, 12, 480, 449],⟨areaIndex (4,8,9),true,(15529/100000)⟩⟩, .regular ⟨.polynomial 47,[498, 12, 494, 29, 435],⟨areaIndex (0,2,5),true,(18967/125000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 6, 14, 486, 433],⟨areaIndex (0,2,9),true,(120273/1000000)⟩⟩, .regular ⟨.polynomial 13,[457, 13, 490, 8, 40, 474, 429],⟨areaIndex (0,5,7),true,(4131/25000)⟩⟩,
   .regular ⟨.polynomial 61,[466, 8, 457, 39, 37, 46, 30],⟨areaIndex (3,8,9),true,(3011/20000)⟩⟩, .regular ⟨.polynomial 49,[44, 473, 17, 83, 5, 476, 436],⟨areaIndex (0,2,7),true,(18437/125000)⟩⟩,
   .regular ⟨.polynomial 59,[473, 84, 67, 479, 489, 477, 37],⟨areaIndex (2,5,7),true,(38227/250000)⟩⟩, .regular ⟨.polynomial 16,[69, 9, 490, 478, 35, 47, 392],⟨areaIndex (1,4,7),true,(4119/20000)⟩⟩,
   .regular ⟨.polynomial 17,[70, 466, 19, 488, 36, 473, 442],⟨areaIndex (2,4,8),true,(123191/1000000)⟩⟩, .regular ⟨.polynomial 50,[48, 462, 489, 46, 500, 16, 38],⟨areaIndex (0,1,8),true,(35129/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(35129/200000)⟩, ⟨areaIndex (2,4,8),true,(123191/1000000)⟩, ⟨areaIndex (1,4,7),true,(4119/20000)⟩,
   ⟨areaIndex (2,5,7),true,(38227/250000)⟩, ⟨areaIndex (0,2,7),true,(18437/125000)⟩, ⟨areaIndex (3,8,9),true,(3011/20000)⟩,
   ⟨areaIndex (0,5,7),true,(4131/25000)⟩, ⟨areaIndex (0,2,9),true,(120273/1000000)⟩, ⟨areaIndex (0,2,5),true,(18967/125000)⟩,
   ⟨areaIndex (4,8,9),true,(15529/100000)⟩, ⟨areaIndex (0,1,9),true,(15533/125000)⟩, ⟨areaIndex (4,5,9),true,(341289/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 18,[45, 464, 481, 43, 483, 11, 40],⟨areaIndex (3,4,7),true,(35497/250000)⟩⟩, .regular ⟨.polynomial 19,[1, 502, 491],⟨areaIndex (0,1,4),true,(72329/200000)⟩⟩,
   .regular ⟨.polynomial 60,[25, 503, 3],⟨areaIndex (0,2,4),true,(205681/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 500, 467],⟨areaIndex (0,5,9),true,(8781/25000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 491, 36],⟨areaIndex (1,4,9),true,(213623/500000)⟩⟩, .regular ⟨.polynomial 25,[488, 486, 4],⟨areaIndex (2,3,4),true,(81997/250000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 484, 470],⟨areaIndex (2,5,9),true,(84727/250000)⟩⟩, .regular ⟨.polynomial 62,[479, 12, 470],⟨areaIndex (3,5,9),true,(6731/20000)⟩⟩,
   .regular ⟨.polynomial 28,[476, 17, 471],⟨areaIndex (4,5,9),true,(34129/100000)⟩⟩, .regular ⟨.polynomial 54,[7],⟨areaIndex (1,3,4),false,(127671/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(65871/100000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(165273/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(165273/250000)⟩, ⟨areaIndex (2,5,9),false,(65871/100000)⟩, ⟨areaIndex (1,3,4),false,(127671/200000)⟩,
   ⟨areaIndex (4,5,9),true,(34129/100000)⟩, ⟨areaIndex (3,5,9),true,(6731/20000)⟩, ⟨areaIndex (2,5,9),true,(84727/250000)⟩,
   ⟨areaIndex (2,3,4),true,(81997/250000)⟩, ⟨areaIndex (1,4,9),true,(213623/500000)⟩, ⟨areaIndex (0,5,9),true,(8781/25000)⟩,
   ⟨areaIndex (0,2,4),true,(205681/500000)⟩, ⟨areaIndex (0,1,4),true,(72329/200000)⟩, ⟨areaIndex (3,4,7),true,(35497/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 34,[33],⟨areaIndex (3,4,5),false,(9257/31250)⟩⟩, .regular ⟨.polynomial 55,[7],⟨areaIndex (2,4,5),false,(168003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[473, 504, 515, 14, 24, 463],⟨areaIndex (0,8,9),false,(620761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[474, 505, 516, 15, 19, 103, 496],⟨areaIndex (2,7,8),true,(10393/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[475, 506, 517, 16, 38, 11],⟨areaIndex (4,8,9),true,(4853/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 479, 514, 48, 39, 0],⟨areaIndex (4,7,9),true,(64149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[461, 488, 505, 510, 18, 520, 37],⟨areaIndex (0,7,8),true,(133891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[462, 489, 506, 511, 509, 494, 2],⟨areaIndex (4,7,8),true,(10123/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[462, 488, 99, 510, 512, 19, 33],⟨areaIndex (3,7,8),true,(126057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[460, 20, 502, 504, 7, 8],⟨areaIndex (4,5,7),false,(523287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[458, 4, 500, 503, 47, 512, 38],⟨areaIndex (1,7,8),true,(7367/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[398, 488, 2, 495, 95, 61, 111],⟨areaIndex (1,2,8),true,(181951/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(181951/1000000)⟩, ⟨areaIndex (1,7,8),true,(7367/50000)⟩, ⟨areaIndex (4,5,7),false,(523287/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(126057/1000000)⟩, ⟨areaIndex (4,7,8),true,(10123/100000)⟩, ⟨areaIndex (0,7,8),true,(133891/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(64149/500000)⟩, ⟨areaIndex (4,8,9),true,(4853/31250)⟩, ⟨areaIndex (2,7,8),true,(10393/100000)⟩,
   ⟨areaIndex (0,8,9),false,(620761/1000000)⟩, ⟨areaIndex (2,4,5),false,(168003/250000)⟩, ⟨areaIndex (3,4,5),false,(9257/31250)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[399, 489, 3, 496, 45, 27],⟨areaIndex (2,5,8),true,(62603/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 490, 5, 493, 22, 33, 29],⟨areaIndex (0,2,8),true,(195211/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 488],⟨areaIndex (0,4,9),true,(17527/25000)⟩⟩, .regular ⟨.polynomial 36,[11, 492],⟨areaIndex (2,3,5),true,(35189/50000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 529, 29],⟨areaIndex (0,2,4),true,(205701/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 526, 491],⟨areaIndex (0,8,9),true,(319891/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 517, 492],⟨areaIndex (1,8,9),true,(16667/50000)⟩⟩, .regular ⟨.polynomial 58,[32, 6, 499],⟨areaIndex (2,4,5),true,(341397/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[513, 510, 14],⟨areaIndex (2,4,9),true,(157149/500000)⟩⟩, .regular ⟨.polynomial 43,[505, 12, 498],⟨areaIndex (3,5,7),true,(312057/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[502, 14, 499],⟨areaIndex (4,5,7),true,(28723/100000)⟩⟩, .regular ⟨.polynomial 46,[503, 18, 498],⟨areaIndex (4,5,9),true,(21331/62500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(21331/62500)⟩, ⟨areaIndex (4,5,7),true,(28723/100000)⟩, ⟨areaIndex (3,5,7),true,(312057/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(157149/500000)⟩, ⟨areaIndex (2,4,5),true,(341397/1000000)⟩, ⟨areaIndex (1,8,9),true,(16667/50000)⟩,
   ⟨areaIndex (0,8,9),true,(319891/1000000)⟩, ⟨areaIndex (0,2,4),true,(205701/500000)⟩, ⟨areaIndex (2,3,5),true,(35189/50000)⟩,
   ⟨areaIndex (0,4,9),true,(17527/25000)⟩, ⟨areaIndex (0,2,8),true,(195211/1000000)⟩, ⟨areaIndex (2,5,8),true,(62603/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 4,[546, 9, 34, 43, 491],⟨areaIndex (0,1,9),true,(62141/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 502, 40, 509, 412],⟨areaIndex (2,5,8),true,(125207/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 5, 11, 532, 479],⟨areaIndex (0,2,9),true,(3007/25000)⟩⟩, .regular ⟨.polynomial 13,[503, 10, 536, 7, 35, 520, 475],⟨areaIndex (0,5,7),true,(165253/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[512, 7, 503, 34, 32, 41, 26],⟨areaIndex (3,8,9),true,(150581/1000000)⟩⟩, .regular ⟨.polynomial 49,[39, 519, 14, 129, 4, 522, 482],⟨areaIndex (0,2,7),true,(73753/500000)⟩⟩,
   .regular ⟨.polynomial 59,[519, 130, 113, 525, 535, 523, 32],⟨areaIndex (2,5,7),true,(152927/1000000)⟩⟩, .regular ⟨.polynomial 16,[115, 8, 536, 524, 81, 42, 438],⟨areaIndex (1,4,7),true,(102983/500000)⟩⟩,
   .regular ⟨.polynomial 50,[42, 507, 534, 40, 545, 61, 32],⟨areaIndex (0,1,8),true,(87837/500000)⟩⟩, .regular ⟨.polynomial 18,[39, 509, 526, 37, 528, 9, 34],⟨areaIndex (3,4,7),true,(17751/125000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 547, 536],⟨areaIndex (0,1,4),true,(180837/500000)⟩⟩, .regular ⟨.polynomial 21,[7, 544, 511],⟨areaIndex (0,5,9),true,(351253/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(351253/1000000)⟩, ⟨areaIndex (0,1,4),true,(180837/500000)⟩, ⟨areaIndex (3,4,7),true,(17751/125000)⟩,
   ⟨areaIndex (0,1,8),true,(87837/500000)⟩, ⟨areaIndex (1,4,7),true,(102983/500000)⟩, ⟨areaIndex (2,5,7),true,(152927/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(73753/500000)⟩, ⟨areaIndex (3,8,9),true,(150581/1000000)⟩, ⟨areaIndex (0,5,7),true,(165253/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(3007/25000)⟩, ⟨areaIndex (2,5,8),true,(125207/1000000)⟩, ⟨areaIndex (0,1,9),true,(62141/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 24,[4, 535, 30],⟨areaIndex (1,4,9),true,(6676/15625)⟩⟩, .regular ⟨.polynomial 25,[532, 530, 3],⟨areaIndex (2,3,4),true,(41001/125000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 528, 514],⟨areaIndex (2,5,9),true,(338927/1000000)⟩⟩, .regular ⟨.polynomial 62,[523, 10, 514],⟨areaIndex (3,5,9),true,(336581/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[5],⟨areaIndex (1,3,4),false,(319163/500000)⟩⟩, .regular ⟨.polynomial 31,[17],⟨areaIndex (2,5,9),false,(41169/62500)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (4,5,9),false,(661073/1000000)⟩⟩, .regular ⟨.polynomial 34,[27],⟨areaIndex (3,4,5),false,(14811/50000)⟩⟩,
   .regular ⟨.polynomial 55,[6],⟨areaIndex (2,4,5),false,(83999/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[516, 547, 558, 12, 20, 506],⟨areaIndex (0,8,9),false,(310379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[517, 548, 559, 13, 16, 146, 539],⟨areaIndex (2,7,8),true,(103931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[518, 549, 560, 14, 32, 10],⟨areaIndex (4,8,9),true,(77649/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(77649/500000)⟩, ⟨areaIndex (2,7,8),true,(103931/1000000)⟩, ⟨areaIndex (0,8,9),false,(310379/500000)⟩,
   ⟨areaIndex (2,4,5),false,(83999/125000)⟩, ⟨areaIndex (3,4,5),false,(14811/50000)⟩, ⟨areaIndex (4,5,9),false,(661073/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(41169/62500)⟩, ⟨areaIndex (1,3,4),false,(319163/500000)⟩, ⟨areaIndex (3,5,9),true,(336581/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(338927/1000000)⟩, ⟨areaIndex (2,3,4),true,(41001/125000)⟩, ⟨areaIndex (1,4,9),true,(6676/15625)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[2, 522, 557, 41, 491, 517],⟨areaIndex (0,1,7),false,(65439/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[3, 523, 558, 42, 34, 1],⟨areaIndex (4,7,9),true,(128299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[505, 532, 549, 554, 17, 564, 32],⟨areaIndex (0,7,8),true,(133897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[505, 531, 142, 553, 135, 13, 35],⟨areaIndex (2,3,8),true,(44147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[506, 532, 143, 554, 556, 18, 30],⟨areaIndex (3,7,8),true,(63031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[504, 19, 546, 548, 8, 9],⟨areaIndex (4,5,7),false,(65409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, false⟩,[461, 538, 28, 2, 512, 510],⟨areaIndex (1,5,8),false,(582637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[503, 5, 545, 548, 43, 557, 36],⟨areaIndex (1,7,8),true,(73671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[443, 533, 3, 540, 140, 106, 156],⟨areaIndex (1,2,8),true,(181953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[444, 534, 4, 541, 41, 26],⟨areaIndex (2,5,8),true,(12521/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[467, 533, 29, 542, 507, 16],⟨areaIndex (2,8,9),false,(555061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 536, 51, 539, 42, 79, 29],⟨areaIndex (0,2,8),true,(7809/40000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(7809/40000)⟩, ⟨areaIndex (2,8,9),false,(555061/1000000)⟩, ⟨areaIndex (2,5,8),true,(12521/100000)⟩,
   ⟨areaIndex (1,2,8),true,(181953/1000000)⟩, ⟨areaIndex (1,7,8),true,(73671/500000)⟩, ⟨areaIndex (1,5,8),false,(582637/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(65409/125000)⟩, ⟨areaIndex (3,7,8),true,(63031/500000)⟩, ⟨areaIndex (2,3,8),true,(44147/125000)⟩,
   ⟨areaIndex (0,7,8),true,(133897/1000000)⟩, ⟨areaIndex (4,7,9),true,(128299/1000000)⟩, ⟨areaIndex (0,1,7),false,(65439/125000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.support 63 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [25, 524] ⟨areaIndex (0,1,3),true,(44283/200000)⟩, .regular ⟨.polynomial 36,[14, 538],⟨areaIndex (2,3,5),true,(703781/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 575, 75],⟨areaIndex (0,2,4),true,(51427/125000)⟩⟩, .regular ⟨.polynomial 38,[12, 572, 537],⟨areaIndex (0,8,9),true,(319897/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 563, 538],⟨areaIndex (1,8,9),true,(166671/500000)⟩⟩, .regular ⟨.polynomial 58,[78, 7, 545],⟨areaIndex (2,4,5),true,(341401/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[559, 556, 16],⟨areaIndex (2,4,9),true,(314299/1000000)⟩⟩, .regular ⟨.polynomial 43,[551, 14, 544],⟨areaIndex (3,5,7),true,(156031/500000)⟩⟩,
   .regular ⟨.polynomial 46,[548, 20, 543],⟨areaIndex (4,5,9),true,(170649/500000)⟩⟩, .regular ⟨.polynomial 4,[591, 54, 34, 42, 536],⟨areaIndex (0,1,9),true,(124289/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[32, 161, 559, 13, 8, 572, 25],⟨areaIndex (1,3,8),true,(190777/1000000)⟩⟩, .regular ⟨.polynomial 13,[547, 8, 580, 5, 35, 564, 519],⟨areaIndex (0,5,7),true,(82629/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(82629/500000)⟩, ⟨areaIndex (1,3,8),true,(190777/1000000)⟩, ⟨areaIndex (0,1,9),true,(124289/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(170649/500000)⟩, ⟨areaIndex (3,5,7),true,(156031/500000)⟩, ⟨areaIndex (2,4,9),true,(314299/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(341401/1000000)⟩, ⟨areaIndex (1,8,9),true,(166671/500000)⟩, ⟨areaIndex (0,8,9),true,(319897/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(51427/125000)⟩, ⟨areaIndex (2,3,5),true,(703781/1000000)⟩, ⟨areaIndex (0,1,3),true,(44283/200000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 61,[556, 5, 547, 34, 32, 85, 27],⟨areaIndex (3,8,9),true,(75297/500000)⟩⟩, .regular ⟨.polynomial 49,[38, 563, 58, 173, 3, 566, 526],⟨areaIndex (0,2,7),true,(14751/100000)⟩⟩,
   .regular ⟨.polynomial 59,[563, 174, 157, 569, 579, 567, 33],⟨areaIndex (2,5,7),true,(76467/500000)⟩⟩, .regular ⟨.polynomial 15,[40, 557, 60, 579, 5, 41, 528],⟨areaIndex (0,3,7),true,(67191/500000)⟩⟩,
   .regular ⟨.polynomial 16,[160, 53, 581, 569, 126, 42, 483],⟨areaIndex (1,4,7),true,(205973/1000000)⟩⟩, .regular ⟨.polynomial 50,[42, 552, 579, 41, 590, 106, 34],⟨areaIndex (0,1,8),true,(35137/200000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 554, 571, 38, 573, 9, 36],⟨areaIndex (3,4,7),true,(142017/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 592, 581],⟨areaIndex (0,1,4),true,(72337/200000)⟩⟩,
   .regular ⟨.polynomial 65,[6, 4, 575],⟨areaIndex (0,2,3),true,(93723/250000)⟩⟩, .regular ⟨.polynomial 20,[5, 590, 563],⟨areaIndex (0,3,9),true,(160191/500000)⟩⟩,
   .regular ⟨.polynomial 66,[595, 543, 18],⟨areaIndex (4,8,9),false,(11681/25000)⟩⟩, .regular ⟨.polynomial 21,[11, 592, 559],⟨areaIndex (0,5,9),true,(175629/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(175629/500000)⟩, ⟨areaIndex (4,8,9),false,(11681/25000)⟩, ⟨areaIndex (0,3,9),true,(160191/500000)⟩,
   ⟨areaIndex (0,2,3),true,(93723/250000)⟩, ⟨areaIndex (0,1,4),true,(72337/200000)⟩, ⟨areaIndex (3,4,7),true,(142017/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(35137/200000)⟩, ⟨areaIndex (1,4,7),true,(205973/1000000)⟩, ⟨areaIndex (0,3,7),true,(67191/500000)⟩,
   ⟨areaIndex (2,5,7),true,(76467/500000)⟩, ⟨areaIndex (0,2,7),true,(14751/100000)⟩, ⟨areaIndex (3,8,9),true,(75297/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 24,[7, 583, 34],⟨areaIndex (1,4,9),true,(53409/125000)⟩⟩, .regular ⟨.polynomial 25,[580, 578, 6],⟨areaIndex (2,3,4),true,(328017/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 576, 562],⟨areaIndex (2,5,9),true,(169467/500000)⟩⟩, .regular ⟨.polynomial 62,[571, 14, 562],⟨areaIndex (3,5,9),true,(168297/500000)⟩⟩,
   .regular ⟨.polynomial 54,[8],⟨areaIndex (1,3,4),false,(127663/200000)⟩⟩, .regular ⟨.polynomial 31,[20],⟨areaIndex (2,5,9),false,(329351/500000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (4,5,9),false,(330533/500000)⟩⟩, .regular ⟨.polynomial 34,[29],⟨areaIndex (3,4,5),false,(296219/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[6],⟨areaIndex (2,4,5),false,(671983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[564, 595, 606, 15, 23, 554],⟨areaIndex (0,8,9),false,(620757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[565, 596, 607, 16, 114, 144, 1],⟨areaIndex (2,5,8),false,(212147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[566, 597, 608, 17, 21, 195, 588],⟨areaIndex (2,7,8),true,(25983/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(25983/250000)⟩, ⟨areaIndex (2,5,8),false,(212147/500000)⟩, ⟨areaIndex (0,8,9),false,(620757/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(671983/1000000)⟩, ⟨areaIndex (3,4,5),false,(296219/1000000)⟩, ⟨areaIndex (4,5,9),false,(330533/500000)⟩,
   ⟨areaIndex (2,5,9),false,(329351/500000)⟩, ⟨areaIndex (1,3,4),false,(127663/200000)⟩, ⟨areaIndex (3,5,9),true,(168297/500000)⟩,
   ⟨areaIndex (2,5,9),true,(169467/500000)⟩, ⟨areaIndex (2,3,4),true,(328017/1000000)⟩, ⟨areaIndex (1,4,9),true,(53409/125000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[567, 598, 609, 18, 81, 11],⟨areaIndex (4,8,9),true,(155299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[558, 0, 33, 610, 561, 15],⟨areaIndex (0,3,8),false,(240537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[559, 1, 34, 611, 511, 9, 601],⟨areaIndex (1,3,8),false,(292641/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, false⟩,[5, 573, 608, 48, 613, 561],⟨areaIndex (0,3,7),false,(537351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,8, false⟩,[6, 574, 609, 49, 6],⟨areaIndex (0,7,8),false,(434757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,5, false⟩,[7, 575, 610, 50, 620, 46, 553],⟨areaIndex (1,5,7),false,(23223/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[556, 582, 193, 604, 186, 16, 40],⟨areaIndex (2,3,8),true,(176589/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[557, 583, 194, 605, 607, 24, 35],⟨areaIndex (3,7,8),true,(7879/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[555, 25, 597, 599, 626, 43, 24],⟨areaIndex (0,1,7),true,(37341/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[556, 26, 598, 600, 12, 13],⟨areaIndex (4,5,7),false,(261633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,8, false⟩,[557, 27, 599, 601, 11, 590, 586],⟨areaIndex (5,7,8),false,(69361/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, false⟩,[514, 591, 49, 4, 573, 570],⟨areaIndex (0,5,8),false,(526733/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(526733/1000000)⟩, ⟨areaIndex (5,7,8),false,(69361/250000)⟩, ⟨areaIndex (4,5,7),false,(261633/500000)⟩,
   ⟨areaIndex (0,1,7),true,(37341/250000)⟩, ⟨areaIndex (3,7,8),true,(7879/62500)⟩, ⟨areaIndex (2,3,8),true,(176589/500000)⟩,
   ⟨areaIndex (1,5,7),false,(23223/31250)⟩, ⟨areaIndex (0,7,8),false,(434757/1000000)⟩, ⟨areaIndex (0,3,7),false,(537351/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(292641/500000)⟩, ⟨areaIndex (0,3,8),false,(240537/500000)⟩, ⟨areaIndex (4,8,9),true,(155299/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, false⟩,[515, 592, 50, 5, 566, 564],⟨areaIndex (1,5,8),false,(116527/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[19, 585, 599, 34, 19],⟨areaIndex (2,5,7),false,(236351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, true⟩,[51, 584, 600, 14, 515, 575],⟨areaIndex (0,2,7),false,(258739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,2, true⟩,[52, 585, 601, 15, 514, 568],⟨areaIndex (1,2,7),false,(123199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[499, 589, 8, 596, 26, 19, 605],⟨areaIndex (2,4,8),false,(207013/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 590, 105, 593, 21, 552],⟨areaIndex (3,4,8),false,(88087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[8, 591, 106, 594, 8],⟨areaIndex (4,5,8),false,(82259/250000)⟩⟩, .support 63 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [35, 579] ⟨areaIndex (0,1,3),true,(110711/500000)⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(110711/500000)⟩, ⟨areaIndex (4,5,8),false,(82259/250000)⟩, ⟨areaIndex (3,4,8),false,(88087/250000)⟩,
   ⟨areaIndex (2,4,8),false,(207013/500000)⟩, ⟨areaIndex (1,2,7),false,(123199/250000)⟩, ⟨areaIndex (0,2,7),false,(258739/500000)⟩,
   ⟨areaIndex (2,5,7),false,(236351/500000)⟩, ⟨areaIndex (1,5,8),false,(116527/200000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(110711/500000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (0,1,4),true,(72337/200000)⟩,
   ⟨areaIndex (0,1,4),false,(675703917831/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (0,1,7),true,(37341/250000)⟩,
   ⟨areaIndex (0,1,7),false,(65439/125000)⟩, ⟨areaIndex (0,1,8),true,(35137/200000)⟩, ⟨areaIndex (0,1,8),false,(61213/125000)⟩,
   ⟨areaIndex (0,1,9),true,(124289/1000000)⟩, ⟨areaIndex (0,1,9),false,(3213644743/5000000000)⟩, ⟨areaIndex (0,2,3),true,(93723/250000)⟩,
   ⟨areaIndex (0,2,3),false,(876486774551/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(18967/125000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(14751/100000)⟩, ⟨areaIndex (0,2,7),false,(258739/500000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),false,(537351/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),false,(240537/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(17527/25000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),false,(526733/1000000)⟩, ⟨areaIndex (0,5,9),true,(175629/500000)⟩, ⟨areaIndex (0,7,8),false,(434757/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(319897/1000000)⟩, ⟨areaIndex (0,8,9),false,(620757/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (1,2,7),false,(123199/250000)⟩, ⟨areaIndex (1,3,4),false,(127663/200000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(190777/1000000)⟩, ⟨areaIndex (1,3,8),false,(292641/500000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,5),true,(81429/250000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(53409/125000)⟩, ⟨areaIndex (1,4,9),false,(43341260431/50000000000)⟩, ⟨areaIndex (1,5,7),true,(349899/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(23223/31250)⟩, ⟨areaIndex (1,5,8),false,(116527/200000)⟩, ⟨areaIndex (1,5,9),true,(535899/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(166671/500000)⟩, ⟨areaIndex (1,8,9),false,(358339/500000)⟩,
   ⟨areaIndex (2,3,4),true,(328017/1000000)⟩, ⟨areaIndex (2,3,4),false,(327601777/500000000)⟩, ⟨areaIndex (2,3,5),true,(703781/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(341401/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(671983/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(123191/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(207013/500000)⟩, ⟨areaIndex (2,5,7),true,(76467/500000)⟩, ⟨areaIndex (2,5,7),false,(236351/500000)⟩,
   ⟨areaIndex (2,5,8),false,(212147/500000)⟩, ⟨areaIndex (2,5,9),false,(329351/500000)⟩, ⟨areaIndex (2,7,8),true,(25983/250000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(357667875013/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(142017/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(88087/250000)⟩,
   ⟨areaIndex (3,5,7),false,(3977/6250)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(168297/500000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,9),false,(105174884529/250000000000)⟩, ⟨areaIndex (4,5,7),true,(28723/100000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(82259/250000)⟩, ⟨areaIndex (4,5,9),true,(170649/500000)⟩,
   ⟨areaIndex (4,5,9),false,(330533/500000)⟩, ⟨areaIndex (4,8,9),true,(155299/1000000)⟩, ⟨areaIndex (4,8,9),false,(11681/25000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(69361/250000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmppmStage2
