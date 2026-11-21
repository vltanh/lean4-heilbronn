module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHLpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(213019/1000000)), ((21139/200000),(201211/500000)), ((283403/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(10327/15625)), ((226711/250000),(1)), ((21133/200000),(386039/1000000)), ((100321/250000),(774649/1000000)), ((788513/1000000),(881851/1000000)), ((362669/1000000),(683183/1000000)), ((329987/1000000),(149403/250000)), ((186651/500000),(360669/500000)), ((788513/1000000),(1)), ((119863/1000000),(437363/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,8,9) true, Bracket.fact (3,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (6,7,9) false, Bracket.fact (1,6,8) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (0,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(166469242719/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩, ⟨areaIndex (3,4,9),false,(99530659713/200000000000)⟩,
   ⟨areaIndex (2,5,6),false,(105537313783/250000000000)⟩, ⟨areaIndex (2,4,5),false,(170370694561/250000000000)⟩, ⟨areaIndex (2,3,5),false,(473643521/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(591058257/1000000000)⟩, ⟨areaIndex (1,5,9),false,(188106416457/200000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩,
   ⟨areaIndex (1,4,5),false,(10327/15625)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(9089174799/15625000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(855129348913/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(824816688037/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(18956247573/62500000000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (0,1,3),false,(246146110991/500000000000)⟩, ⟨areaIndex (0,1,2),false,(82638803879/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(44195698987/200000000000)⟩,
   ⟨areaIndex (4,5,8),true,(51799339001/500000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(4575170483/12500000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(392901151787/500000000000)⟩, ⟨areaIndex (1,3,4),true,(181556529/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(2564918169/7812500000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(46427486271/200000000000)⟩,
   ⟨areaIndex (0,2,4),true,(529729830031/1000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (166469242719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (806805291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (99530659713/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,6) true false
      [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5])] (105537313783/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (170370694561/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (473643521/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (591058257/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (188106416457/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (42994856361/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (10327/15625) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36016456467/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (9089174799/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (68918030451/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (855129348913/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (824816688037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (18956247573/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (246146110991/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (82638803879/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (44195698987/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true true
      [((1),[4, 11]), ((1),[5, 10]), ((-1),[4, 5]), ((-1),[10])] (51799339001/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (4575170483/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (392901151787/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (181556529/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (2564918169/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (46427486271/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (529729830031/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,3,6⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,6,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 3 2 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 6 1 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 2 0 3 5 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 3 5 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 3 4 5 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 5 0 3 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 4 0 5 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 7 0 1 5 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 8 0 1 2 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 7 2 3 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 8 0 1 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 9 1 2 3 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 6 0 1 2 3

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 9 0 2 3 4

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 1 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 9 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,1,2,5)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,5,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,1,5,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,4,5,6)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,5,6,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,2,3,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,2,4,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,3,4,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,3,4,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,5,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,5,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,5,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-1),[(0,5,9),(0,1,5)]), ((105741/100000),[(0,5,9)]), ((-105741/100000),[(1,5,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 5 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((-1),[(0,5,8),(0,1,5)]), ((1023/1000),[(0,5,8)]), ((-1023/1000),[(1,5,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms57 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,3,4) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,4,5) 6

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,2,3) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,2,4) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,3,4) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,5,9) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,3,4) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (2,3,8) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,5,9) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (3,4,9) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (3,5,9) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (3,8,9) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 0 6 3 5 8 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 0 8 1 2 3 5

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 1 8 0 4 5 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 1 9 0 3 5 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 3 0 5 7 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 3 7 0 1 2 5

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 5 6 0 1 2 4

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 5 7 0 1 2 3

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 5 7 0 1 4 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 5 8 0 2 3 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 5 8 1 2 3 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 8 9 0 3 4 5

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (0,3,5,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,5,8,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (1,5,7,8)

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (1,5,8,9)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (3,4,7,9)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .fan (0,5,7) 8

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .fan (0,5,9) 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .fan (1,4,7) 8

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .fan (1,4,9) 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .fan (1,5,7) 8

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .fan (2,3,5) 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨0,1,5,6,8⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨3,0,1,2,5⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨5,0,1,6,7⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 0 8 1 3 5 9

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 0 8 2 4 7 9

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 2 3 1 4 7 9

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 2 7 0 1 3 5

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 5 6 0 1 2 7

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 5 8 0 1 2 9

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .six 5 8 2 3 4 9

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 5 9 0 2 7 8

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .affine (0,1,2,4)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .affine (0,1,5,6)

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .fan (0,1,5) 6

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .plucker ⟨6,0,4,5,7⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 0 6 1 2 3 5

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 0 6 3 4 5 8

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 3 8 0 1 5 9

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .affine (0,2,5,6)

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .affine (0,4,8,9)

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .affine (1,4,8,9)

def clause125 : Clause := [(relation125.index facts true).getD []]

def terms126 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause126 : Clause := [(terms126.index facts).getD []]

theorem clause126_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause126).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms126 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms126,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation127 : Relation := .plucker ⟨5,0,1,6,9⟩

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .plucker ⟨6,0,4,5,9⟩

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .six 0 6 2 3 4 5

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .six 1 3 2 5 8 9

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .six 2 3 4 7 8 9

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .affine (3,7,8,9)

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .fan (1,3,5) 8

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .affine (1,3,5,8)

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .fan (0,4,7) 8

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .fan (2,3,5) 8

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .plucker ⟨0,3,5,8,9⟩

def clause140 : Clause := [(relation140.index facts false).getD []]

def relation141 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause141 : Clause := [(relation141.index facts true).getD []]

def relation142 : Relation := .six 2 3 0 4 7 9

def clause142 : Clause := [(relation142.index facts false).getD []]

def relation143 : Relation := .six 3 7 0 4 5 9

def clause143 : Clause := [(relation143.index facts false).getD []]

def relation144 : Relation := .six 4 9 0 1 3 5

def clause144 : Clause := [(relation144.index facts true).getD []]

def relation145 : Relation := .six 7 9 0 3 4 5

def clause145 : Clause := [(relation145.index facts false).getD []]

def relation146 : Relation := .affine (0,3,8,9)

def clause146 : Clause := [(relation146.index facts false).getD []]

def relation147 : Relation := .affine (0,5,7,8)

def clause147 : Clause := [(relation147.index facts false).getD []]

def relation148 : Relation := .affine (2,3,5,8)

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .plucker ⟨0,5,6,8,9⟩

def clause150 : Clause := [(relation150.index facts false).getD []]

def relation151 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause151 : Clause := [(relation151.index facts false).getD []]

def relation152 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause152 : Clause := [(relation152.index facts true).getD []]

def relation153 : Relation := .six 0 6 3 4 5 9

def clause153 : Clause := [(relation153.index facts true).getD []]

def relation154 : Relation := .six 0 8 1 3 5 7

def clause154 : Clause := [(relation154.index facts false).getD []]

def relation155 : Relation := .six 1 3 0 4 5 9

def clause155 : Clause := [(relation155.index facts true).getD []]

def relation156 : Relation := .six 5 6 0 1 2 8

def clause156 : Clause := [(relation156.index facts false).getD []]

def relation157 : Relation := .six 5 8 0 4 7 9

def clause157 : Clause := [(relation157.index facts true).getD []]

def relation158 : Relation := .six 7 9 0 1 3 5

def clause158 : Clause := [(relation158.index facts true).getD []]

def relation159 : Relation := .affine (1,3,8,9)

def clause159 : Clause := [(relation159.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156, clause157, clause158, clause159]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   clause126_holds S hs,
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation157 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation158 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation159 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[71, 67, 47],⟨areaIndex (0,2,3),true,(418137/1000000)⟩⟩, .regular ⟨.polynomial 1,[19, 67, 61],⟨areaIndex (3,5,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[77, 70, 76, 1, 22],⟨areaIndex (0,1,3),true,(46707/200000)⟩⟩, .regular ⟨.polynomial 3,[78, 67, 77, 75, 23],⟨areaIndex (0,1,4),true,(2799/12500)⟩⟩,
   .regular ⟨.polynomial 4,[79, 65, 78, 75, 24],⟨areaIndex (0,1,7),true,(83327/500000)⟩⟩, .regular ⟨.polynomial 5,[80, 64, 79, 75, 25],⟨areaIndex (0,1,9),true,(116623/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 66, 72, 67, 24],⟨areaIndex (0,7,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 7,[82, 61, 81, 64, 32],⟨areaIndex (1,2,5),true,(306567/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 58, 60, 59, 19],⟨areaIndex (1,5,8),true,(37177/250000)⟩⟩, .regular ⟨.polynomial 9,[63, 56, 62, 57, 22],⟨areaIndex (3,5,7),true,(99151/500000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 47, 55, 49, 16],⟨areaIndex (3,5,9),true,(13689/40000)⟩⟩, .regular ⟨.polynomial 11,[85, 59, 79, 3, 21],⟨areaIndex (0,2,5),true,(410417/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(410417/1000000)⟩, ⟨areaIndex (3,5,9),true,(13689/40000)⟩, ⟨areaIndex (3,5,7),true,(99151/500000)⟩,
   ⟨areaIndex (1,5,8),true,(37177/250000)⟩, ⟨areaIndex (1,2,5),true,(306567/1000000)⟩, ⟨areaIndex (0,7,8),true,(25703/250000)⟩,
   ⟨areaIndex (0,1,9),true,(116623/1000000)⟩, ⟨areaIndex (0,1,7),true,(83327/500000)⟩, ⟨areaIndex (0,1,4),true,(2799/12500)⟩,
   ⟨areaIndex (0,1,3),true,(46707/200000)⟩, ⟨areaIndex (3,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,2,3),true,(418137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[80, 61, 74, 66, 36],⟨areaIndex (3,5,6),true,(97139/250000)⟩⟩, .regular ⟨.polynomial 13,[77, 62, 75, 64, 37],⟨areaIndex (4,5,6),true,(169363/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[76, 5, 74, 63, 38],⟨areaIndex (5,6,8),true,(7019/62500)⟩⟩, .regular ⟨.polynomial 15,[79, 5, 76, 54, 33],⟨areaIndex (4,5,7),true,(2128/15625)⟩⟩,
   .regular ⟨.polynomial 16,[84, 44, 76, 5, 30],⟨areaIndex (3,5,8),true,(36363/200000)⟩⟩, .regular ⟨.polynomial 17,[78, 45, 77, 46, 31],⟨areaIndex (5,7,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 45, 58, 54, 18],⟨areaIndex (2,7,8),true,(103911/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 60, 78, 75, 26],⟨areaIndex (0,2,9),true,(103217/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[65, 52, 61, 57, 21],⟨areaIndex (2,4,9),true,(3811/31250)⟩⟩, .regular ⟨.polynomial 21,[63, 86, 49, 20, 62, 87, 39],⟨areaIndex (2,8,9),true,(103143/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[77, 84, 61, 95, 76, 85, 31],⟨areaIndex (0,3,6),true,(174751/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 98, 83, 80, 89, 15, 41],⟨areaIndex (1,2,8),true,(70023/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(70023/500000)⟩, ⟨areaIndex (0,3,6),true,(174751/1000000)⟩, ⟨areaIndex (2,8,9),true,(103143/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(3811/31250)⟩, ⟨areaIndex (0,2,9),true,(103217/1000000)⟩, ⟨areaIndex (2,7,8),true,(103911/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(25703/250000)⟩, ⟨areaIndex (3,5,8),true,(36363/200000)⟩, ⟨areaIndex (4,5,7),true,(2128/15625)⟩,
   ⟨areaIndex (5,6,8),true,(7019/62500)⟩, ⟨areaIndex (4,5,6),true,(169363/1000000)⟩, ⟨areaIndex (3,5,6),true,(97139/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52, 79, 58, 75, 13, 74, 32],⟨areaIndex (3,5,8),true,(195039/1000000)⟩⟩, .regular ⟨.polynomial 24,[53, 80, 59, 76, 14, 75, 23],⟨areaIndex (1,4,9),true,(330057/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 71, 56, 74, 58, 73, 32],⟨areaIndex (5,7,9),true,(41349/250000)⟩⟩, .regular ⟨.polynomial 26,[93, 68, 61, 15, 92, 69, 32],⟨areaIndex (0,8,9),true,(175659/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[88, 65, 56, 97, 0, 67, 42],⟨areaIndex (3,4,8),true,(141693/1000000)⟩⟩, .regular ⟨.polynomial 28,[103, 64, 88, 82, 23, 19, 36],⟨areaIndex (0,3,7),true,(120799/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[105, 5, 22, 96, 104, 76, 50],⟨areaIndex (1,3,8),true,(40111/250000)⟩⟩, .regular ⟨.polynomial 30,[79, 61, 72, 69, 76, 15, 32],⟨areaIndex (2,4,7),true,(25571/200000)⟩⟩,
   .regular ⟨.polynomial 31,[29, 65, 100, 82, 106, 3, 42],⟨areaIndex (0,4,8),true,(129541/1000000)⟩⟩, .regular ⟨.polynomial 32,[90, 63, 80, 7, 86, 12, 35],⟨areaIndex (1,2,7),true,(4269/31250)⟩⟩,
   .regular ⟨.polynomial 33,[109, 21, 91, 96, 33, 83, 37],⟨areaIndex (0,1,3),true,(239179/1000000)⟩⟩, .regular ⟨.polynomial 34,[34, 65, 104, 75, 107, 70, 41],⟨areaIndex (0,7,9),true,(200799/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(200799/1000000)⟩, ⟨areaIndex (0,1,3),true,(239179/1000000)⟩, ⟨areaIndex (1,2,7),true,(4269/31250)⟩,
   ⟨areaIndex (0,4,8),true,(129541/1000000)⟩, ⟨areaIndex (2,4,7),true,(25571/200000)⟩, ⟨areaIndex (1,3,8),true,(40111/250000)⟩,
   ⟨areaIndex (0,3,7),true,(120799/1000000)⟩, ⟨areaIndex (3,4,8),true,(141693/1000000)⟩, ⟨areaIndex (0,8,9),true,(175659/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(41349/250000)⟩, ⟨areaIndex (1,4,9),true,(330057/1000000)⟩, ⟨areaIndex (3,5,8),true,(195039/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[93, 9, 90, 76, 28, 71, 41],⟨areaIndex (1,7,9),true,(38989/250000)⟩⟩, .regular ⟨.polynomial 36,[76, 77, 81, 72, 85, 67, 43],⟨areaIndex (5,7,9),true,(46407/250000)⟩⟩,
   .regular ⟨.polynomial 37,[64, 112, 58],⟨areaIndex (1,2,5),false,(662187/1000000)⟩⟩, .regular ⟨.polynomial 38,[63, 34, 100],⟨areaIndex (1,5,7),true,(506467/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[114, 63, 54],⟨areaIndex (1,5,9),false,(904437/1000000)⟩⟩, .regular ⟨.polynomial 40,[112, 11, 88],⟨areaIndex (0,2,3),true,(27871/62500)⟩⟩,
   .regular ⟨.polynomial 41,[108, 9, 13],⟨areaIndex (0,3,4),true,(182117/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 7, 78],⟨areaIndex (0,3,9),true,(207299/500000)⟩⟩,
   .regular ⟨.polynomial 43,[107, 106, 30],⟨areaIndex (0,4,5),true,(355363/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 38, 76],⟨areaIndex (0,4,7),true,(325353/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[108, 104, 31],⟨areaIndex (0,5,8),true,(4661/15625)⟩⟩, .regular ⟨.polynomial 46,[13, 100, 94],⟨areaIndex (1,2,3),true,(20163/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(20163/62500)⟩, ⟨areaIndex (0,5,8),true,(4661/15625)⟩, ⟨areaIndex (0,4,7),true,(325353/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(355363/1000000)⟩, ⟨areaIndex (0,3,9),true,(207299/500000)⟩, ⟨areaIndex (0,3,4),true,(182117/500000)⟩,
   ⟨areaIndex (0,2,3),true,(27871/62500)⟩, ⟨areaIndex (1,5,9),false,(904437/1000000)⟩, ⟨areaIndex (1,5,7),true,(506467/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(662187/1000000)⟩, ⟨areaIndex (5,7,9),true,(46407/250000)⟩, ⟨areaIndex (1,7,9),true,(38989/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[24, 98, 91],⟨areaIndex (1,2,4),true,(163023/500000)⟩⟩, .regular ⟨.polynomial 48,[18, 99, 20],⟨areaIndex (1,3,4),true,(395137/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[103, 13, 85],⟨areaIndex (1,3,9),true,(85489/250000)⟩⟩, .regular ⟨.polynomial 50,[98, 19, 89],⟨areaIndex (2,3,4),true,(62771/200000)⟩⟩,
   .regular ⟨.polynomial 51,[99, 33, 88],⟨areaIndex (2,3,8),true,(289911/1000000)⟩⟩, .regular ⟨.polynomial 52,[95, 34, 35],⟨areaIndex (2,5,7),true,(299723/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[96, 32, 82],⟨areaIndex (2,5,9),true,(289143/1000000)⟩⟩, .regular ⟨.polynomial 54,[45, 90, 17],⟨areaIndex (3,5,9),true,(47693/100000)⟩⟩,
   .support 55 ⟨areaIndex (0,5,9), areaIndex (0,1,5), areaIndex (1,5,9), (105741/100000)⟩ [115, 80] ⟨areaIndex (1,5,9),true,(23077/50000)⟩, .support 56 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [10, 81] ⟨areaIndex (1,5,8),true,(12189/62500)⟩,
   .regular ⟨.polynomial 57,[10],⟨areaIndex (1,2,5),true,(20163/62500)⟩⟩, .regular ⟨.polynomial 57,[20],⟨areaIndex (1,2,3),false,(662187/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(662187/1000000)⟩, ⟨areaIndex (1,2,5),true,(20163/62500)⟩, ⟨areaIndex (1,5,8),true,(12189/62500)⟩,
   ⟨areaIndex (1,5,9),true,(23077/50000)⟩, ⟨areaIndex (3,5,9),true,(47693/100000)⟩, ⟨areaIndex (2,5,9),true,(289143/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(299723/1000000)⟩, ⟨areaIndex (2,3,8),true,(289911/1000000)⟩, ⟨areaIndex (2,3,4),true,(62771/200000)⟩,
   ⟨areaIndex (1,3,9),true,(85489/250000)⟩, ⟨areaIndex (1,3,4),true,(395137/1000000)⟩, ⟨areaIndex (1,2,4),true,(163023/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[99],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,2, true⟩,[85, 110, 123, 134, 136, 81],⟨areaIndex (0,2,6),false,(43003/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[86, 111, 124, 135, 17, 113],⟨areaIndex (4,5,6),true,(94707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[85, 110, 33, 134, 83, 81],⟨areaIndex (0,5,7),false,(153127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[86, 111, 34, 135, 60, 76, 75],⟨areaIndex (1,4,7),false,(323759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[87, 112, 35, 136, 139, 26, 75],⟨areaIndex (1,5,7),false,(399517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[88, 113, 36, 137, 21, 110, 105],⟨areaIndex (4,5,7),true,(83241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[85, 42, 20, 133, 37, 128],⟨areaIndex (0,7,8),true,(57137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[86, 43, 21, 134, 24, 127],⟨areaIndex (0,8,9),true,(213851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[87, 44, 22, 135, 144, 21, 10],⟨areaIndex (1,2,8),true,(97541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[88, 45, 23, 136, 65, 123, 30],⟨areaIndex (1,7,8),true,(15301/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[89, 46, 24, 137, 65, 20, 14],⟨areaIndex (1,8,9),true,(717/3125)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(717/3125)⟩, ⟨areaIndex (1,7,8),true,(15301/100000)⟩, ⟨areaIndex (1,2,8),true,(97541/500000)⟩,
   ⟨areaIndex (0,8,9),true,(213851/1000000)⟩, ⟨areaIndex (0,7,8),true,(57137/500000)⟩, ⟨areaIndex (4,5,7),true,(83241/500000)⟩,
   ⟨areaIndex (1,5,7),false,(399517/500000)⟩, ⟨areaIndex (1,4,7),false,(323759/500000)⟩, ⟨areaIndex (0,5,7),false,(153127/200000)⟩,
   ⟨areaIndex (4,5,6),true,(94707/500000)⟩, ⟨areaIndex (0,2,6),false,(43003/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[89, 107, 36, 42, 147, 24, 128],⟨areaIndex (1,2,7),true,(151573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, false⟩,[9, 55, 5, 26, 28, 6],⟨areaIndex (4,5,8),true,(112583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[88, 102, 5, 27, 31, 113, 111],⟨areaIndex (3,4,8),true,(1847/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[89, 103, 6, 28, 143, 19],⟨areaIndex (3,5,8),true,(234977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[90, 104, 7, 29, 30, 9, 106],⟨areaIndex (4,7,8),true,(27081/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[91, 105, 8, 30, 138, 39],⟨areaIndex (5,7,8),true,(68123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[18, 125, 131, 5, 28, 26],⟨areaIndex (3,4,7),true,(99573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[19, 126, 132, 6, 133, 127],⟨areaIndex (3,5,7),true,(51957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[20, 127, 133, 7, 131, 124, 119],⟨areaIndex (4,5,7),true,(173441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[92, 6, 131, 50, 154, 58, 144],⟨areaIndex (0,6,8),true,(51777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[17, 5, 11, 132, 156, 37, 143],⟨areaIndex (0,5,8),true,(356649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[17, 5, 12, 25, 139, 28, 123],⟨areaIndex (2,8,9),true,(408/3125)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(408/3125)⟩, ⟨areaIndex (0,5,8),true,(356649/1000000)⟩, ⟨areaIndex (0,6,8),true,(51777/500000)⟩,
   ⟨areaIndex (4,5,7),true,(173441/1000000)⟩, ⟨areaIndex (3,5,7),true,(51957/250000)⟩, ⟨areaIndex (3,4,7),true,(99573/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(68123/500000)⟩, ⟨areaIndex (4,7,8),true,(27081/200000)⟩, ⟨areaIndex (3,5,8),true,(234977/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(1847/10000)⟩, ⟨areaIndex (4,5,8),true,(112583/1000000)⟩, ⟨areaIndex (1,2,7),true,(151573/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[23, 4, 30, 131, 96, 95, 135],⟨areaIndex (1,4,7),false,(16011/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[24, 9, 127, 32, 160, 50, 159],⟨areaIndex (0,1,8),true,(167441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[90, 12, 128, 129, 126, 116, 48],⟨areaIndex (7,8,9),true,(2641/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[89, 117, 122, 8, 45, 159, 67],⟨areaIndex (0,2,7),true,(30871/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[90, 118, 123, 9, 40, 39, 144],⟨areaIndex (1,2,7),true,(179459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[91, 119, 124, 10, 137, 133, 34],⟨areaIndex (2,5,7),true,(96041/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[92, 120, 125, 11, 37, 133, 6],⟨areaIndex (2,7,8),true,(137313/1000000)⟩⟩, .regular ⟨.polynomial 59,[127, 13],⟨areaIndex (2,3,5),true,(23003/31250)⟩⟩,
   .regular ⟨.polynomial 0,[4, 62, 139],⟨areaIndex (0,2,3),true,(460767/1000000)⟩⟩, .regular ⟨.polynomial 60,[159, 60, 18],⟨areaIndex (0,3,4),true,(407241/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[112, 160, 11],⟨areaIndex (3,5,8),false,(53811/125000)⟩⟩, .regular ⟨.polynomial 61,[158, 157, 32],⟨areaIndex (0,4,5),true,(187707/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(187707/500000)⟩, ⟨areaIndex (3,5,8),false,(53811/125000)⟩, ⟨areaIndex (0,3,4),true,(407241/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(460767/1000000)⟩, ⟨areaIndex (2,3,5),true,(23003/31250)⟩, ⟨areaIndex (2,7,8),true,(137313/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(96041/250000)⟩, ⟨areaIndex (1,2,7),true,(179459/1000000)⟩, ⟨areaIndex (0,2,7),true,(30871/125000)⟩,
   ⟨areaIndex (7,8,9),true,(2641/25000)⟩, ⟨areaIndex (0,1,8),true,(167441/1000000)⟩, ⟨areaIndex (1,4,7),false,(16011/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[7, 149, 143],⟨areaIndex (1,2,3),true,(365459/1000000)⟩⟩, .regular ⟨.polynomial 63,[27, 147, 140],⟨areaIndex (1,2,4),true,(190541/500000)⟩⟩,
   .regular ⟨.polynomial 64,[67, 148, 23],⟨areaIndex (1,3,4),true,(6846/15625)⟩⟩, .regular ⟨.polynomial 65,[41, 27, 127],⟨areaIndex (1,5,9),true,(64683/125000)⟩⟩,
   .regular ⟨.polynomial 66,[147, 68, 21],⟨areaIndex (2,3,4),true,(80107/250000)⟩⟩, .regular ⟨.polynomial 67,[148, 10, 137],⟨areaIndex (2,3,8),true,(323313/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[144, 18, 130],⟨areaIndex (2,5,9),true,(3957/12500)⟩⟩, .regular ⟨.polynomial 69,[24, 138, 133],⟨areaIndex (3,4,9),true,(285573/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[24, 139, 66],⟨areaIndex (3,5,9),true,(60807/125000)⟩⟩, .regular ⟨.polynomial 71,[141, 140, 18],⟨areaIndex (3,8,9),true,(7291/25000)⟩⟩,
   .regular ⟨.polynomial 4,[181, 167, 180, 18, 126],⟨areaIndex (0,1,7),true,(85993/500000)⟩⟩, .regular ⟨.polynomial 5,[182, 166, 181, 87, 127],⟨areaIndex (0,1,9),true,(120297/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(120297/1000000)⟩, ⟨areaIndex (0,1,7),true,(85993/500000)⟩, ⟨areaIndex (3,8,9),true,(7291/25000)⟩,
   ⟨areaIndex (3,5,9),true,(60807/125000)⟩, ⟨areaIndex (3,4,9),true,(285573/1000000)⟩, ⟨areaIndex (2,5,9),true,(3957/12500)⟩,
   ⟨areaIndex (2,3,8),true,(323313/1000000)⟩, ⟨areaIndex (2,3,4),true,(80107/250000)⟩, ⟨areaIndex (1,5,9),true,(64683/125000)⟩,
   ⟨areaIndex (1,3,4),true,(6846/15625)⟩, ⟨areaIndex (1,2,4),true,(190541/500000)⟩, ⟨areaIndex (1,2,3),true,(365459/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[78, 25, 174, 169, 126],⟨areaIndex (0,7,8),true,(122281/1000000)⟩⟩, .regular ⟨.polynomial 7,[184, 163, 183, 12, 134],⟨areaIndex (1,2,5),true,(177783/500000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 157, 163, 9, 50],⟨areaIndex (3,4,7),true,(13317/125000)⟩⟩, .regular ⟨.polynomial 9,[165, 158, 164, 19, 51],⟨areaIndex (3,5,7),true,(213741/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[186, 20, 180, 2, 122],⟨areaIndex (0,2,5),true,(228311/500000)⟩⟩, .regular ⟨.polynomial 13,[17, 162, 175, 164, 137],⟨areaIndex (4,5,6),true,(194679/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[18, 9, 173, 153, 132],⟨areaIndex (4,5,9),true,(35103/125000)⟩⟩, .regular ⟨.polynomial 16,[183, 143, 32, 10, 129],⟨areaIndex (3,5,8),true,(270453/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[177, 144, 33, 78, 130],⟨areaIndex (5,7,8),true,(148551/1000000)⟩⟩, .regular ⟨.polynomial 74,[183, 145, 34, 11, 22],⟨areaIndex (0,8,9),true,(261707/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[16, 146, 160, 12, 23],⟨areaIndex (2,8,9),true,(2657/20000)⟩⟩, .regular ⟨.polynomial 19,[11, 16, 178, 175, 78],⟨areaIndex (0,2,9),true,(56733/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(56733/500000)⟩, ⟨areaIndex (2,8,9),true,(2657/20000)⟩, ⟨areaIndex (0,8,9),true,(261707/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(148551/1000000)⟩, ⟨areaIndex (3,5,8),true,(270453/1000000)⟩, ⟨areaIndex (4,5,9),true,(35103/125000)⟩,
   ⟨areaIndex (4,5,6),true,(194679/1000000)⟩, ⟨areaIndex (0,2,5),true,(228311/500000)⟩, ⟨areaIndex (3,5,7),true,(213741/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(13317/125000)⟩, ⟨areaIndex (1,2,5),true,(177783/500000)⟩, ⟨areaIndex (0,7,8),true,(122281/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[21, 182, 159, 193, 174, 183, 129],⟨areaIndex (0,3,6),true,(185309/1000000)⟩⟩, .regular ⟨.polynomial 76,[149, 0, 15, 183, 16, 39, 26],⟨areaIndex (0,6,9),true,(110027/500000)⟩⟩,
   .regular ⟨.polynomial 77,[25, 39, 30, 36, 12, 188, 132],⟨areaIndex (0,2,8),true,(144753/500000)⟩⟩, .regular ⟨.polynomial 23,[7, 198, 40, 26, 189, 13, 141],⟨areaIndex (1,2,8),true,(214239/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[28, 52, 9, 38, 183, 174, 139],⟨areaIndex (1,5,8),true,(112311/500000)⟩⟩, .regular ⟨.polynomial 79,[9, 17, 42, 74, 191, 25, 143],⟨areaIndex (1,8,9),true,(23021/100000)⟩⟩,
   .regular ⟨.polynomial 80,[187, 171, 88, 33, 185, 173, 65],⟨areaIndex (0,7,9),true,(236621/1000000)⟩⟩, .regular ⟨.polynomial 25,[46, 172, 157, 35, 12, 174, 133],⟨areaIndex (5,7,9),true,(187297/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[45, 24, 156, 34, 10, 167, 142],⟨areaIndex (3,4,8),true,(46601/250000)⟩⟩, .regular ⟨.polynomial 81,[204, 17, 16, 182, 203, 176, 90],⟨areaIndex (0,3,7),true,(33333/250000)⟩⟩,
   .regular ⟨.polynomial 29,[205, 14, 20, 196, 204, 28, 150],⟨areaIndex (1,3,8),true,(19129/100000)⟩⟩, .regular ⟨.polynomial 30,[39, 161, 28, 20, 176, 50, 132],⟨areaIndex (2,4,7),true,(73321/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(73321/500000)⟩, ⟨areaIndex (1,3,8),true,(19129/100000)⟩, ⟨areaIndex (0,3,7),true,(33333/250000)⟩,
   ⟨areaIndex (3,4,8),true,(46601/250000)⟩, ⟨areaIndex (5,7,9),true,(187297/1000000)⟩, ⟨areaIndex (0,7,9),true,(236621/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(23021/100000)⟩, ⟨areaIndex (1,5,8),true,(112311/500000)⟩, ⟨areaIndex (1,2,8),true,(214239/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(144753/500000)⟩, ⟨areaIndex (0,6,9),true,(110027/500000)⟩, ⟨areaIndex (0,3,6),true,(185309/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[207, 119, 35, 194, 39, 181, 135],⟨areaIndex (0,1,3),true,(267617/1000000)⟩⟩, .regular ⟨.polynomial 82,[208, 19, 35, 195, 205, 182, 136],⟨areaIndex (0,1,4),true,(12177/50000)⟩⟩,
   .regular ⟨.polynomial 83,[209, 22, 37, 195, 1, 44, 68],⟨areaIndex (0,2,3),true,(235481/500000)⟩⟩, .regular ⟨.polynomial 84,[1, 18, 185, 196, 49, 54, 69],⟨areaIndex (0,4,8),true,(162397/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[1, 19, 183, 53, 6, 178, 41],⟨areaIndex (0,2,7),true,(26837/100000)⟩⟩, .regular ⟨.polynomial 86,[40, 20, 184, 12, 190, 179, 42],⟨areaIndex (1,2,7),true,(24341/125000)⟩⟩,
   .regular ⟨.polynomial 35,[41, 10, 192, 178, 28, 173, 77],⟨areaIndex (1,7,9),true,(192499/1000000)⟩⟩, .regular ⟨.polynomial 36,[178, 179, 183, 174, 47, 169, 145],⟨areaIndex (5,7,9),true,(48063/250000)⟩⟩,
   .regular ⟨.polynomial 87,[46, 168, 179, 22, 44, 34, 158],⟨areaIndex (4,8,9),true,(4877/25000)⟩⟩, .regular ⟨.polynomial 41,[207, 5, 12],⟨areaIndex (0,3,4),true,(441801/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[208, 59, 26],⟨areaIndex (0,3,5),true,(360051/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 16, 178],⟨areaIndex (0,3,9),true,(462953/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(462953/1000000)⟩, ⟨areaIndex (0,3,5),true,(360051/500000)⟩, ⟨areaIndex (0,3,4),true,(441801/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(4877/25000)⟩, ⟨areaIndex (5,7,9),true,(48063/250000)⟩, ⟨areaIndex (1,7,9),true,(192499/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(24341/125000)⟩, ⟨areaIndex (0,2,7),true,(26837/100000)⟩, ⟨areaIndex (0,4,8),true,(162397/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(235481/500000)⟩, ⟨areaIndex (0,1,4),true,(12177/50000)⟩, ⟨areaIndex (0,1,3),true,(267617/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[207, 206, 30],⟨areaIndex (0,4,5),true,(380679/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 36, 68],⟨areaIndex (0,4,7),true,(420083/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[63, 28, 174],⟨areaIndex (0,5,9),true,(177839/250000)⟩⟩, .regular ⟨.polynomial 46,[9, 200, 194],⟨areaIndex (1,2,3),true,(47591/125000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 198, 191],⟨areaIndex (1,2,4),true,(400239/1000000)⟩⟩, .regular ⟨.polynomial 48,[18, 199, 20],⟨areaIndex (1,3,4),true,(235347/500000)⟩⟩,
   .regular ⟨.polynomial 49,[203, 11, 185],⟨areaIndex (1,3,9),true,(378499/1000000)⟩⟩, .regular ⟨.polynomial 90,[26, 80, 34],⟨areaIndex (1,5,7),true,(526183/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[27, 26, 180],⟨areaIndex (1,5,9),true,(68479/125000)⟩⟩, .regular ⟨.polynomial 50,[200, 21, 42],⟨areaIndex (2,3,4),true,(173089/500000)⟩⟩,
   .regular ⟨.polynomial 53,[196, 35, 182],⟨areaIndex (2,5,9),true,(6377/20000)⟩⟩, .regular ⟨.polynomial 92,[44, 190, 185],⟨areaIndex (3,4,9),true,(36567/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(36567/125000)⟩, ⟨areaIndex (2,5,9),true,(6377/20000)⟩, ⟨areaIndex (2,3,4),true,(173089/500000)⟩,
   ⟨areaIndex (1,5,9),true,(68479/125000)⟩, ⟨areaIndex (1,5,7),true,(526183/1000000)⟩, ⟨areaIndex (1,3,9),true,(378499/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(235347/500000)⟩, ⟨areaIndex (1,2,4),true,(400239/1000000)⟩, ⟨areaIndex (1,2,3),true,(47591/125000)⟩,
   ⟨areaIndex (0,5,9),true,(177839/250000)⟩, ⟨areaIndex (0,4,7),true,(420083/1000000)⟩, ⟨areaIndex (0,4,5),true,(380679/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[44, 191, 16],⟨areaIndex (3,5,9),true,(498993/1000000)⟩⟩, .support 56 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [74, 181] ⟨areaIndex (1,5,8),true,(14573/62500)⟩,
   .regular ⟨.polynomial 57,[10],⟨areaIndex (1,2,5),true,(47591/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[183, 208, 221, 232, 14, 210],⟨areaIndex (4,5,6),true,(196061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[182, 207, 30, 23, 180, 178],⟨areaIndex (0,5,7),false,(764051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[183, 208, 31, 24, 235, 122, 171],⟨areaIndex (1,5,7),false,(15881/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[184, 209, 32, 25, 17, 206, 201],⟨areaIndex (4,5,7),true,(43473/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[184, 206, 27, 40, 36, 203, 193],⟨areaIndex (7,8,9),true,(108619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[182, 48, 81, 230, 34, 225],⟨areaIndex (0,7,8),true,(398/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[183, 49, 82, 231, 21, 18],⟨areaIndex (0,8,9),true,(262763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[184, 50, 83, 232, 59, 219, 14],⟨areaIndex (1,7,8),true,(163043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[185, 51, 84, 233, 59, 16, 14],⟨areaIndex (1,8,9),true,(270101/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(270101/1000000)⟩, ⟨areaIndex (1,7,8),true,(163043/1000000)⟩, ⟨areaIndex (0,8,9),true,(262763/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(398/3125)⟩, ⟨areaIndex (7,8,9),true,(108619/1000000)⟩, ⟨areaIndex (4,5,7),true,(43473/250000)⟩,
   ⟨areaIndex (1,5,7),false,(15881/20000)⟩, ⟨areaIndex (0,5,7),false,(764051/1000000)⟩, ⟨areaIndex (4,5,6),true,(196061/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(47591/125000)⟩, ⟨areaIndex (1,5,8),true,(14573/62500)⟩, ⟨areaIndex (3,5,9),true,(498993/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[7, 51, 3, 85, 242, 6],⟨areaIndex (1,5,8),false,(226531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[183, 197, 3, 86, 27, 208, 13],⟨areaIndex (3,4,8),true,(26339/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[184, 198, 4, 87, 27, 13],⟨areaIndex (3,5,8),true,(278291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[185, 199, 5, 88, 25, 8, 201],⟨areaIndex (4,7,8),true,(151711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[186, 200, 6, 89, 233, 32],⟨areaIndex (5,7,8),true,(37809/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[113, 220, 226, 35, 87, 50, 239],⟨areaIndex (0,7,8),true,(32763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[114, 221, 227, 36, 24, 20],⟨areaIndex (3,4,7),true,(28681/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[90, 3, 8, 225, 249, 30, 236],⟨areaIndex (0,5,8),true,(91287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[184, 35, 8, 226, 249, 239, 54],⟨areaIndex (0,6,8),true,(106741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[15, 4, 10, 19, 233, 22, 217],⟨areaIndex (2,8,9),true,(139373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[117, 7, 220, 76, 253, 45, 252],⟨areaIndex (0,1,8),true,(88603/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[181, 209, 214, 4, 31, 30, 235],⟨areaIndex (1,2,7),true,(40837/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(40837/200000)⟩, ⟨areaIndex (0,1,8),true,(88603/500000)⟩, ⟨areaIndex (2,8,9),true,(139373/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(106741/1000000)⟩, ⟨areaIndex (0,5,8),true,(91287/250000)⟩, ⟨areaIndex (3,4,7),true,(28681/250000)⟩,
   ⟨areaIndex (0,7,8),true,(32763/250000)⟩, ⟨areaIndex (5,7,8),true,(37809/250000)⟩, ⟨areaIndex (4,7,8),true,(151711/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(278291/1000000)⟩, ⟨areaIndex (3,4,8),true,(26339/125000)⟩, ⟨areaIndex (1,5,8),false,(226531/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[182, 210, 215, 5, 88, 224, 25],⟨areaIndex (2,5,7),true,(205317/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[183, 211, 216, 6, 79, 224, 3],⟨areaIndex (2,7,8),true,(14673/100000)⟩⟩,
   .regular ⟨.polynomial 59,[218, 9],⟨areaIndex (2,3,5),true,(375543/500000)⟩⟩, .regular ⟨.polynomial 60,[249, 47, 13],⟨areaIndex (0,3,4),true,(466109/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[250, 8, 13],⟨areaIndex (0,3,5),true,(736439/1000000)⟩⟩, .regular ⟨.polynomial 1,[203, 251, 9],⟨areaIndex (3,5,8),false,(421989/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[249, 248, 26],⟨areaIndex (0,4,5),true,(382061/1000000)⟩⟩, .regular ⟨.polynomial 93,[26, 13, 14],⟨areaIndex (0,5,8),false,(481763/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[12, 22, 216],⟨areaIndex (0,5,9),true,(720911/1000000)⟩⟩, .regular ⟨.polynomial 94,[203, 13, 217],⟨areaIndex (0,8,9),false,(421989/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 243, 237],⟨areaIndex (1,2,3),true,(78037/200000)⟩⟩, .regular ⟨.polynomial 64,[60, 241, 21],⟨areaIndex (1,3,4),true,(247501/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(247501/500000)⟩, ⟨areaIndex (1,2,3),true,(78037/200000)⟩, ⟨areaIndex (0,8,9),false,(421989/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(720911/1000000)⟩, ⟨areaIndex (0,5,8),false,(481763/1000000)⟩, ⟨areaIndex (0,4,5),true,(382061/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(421989/1000000)⟩, ⟨areaIndex (0,3,5),true,(736439/1000000)⟩, ⟨areaIndex (0,3,4),true,(466109/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(375543/500000)⟩, ⟨areaIndex (2,7,8),true,(14673/100000)⟩, ⟨areaIndex (2,5,7),true,(205317/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 95,[242, 25, 20],⟨areaIndex (1,4,7),true,(203877/500000)⟩⟩, .regular ⟨.polynomial 96,[243, 25, 52],⟨areaIndex (1,4,9),true,(558181/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[36, 27, 21],⟨areaIndex (1,5,7),true,(547447/1000000)⟩⟩, .regular ⟨.polynomial 65,[37, 27, 223],⟨areaIndex (1,5,9),true,(596269/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[243, 64, 21],⟨areaIndex (2,3,4),true,(177183/500000)⟩⟩, .regular ⟨.polynomial 98,[136, 244, 16],⟨areaIndex (3,5,7),false,(201683/500000)⟩⟩,
   .regular ⟨.polynomial 67,[245, 16, 234],⟨areaIndex (2,3,8),true,(33273/100000)⟩⟩, .regular ⟨.polynomial 68,[241, 21, 227],⟨areaIndex (2,5,9),true,(325373/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[25, 235, 230],⟨areaIndex (3,4,9),true,(75181/250000)⟩⟩, .regular ⟨.polynomial 71,[237, 236, 37],⟨areaIndex (3,8,9),true,(294619/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[277, 13, 276, 82, 222],⟨areaIndex (0,1,9),true,(127207/1000000)⟩⟩, .regular ⟨.polynomial 99,[70, 16, 277, 19, 221],⟨areaIndex (0,1,4),true,(10557/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(10557/40000)⟩, ⟨areaIndex (0,1,9),true,(127207/1000000)⟩, ⟨areaIndex (3,8,9),true,(294619/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(75181/250000)⟩, ⟨areaIndex (2,5,9),true,(325373/1000000)⟩, ⟨areaIndex (2,3,8),true,(33273/100000)⟩,
   ⟨areaIndex (3,5,7),false,(201683/500000)⟩, ⟨areaIndex (2,3,4),true,(177183/500000)⟩, ⟨areaIndex (1,5,9),true,(596269/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(547447/1000000)⟩, ⟨areaIndex (1,4,9),true,(558181/1000000)⟩, ⟨areaIndex (1,4,7),true,(203877/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 100,[278, 27, 25, 266, 16],⟨areaIndex (0,1,6),true,(12003/125000)⟩⟩, .regular ⟨.polynomial 7,[280, 259, 279, 14, 166],⟨areaIndex (0,1,3),true,(137379/500000)⟩⟩,
   .regular ⟨.polynomial 101,[9, 6, 251, 250, 145],⟨areaIndex (2,4,9),true,(33479/200000)⟩⟩, .regular ⟨.polynomial 102,[1, 24, 22, 16, 217],⟨areaIndex (0,2,3),true,(99723/200000)⟩⟩,
   .regular ⟨.polynomial 72,[16, 255, 261, 11, 148],⟨areaIndex (3,4,7),true,(14911/125000)⟩⟩, .regular ⟨.polynomial 9,[263, 256, 262, 26, 149],⟨areaIndex (3,5,7),true,(107923/500000)⟩⟩,
   .regular ⟨.polynomial 11,[284, 27, 25, 51, 220],⟨areaIndex (0,2,5),true,(494799/1000000)⟩⟩, .regular ⟨.polynomial 103,[285, 250, 24, 265, 229],⟨areaIndex (1,4,5),true,(370591/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[27, 261, 274, 266, 236],⟨areaIndex (3,5,6),true,(3997/10000)⟩⟩, .regular ⟨.polynomial 13,[26, 262, 275, 1, 237],⟨areaIndex (4,5,6),true,(98813/500000)⟩⟩,
   .regular ⟨.polynomial 104,[276, 19, 275, 263, 238],⟨areaIndex (5,6,7),true,(325971/1000000)⟩⟩, .regular ⟨.polynomial 73,[28, 58, 26, 254, 233],⟨areaIndex (4,5,9),true,(18299/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(18299/62500)⟩, ⟨areaIndex (5,6,7),true,(325971/1000000)⟩, ⟨areaIndex (4,5,6),true,(98813/500000)⟩,
   ⟨areaIndex (3,5,6),true,(3997/10000)⟩, ⟨areaIndex (1,4,5),true,(370591/1000000)⟩, ⟨areaIndex (0,2,5),true,(494799/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(107923/500000)⟩, ⟨areaIndex (3,4,7),true,(14911/125000)⟩, ⟨areaIndex (0,2,3),true,(99723/200000)⟩,
   ⟨areaIndex (2,4,9),true,(33479/200000)⟩, ⟨areaIndex (0,1,3),true,(137379/500000)⟩, ⟨areaIndex (0,1,6),true,(12003/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 16,[31, 244, 40, 59, 230],⟨areaIndex (3,5,8),true,(71209/250000)⟩⟩, .regular ⟨.polynomial 105,[30, 245, 41, 1, 231],⟨areaIndex (4,5,8),true,(161839/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[279, 246, 42, 78, 232],⟨areaIndex (5,7,8),true,(38273/250000)⟩⟩, .regular ⟨.polynomial 106,[272, 38, 24, 266, 21],⟨areaIndex (1,2,7),true,(44179/200000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 282, 259, 15, 274, 283, 229],⟨areaIndex (0,3,6),true,(38747/200000)⟩⟩, .regular ⟨.polynomial 76,[249, 0, 19, 283, 64, 44, 35],⟨areaIndex (0,6,9),true,(58461/250000)⟩⟩,
   .regular ⟨.polynomial 77,[31, 46, 39, 43, 63, 288, 232],⟨areaIndex (0,2,8),true,(314067/1000000)⟩⟩, .regular ⟨.polynomial 107,[66, 44, 27, 289, 72, 47, 233],⟨areaIndex (0,8,9),true,(142443/500000)⟩⟩,
   .regular ⟨.polynomial 108,[254, 1, 264, 88, 17, 50, 34],⟨areaIndex (2,4,7),true,(156991/1000000)⟩⟩, .regular ⟨.polynomial 78,[38, 57, 9, 46, 36, 275, 240],⟨areaIndex (1,5,8),true,(252373/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[287, 271, 86, 18, 37, 273, 165],⟨areaIndex (0,7,9),true,(250767/1000000)⟩⟩, .regular ⟨.polynomial 109,[34, 272, 257, 36, 33, 274, 233],⟨areaIndex (1,7,9),true,(106689/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(106689/500000)⟩, ⟨areaIndex (0,7,9),true,(250767/1000000)⟩, ⟨areaIndex (1,5,8),true,(252373/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(156991/1000000)⟩, ⟨areaIndex (0,8,9),true,(142443/500000)⟩, ⟨areaIndex (0,2,8),true,(314067/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(58461/250000)⟩, ⟨areaIndex (0,3,6),true,(38747/200000)⟩, ⟨areaIndex (1,2,7),true,(44179/200000)⟩,
   ⟨areaIndex (5,7,8),true,(38273/250000)⟩, ⟨areaIndex (4,5,8),true,(161839/1000000)⟩, ⟨areaIndex (3,5,8),true,(71209/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 110,[22, 47, 43, 8, 302, 275, 238],⟨areaIndex (0,2,7),true,(7611/25000)⟩⟩, .regular ⟨.polynomial 81,[304, 19, 18, 282, 303, 276, 190],⟨areaIndex (0,3,7),true,(138989/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[305, 13, 71, 296, 304, 31, 250],⟨areaIndex (1,3,8),true,(24927/125000)⟩⟩, .regular ⟨.polynomial 31,[25, 13, 46, 281, 305, 61, 241],⟨areaIndex (0,4,8),true,(21681/125000)⟩⟩,
   .regular ⟨.polynomial 33,[307, 19, 41, 294, 24, 281, 235],⟨areaIndex (0,1,3),true,(141929/500000)⟩⟩, .regular ⟨.polynomial 111,[308, 18, 13, 295, 4, 282, 236],⟨areaIndex (0,1,7),true,(187543/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[309, 262, 290, 58, 31, 276, 65],⟨areaIndex (0,2,9),true,(24031/200000)⟩⟩, .regular ⟨.polynomial 113,[38, 263, 34, 277, 280, 17, 49],⟨areaIndex (2,4,9),true,(90019/500000)⟩⟩,
   .regular ⟨.polynomial 114,[7, 264, 62, 36, 13, 96, 250],⟨areaIndex (2,7,8),true,(149219/1000000)⟩⟩, .regular ⟨.polynomial 36,[276, 277, 281, 272, 54, 267, 243],⟨areaIndex (5,7,9),true,(19461/100000)⟩⟩,
   .regular ⟨.polynomial 87,[54, 266, 277, 14, 51, 36, 256],⟨areaIndex (4,8,9),true,(103623/500000)⟩⟩, .regular ⟨.polynomial 115,[265, 35, 260],⟨areaIndex (1,2,4),false,(378241/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(378241/500000)⟩, ⟨areaIndex (4,8,9),true,(103623/500000)⟩, ⟨areaIndex (5,7,9),true,(19461/100000)⟩,
   ⟨areaIndex (2,7,8),true,(149219/1000000)⟩, ⟨areaIndex (2,4,9),true,(90019/500000)⟩, ⟨areaIndex (0,2,9),true,(24031/200000)⟩,
   ⟨areaIndex (0,1,7),true,(187543/1000000)⟩, ⟨areaIndex (0,1,3),true,(141929/500000)⟩, ⟨areaIndex (0,4,8),true,(21681/125000)⟩,
   ⟨areaIndex (1,3,8),true,(24927/125000)⟩, ⟨areaIndex (0,3,7),true,(138989/1000000)⟩, ⟨areaIndex (0,2,7),true,(7611/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 116,[35, 302, 289],⟨areaIndex (0,1,5),true,(35253/125000)⟩⟩, .regular ⟨.polynomial 40,[12, 11, 288],⟨areaIndex (0,2,3),true,(536429/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[308, 10, 72],⟨areaIndex (0,3,4),true,(11929/25000)⟩⟩, .regular ⟨.polynomial 88,[309, 67, 26],⟨areaIndex (0,3,5),true,(92873/125000)⟩⟩,
   .regular ⟨.polynomial 43,[307, 306, 30],⟨areaIndex (0,4,5),true,(191813/500000)⟩⟩, .regular ⟨.polynomial 44,[13, 71, 73],⟨areaIndex (0,4,7),true,(456211/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 299, 293],⟨areaIndex (1,2,3),true,(81379/200000)⟩⟩, .regular ⟨.polynomial 48,[16, 297, 77],⟨areaIndex (1,3,4),true,(62891/125000)⟩⟩,
   .regular ⟨.polynomial 49,[301, 20, 283],⟨areaIndex (1,3,9),true,(199689/500000)⟩⟩, .regular ⟨.polynomial 90,[23, 82, 30],⟨areaIndex (1,5,7),true,(142127/250000)⟩⟩,
   .regular ⟨.polynomial 91,[24, 82, 278],⟨areaIndex (1,5,9),true,(307737/500000)⟩⟩, .regular ⟨.polynomial 50,[298, 26, 42],⟨areaIndex (2,3,4),true,(369279/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(369279/1000000)⟩, ⟨areaIndex (1,5,9),true,(307737/500000)⟩, ⟨areaIndex (1,5,7),true,(142127/250000)⟩,
   ⟨areaIndex (1,3,9),true,(199689/500000)⟩, ⟨areaIndex (1,3,4),true,(62891/125000)⟩, ⟨areaIndex (1,2,3),true,(81379/200000)⟩,
   ⟨areaIndex (0,4,7),true,(456211/1000000)⟩, ⟨areaIndex (0,4,5),true,(191813/500000)⟩, ⟨areaIndex (0,3,5),true,(92873/125000)⟩,
   ⟨areaIndex (0,3,4),true,(11929/25000)⟩, ⟨areaIndex (0,2,3),true,(536429/1000000)⟩, ⟨areaIndex (0,1,5),true,(35253/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 51,[299, 15, 288],⟨areaIndex (2,3,8),true,(335219/1000000)⟩⟩, .regular ⟨.polynomial 92,[44, 288, 283],⟨areaIndex (3,4,9),true,(38161/125000)⟩⟩,
   .regular ⟨.polynomial 54,[44, 289, 16],⟨areaIndex (3,5,9),true,(15733/31250)⟩⟩, .regular ⟨.polynomial 57,[8],⟨areaIndex (1,2,5),true,(81379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[280, 305, 318, 51, 23, 274],⟨areaIndex (0,3,6),false,(343403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[281, 306, 319, 52, 12, 45],⟨areaIndex (4,5,6),true,(198037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[282, 307, 320, 53, 12, 65, 95],⟨areaIndex (4,6,7),true,(309427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[283, 308, 321, 54, 83, 33],⟨areaIndex (5,6,8),true,(5067/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[282, 307, 30, 31, 280, 278],⟨areaIndex (0,5,7),false,(763337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[283, 308, 31, 32, 57, 21, 272],⟨areaIndex (1,4,7),false,(125617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[284, 309, 32, 33, 21, 223, 272],⟨areaIndex (1,5,7),false,(39573/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[285, 310, 33, 34, 18, 307, 302],⟨areaIndex (4,5,7),true,(4407/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4407/25000)⟩, ⟨areaIndex (1,5,7),false,(39573/50000)⟩, ⟨areaIndex (1,4,7),false,(125617/200000)⟩,
   ⟨areaIndex (0,5,7),false,(763337/1000000)⟩, ⟨areaIndex (5,6,8),true,(5067/31250)⟩, ⟨areaIndex (4,6,7),true,(309427/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(198037/1000000)⟩, ⟨areaIndex (0,3,6),false,(343403/1000000)⟩, ⟨areaIndex (1,2,5),true,(81379/200000)⟩,
   ⟨areaIndex (3,5,9),true,(15733/31250)⟩, ⟨areaIndex (3,4,9),true,(38161/125000)⟩, ⟨areaIndex (2,3,8),true,(335219/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[285, 307, 32, 41, 37, 304, 294],⟨areaIndex (7,8,9),true,(55079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[283, 48, 89, 331, 31, 318, 15],⟨areaIndex (1,7,8),true,(173841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[284, 49, 90, 332, 63, 17, 15],⟨areaIndex (1,8,9),true,(291717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[6, 48, 93, 91, 6],⟨areaIndex (0,5,8),false,(479193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[7, 49, 94, 92, 27, 5],⟨areaIndex (1,5,8),false,(220143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,1, false⟩,[1, 9, 92, 331, 28, 90],⟨areaIndex (0,1,6),true,(24303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[284, 298, 46, 94, 27, 309, 16],⟨areaIndex (3,4,8),true,(44333/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[285, 299, 47, 95, 27, 16],⟨areaIndex (3,5,8),true,(287379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[286, 300, 48, 96, 26, 8, 302],⟨areaIndex (4,7,8),true,(31667/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[287, 301, 49, 97, 334, 35],⟨areaIndex (5,7,8),true,(15407/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[214, 321, 327, 54, 95, 51, 340],⟨areaIndex (0,7,8),true,(135873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[215, 322, 328, 55, 27, 23],⟨areaIndex (3,4,7),true,(30631/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(30631/250000)⟩, ⟨areaIndex (0,7,8),true,(135873/1000000)⟩, ⟨areaIndex (5,7,8),true,(15407/100000)⟩,
   ⟨areaIndex (4,7,8),true,(31667/200000)⟩, ⟨areaIndex (3,5,8),true,(287379/1000000)⟩, ⟨areaIndex (3,4,8),true,(44333/200000)⟩,
   ⟨areaIndex (0,1,6),true,(24303/250000)⟩, ⟨areaIndex (1,5,8),false,(220143/500000)⟩, ⟨areaIndex (0,5,8),false,(479193/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(291717/1000000)⟩, ⟨areaIndex (1,7,8),true,(173841/1000000)⟩, ⟨areaIndex (7,8,9),true,(55079/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[14, 3, 10, 326, 35, 31, 337],⟨areaIndex (0,5,8),true,(185573/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[285, 38, 10, 327, 7, 340, 55],⟨areaIndex (0,6,8),true,(109247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[15, 4, 12, 52, 334, 78, 318],⟨areaIndex (2,8,9),true,(144039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[218, 69, 98, 326, 354, 46, 38],⟨areaIndex (0,1,7),true,(19879/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[219, 70, 99, 327, 218, 23, 342],⟨areaIndex (0,6,7),false,(298933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[220, 71, 100, 328, 34, 25],⟨areaIndex (1,2,7),true,(112969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[221, 10, 324, 29, 357, 49, 41],⟨areaIndex (0,1,8),true,(182431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[285, 313, 318, 7, 100, 327, 83],⟨areaIndex (2,5,7),true,(417521/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[320, 10],⟨areaIndex (2,3,5),true,(2356/3125)⟩⟩, .regular ⟨.polynomial 117,[15, 347, 334],⟨areaIndex (0,1,5),true,(70803/250000)⟩⟩,
   .regular ⟨.polynomial 60,[352, 54, 15],⟨areaIndex (0,3,4),true,(488113/1000000)⟩⟩, .regular ⟨.polynomial 1,[353, 10, 15],⟨areaIndex (0,3,5),true,(30061/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(30061/40000)⟩, ⟨areaIndex (0,3,4),true,(488113/1000000)⟩, ⟨areaIndex (0,1,5),true,(70803/250000)⟩,
   ⟨areaIndex (2,3,5),true,(2356/3125)⟩, ⟨areaIndex (2,5,7),true,(417521/1000000)⟩, ⟨areaIndex (0,1,8),true,(182431/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(112969/500000)⟩, ⟨areaIndex (0,6,7),false,(298933/1000000)⟩, ⟨areaIndex (0,1,7),true,(19879/100000)⟩,
   ⟨areaIndex (2,8,9),true,(144039/1000000)⟩, ⟨areaIndex (0,6,8),true,(109247/1000000)⟩, ⟨areaIndex (0,5,8),true,(185573/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 1,[306, 354, 11],⟨areaIndex (3,5,8),false,(415991/1000000)⟩⟩, .regular ⟨.polynomial 61,[352, 351, 31],⟨areaIndex (0,4,5),true,(384037/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[29, 15, 16],⟨areaIndex (0,5,8),false,(236697/500000)⟩⟩, .regular ⟨.polynomial 94,[14, 67, 319],⟨areaIndex (0,5,9),true,(93629/125000)⟩⟩,
   .regular ⟨.polynomial 94,[306, 15, 320],⟨areaIndex (0,8,9),false,(415991/1000000)⟩⟩, .regular ⟨.polynomial 62,[11, 346, 340],⟨areaIndex (1,2,3),true,(205969/500000)⟩⟩,
   .regular ⟨.polynomial 64,[63, 344, 23],⟨areaIndex (1,3,4),true,(514081/1000000)⟩⟩, .regular ⟨.polynomial 95,[345, 29, 22],⟨areaIndex (1,4,7),true,(53147/125000)⟩⟩,
   .regular ⟨.polynomial 96,[346, 29, 57],⟨areaIndex (1,4,9),true,(591963/1000000)⟩⟩, .regular ⟨.polynomial 97,[71, 31, 23],⟨areaIndex (1,5,7),true,(145071/250000)⟩⟩,
   .regular ⟨.polynomial 65,[72, 31, 326],⟨areaIndex (1,5,9),true,(63709/100000)⟩⟩, .regular ⟨.polynomial 66,[346, 74, 23],⟨areaIndex (2,3,4),true,(74503/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(74503/200000)⟩, ⟨areaIndex (1,5,9),true,(63709/100000)⟩, ⟨areaIndex (1,5,7),true,(145071/250000)⟩,
   ⟨areaIndex (1,4,9),true,(591963/1000000)⟩, ⟨areaIndex (1,4,7),true,(53147/125000)⟩, ⟨areaIndex (1,3,4),true,(514081/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(205969/500000)⟩, ⟨areaIndex (0,8,9),false,(415991/1000000)⟩, ⟨areaIndex (0,5,9),true,(93629/125000)⟩,
   ⟨areaIndex (0,5,8),false,(236697/500000)⟩, ⟨areaIndex (0,4,5),true,(384037/1000000)⟩, ⟨areaIndex (3,5,8),false,(415991/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 98,[239, 347, 16],⟨areaIndex (3,5,7),false,(396479/1000000)⟩⟩, .regular ⟨.polynomial 68,[343, 22, 329],⟨areaIndex (2,5,9),true,(330039/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[26, 337, 332],⟨areaIndex (3,4,9),true,(77131/250000)⟩⟩, .regular ⟨.polynomial 71,[339, 338, 38],⟨areaIndex (3,8,9),true,(148079/500000)⟩⟩,
   .regular ⟨.polynomial 2,[379, 16, 18, 62, 324],⟨areaIndex (0,1,3),true,(285877/1000000)⟩⟩, .regular ⟨.polynomial 5,[380, 13, 19, 70, 325],⟨areaIndex (0,1,9),true,(33409/250000)⟩⟩,
   .regular ⟨.polynomial 99,[1, 16, 20, 19, 324],⟨areaIndex (0,1,4),true,(70451/250000)⟩⟩, .regular ⟨.polynomial 100,[21, 29, 24, 369, 16],⟨areaIndex (0,1,6),true,(101197/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[21, 370, 20, 371, 324],⟨areaIndex (0,3,6),true,(99093/500000)⟩⟩, .regular ⟨.polynomial 7,[384, 363, 23, 15, 270],⟨areaIndex (0,1,3),true,(286543/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 357, 363, 10, 250],⟨areaIndex (3,4,7),true,(31129/250000)⟩⟩, .regular ⟨.polynomial 9,[365, 358, 364, 26, 251],⟨areaIndex (3,5,7),true,(54061/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(54061/250000)⟩, ⟨areaIndex (3,4,7),true,(31129/250000)⟩, ⟨areaIndex (0,1,3),true,(286543/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(99093/500000)⟩, ⟨areaIndex (0,1,6),true,(101197/1000000)⟩, ⟨areaIndex (0,1,4),true,(70451/250000)⟩,
   ⟨areaIndex (0,1,9),true,(33409/250000)⟩, ⟨areaIndex (0,1,3),true,(285877/1000000)⟩, ⟨areaIndex (3,8,9),true,(148079/500000)⟩,
   ⟨areaIndex (3,4,9),true,(77131/250000)⟩, ⟨areaIndex (2,5,9),true,(330039/1000000)⟩, ⟨areaIndex (3,5,7),false,(396479/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 11,[26, 27, 24, 56, 322],⟨areaIndex (0,2,5),true,(262233/500000)⟩⟩, .regular ⟨.polynomial 12,[25, 362, 375, 367, 337],⟨areaIndex (3,5,6),true,(403661/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[376, 16, 375, 363, 338],⟨areaIndex (5,6,7),true,(334593/1000000)⟩⟩, .regular ⟨.polynomial 73,[25, 60, 23, 354, 333],⟨areaIndex (4,5,9),true,(298823/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 344, 39, 61, 330],⟨areaIndex (3,5,8),true,(291713/1000000)⟩⟩, .regular ⟨.polynomial 17,[378, 345, 40, 79, 331],⟨areaIndex (5,7,8),true,(155397/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[381, 3, 380, 59, 37],⟨areaIndex (4,5,6),true,(100179/500000)⟩⟩, .regular ⟨.polynomial 106,[372, 35, 21, 366, 18],⟨areaIndex (1,2,7),true,(234049/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[26, 382, 35, 12, 64, 11, 330],⟨areaIndex (0,2,6),true,(197183/1000000)⟩⟩, .regular ⟨.polynomial 22,[26, 383, 360, 13, 375, 384, 64],⟨areaIndex (1,4,5),true,(189719/500000)⟩⟩,
   .regular ⟨.polynomial 121,[361, 44, 5, 385, 51, 384, 65],⟨areaIndex (4,5,8),true,(84309/500000)⟩⟩, .regular ⟨.polynomial 76,[351, 14, 19, 385, 68, 45, 34],⟨areaIndex (0,6,9),true,(242733/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(242733/1000000)⟩, ⟨areaIndex (4,5,8),true,(84309/500000)⟩, ⟨areaIndex (1,4,5),true,(189719/500000)⟩,
   ⟨areaIndex (0,2,6),true,(197183/1000000)⟩, ⟨areaIndex (1,2,7),true,(234049/1000000)⟩, ⟨areaIndex (4,5,6),true,(100179/500000)⟩,
   ⟨areaIndex (5,7,8),true,(155397/1000000)⟩, ⟨areaIndex (3,5,8),true,(291713/1000000)⟩, ⟨areaIndex (4,5,9),true,(298823/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(334593/1000000)⟩, ⟨areaIndex (3,5,6),true,(403661/1000000)⟩, ⟨areaIndex (0,2,5),true,(262233/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 77,[30, 47, 39, 41, 68, 390, 334],⟨areaIndex (0,2,8),true,(331527/1000000)⟩⟩, .regular ⟨.polynomial 107,[70, 42, 26, 391, 76, 48, 335],⟨areaIndex (0,8,9),true,(151147/500000)⟩⟩,
   .regular ⟨.polynomial 108,[356, 1, 366, 94, 90, 51, 33],⟨areaIndex (2,4,7),true,(85849/500000)⟩⟩, .regular ⟨.polynomial 78,[37, 60, 11, 44, 35, 377, 342],⟨areaIndex (1,5,8),true,(67093/250000)⟩⟩,
   .regular ⟨.polynomial 80,[389, 373, 90, 86, 36, 375, 267],⟨areaIndex (0,7,9),true,(263061/1000000)⟩⟩, .regular ⟨.polynomial 109,[33, 374, 359, 35, 32, 376, 335],⟨areaIndex (1,7,9),true,(224857/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[20, 46, 42, 10, 44, 377, 340],⟨areaIndex (0,2,7),true,(65013/200000)⟩⟩, .regular ⟨.polynomial 81,[406, 19, 18, 384, 45, 378, 292],⟨areaIndex (0,3,7),true,(143803/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[46, 28, 33, 398, 26, 15, 346],⟨areaIndex (1,3,8),true,(51727/250000)⟩⟩, .regular ⟨.polynomial 31,[23, 10, 45, 383, 47, 62, 343],⟨areaIndex (0,4,8),true,(182783/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[409, 20, 40, 396, 92, 383, 337],⟨areaIndex (0,1,3),true,(297853/1000000)⟩⟩, .regular ⟨.polynomial 33,[410, 21, 41, 397, 93, 384, 360],⟨areaIndex (2,5,6),true,(127707/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(127707/500000)⟩, ⟨areaIndex (0,1,3),true,(297853/1000000)⟩, ⟨areaIndex (0,4,8),true,(182783/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(51727/250000)⟩, ⟨areaIndex (0,3,7),true,(143803/1000000)⟩, ⟨areaIndex (0,2,7),true,(65013/200000)⟩,
   ⟨areaIndex (1,7,9),true,(224857/1000000)⟩, ⟨areaIndex (0,7,9),true,(263061/1000000)⟩, ⟨areaIndex (1,5,8),true,(67093/250000)⟩,
   ⟨areaIndex (2,4,7),true,(85849/500000)⟩, ⟨areaIndex (0,8,9),true,(151147/500000)⟩, ⟨areaIndex (0,2,8),true,(331527/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 112,[411, 364, 392, 59, 30, 378, 67],⟨areaIndex (0,2,9),true,(126267/1000000)⟩⟩, .regular ⟨.polynomial 86,[43, 19, 384, 9, 390, 379, 48],⟨areaIndex (1,2,7),true,(14667/62500)⟩⟩,
   .regular ⟨.polynomial 113,[38, 366, 35, 380, 383, 15, 49],⟨areaIndex (2,4,9),true,(189951/1000000)⟩⟩, .regular ⟨.polynomial 114,[8, 367, 64, 37, 14, 101, 353],⟨areaIndex (2,7,8),true,(158603/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[379, 380, 384, 375, 55, 370, 346],⟨areaIndex (5,7,9),true,(12191/62500)⟩⟩, .regular ⟨.polynomial 87,[54, 369, 380, 15, 51, 37, 359],⟨areaIndex (4,8,9),true,(212743/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[368, 35, 363],⟨areaIndex (1,2,4),false,(738603/1000000)⟩⟩, .regular ⟨.polynomial 37,[369, 57, 363],⟨areaIndex (1,2,5),false,(26319/40000)⟩⟩,
   .regular ⟨.polynomial 116,[36, 406, 393],⟨areaIndex (0,1,5),true,(287197/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 13, 392],⟨areaIndex (0,2,3),true,(140467/250000)⟩⟩,
   .regular ⟨.polynomial 123,[25, 408, 10],⟨areaIndex (0,2,5),true,(545597/1000000)⟩⟩, .regular ⟨.polynomial 41,[413, 13, 76],⟨areaIndex (0,3,4),true,(62181/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(62181/125000)⟩, ⟨areaIndex (0,2,5),true,(545597/1000000)⟩, ⟨areaIndex (0,2,3),true,(140467/250000)⟩,
   ⟨areaIndex (0,1,5),true,(287197/1000000)⟩, ⟨areaIndex (1,2,5),false,(26319/40000)⟩, ⟨areaIndex (1,2,4),false,(738603/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(212743/1000000)⟩, ⟨areaIndex (5,7,9),true,(12191/62500)⟩, ⟨areaIndex (2,7,8),true,(158603/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(189951/1000000)⟩, ⟨areaIndex (1,2,7),true,(14667/62500)⟩, ⟨areaIndex (0,2,9),true,(126267/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 88,[414, 71, 31],⟨areaIndex (0,3,5),true,(755859/1000000)⟩⟩, .regular ⟨.polynomial 43,[412, 411, 30],⟨areaIndex (0,4,5),true,(193179/500000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 75, 77],⟨areaIndex (0,4,7),true,(476991/1000000)⟩⟩, .regular ⟨.polynomial 124,[17, 25, 9],⟨areaIndex (0,4,9),true,(34891/50000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 405, 399],⟨areaIndex (1,2,3),true,(6573/15625)⟩⟩, .regular ⟨.polynomial 48,[20, 403, 82],⟨areaIndex (1,3,4),true,(521573/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[407, 24, 389],⟨areaIndex (1,3,9),true,(410857/1000000)⟩⟩, .regular ⟨.polynomial 125,[405, 88, 13],⟨areaIndex (1,4,9),true,(29873/50000)⟩⟩,
   .regular ⟨.polynomial 90,[28, 90, 38],⟨areaIndex (1,5,7),true,(59761/100000)⟩⟩, .regular ⟨.polynomial 91,[29, 90, 385],⟨areaIndex (1,5,9),true,(653089/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[405, 31, 47],⟨areaIndex (2,3,4),true,(194607/500000)⟩⟩, .regular ⟨.polynomial 51,[406, 19, 395],⟨areaIndex (2,3,8),true,(344603/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(344603/1000000)⟩, ⟨areaIndex (2,3,4),true,(194607/500000)⟩, ⟨areaIndex (1,5,9),true,(653089/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(59761/100000)⟩, ⟨areaIndex (1,4,9),true,(29873/50000)⟩, ⟨areaIndex (1,3,9),true,(410857/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(521573/1000000)⟩, ⟨areaIndex (1,2,3),true,(6573/15625)⟩, ⟨areaIndex (0,4,9),true,(34891/50000)⟩,
   ⟨areaIndex (0,4,7),true,(476991/1000000)⟩, ⟨areaIndex (0,4,5),true,(193179/500000)⟩, ⟨areaIndex (0,3,5),true,(755859/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 92,[49, 395, 390],⟨areaIndex (3,4,9),true,(77629/250000)⟩⟩, .regular ⟨.polynomial 54,[49, 396, 20],⟨areaIndex (3,5,9),true,(5043/10000)⟩⟩,
   .regular ⟨.polynomial 57,[9],⟨areaIndex (1,2,5),true,(6573/15625)⟩⟩, .regular ⟨.polynomial 57,[19],⟨areaIndex (1,2,3),false,(26319/40000)⟩⟩,
   .regular ⟨.polynomial 126,[5],⟨areaIndex (2,4,5),false,(305393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[389, 414, 427, 57, 30, 383],⟨areaIndex (0,3,6),false,(21233/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,0,9, true⟩,[390, 415, 428, 58, 60, 380],⟨areaIndex (0,6,9),false,(382847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[391, 416, 429, 59, 17, 45],⟨areaIndex (4,5,6),true,(201077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,9, true⟩,[392, 417, 430, 60, 16, 12, 52],⟨areaIndex (4,6,9),true,(482003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[393, 418, 431, 61, 92, 41],⟨areaIndex (5,6,8),true,(2099/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[392, 417, 38, 39, 390, 388],⟨areaIndex (0,5,7),false,(95341/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[393, 418, 39, 40, 64, 28, 382],⟨areaIndex (1,4,7),false,(154087/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(154087/250000)⟩, ⟨areaIndex (0,5,7),false,(95341/125000)⟩, ⟨areaIndex (5,6,8),true,(2099/12500)⟩,
   ⟨areaIndex (4,6,9),true,(482003/1000000)⟩, ⟨areaIndex (4,5,6),true,(201077/1000000)⟩, ⟨areaIndex (0,6,9),false,(382847/1000000)⟩,
   ⟨areaIndex (0,3,6),false,(21233/62500)⟩, ⟨areaIndex (2,4,5),false,(305393/500000)⟩, ⟨areaIndex (1,2,3),false,(26319/40000)⟩,
   ⟨areaIndex (1,2,5),true,(6573/15625)⟩, ⟨areaIndex (3,5,9),true,(5043/10000)⟩, ⟨areaIndex (3,4,9),true,(77629/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[394, 419, 40, 41, 27, 28, 382],⟨areaIndex (1,5,7),false,(197057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[395, 420, 41, 42, 23, 417, 412],⟨areaIndex (4,5,7),true,(178337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[395, 417, 40, 49, 45, 414, 404],⟨areaIndex (7,8,9),true,(22299/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[393, 58, 98, 441, 95, 428, 18],⟨areaIndex (1,7,8),true,(90691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[394, 59, 99, 442, 70, 21, 18],⟨areaIndex (1,8,9),true,(12217/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[6, 59, 102, 100, 6],⟨areaIndex (0,5,8),false,(235729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[7, 60, 103, 101, 33, 5],⟨areaIndex (1,5,8),false,(107177/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,1, false⟩,[1, 9, 101, 441, 34, 96],⟨areaIndex (0,1,6),true,(12817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[394, 408, 54, 103, 32, 419, 19],⟨areaIndex (3,4,8),true,(11373/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[395, 409, 55, 104, 32, 19],⟨areaIndex (3,5,8),true,(146263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[396, 410, 56, 105, 31, 8, 412],⟨areaIndex (4,7,8),true,(40721/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[397, 411, 57, 106, 444, 42],⟨areaIndex (5,7,8),true,(31117/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(31117/200000)⟩, ⟨areaIndex (4,7,8),true,(40721/250000)⟩, ⟨areaIndex (3,5,8),true,(146263/500000)⟩,
   ⟨areaIndex (3,4,8),true,(11373/50000)⟩, ⟨areaIndex (0,1,6),true,(12817/125000)⟩, ⟨areaIndex (1,5,8),false,(107177/250000)⟩,
   ⟨areaIndex (0,5,8),false,(235729/500000)⟩, ⟨areaIndex (1,8,9),true,(12217/40000)⟩, ⟨areaIndex (1,7,8),true,(90691/500000)⟩,
   ⟨areaIndex (7,8,9),true,(22299/200000)⟩, ⟨areaIndex (4,5,7),true,(178337/1000000)⟩, ⟨areaIndex (1,5,7),false,(197057/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[20, 431, 437, 46, 101, 59, 450],⟨areaIndex (0,7,8),true,(69677/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[21, 432, 438, 47, 31, 26],⟨areaIndex (3,4,7),true,(128733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[22, 433, 439, 48, 440, 101],⟨areaIndex (3,5,7),true,(54407/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[15, 4, 11, 437, 42, 37, 448],⟨areaIndex (0,5,8),true,(2361/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[396, 46, 11, 438, 8, 451, 64],⟨areaIndex (0,6,8),true,(111553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[16, 5, 13, 61, 445, 87, 429],⟨areaIndex (2,8,9),true,(29509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[329, 3, 106, 437, 465, 55, 45],⟨areaIndex (0,1,7),true,(51803/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[330, 4, 107, 438, 38, 28],⟨areaIndex (1,2,7),true,(118391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[331, 10, 434, 32, 467, 57, 47],⟨areaIndex (0,1,8),true,(187787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[395, 423, 428, 7, 108, 437, 91],⟨areaIndex (2,5,7),true,(105243/250000)⟩⟩,
   .regular ⟨.polynomial 59,[430, 10],⟨areaIndex (2,3,5),true,(151087/200000)⟩⟩, .regular ⟨.polynomial 117,[15, 457, 444],⟨areaIndex (0,1,5),true,(36067/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(36067/125000)⟩, ⟨areaIndex (2,3,5),true,(151087/200000)⟩, ⟨areaIndex (2,5,7),true,(105243/250000)⟩,
   ⟨areaIndex (0,1,8),true,(187787/1000000)⟩, ⟨areaIndex (1,2,7),true,(118391/500000)⟩, ⟨areaIndex (0,1,7),true,(51803/250000)⟩,
   ⟨areaIndex (2,8,9),true,(29509/200000)⟩, ⟨areaIndex (0,6,8),true,(111553/1000000)⟩, ⟨areaIndex (0,5,8),true,(2361/6250)⟩,
   ⟨areaIndex (3,5,7),true,(54407/250000)⟩, ⟨areaIndex (3,4,7),true,(128733/1000000)⟩, ⟨areaIndex (0,7,8),true,(69677/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 60,[462, 62, 15],⟨areaIndex (0,3,4),true,(503243/1000000)⟩⟩, .regular ⟨.polynomial 1,[463, 9, 15],⟨areaIndex (0,3,5),true,(381643/500000)⟩⟩,
   .regular ⟨.polynomial 1,[416, 464, 10],⟨areaIndex (3,5,8),false,(409377/1000000)⟩⟩, .regular ⟨.polynomial 61,[462, 461, 31],⟨areaIndex (0,4,5),true,(387077/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[29, 15, 16],⟨areaIndex (0,5,8),false,(467789/1000000)⟩⟩, .regular ⟨.polynomial 94,[13, 75, 429],⟨areaIndex (0,5,9),true,(386527/500000)⟩⟩,
   .regular ⟨.polynomial 94,[416, 14, 430],⟨areaIndex (0,8,9),false,(409377/1000000)⟩⟩, .regular ⟨.polynomial 62,[11, 456, 450],⟨areaIndex (1,2,3),true,(211391/500000)⟩⟩,
   .regular ⟨.polynomial 64,[71, 454, 23],⟨areaIndex (1,3,4),true,(65921/125000)⟩⟩, .regular ⟨.polynomial 95,[455, 29, 22],⟨areaIndex (1,4,7),true,(218633/500000)⟩⟩,
   .regular ⟨.polynomial 96,[456, 29, 64],⟨areaIndex (1,4,9),true,(19099/31250)⟩⟩, .regular ⟨.polynomial 97,[79, 31, 23],⟨areaIndex (1,5,7),true,(605339/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(605339/1000000)⟩, ⟨areaIndex (1,4,9),true,(19099/31250)⟩, ⟨areaIndex (1,4,7),true,(218633/500000)⟩,
   ⟨areaIndex (1,3,4),true,(65921/125000)⟩, ⟨areaIndex (1,2,3),true,(211391/500000)⟩, ⟨areaIndex (0,8,9),false,(409377/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(386527/500000)⟩, ⟨areaIndex (0,5,8),false,(467789/1000000)⟩, ⟨areaIndex (0,4,5),true,(387077/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(409377/1000000)⟩, ⟨areaIndex (0,3,5),true,(381643/500000)⟩, ⟨areaIndex (0,3,4),true,(503243/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 65,[80, 31, 436],⟨areaIndex (1,5,9),true,(666797/1000000)⟩⟩, .regular ⟨.polynomial 66,[456, 82, 23],⟨areaIndex (2,3,4),true,(393431/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[349, 457, 16],⟨areaIndex (3,5,7),false,(98257/250000)⟩⟩, .regular ⟨.polynomial 68,[453, 21, 439],⟨areaIndex (2,5,9),true,(66709/200000)⟩⟩,
   .regular ⟨.polynomial 69,[26, 447, 442],⟨areaIndex (3,4,9),true,(314733/1000000)⟩⟩, .regular ⟨.polynomial 70,[26, 448, 72],⟨areaIndex (3,5,9),true,(126421/250000)⟩⟩,
   .regular ⟨.polynomial 71,[450, 449, 39],⟨areaIndex (3,8,9),true,(59499/200000)⟩⟩, .regular ⟨.polynomial 2,[490, 17, 19, 69, 435],⟨areaIndex (0,1,3),true,(75107/250000)⟩⟩,
   .regular ⟨.polynomial 5,[491, 14, 20, 79, 436],⟨areaIndex (0,1,9),true,(34903/250000)⟩⟩, .regular ⟨.polynomial 99,[1, 17, 21, 20, 435],⟨areaIndex (0,1,4),true,(18569/62500)⟩⟩,
   .regular ⟨.polynomial 100,[22, 29, 25, 480, 17],⟨areaIndex (0,1,6),true,(5307/50000)⟩⟩, .regular ⟨.polynomial 118,[22, 481, 21, 482, 435],⟨areaIndex (0,3,6),true,(40497/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(40497/200000)⟩, ⟨areaIndex (0,1,6),true,(5307/50000)⟩, ⟨areaIndex (0,1,4),true,(18569/62500)⟩,
   ⟨areaIndex (0,1,9),true,(34903/250000)⟩, ⟨areaIndex (0,1,3),true,(75107/250000)⟩, ⟨areaIndex (3,8,9),true,(59499/200000)⟩,
   ⟨areaIndex (3,5,9),true,(126421/250000)⟩, ⟨areaIndex (3,4,9),true,(314733/1000000)⟩, ⟨areaIndex (2,5,9),true,(66709/200000)⟩,
   ⟨areaIndex (3,5,7),false,(98257/250000)⟩, ⟨areaIndex (2,3,4),true,(393431/1000000)⟩, ⟨areaIndex (1,5,9),true,(666797/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 72,[15, 467, 473, 10, 56],⟨areaIndex (3,4,7),true,(32537/250000)⟩⟩, .regular ⟨.polynomial 9,[475, 468, 474, 26, 57],⟨areaIndex (3,5,7),true,(108921/500000)⟩⟩,
   .regular ⟨.polynomial 12,[24, 471, 484, 476, 446],⟨areaIndex (3,5,6),true,(406749/1000000)⟩⟩, .regular ⟨.polynomial 127,[485, 14, 21, 472, 447],⟨areaIndex (5,6,9),true,(189033/500000)⟩⟩,
   .regular ⟨.polynomial 73,[24, 10, 22, 463, 442],⟨areaIndex (4,5,9),true,(3801/12500)⟩⟩, .regular ⟨.polynomial 16,[27, 453, 37, 11, 439],⟨areaIndex (3,5,8),true,(59539/200000)⟩⟩,
   .regular ⟨.polynomial 17,[487, 454, 38, 85, 440],⟨areaIndex (5,7,8),true,(3141/20000)⟩⟩, .regular ⟨.polynomial 128,[490, 3, 489, 58, 60],⟨areaIndex (4,5,6),true,(8357/40000)⟩⟩,
   .regular ⟨.polynomial 106,[481, 34, 20, 475, 17],⟨areaIndex (1,2,7),true,(4857/20000)⟩⟩, .regular ⟨.polynomial 120,[25, 491, 34, 10, 66, 9, 439],⟨areaIndex (0,2,6),true,(25839/125000)⟩⟩,
   .regular ⟨.polynomial 129,[20, 492, 469, 0, 35, 493, 65],⟨areaIndex (0,3,6),true,(51601/250000)⟩⟩, .regular ⟨.polynomial 121,[470, 42, 5, 494, 50, 493, 65],⟨areaIndex (4,5,8),true,(174297/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(174297/1000000)⟩, ⟨areaIndex (0,3,6),true,(51601/250000)⟩, ⟨areaIndex (0,2,6),true,(25839/125000)⟩,
   ⟨areaIndex (1,2,7),true,(4857/20000)⟩, ⟨areaIndex (4,5,6),true,(8357/40000)⟩, ⟨areaIndex (5,7,8),true,(3141/20000)⟩,
   ⟨areaIndex (3,5,8),true,(59539/200000)⟩, ⟨areaIndex (4,5,9),true,(3801/12500)⟩, ⟨areaIndex (5,6,9),true,(189033/500000)⟩,
   ⟨areaIndex (3,5,6),true,(406749/1000000)⟩, ⟨areaIndex (3,5,7),true,(108921/500000)⟩, ⟨areaIndex (3,4,7),true,(32537/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 76,[460, 1, 17, 494, 18, 43, 33],⟨areaIndex (0,6,9),true,(252269/1000000)⟩⟩, .regular ⟨.polynomial 77,[29, 45, 38, 40, 70, 499, 443],⟨areaIndex (0,2,8),true,(13763/40000)⟩⟩,
   .regular ⟨.polynomial 107,[20, 41, 25, 500, 79, 46, 444],⟨areaIndex (0,8,9),true,(315277/1000000)⟩⟩, .regular ⟨.polynomial 108,[465, 1, 475, 101, 96, 50, 32],⟨areaIndex (2,4,7),true,(46087/250000)⟩⟩,
   .regular ⟨.polynomial 130,[478, 81, 464, 32, 24, 103, 446],⟨areaIndex (2,8,9),true,(36999/250000)⟩⟩, .regular ⟨.polynomial 78,[37, 60, 12, 44, 35, 487, 452],⟨areaIndex (1,5,8),true,(280887/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[32, 483, 468, 34, 31, 485, 444],⟨areaIndex (1,7,9),true,(3617/15625)⟩⟩, .regular ⟨.polynomial 131,[56, 484, 97, 486, 469, 79, 445],⟨areaIndex (7,8,9),true,(28331/250000)⟩⟩,
   .regular ⟨.polynomial 110,[24, 46, 42, 11, 44, 487, 450],⟨areaIndex (0,2,7),true,(342031/1000000)⟩⟩, .regular ⟨.polynomial 81,[516, 19, 94, 494, 45, 488, 97],⟨areaIndex (0,3,7),true,(148689/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[46, 27, 33, 508, 25, 16, 456],⟨areaIndex (1,3,8),true,(215207/1000000)⟩⟩, .regular ⟨.polynomial 31,[27, 11, 45, 493, 47, 62, 453],⟨areaIndex (0,4,8),true,(38171/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(38171/200000)⟩, ⟨areaIndex (1,3,8),true,(215207/1000000)⟩, ⟨areaIndex (0,3,7),true,(148689/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(342031/1000000)⟩, ⟨areaIndex (7,8,9),true,(28331/250000)⟩, ⟨areaIndex (1,7,9),true,(3617/15625)⟩,
   ⟨areaIndex (1,5,8),true,(280887/1000000)⟩, ⟨areaIndex (2,8,9),true,(36999/250000)⟩, ⟨areaIndex (2,4,7),true,(46087/250000)⟩,
   ⟨areaIndex (0,8,9),true,(315277/1000000)⟩, ⟨areaIndex (0,2,8),true,(13763/40000)⟩, ⟨areaIndex (0,6,9),true,(252269/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[519, 21, 40, 506, 98, 493, 447],⟨areaIndex (0,1,3),true,(153263/500000)⟩⟩, .regular ⟨.polynomial 112,[520, 473, 501, 57, 28, 487, 66],⟨areaIndex (0,2,9),true,(16551/125000)⟩⟩,
   .regular ⟨.polynomial 86,[42, 19, 493, 8, 499, 488, 47],⟨areaIndex (1,2,7),true,(24713/100000)⟩⟩, .regular ⟨.polynomial 113,[37, 475, 34, 489, 492, 15, 48],⟨areaIndex (2,4,9),true,(25059/125000)⟩⟩,
   .regular ⟨.polynomial 114,[7, 476, 63, 36, 14, 107, 462],⟨areaIndex (2,7,8),true,(33041/200000)⟩⟩, .regular ⟨.polynomial 36,[488, 489, 493, 484, 54, 479, 455],⟨areaIndex (5,7,9),true,(97647/500000)⟩⟩,
   .regular ⟨.polynomial 87,[53, 478, 489, 15, 50, 35, 468],⟨areaIndex (4,8,9),true,(8693/40000)⟩⟩, .regular ⟨.polynomial 115,[477, 33, 472],⟨areaIndex (1,2,4),false,(723303/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[478, 56, 472],⟨areaIndex (1,2,5),false,(652651/1000000)⟩⟩, .regular ⟨.polynomial 116,[34, 515, 502],⟨areaIndex (0,1,5),true,(14607/50000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 12, 501],⟨areaIndex (0,2,3),true,(14593/25000)⟩⟩, .regular ⟨.polynomial 41,[521, 11, 74],⟨areaIndex (0,3,4),true,(102263/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(102263/200000)⟩, ⟨areaIndex (0,2,3),true,(14593/25000)⟩, ⟨areaIndex (0,1,5),true,(14607/50000)⟩,
   ⟨areaIndex (1,2,5),false,(652651/1000000)⟩, ⟨areaIndex (1,2,4),false,(723303/1000000)⟩, ⟨areaIndex (4,8,9),true,(8693/40000)⟩,
   ⟨areaIndex (5,7,9),true,(97647/500000)⟩, ⟨areaIndex (2,7,8),true,(33041/200000)⟩, ⟨areaIndex (2,4,9),true,(25059/125000)⟩,
   ⟨areaIndex (1,2,7),true,(24713/100000)⟩, ⟨areaIndex (0,2,9),true,(16551/125000)⟩, ⟨areaIndex (0,1,3),true,(153263/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 88,[522, 68, 30],⟨areaIndex (0,3,5),true,(153691/200000)⟩⟩, .regular ⟨.polynomial 43,[520, 519, 29],⟨areaIndex (0,4,5),true,(15797/40000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 73, 75],⟨areaIndex (0,4,7),true,(493093/1000000)⟩⟩, .regular ⟨.polynomial 124,[15, 24, 8],⟨areaIndex (0,4,9),true,(723457/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 513, 507],⟨areaIndex (1,2,3),true,(43313/100000)⟩⟩, .regular ⟨.polynomial 48,[18, 511, 80],⟨areaIndex (1,3,4),true,(535667/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[515, 23, 497],⟨areaIndex (1,3,9),true,(26093/62500)⟩⟩, .regular ⟨.polynomial 125,[513, 86, 12],⟨areaIndex (1,4,9),true,(2463/4000)⟩⟩,
   .regular ⟨.polynomial 90,[26, 88, 37],⟨areaIndex (1,5,7),true,(619319/1000000)⟩⟩, .regular ⟨.polynomial 91,[27, 88, 493],⟨areaIndex (1,5,9),true,(42457/62500)⟩⟩,
   .regular ⟨.polynomial 50,[513, 30, 45],⟨areaIndex (2,3,4),true,(50937/125000)⟩⟩, .regular ⟨.polynomial 51,[514, 18, 503],⟨areaIndex (2,3,8),true,(70241/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(70241/200000)⟩, ⟨areaIndex (2,3,4),true,(50937/125000)⟩, ⟨areaIndex (1,5,9),true,(42457/62500)⟩,
   ⟨areaIndex (1,5,7),true,(619319/1000000)⟩, ⟨areaIndex (1,4,9),true,(2463/4000)⟩, ⟨areaIndex (1,3,9),true,(26093/62500)⟩,
   ⟨areaIndex (1,3,4),true,(535667/1000000)⟩, ⟨areaIndex (1,2,3),true,(43313/100000)⟩, ⟨areaIndex (0,4,9),true,(723457/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(493093/1000000)⟩, ⟨areaIndex (0,4,5),true,(15797/40000)⟩, ⟨areaIndex (0,3,5),true,(153691/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 53,[510, 31, 496],⟨areaIndex (2,5,9),true,(83499/250000)⟩⟩, .regular ⟨.polynomial 92,[48, 504, 499],⟨areaIndex (3,4,9),true,(79037/250000)⟩⟩,
   .regular ⟨.polynomial 54,[48, 505, 20],⟨areaIndex (3,5,9),true,(63267/125000)⟩⟩, .regular ⟨.polynomial 132,[507, 506, 31],⟨areaIndex (3,8,9),true,(74831/250000)⟩⟩,
   .regular ⟨.polynomial 57,[11],⟨areaIndex (1,2,5),true,(43313/100000)⟩⟩, .regular ⟨.polynomial 57,[20],⟨areaIndex (1,2,3),false,(652651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[498, 523, 536, 55, 29, 492],⟨areaIndex (0,3,6),false,(337451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,9, true⟩,[499, 524, 537, 56, 58, 489],⟨areaIndex (0,6,9),false,(190639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,9, true⟩,[500, 525, 538, 57, 16, 12, 51],⟨areaIndex (4,6,9),true,(496033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[501, 526, 539, 58, 89, 39],⟨areaIndex (5,6,8),true,(172943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[500, 525, 36, 37, 498, 496],⟨areaIndex (0,5,7),false,(762111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[501, 526, 37, 38, 61, 27, 490],⟨areaIndex (1,4,7),false,(607017/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(607017/1000000)⟩, ⟨areaIndex (0,5,7),false,(762111/1000000)⟩, ⟨areaIndex (5,6,8),true,(172943/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(496033/1000000)⟩, ⟨areaIndex (0,6,9),false,(190639/500000)⟩, ⟨areaIndex (0,3,6),false,(337451/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(652651/1000000)⟩, ⟨areaIndex (1,2,5),true,(43313/100000)⟩, ⟨areaIndex (3,8,9),true,(74831/250000)⟩,
   ⟨areaIndex (3,5,9),true,(63267/125000)⟩, ⟨areaIndex (3,4,9),true,(79037/250000)⟩, ⟨areaIndex (2,5,9),true,(83499/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[502, 527, 38, 39, 26, 27, 490],⟨areaIndex (1,5,7),false,(784743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[503, 528, 39, 40, 24, 86],⟨areaIndex (3,5,7),true,(111413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[504, 529, 40, 41, 24, 526, 521],⟨areaIndex (4,5,7),true,(181079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[501, 57, 95, 549, 92, 536, 18],⟨areaIndex (1,7,8),true,(46811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[502, 58, 96, 550, 67, 21, 18],⟨areaIndex (1,8,9),true,(63181/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[6, 58, 100, 97, 6],⟨areaIndex (0,5,8),false,(465707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[7, 59, 101, 98, 32, 5],⟨areaIndex (1,5,8),false,(83867/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,1, false⟩,[1, 9, 98, 549, 33, 94],⟨areaIndex (0,1,6),true,(53739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,2,5, true⟩,[2, 10, 99, 550, 508, 530],⟨areaIndex (2,5,6),false,(208267/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[503, 517, 54, 101, 33, 528, 19],⟨areaIndex (3,4,8),true,(232977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[504, 518, 55, 102, 33, 19],⟨areaIndex (3,5,8),true,(59687/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[505, 519, 56, 103, 32, 8, 521],⟨areaIndex (4,7,8),true,(166827/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(166827/1000000)⟩, ⟨areaIndex (3,5,8),true,(59687/200000)⟩, ⟨areaIndex (3,4,8),true,(232977/1000000)⟩,
   ⟨areaIndex (2,5,6),false,(208267/500000)⟩, ⟨areaIndex (0,1,6),true,(53739/500000)⟩, ⟨areaIndex (1,5,8),false,(83867/200000)⟩,
   ⟨areaIndex (0,5,8),false,(465707/1000000)⟩, ⟨areaIndex (1,8,9),true,(63181/200000)⟩, ⟨areaIndex (1,7,8),true,(46811/250000)⟩,
   ⟨areaIndex (4,5,7),true,(181079/1000000)⟩, ⟨areaIndex (3,5,7),true,(111413/500000)⟩, ⟨areaIndex (1,5,7),false,(784743/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[506, 520, 57, 104, 553, 42],⟨areaIndex (5,7,8),true,(157153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[19, 540, 546, 46, 100, 59, 559],⟨areaIndex (0,7,8),true,(142283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[20, 541, 547, 47, 32, 27],⟨areaIndex (3,4,7),true,(33599/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[15, 3, 11, 545, 41, 37, 556],⟨areaIndex (0,5,8),true,(385413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[504, 45, 11, 546, 8, 559, 63],⟨areaIndex (0,6,8),true,(28471/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[16, 4, 13, 59, 553, 28, 537],⟨areaIndex (2,8,9),true,(75251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[437, 7, 540, 30, 573, 53, 44],⟨areaIndex (0,1,8),true,(48001/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[501, 529, 534, 4, 104, 543, 30],⟨areaIndex (2,5,7),true,(211867/500000)⟩⟩,
   .regular ⟨.polynomial 59,[536, 7],⟨areaIndex (2,3,5),true,(757003/1000000)⟩⟩, .regular ⟨.polynomial 117,[13, 563, 550],⟨areaIndex (0,1,5),true,(146739/500000)⟩⟩,
   .regular ⟨.polynomial 60,[568, 58, 12],⟨areaIndex (0,3,4),true,(16151/31250)⟩⟩, .regular ⟨.polynomial 1,[569, 7, 12],⟨areaIndex (0,3,5),true,(48553/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(48553/62500)⟩, ⟨areaIndex (0,3,4),true,(16151/31250)⟩, ⟨areaIndex (0,1,5),true,(146739/500000)⟩,
   ⟨areaIndex (2,3,5),true,(757003/1000000)⟩, ⟨areaIndex (2,5,7),true,(211867/500000)⟩, ⟨areaIndex (0,1,8),true,(48001/250000)⟩,
   ⟨areaIndex (2,8,9),true,(75251/500000)⟩, ⟨areaIndex (0,6,8),true,(28471/250000)⟩, ⟨areaIndex (0,5,8),true,(385413/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(33599/250000)⟩, ⟨areaIndex (0,7,8),true,(142283/1000000)⟩, ⟨areaIndex (5,7,8),true,(157153/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 1,[522, 570, 8],⟨areaIndex (3,5,8),false,(100431/250000)⟩⟩, .regular ⟨.polynomial 93,[26, 11, 12],⟨areaIndex (0,5,8),false,(18507/40000)⟩⟩,
   .regular ⟨.polynomial 94,[10, 71, 534],⟨areaIndex (0,5,9),true,(79369/100000)⟩⟩, .regular ⟨.polynomial 94,[521, 11, 535],⟨areaIndex (0,8,9),false,(100431/250000)⟩⟩,
   .regular ⟨.polynomial 64,[65, 558, 18],⟨areaIndex (1,3,4),true,(8456/15625)⟩⟩, .regular ⟨.polynomial 133,[66, 71, 18],⟨areaIndex (1,3,5),true,(794529/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[560, 26, 18],⟨areaIndex (1,4,7),true,(447071/1000000)⟩⟩, .regular ⟨.polynomial 96,[561, 26, 60],⟨areaIndex (1,4,9),true,(62623/100000)⟩⟩,
   .regular ⟨.polynomial 97,[74, 28, 19],⟨areaIndex (1,5,7),true,(156321/250000)⟩⟩, .regular ⟨.polynomial 65,[75, 28, 541],⟨areaIndex (1,5,9),true,(10778/15625)⟩⟩,
   .regular ⟨.polynomial 66,[561, 78, 19],⟨areaIndex (2,3,4),true,(12867/31250)⟩⟩, .regular ⟨.polynomial 98,[454, 562, 15],⟨areaIndex (3,5,7),false,(195133/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(195133/500000)⟩, ⟨areaIndex (2,3,4),true,(12867/31250)⟩, ⟨areaIndex (1,5,9),true,(10778/15625)⟩,
   ⟨areaIndex (1,5,7),true,(156321/250000)⟩, ⟨areaIndex (1,4,9),true,(62623/100000)⟩, ⟨areaIndex (1,4,7),true,(447071/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(794529/1000000)⟩, ⟨areaIndex (1,3,4),true,(8456/15625)⟩, ⟨areaIndex (0,8,9),false,(100431/250000)⟩,
   ⟨areaIndex (0,5,9),true,(79369/100000)⟩, ⟨areaIndex (0,5,8),false,(18507/40000)⟩, ⟨areaIndex (3,5,8),false,(100431/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 68,[558, 18, 544],⟨areaIndex (2,5,9),true,(168251/500000)⟩⟩, .regular ⟨.polynomial 70,[35, 552, 67],⟨areaIndex (3,5,9),true,(6389/12500)⟩⟩,
   .regular ⟨.polynomial 2,[593, 14, 16, 63, 538],⟨areaIndex (0,1,3),true,(313897/1000000)⟩⟩, .regular ⟨.polynomial 5,[594, 12, 17, 73, 539],⟨areaIndex (0,1,9),true,(36303/250000)⟩⟩,
   .regular ⟨.polynomial 100,[18, 23, 21, 582, 14],⟨areaIndex (0,1,6),true,(110831/1000000)⟩⟩, .regular ⟨.polynomial 134,[17, 568, 79, 20, 543],⟨areaIndex (3,5,7),true,(44811/200000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 569, 575, 7, 48],⟨areaIndex (3,4,7),true,(33947/250000)⟩⟩, .regular ⟨.polynomial 11,[21, 22, 19, 50, 533],⟨areaIndex (0,2,5),true,(112837/200000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 573, 586, 14, 548],⟨areaIndex (3,5,6),true,(206301/500000)⟩⟩, .regular ⟨.polynomial 104,[587, 12, 586, 574, 549],⟨areaIndex (5,6,7),true,(346409/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[588, 12, 19, 575, 550],⟨areaIndex (5,6,9),true,(389523/1000000)⟩⟩, .regular ⟨.polynomial 135,[3, 566, 69, 26, 545],⟨areaIndex (2,4,5),true,(49911/125000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(49911/125000)⟩, ⟨areaIndex (5,6,9),true,(389523/1000000)⟩, ⟨areaIndex (5,6,7),true,(346409/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(206301/500000)⟩, ⟨areaIndex (0,2,5),true,(112837/200000)⟩, ⟨areaIndex (3,4,7),true,(33947/250000)⟩,
   ⟨areaIndex (3,5,7),true,(44811/200000)⟩, ⟨areaIndex (0,1,6),true,(110831/1000000)⟩, ⟨areaIndex (0,1,9),true,(36303/250000)⟩,
   ⟨areaIndex (0,1,3),true,(313897/1000000)⟩, ⟨areaIndex (3,5,9),true,(6389/12500)⟩, ⟨areaIndex (2,5,9),true,(168251/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 73,[70, 10, 21, 567, 546],⟨areaIndex (4,5,9),true,(313209/1000000)⟩⟩, .regular ⟨.polynomial 17,[590, 557, 33, 79, 543],⟨areaIndex (5,7,8),true,(158851/1000000)⟩⟩,
   .regular ⟨.polynomial 128,[593, 3, 592, 53, 54],⟨areaIndex (4,5,6),true,(216001/1000000)⟩⟩, .regular ⟨.polynomial 106,[584, 31, 18, 578, 15],⟨areaIndex (1,2,7),true,(249979/1000000)⟩⟩,
   .regular ⟨.polynomial 136,[33, 60, 598, 47, 24],⟨areaIndex (1,3,8),true,(108097/500000)⟩⟩, .regular ⟨.polynomial 74,[599, 561, 37, 61, 25],⟨areaIndex (3,5,8),true,(3087/10000)⟩⟩,
   .regular ⟨.polynomial 121,[573, 37, 0, 597, 44, 596, 59],⟨areaIndex (4,5,8),true,(180669/1000000)⟩⟩, .regular ⟨.polynomial 77,[74, 39, 34, 36, 62, 601, 545],⟨areaIndex (0,2,8),true,(178031/500000)⟩⟩,
   .regular ⟨.polynomial 107,[18, 37, 22, 602, 73, 40, 546],⟨areaIndex (0,8,9),true,(326401/1000000)⟩⟩, .regular ⟨.polynomial 108,[567, 1, 577, 93, 89, 43, 29],⟨areaIndex (2,4,7),true,(39523/200000)⟩⟩,
   .regular ⟨.polynomial 130,[580, 75, 566, 77, 21, 5, 548],⟨areaIndex (2,8,9),true,(38341/250000)⟩⟩, .regular ⟨.polynomial 78,[81, 54, 10, 40, 32, 589, 554],⟨areaIndex (1,5,8),true,(146971/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(146971/500000)⟩, ⟨areaIndex (2,8,9),true,(38341/250000)⟩, ⟨areaIndex (2,4,7),true,(39523/200000)⟩,
   ⟨areaIndex (0,8,9),true,(326401/1000000)⟩, ⟨areaIndex (0,2,8),true,(178031/500000)⟩, ⟨areaIndex (4,5,8),true,(180669/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(3087/10000)⟩, ⟨areaIndex (1,3,8),true,(108097/500000)⟩, ⟨areaIndex (1,2,7),true,(249979/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(216001/1000000)⟩, ⟨areaIndex (5,7,8),true,(158851/1000000)⟩, ⟨areaIndex (4,5,9),true,(313209/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 109,[29, 585, 570, 79, 28, 587, 546],⟨areaIndex (1,7,9),true,(237029/1000000)⟩⟩, .regular ⟨.polynomial 25,[58, 586, 571, 40, 12, 588, 547],⟨areaIndex (5,7,9),true,(49221/250000)⟩⟩,
   .regular ⟨.polynomial 131,[50, 587, 91, 589, 572, 74, 548],⟨areaIndex (7,8,9),true,(14463/125000)⟩⟩, .regular ⟨.polynomial 110,[24, 43, 39, 11, 41, 590, 553],⟨areaIndex (0,2,7),true,(358017/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[619, 22, 20, 597, 42, 591, 91],⟨areaIndex (0,3,7),true,(7707/50000)⟩⟩, .regular ⟨.polynomial 122,[43, 73, 31, 611, 25, 11, 559],⟨areaIndex (1,3,8),true,(223627/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 11, 42, 596, 44, 56, 556],⟨areaIndex (0,4,8),true,(19929/100000)⟩⟩, .regular ⟨.polynomial 33,[622, 22, 86, 609, 92, 596, 58],⟨areaIndex (0,1,3),true,(63831/200000)⟩⟩,
   .regular ⟨.polynomial 111,[623, 22, 16, 610, 4, 597, 59],⟨areaIndex (0,1,7),true,(213091/1000000)⟩⟩, .regular ⟨.polynomial 112,[624, 577, 605, 53, 29, 591, 62],⟨areaIndex (0,2,9),true,(138307/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[89, 20, 597, 10, 603, 592, 45],⟨areaIndex (1,2,7),true,(260847/1000000)⟩⟩, .regular ⟨.polynomial 114,[7, 579, 57, 34, 15, 9, 565],⟨areaIndex (2,7,8),true,(85939/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(85939/500000)⟩, ⟨areaIndex (1,2,7),true,(260847/1000000)⟩, ⟨areaIndex (0,2,9),true,(138307/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(213091/1000000)⟩, ⟨areaIndex (0,1,3),true,(63831/200000)⟩, ⟨areaIndex (0,4,8),true,(19929/100000)⟩,
   ⟨areaIndex (1,3,8),true,(223627/1000000)⟩, ⟨areaIndex (0,3,7),true,(7707/50000)⟩, ⟨areaIndex (0,2,7),true,(358017/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(14463/125000)⟩, ⟨areaIndex (5,7,9),true,(49221/250000)⟩, ⟨areaIndex (1,7,9),true,(237029/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 87,[49, 580, 591, 15, 94, 80, 570],⟨areaIndex (4,8,9),true,(223409/1000000)⟩⟩, .regular ⟨.polynomial 37,[579, 51, 573],⟨areaIndex (1,2,5),false,(647709/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[33, 616, 603],⟨areaIndex (0,1,5),true,(296831/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 10, 602],⟨areaIndex (0,2,3),true,(605157/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[622, 9, 66],⟨areaIndex (0,3,4),true,(525267/1000000)⟩⟩, .regular ⟨.polynomial 88,[623, 61, 23],⟨areaIndex (0,3,5),true,(787113/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[621, 620, 27],⟨areaIndex (0,4,5),true,(402001/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 65, 67],⟨areaIndex (0,4,7),true,(1271/2500)⟩⟩,
   .regular ⟨.polynomial 124,[13, 23, 7],⟨areaIndex (0,4,9),true,(7491/10000)⟩⟩, .regular ⟨.polynomial 89,[65, 24, 589],⟨areaIndex (0,5,9),true,(402407/500000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 615, 609],⟨areaIndex (1,2,3),true,(446847/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 613, 73],⟨areaIndex (1,3,4),true,(137401/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(137401/250000)⟩, ⟨areaIndex (1,2,3),true,(446847/1000000)⟩, ⟨areaIndex (0,5,9),true,(402407/500000)⟩,
   ⟨areaIndex (0,4,9),true,(7491/10000)⟩, ⟨areaIndex (0,4,7),true,(1271/2500)⟩, ⟨areaIndex (0,4,5),true,(402001/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(787113/1000000)⟩, ⟨areaIndex (0,3,4),true,(525267/1000000)⟩, ⟨areaIndex (0,2,3),true,(605157/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(296831/1000000)⟩, ⟨areaIndex (1,2,5),false,(647709/1000000)⟩, ⟨areaIndex (4,8,9),true,(223409/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 137,[18, 24, 30],⟨areaIndex (1,3,5),true,(826269/1000000)⟩⟩, .regular ⟨.polynomial 49,[618, 24, 600],⟨areaIndex (1,3,9),true,(423029/1000000)⟩⟩,
   .regular ⟨.polynomial 125,[616, 81, 13],⟨areaIndex (1,4,9),true,(316157/500000)⟩⟩, .regular ⟨.polynomial 90,[27, 83, 37],⟨areaIndex (1,5,7),true,(640037/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[28, 83, 596],⟨areaIndex (1,5,9),true,(702847/1000000)⟩⟩, .regular ⟨.polynomial 50,[616, 31, 46],⟨areaIndex (2,3,4),true,(426403/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[617, 18, 606],⟨areaIndex (2,3,8),true,(178939/500000)⟩⟩, .regular ⟨.polynomial 53,[613, 32, 599],⟨areaIndex (2,5,9),true,(84841/250000)⟩⟩,
   .regular ⟨.polynomial 92,[49, 607, 602],⟨areaIndex (3,4,9),true,(80447/250000)⟩⟩, .regular ⟨.polynomial 132,[609, 608, 30],⟨areaIndex (3,8,9),true,(37713/125000)⟩⟩,
   .regular ⟨.polynomial 57,[11],⟨areaIndex (1,2,5),true,(446847/1000000)⟩⟩, .regular ⟨.polynomial 57,[21],⟨areaIndex (1,2,3),false,(647709/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(647709/1000000)⟩, ⟨areaIndex (1,2,5),true,(446847/1000000)⟩, ⟨areaIndex (3,8,9),true,(37713/125000)⟩,
   ⟨areaIndex (3,4,9),true,(80447/250000)⟩, ⟨areaIndex (2,5,9),true,(84841/250000)⟩, ⟨areaIndex (2,3,8),true,(178939/500000)⟩,
   ⟨areaIndex (2,3,4),true,(426403/1000000)⟩, ⟨areaIndex (1,5,9),true,(702847/1000000)⟩, ⟨areaIndex (1,5,7),true,(640037/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(316157/500000)⟩, ⟨areaIndex (1,3,9),true,(423029/1000000)⟩, ⟨areaIndex (1,3,5),true,(826269/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[600, 625, 638, 55, 28, 594],⟨areaIndex (0,3,6),false,(167067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,9, true⟩,[601, 626, 639, 56, 57, 591],⟨areaIndex (0,6,9),false,(379807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,9, true⟩,[602, 627, 640, 57, 17, 11, 49],⟨areaIndex (4,6,9),true,(10229/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[603, 628, 641, 58, 83, 39],⟨areaIndex (5,6,8),true,(8919/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[602, 627, 35, 36, 600, 598],⟨areaIndex (0,5,7),false,(380711/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[603, 628, 36, 37, 26, 27, 591],⟨areaIndex (1,5,7),false,(39053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[604, 629, 37, 38, 24, 81],⟨areaIndex (3,5,7),true,(46043/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[605, 630, 38, 39, 24, 55, 622],⟨areaIndex (4,5,7),true,(185079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[602, 50, 88, 650, 35, 637, 16],⟨areaIndex (1,7,8),true,(192923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[603, 51, 89, 651, 65, 19, 16],⟨areaIndex (1,8,9),true,(325791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[5, 56, 92, 90, 5],⟨areaIndex (0,5,8),false,(7192/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[6, 57, 93, 91, 32, 5],⟨areaIndex (1,5,8),false,(205117/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(205117/500000)⟩, ⟨areaIndex (0,5,8),false,(7192/15625)⟩, ⟨areaIndex (1,8,9),true,(325791/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(192923/1000000)⟩, ⟨areaIndex (4,5,7),true,(185079/1000000)⟩, ⟨areaIndex (3,5,7),true,(46043/200000)⟩,
   ⟨areaIndex (1,5,7),false,(39053/50000)⟩, ⟨areaIndex (0,5,7),false,(380711/500000)⟩, ⟨areaIndex (5,6,8),true,(8919/50000)⟩,
   ⟨areaIndex (4,6,9),true,(10229/20000)⟩, ⟨areaIndex (0,6,9),false,(379807/1000000)⟩, ⟨areaIndex (0,3,6),false,(167067/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,0,1, false⟩,[1, 8, 91, 650, 33, 89],⟨areaIndex (0,1,6),true,(22447/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, false⟩,[2, 9, 92, 651, 27, 52],⟨areaIndex (0,6,9),true,(132537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,2,5, true⟩,[3, 10, 93, 652, 610, 632],⟨areaIndex (2,5,6),false,(204187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[605, 619, 54, 95, 34, 630, 18],⟨areaIndex (3,4,8),true,(119431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[606, 620, 55, 96, 32, 8, 622],⟨areaIndex (4,7,8),true,(171041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[607, 621, 56, 97, 654, 51],⟨areaIndex (5,7,8),true,(159547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[18, 641, 647, 43, 95, 58, 660],⟨areaIndex (0,7,8),true,(72493/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[19, 642, 648, 44, 31, 25],⟨areaIndex (3,4,7),true,(70069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[607, 4, 646, 50, 41, 38, 37],⟨areaIndex (0,5,8),true,(19639/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[605, 44, 11, 647, 8, 660, 7],⟨areaIndex (0,6,8),true,(116607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[16, 4, 13, 58, 654, 26, 638],⟨areaIndex (2,8,9),true,(38463/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[538, 65, 641, 28, 674, 51, 44],⟨areaIndex (0,1,8),true,(39323/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(39323/200000)⟩, ⟨areaIndex (2,8,9),true,(38463/250000)⟩, ⟨areaIndex (0,6,8),true,(116607/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(19639/50000)⟩, ⟨areaIndex (3,4,7),true,(70069/500000)⟩, ⟨areaIndex (0,7,8),true,(72493/500000)⟩,
   ⟨areaIndex (5,7,8),true,(159547/1000000)⟩, ⟨areaIndex (4,7,8),true,(171041/1000000)⟩, ⟨areaIndex (3,4,8),true,(119431/500000)⟩,
   ⟨areaIndex (2,5,6),false,(204187/500000)⟩, ⟨areaIndex (0,6,9),true,(132537/500000)⟩, ⟨areaIndex (0,1,6),true,(22447/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[602, 630, 635, 4, 99, 72, 28],⟨areaIndex (2,5,7),true,(428609/1000000)⟩⟩, .regular ⟨.polynomial 117,[12, 663, 650],⟨areaIndex (0,1,5),true,(59647/200000)⟩⟩,
   .regular ⟨.polynomial 60,[668, 55, 10],⟨areaIndex (0,3,4),true,(33197/62500)⟩⟩, .regular ⟨.polynomial 1,[669, 6, 69],⟨areaIndex (0,3,5),true,(9931/12500)⟩⟩,
   .regular ⟨.polynomial 1,[622, 670, 7],⟨areaIndex (3,5,8),false,(394357/1000000)⟩⟩, .regular ⟨.polynomial 138,[58, 10, 12],⟨areaIndex (0,4,7),true,(515317/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[9, 11, 12],⟨areaIndex (0,5,7),true,(697313/1000000)⟩⟩, .regular ⟨.polynomial 93,[26, 12, 13],⟨areaIndex (0,5,8),false,(456889/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[11, 71, 636],⟨areaIndex (0,5,9),true,(812181/1000000)⟩⟩, .regular ⟨.polynomial 94,[623, 12, 637],⟨areaIndex (0,8,9),false,(394357/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[660, 25, 17],⟨areaIndex (1,4,7),true,(114241/250000)⟩⟩, .regular ⟨.polynomial 96,[661, 25, 58],⟨areaIndex (1,4,9),true,(3211/5000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(3211/5000)⟩, ⟨areaIndex (1,4,7),true,(114241/250000)⟩, ⟨areaIndex (0,8,9),false,(394357/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(812181/1000000)⟩, ⟨areaIndex (0,5,8),false,(456889/1000000)⟩, ⟨areaIndex (0,5,7),true,(697313/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(515317/1000000)⟩, ⟨areaIndex (3,5,8),false,(394357/1000000)⟩, ⟨areaIndex (0,3,5),true,(9931/12500)⟩,
   ⟨areaIndex (0,3,4),true,(33197/62500)⟩, ⟨areaIndex (0,1,5),true,(59647/200000)⟩, ⟨areaIndex (2,5,7),true,(428609/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 97,[72, 27, 18],⟨areaIndex (1,5,7),true,(161603/250000)⟩⟩, .regular ⟨.polynomial 65,[73, 27, 641],⟨areaIndex (1,5,9),true,(712733/1000000)⟩⟩,
   .regular ⟨.polynomial 139,[43, 656, 80],⟨areaIndex (2,3,5),true,(379789/500000)⟩⟩, .regular ⟨.polynomial 68,[657, 16, 643],⟨areaIndex (2,5,9),true,(84963/250000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 651, 646],⟨areaIndex (3,4,9),true,(163069/500000)⟩⟩, .regular ⟨.polynomial 70,[34, 652, 75],⟨areaIndex (3,5,9),true,(520099/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[693, 14, 16, 62, 638],⟨areaIndex (0,1,3),true,(327829/1000000)⟩⟩, .regular ⟨.polynomial 5,[694, 10, 17, 69, 639],⟨areaIndex (0,1,9),true,(37627/250000)⟩⟩,
   .regular ⟨.polynomial 100,[18, 22, 20, 682, 12],⟨areaIndex (0,1,6),true,(14517/125000)⟩⟩, .regular ⟨.polynomial 140,[639, 11, 687, 12, 24],⟨areaIndex (0,3,9),false,(86421/125000)⟩⟩,
   .regular ⟨.polynomial 102,[3, 7, 18, 59, 632],⟨areaIndex (0,2,3),true,(305009/500000)⟩⟩, .regular ⟨.polynomial 134,[19, 670, 78, 8, 645],⟨areaIndex (3,5,7),true,(231527/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(231527/1000000)⟩, ⟨areaIndex (0,2,3),true,(305009/500000)⟩, ⟨areaIndex (0,3,9),false,(86421/125000)⟩,
   ⟨areaIndex (0,1,6),true,(14517/125000)⟩, ⟨areaIndex (0,1,9),true,(37627/250000)⟩, ⟨areaIndex (0,1,3),true,(327829/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(520099/1000000)⟩, ⟨areaIndex (3,4,9),true,(163069/500000)⟩, ⟨areaIndex (2,5,9),true,(84963/250000)⟩,
   ⟨areaIndex (2,3,5),true,(379789/500000)⟩, ⟨areaIndex (1,5,9),true,(712733/1000000)⟩, ⟨areaIndex (1,5,7),true,(161603/250000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 141,[21, 659, 79, 7, 2],⟨areaIndex (3,4,7),true,(901/6250)⟩⟩, .regular ⟨.polynomial 11,[23, 10, 21, 50, 635],⟨areaIndex (0,2,5),true,(146829/250000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 675, 688, 61, 650],⟨areaIndex (3,5,6),true,(85113/200000)⟩⟩, .regular ⟨.polynomial 104,[689, 14, 20, 676, 651],⟨areaIndex (5,6,7),true,(176413/500000)⟩⟩,
   .regular ⟨.polynomial 127,[690, 14, 19, 677, 652],⟨areaIndex (5,6,9),true,(200201/500000)⟩⟩, .regular ⟨.polynomial 135,[3, 668, 70, 14, 647],⟨areaIndex (2,4,5),true,(204497/500000)⟩⟩,
   .regular ⟨.polynomial 73,[71, 12, 21, 669, 648],⟨areaIndex (4,5,9),true,(323373/1000000)⟩⟩, .regular ⟨.polynomial 17,[24, 659, 34, 89, 645],⟨areaIndex (5,7,8),true,(32309/200000)⟩⟩,
   .regular ⟨.polynomial 128,[695, 3, 694, 53, 54],⟨areaIndex (4,5,6),true,(223277/1000000)⟩⟩, .regular ⟨.polynomial 74,[699, 661, 36, 59, 23],⟨areaIndex (3,5,8),true,(322429/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[24, 29, 700, 662, 37],⟨areaIndex (3,8,9),false,(373921/1000000)⟩⟩, .regular ⟨.polynomial 121,[674, 37, 1, 698, 43, 697, 58],⟨areaIndex (4,5,8),true,(4717/25000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(4717/25000)⟩, ⟨areaIndex (3,8,9),false,(373921/1000000)⟩, ⟨areaIndex (3,5,8),true,(322429/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(223277/1000000)⟩, ⟨areaIndex (5,7,8),true,(32309/200000)⟩, ⟨areaIndex (4,5,9),true,(323373/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(204497/500000)⟩, ⟨areaIndex (5,6,9),true,(200201/500000)⟩, ⟨areaIndex (5,6,7),true,(176413/500000)⟩,
   ⟨areaIndex (3,5,6),true,(85113/200000)⟩, ⟨areaIndex (0,2,5),true,(146829/250000)⟩, ⟨areaIndex (3,4,7),true,(901/6250)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 77,[73, 39, 21, 36, 61, 702, 646],⟨areaIndex (0,2,8),true,(370051/1000000)⟩⟩, .regular ⟨.polynomial 107,[19, 37, 23, 703, 71, 40, 647],⟨areaIndex (0,8,9),true,(338023/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[648, 28, 20, 38, 24, 704, 41],⟨areaIndex (1,3,9),false,(282521/500000)⟩⟩, .regular ⟨.polynomial 78,[80, 53, 8, 39, 30, 689, 654],⟨areaIndex (1,5,8),true,(153431/500000)⟩⟩,
   .regular ⟨.polynomial 142,[34, 685, 670, 17, 79, 687, 646],⟨areaIndex (0,7,9),true,(73733/250000)⟩⟩, .regular ⟨.polynomial 109,[30, 686, 671, 78, 29, 688, 647],⟨areaIndex (1,7,9),true,(30407/125000)⟩⟩,
   .regular ⟨.polynomial 25,[58, 687, 672, 27, 11, 689, 648],⟨areaIndex (5,7,9),true,(99759/500000)⟩⟩, .regular ⟨.polynomial 131,[50, 688, 90, 690, 673, 72, 649],⟨areaIndex (7,8,9),true,(59187/500000)⟩⟩,
   .regular ⟨.polynomial 110,[25, 43, 40, 93, 42, 691, 654],⟨areaIndex (0,2,7),true,(379211/1000000)⟩⟩, .regular ⟨.polynomial 81,[720, 21, 19, 698, 43, 692, 91],⟨areaIndex (0,3,7),true,(160393/1000000)⟩⟩,
   .regular ⟨.polynomial 143,[87, 681, 15, 0, 37, 21, 661],⟨areaIndex (3,5,7),true,(234437/1000000)⟩⟩, .regular ⟨.polynomial 122,[45, 73, 33, 713, 27, 13, 661],⟨areaIndex (1,3,8),true,(5817/25000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(5817/25000)⟩, ⟨areaIndex (3,5,7),true,(234437/1000000)⟩, ⟨areaIndex (0,3,7),true,(160393/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(379211/1000000)⟩, ⟨areaIndex (7,8,9),true,(59187/500000)⟩, ⟨areaIndex (5,7,9),true,(99759/500000)⟩,
   ⟨areaIndex (1,7,9),true,(30407/125000)⟩, ⟨areaIndex (0,7,9),true,(73733/250000)⟩, ⟨areaIndex (1,5,8),true,(153431/500000)⟩,
   ⟨areaIndex (1,3,9),false,(282521/500000)⟩, ⟨areaIndex (0,8,9),true,(338023/1000000)⟩, ⟨areaIndex (0,2,8),true,(370051/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 31,[29, 12, 44, 698, 46, 56, 658],⟨areaIndex (0,4,8),true,(209033/1000000)⟩⟩, .regular ⟨.polynomial 144,[659, 664, 30, 18, 47, 32, 45],⟨areaIndex (1,4,9),false,(168213/200000)⟩⟩,
   .regular ⟨.polynomial 33,[725, 23, 87, 712, 27, 699, 59],⟨areaIndex (0,1,3),true,(337597/1000000)⟩⟩, .regular ⟨.polynomial 111,[726, 23, 100, 713, 6, 700, 60],⟨areaIndex (0,1,7),true,(226111/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[727, 5, 89, 45, 1, 51, 70],⟨areaIndex (0,2,3),true,(306053/500000)⟩⟩, .regular ⟨.polynomial 112,[728, 681, 709, 56, 33, 695, 65],⟨areaIndex (0,2,9),true,(72123/500000)⟩⟩,
   .regular ⟨.polynomial 85,[1, 22, 701, 57, 8, 696, 49],⟨areaIndex (0,2,7),true,(381197/1000000)⟩⟩, .regular ⟨.polynomial 86,[92, 23, 702, 15, 708, 697, 50],⟨areaIndex (1,2,7),true,(55469/200000)⟩⟩,
   .regular ⟨.polynomial 114,[1, 684, 61, 40, 19, 13, 670],⟨areaIndex (2,7,8),true,(3603/20000)⟩⟩, .regular ⟨.polynomial 145,[696, 16, 98, 692, 53, 687, 676],⟨areaIndex (5,7,9),true,(40251/200000)⟩⟩,
   .regular ⟨.polynomial 87,[55, 686, 697, 20, 99, 84, 676],⟨areaIndex (4,8,9),true,(57411/250000)⟩⟩, .regular ⟨.polynomial 37,[685, 57, 679],⟨areaIndex (1,2,5),false,(80369/125000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,2,5),false,(80369/125000)⟩, ⟨areaIndex (4,8,9),true,(57411/250000)⟩, ⟨areaIndex (5,7,9),true,(40251/200000)⟩,
   ⟨areaIndex (2,7,8),true,(3603/20000)⟩, ⟨areaIndex (1,2,7),true,(55469/200000)⟩, ⟨areaIndex (0,2,7),true,(381197/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(72123/500000)⟩, ⟨areaIndex (0,2,3),true,(306053/500000)⟩, ⟨areaIndex (0,1,7),true,(226111/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(337597/1000000)⟩, ⟨areaIndex (1,4,9),false,(168213/200000)⟩, ⟨areaIndex (0,4,8),true,(209033/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 116,[39, 722, 709],⟨areaIndex (0,1,5),true,(37767/125000)⟩⟩, .regular ⟨.polynomial 40,[6, 15, 708],⟨areaIndex (0,2,3),true,(63459/100000)⟩⟩,
   .regular ⟨.polynomial 41,[728, 13, 70],⟨areaIndex (0,3,4),true,(108179/200000)⟩⟩, .regular ⟨.polynomial 88,[729, 66, 29],⟨areaIndex (0,3,5),true,(808209/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 23, 699],⟨areaIndex (0,3,9),true,(21933/40000)⟩⟩, .regular ⟨.polynomial 146,[731, 55, 30],⟨areaIndex (0,3,9),false,(337639/500000)⟩⟩,
   .regular ⟨.polynomial 43,[729, 728, 33],⟨areaIndex (0,4,5),true,(409277/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 72, 74],⟨areaIndex (0,4,7),true,(26253/50000)⟩⟩,
   .regular ⟨.polynomial 124,[19, 30, 9],⟨areaIndex (0,4,9),true,(7767/10000)⟩⟩, .regular ⟨.polynomial 147,[72, 74, 37],⟨areaIndex (0,5,7),true,(699311/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[684, 32, 698],⟨areaIndex (0,5,8),false,(224557/500000)⟩⟩, .regular ⟨.polynomial 89,[74, 33, 699],⟨areaIndex (0,5,9),true,(823803/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(823803/1000000)⟩, ⟨areaIndex (0,5,8),false,(224557/500000)⟩, ⟨areaIndex (0,5,7),true,(699311/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(7767/10000)⟩, ⟨areaIndex (0,4,7),true,(26253/50000)⟩, ⟨areaIndex (0,4,5),true,(409277/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(337639/500000)⟩, ⟨areaIndex (0,3,9),true,(21933/40000)⟩, ⟨areaIndex (0,3,5),true,(808209/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(108179/200000)⟩, ⟨areaIndex (0,2,3),true,(63459/100000)⟩, ⟨areaIndex (0,1,5),true,(37767/125000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 46,[16, 725, 719],⟨areaIndex (1,2,3),true,(92669/200000)⟩⟩, .regular ⟨.polynomial 137,[25, 33, 39],⟨areaIndex (1,3,5),true,(861971/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[727, 32, 709],⟨areaIndex (1,3,9),true,(53657/125000)⟩⟩, .regular ⟨.polynomial 125,[725, 89, 16],⟨areaIndex (1,4,9),true,(129687/200000)⟩⟩,
   .regular ⟨.polynomial 90,[36, 91, 44],⟨areaIndex (1,5,7),true,(66133/100000)⟩⟩, .regular ⟨.polynomial 91,[37, 91, 705],⟨areaIndex (1,5,9),true,(725653/1000000)⟩⟩,
   .regular ⟨.polynomial 148,[107, 720, 44],⟨areaIndex (2,3,5),true,(773307/1000000)⟩⟩, .regular ⟨.polynomial 51,[726, 22, 715],⟨areaIndex (2,3,8),true,(7323/20000)⟩⟩,
   .regular ⟨.polynomial 92,[55, 715, 710],⟨areaIndex (3,4,9),true,(4127/12500)⟩⟩, .regular ⟨.polynomial 132,[717, 716, 37],⟨areaIndex (3,8,9),true,(152187/500000)⟩⟩,
   .regular ⟨.polynomial 57,[9],⟨areaIndex (1,2,5),true,(92669/200000)⟩⟩, .regular ⟨.polynomial 126,[53],⟨areaIndex (2,3,4),false,(295503/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(295503/500000)⟩, ⟨areaIndex (1,2,5),true,(92669/200000)⟩, ⟨areaIndex (3,8,9),true,(152187/500000)⟩,
   ⟨areaIndex (3,4,9),true,(4127/12500)⟩, ⟨areaIndex (2,3,8),true,(7323/20000)⟩, ⟨areaIndex (2,3,5),true,(773307/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(725653/1000000)⟩, ⟨areaIndex (1,5,7),true,(66133/100000)⟩, ⟨areaIndex (1,4,9),true,(129687/200000)⟩,
   ⟨areaIndex (1,3,9),true,(53657/125000)⟩, ⟨areaIndex (1,3,5),true,(861971/1000000)⟩, ⟨areaIndex (1,2,3),true,(92669/200000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,0,9, true⟩,[708, 733, 746, 63, 64, 698],⟨areaIndex (0,6,9),false,(378417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,9, true⟩,[709, 734, 747, 64, 16, 9, 54],⟨areaIndex (4,6,9),true,(527757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[710, 735, 748, 65, 89, 46],⟨areaIndex (5,6,8),true,(183707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,9, true⟩,[711, 736, 749, 66, 15, 9],⟨areaIndex (5,6,9),true,(203423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[710, 735, 42, 33, 24, 9],⟨areaIndex (3,5,7),true,(241503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[707, 55, 92, 755, 764, 16, 6],⟨areaIndex (1,2,8),true,(297407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[708, 56, 93, 756, 38, 743, 13],⟨areaIndex (1,7,8),true,(25227/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[709, 57, 94, 757, 71, 16, 13],⟨areaIndex (1,8,9),true,(167839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,5, false⟩,[26, 727, 51, 46, 710, 706],⟨areaIndex (0,5,7),false,(189731/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[27, 728, 52, 47, 30, 12],⟨areaIndex (3,4,7),true,(9557/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[28, 729, 53, 48, 27, 733, 63],⟨areaIndex (4,5,7),true,(47819/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,1, false⟩,[24, 8, 97, 757, 34, 95],⟨areaIndex (0,1,6),true,(119159/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,1,6),true,(119159/1000000)⟩, ⟨areaIndex (4,5,7),true,(47819/250000)⟩, ⟨areaIndex (3,4,7),true,(9557/62500)⟩,
   ⟨areaIndex (0,5,7),false,(189731/250000)⟩, ⟨areaIndex (1,8,9),true,(167839/500000)⟩, ⟨areaIndex (1,7,8),true,(25227/125000)⟩,
   ⟨areaIndex (1,2,8),true,(297407/1000000)⟩, ⟨areaIndex (3,5,7),true,(241503/1000000)⟩, ⟨areaIndex (5,6,9),true,(203423/500000)⟩,
   ⟨areaIndex (5,6,8),true,(183707/1000000)⟩, ⟨areaIndex (4,6,9),true,(527757/1000000)⟩, ⟨areaIndex (0,6,9),false,(378417/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,0,9, false⟩,[25, 9, 98, 758, 24, 58],⟨areaIndex (0,6,9),true,(141943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,2,5, true⟩,[26, 10, 99, 759, 717, 739],⟨areaIndex (2,5,6),false,(15781/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,3, true⟩,[712, 10, 1, 760, 716, 33],⟨areaIndex (0,3,6),false,(322353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,4,5, false⟩,[713, 11, 2, 761, 32, 68],⟨areaIndex (4,5,6),true,(111679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[714, 728, 62, 103, 37, 739, 19],⟨areaIndex (3,4,8),true,(61541/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[715, 729, 63, 104, 33, 6, 731],⟨areaIndex (4,7,8),true,(176397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[716, 730, 64, 105, 32, 44],⟨areaIndex (5,7,8),true,(163707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[64, 738, 61, 756, 103, 769, 65],⟨areaIndex (0,7,8),true,(75191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[54, 45, 12, 754, 43, 37, 32],⟨areaIndex (0,5,8),true,(402579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[55, 46, 13, 755, 9, 768, 8],⟨areaIndex (0,6,8),true,(121249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[645, 72, 748, 26, 781, 55, 45],⟨areaIndex (0,1,8),true,(101253/500000)⟩⟩, .regular ⟨.polynomial 117,[11, 769, 756],⟨areaIndex (0,1,5),true,(305159/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(305159/1000000)⟩, ⟨areaIndex (0,1,8),true,(101253/500000)⟩, ⟨areaIndex (0,6,8),true,(121249/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(402579/1000000)⟩, ⟨areaIndex (0,7,8),true,(75191/500000)⟩, ⟨areaIndex (5,7,8),true,(163707/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(176397/1000000)⟩, ⟨areaIndex (3,4,8),true,(61541/250000)⟩, ⟨areaIndex (4,5,6),true,(111679/500000)⟩,
   ⟨areaIndex (0,3,6),false,(322353/1000000)⟩, ⟨areaIndex (2,5,6),false,(15781/40000)⟩, ⟨areaIndex (0,6,9),true,(141943/500000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 60,[774, 59, 7],⟨areaIndex (0,3,4),true,(548197/1000000)⟩⟩, .regular ⟨.polynomial 1,[775, 4, 75],⟨areaIndex (0,3,5),true,(102251/125000)⟩⟩,
   .regular ⟨.polynomial 1,[728, 776, 5],⟨areaIndex (3,5,8),false,(192279/500000)⟩⟩, .regular ⟨.polynomial 61,[774, 773, 11],⟨areaIndex (0,4,5),true,(204679/500000)⟩⟩,
   .regular ⟨.polynomial 138,[63, 8, 10],⟨areaIndex (0,4,7),true,(133953/250000)⟩⟩, .regular ⟨.polynomial 93,[8, 9, 10],⟨areaIndex (0,5,7),true,(179167/250000)⟩⟩,
   .regular ⟨.polynomial 93,[21, 10, 11],⟨areaIndex (0,5,8),false,(88967/200000)⟩⟩, .regular ⟨.polynomial 94,[10, 77, 743],⟨areaIndex (0,5,9),true,(416801/500000)⟩⟩,
   .regular ⟨.polynomial 94,[730, 11, 744],⟨areaIndex (0,8,9),false,(192279/500000)⟩⟩, .regular ⟨.polynomial 64,[69, 767, 16],⟨areaIndex (1,3,4),true,(142961/250000)⟩⟩,
   .regular ⟨.polynomial 95,[768, 27, 16],⟨areaIndex (1,4,7),true,(471213/1000000)⟩⟩, .regular ⟨.polynomial 96,[769, 27, 60],⟨areaIndex (1,4,9),true,(329161/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(329161/500000)⟩, ⟨areaIndex (1,4,7),true,(471213/1000000)⟩, ⟨areaIndex (1,3,4),true,(142961/250000)⟩,
   ⟨areaIndex (0,8,9),false,(192279/500000)⟩, ⟨areaIndex (0,5,9),true,(416801/500000)⟩, ⟨areaIndex (0,5,8),false,(88967/200000)⟩,
   ⟨areaIndex (0,5,7),true,(179167/250000)⟩, ⟨areaIndex (0,4,7),true,(133953/250000)⟩, ⟨areaIndex (0,4,5),true,(204679/500000)⟩,
   ⟨areaIndex (3,5,8),false,(192279/500000)⟩, ⟨areaIndex (0,3,5),true,(102251/125000)⟩, ⟨areaIndex (0,3,4),true,(548197/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 97,[80, 29, 17],⟨areaIndex (1,5,7),true,(134477/200000)⟩⟩, .regular ⟨.polynomial 65,[81, 29, 749],⟨areaIndex (1,5,9),true,(36777/50000)⟩⟩,
   .regular ⟨.polynomial 139,[42, 764, 88],⟨areaIndex (2,3,5),true,(781579/1000000)⟩⟩, .regular ⟨.polynomial 69,[29, 758, 753],⟨areaIndex (3,4,9),true,(10591/31250)⟩⟩,
   .regular ⟨.polynomial 70,[35, 759, 66],⟨areaIndex (3,5,9),true,(267879/500000)⟩⟩, .regular ⟨.polynomial 2,[800, 15, 17, 63, 745],⟨areaIndex (0,1,3),true,(2781/8000)⟩⟩,
   .regular ⟨.polynomial 5,[801, 10, 18, 72, 746],⟨areaIndex (0,1,9),true,(31329/200000)⟩⟩, .regular ⟨.polynomial 100,[19, 21, 20, 789, 12],⟨areaIndex (0,1,6),true,(62757/500000)⟩⟩,
   .regular ⟨.polynomial 149,[746, 743, 63, 16, 12],⟨areaIndex (0,3,4),false,(165001/250000)⟩⟩, .regular ⟨.polynomial 140,[795, 13, 64, 24, 747],⟨areaIndex (0,8,9),true,(338889/1000000)⟩⟩,
   .regular ⟨.polynomial 140,[748, 13, 796, 14, 25],⟨areaIndex (0,3,9),false,(81021/125000)⟩⟩, .regular ⟨.polynomial 150,[793, 1, 15, 25, 16],⟨areaIndex (0,6,9),true,(59613/200000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(59613/200000)⟩, ⟨areaIndex (0,3,9),false,(81021/125000)⟩, ⟨areaIndex (0,8,9),true,(338889/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(165001/250000)⟩, ⟨areaIndex (0,1,6),true,(62757/500000)⟩, ⟨areaIndex (0,1,9),true,(31329/200000)⟩,
   ⟨areaIndex (0,1,3),true,(2781/8000)⟩, ⟨areaIndex (3,5,9),true,(267879/500000)⟩, ⟨areaIndex (3,4,9),true,(10591/31250)⟩,
   ⟨areaIndex (2,3,5),true,(781579/1000000)⟩, ⟨areaIndex (1,5,9),true,(36777/50000)⟩, ⟨areaIndex (1,5,7),true,(134477/200000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 102,[6, 9, 22, 59, 742],⟨areaIndex (0,2,3),true,(82147/125000)⟩⟩, .regular ⟨.polynomial 151,[7, 44, 23, 786, 743],⟨areaIndex (0,3,7),true,(32323/200000)⟩⟩,
   .regular ⟨.polynomial 152,[24, 769, 0, 9, 3],⟨areaIndex (3,5,7),true,(50191/200000)⟩⟩, .regular ⟨.polynomial 11,[27, 12, 25, 52, 745],⟨areaIndex (0,2,5),true,(77957/125000)⟩⟩,
   .regular ⟨.polynomial 12,[26, 785, 798, 62, 760],⟨areaIndex (3,5,6),true,(220559/500000)⟩⟩, .regular ⟨.polynomial 14,[799, 97, 32, 786, 761],⟨areaIndex (5,6,8),true,(4657/25000)⟩⟩,
   .regular ⟨.polynomial 127,[800, 16, 22, 787, 762],⟨areaIndex (5,6,9),true,(82403/200000)⟩⟩, .regular ⟨.polynomial 15,[27, 4, 25, 778, 757],⟨areaIndex (4,5,7),true,(192447/1000000)⟩⟩,
   .regular ⟨.polynomial 128,[803, 1, 802, 54, 55],⟨areaIndex (4,5,6),true,(115479/500000)⟩⟩, .regular ⟨.polynomial 74,[807, 769, 36, 59, 24],⟨areaIndex (3,5,8),true,(42641/125000)⟩⟩,
   .regular ⟨.polynomial 74,[25, 31, 808, 770, 37],⟨areaIndex (3,8,9),false,(17293/50000)⟩⟩, .regular ⟨.polynomial 121,[782, 37, 1, 806, 42, 805, 44],⟨areaIndex (4,5,8),true,(3194/15625)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(3194/15625)⟩, ⟨areaIndex (3,8,9),false,(17293/50000)⟩, ⟨areaIndex (3,5,8),true,(42641/125000)⟩,
   ⟨areaIndex (4,5,6),true,(115479/500000)⟩, ⟨areaIndex (4,5,7),true,(192447/1000000)⟩, ⟨areaIndex (5,6,9),true,(82403/200000)⟩,
   ⟨areaIndex (5,6,8),true,(4657/25000)⟩, ⟨areaIndex (3,5,6),true,(220559/500000)⟩, ⟨areaIndex (0,2,5),true,(77957/125000)⟩,
   ⟨areaIndex (3,5,7),true,(50191/200000)⟩, ⟨areaIndex (0,3,7),true,(32323/200000)⟩, ⟨areaIndex (0,2,3),true,(82147/125000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 153,[783, 12, 19, 807, 20, 806, 45],⟨areaIndex (4,5,9),true,(169169/500000)⟩⟩, .regular ⟨.polynomial 77,[72, 40, 22, 38, 62, 811, 755],⟨areaIndex (0,2,8),true,(391749/1000000)⟩⟩,
   .regular ⟨.polynomial 154,[11, 39, 25, 812, 799, 41, 756],⟨areaIndex (0,7,8),true,(4759/31250)⟩⟩, .regular ⟨.polynomial 107,[22, 40, 25, 813, 72, 42, 30],⟨areaIndex (1,3,5),true,(454689/500000)⟩⟩,
   .regular ⟨.polynomial 107,[23, 41, 26, 814, 73, 43, 758],⟨areaIndex (0,8,9),true,(17659/50000)⟩⟩, .regular ⟨.polynomial 107,[759, 32, 24, 42, 27, 815, 44],⟨areaIndex (1,3,9),false,(7913/15625)⟩⟩,
   .regular ⟨.polynomial 155,[38, 75, 5, 24, 34, 32, 760],⟨areaIndex (0,4,9),true,(194417/250000)⟩⟩, .regular ⟨.polynomial 78,[39, 59, 6, 44, 35, 801, 766],⟨areaIndex (1,5,8),true,(64411/200000)⟩⟩,
   .regular ⟨.polynomial 142,[39, 797, 782, 19, 1, 799, 68],⟨areaIndex (0,7,9),true,(3101/10000)⟩⟩, .regular ⟨.polynomial 109,[34, 798, 783, 80, 33, 800, 69],⟨areaIndex (1,7,9),true,(250653/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 799, 784, 31, 9, 801, 70],⟨areaIndex (5,7,9),true,(12907/62500)⟩⟩, .regular ⟨.polynomial 81,[830, 20, 19, 808, 47, 802, 95],⟨areaIndex (0,3,7),true,(21331/125000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(21331/125000)⟩, ⟨areaIndex (5,7,9),true,(12907/62500)⟩, ⟨areaIndex (1,7,9),true,(250653/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(3101/10000)⟩, ⟨areaIndex (1,5,8),true,(64411/200000)⟩, ⟨areaIndex (0,4,9),true,(194417/250000)⟩,
   ⟨areaIndex (1,3,9),false,(7913/15625)⟩, ⟨areaIndex (0,8,9),true,(17659/50000)⟩, ⟨areaIndex (1,3,5),true,(454689/500000)⟩,
   ⟨areaIndex (0,7,8),true,(4759/31250)⟩, ⟨areaIndex (0,2,8),true,(391749/1000000)⟩, ⟨areaIndex (4,5,9),true,(169169/500000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 122,[48, 74, 34, 822, 29, 14, 770],⟨areaIndex (1,3,8),true,(121983/500000)⟩⟩, .regular ⟨.polynomial 144,[767, 772, 31, 12, 49, 33, 47],⟨areaIndex (1,4,9),false,(397581/500000)⟩⟩,
   .regular ⟨.polynomial 33,[833, 21, 85, 820, 25, 807, 60],⟨areaIndex (0,1,3),true,(368119/1000000)⟩⟩, .regular ⟨.polynomial 156,[834, 21, 69, 821, 13, 808, 61],⟨areaIndex (0,1,8),true,(206363/1000000)⟩⟩,
   .regular ⟨.polynomial 157,[47, 788, 790, 55, 7, 16, 775],⟨areaIndex (5,7,8),true,(171177/1000000)⟩⟩, .regular ⟨.polynomial 158,[2, 6, 51, 7, 53, 796, 771],⟨areaIndex (0,7,9),true,(78127/250000)⟩⟩,
   .regular ⟨.polynomial 145,[801, 0, 50, 797, 52, 792, 33],⟨areaIndex (5,7,9),true,(10849/50000)⟩⟩, .regular ⟨.polynomial 35,[90, 0, 15, 803, 80, 798, 702],⟨areaIndex (1,7,9),true,(125799/500000)⟩⟩,
   .regular ⟨.polynomial 87,[55, 792, 803, 15, 52, 82, 782],⟨areaIndex (4,8,9),true,(23681/100000)⟩⟩, .regular ⟨.polynomial 116,[37, 827, 814],⟨areaIndex (0,1,5),true,(155757/500000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 780, 44],⟨areaIndex (0,1,9),true,(166917/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 5, 802],⟨areaIndex (0,3,9),true,(144039/250000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(144039/250000)⟩, ⟨areaIndex (0,1,9),true,(166917/1000000)⟩, ⟨areaIndex (0,1,5),true,(155757/500000)⟩,
   ⟨areaIndex (4,8,9),true,(23681/100000)⟩, ⟨areaIndex (1,7,9),true,(125799/500000)⟩, ⟨areaIndex (5,7,9),true,(10849/50000)⟩,
   ⟨areaIndex (0,7,9),true,(78127/250000)⟩, ⟨areaIndex (5,7,8),true,(171177/1000000)⟩, ⟨areaIndex (0,1,8),true,(206363/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(368119/1000000)⟩, ⟨areaIndex (1,4,9),false,(397581/500000)⟩, ⟨areaIndex (1,3,8),true,(121983/500000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 146,[834, 51, 25],⟨areaIndex (0,3,9),false,(318709/500000)⟩⟩, .regular ⟨.polynomial 43,[832, 831, 28],⟨areaIndex (0,4,5),true,(208479/500000)⟩⟩,
   .regular ⟨.polynomial 147,[65, 23, 9],⟨areaIndex (0,5,7),true,(181511/250000)⟩⟩, .regular ⟨.polynomial 89,[66, 22, 799],⟨areaIndex (0,5,9),true,(848759/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[825, 8, 807],⟨areaIndex (1,3,9),true,(218799/500000)⟩⟩, .regular ⟨.polynomial 159,[16, 0, 30],⟨areaIndex (1,8,9),true,(41963/125000)⟩⟩,
   .regular ⟨.polynomial 91,[22, 0, 802],⟨areaIndex (1,5,9),true,(750759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[793, 33, 70, 841, 7, 3],⟨areaIndex (0,8,9),true,(353221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[794, 34, 71, 842, 9, 3, 1],⟨areaIndex (1,8,9),true,(352419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,5, false⟩,[8, 812, 15, 21, 795, 791],⟨areaIndex (0,5,7),false,(30069/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[792, 806, 2, 73, 7, 15],⟨areaIndex (5,7,8),true,(35193/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[29, 814, 15, 832, 19, 845, 3],⟨areaIndex (0,7,8),true,(40401/250000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(40401/250000)⟩, ⟨areaIndex (5,7,8),true,(35193/200000)⟩, ⟨areaIndex (0,5,7),false,(30069/40000)⟩,
   ⟨areaIndex (1,8,9),true,(352419/1000000)⟩, ⟨areaIndex (0,8,9),true,(353221/1000000)⟩, ⟨areaIndex (1,5,9),true,(750759/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(41963/125000)⟩, ⟨areaIndex (1,3,9),true,(218799/500000)⟩, ⟨areaIndex (0,5,9),true,(848759/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(181511/250000)⟩, ⟨areaIndex (0,4,5),true,(208479/500000)⟩, ⟨areaIndex (0,3,9),false,(318709/500000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[22, 15, 3, 830, 14, 10, 8],⟨areaIndex (0,5,8),true,(421081/1000000)⟩⟩, .regular ⟨.polynomial 93,[0, 1, 2],⟨areaIndex (0,5,7),true,(15173/20000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(15173/20000)⟩, ⟨areaIndex (0,5,8),true,(421081/1000000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (0,5,7)) (low := (15173/20000))
    (high := (30069/40000)) hb66
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlppStage0
