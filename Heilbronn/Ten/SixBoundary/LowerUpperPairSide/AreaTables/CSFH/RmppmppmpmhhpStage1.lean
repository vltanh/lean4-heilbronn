module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHHp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((379167/1000000),(298691/500000)), ((74899/500000),(201211/500000)), ((161113/250000),(871511/1000000)), ((177061/250000),(907/1000)), ((161113/250000),(871511/1000000)), ((156357/200000),(1)), ((208879/1000000),(280379/500000)), ((3871/20000),(468297/1000000)), ((124221/200000),(778511/1000000)), ((196741/500000),(17547/31250)), ((70551/200000),(536263/1000000)), ((46073/62500),(437097/500000)), ((32753/40000),(1)), ((91629/500000),(14539/31250))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,7) true,
   Bracket.fact (0,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,7,9) false, Bracket.fact (6,8,9) false,
   Bracket.fact (1,5,6) false, Bracket.fact (0,6,9) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(264293554349/500000000000)⟩, ⟨areaIndex (3,8,9),false,(46843839079/100000000000)⟩, ⟨areaIndex (2,7,9),false,(6578242789/31250000000)⟩,
   ⟨areaIndex (2,4,8),false,(129689/250000)⟩, ⟨areaIndex (2,4,5),false,(871511/1000000)⟩, ⟨areaIndex (2,3,9),false,(32165627577/125000000000)⟩,
   ⟨areaIndex (1,8,9),false,(353023996641/500000000000)⟩, ⟨areaIndex (1,5,9),false,(14373362811/15625000000)⟩, ⟨areaIndex (1,4,5),false,(871511/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(153831723971/250000000000)⟩, ⟨areaIndex (1,2,4),false,(721713/1000000)⟩, ⟨areaIndex (1,2,3),false,(654593691/1000000000)⟩,
   ⟨areaIndex (0,5,9),false,(620833/1000000)⟩, ⟨areaIndex (0,4,9),false,(791569848499/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(541062788663/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(361871/500000)⟩, ⟨areaIndex (0,3,7),false,(222470509399/500000000000)⟩, ⟨areaIndex (0,3,5),false,(620833/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(64028497429/125000000000)⟩, ⟨areaIndex (0,2,7),false,(56761797693/125000000000)⟩, ⟨areaIndex (0,2,5),false,(541062788663/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(871511/1000000)⟩, ⟨areaIndex (0,2,3),false,(433608746399/500000000000)⟩, ⟨areaIndex (0,1,9),false,(144397147767/250000000000)⟩,
   ⟨areaIndex (0,1,7),false,(229847002779/500000000000)⟩, ⟨areaIndex (0,1,5),false,(124918428763/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(28171559013/250000000000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(7730876303/62500000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(128489/1000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(7718300653/31250000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(376095241849/500000000000)⟩, ⟨areaIndex (1,3,4),true,(172114277/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(22906725063/200000000000)⟩, ⟨areaIndex (0,4,9),true,(207413852209/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(187380888883/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(168677236609/500000000000)⟩, ⟨areaIndex (0,1,3),true,(214231038223/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (264293554349/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (46843839079/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (6578242789/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (129689/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (871511/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (32165627577/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (353023996641/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (14373362811/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (871511/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (153831723971/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (721713/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (654593691/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (791569848499/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (541062788663/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (361871/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (222470509399/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (64028497429/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (56761797693/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (541062788663/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (871511/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (433608746399/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (144397147767/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (229847002779/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (124918428763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (28171559013/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (7730876303/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (128489/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (7718300653/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (376095241849/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (172114277/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (22906725063/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (207413852209/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (187380888883/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (168677236609/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (214231038223/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,9) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 2 1 3 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 1 6 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 4 3 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 0 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 5 6 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 5 0 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 7 0 2 6 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 0 1 3 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 5 0 1 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 8 0 2 3 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 6 7 0 2 3 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,6,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,5,6)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,6,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,6,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,3,6,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (3,6,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (5,6,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,6,7)]), ((-1),[(4,6,7)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,2,5) 6

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,6,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 9 2 3 6 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 6 0 5 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 9 0 1 3 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 6 7 2 3 4 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,6,7)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,7,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,2,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,6) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 9 1 2 4 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,2,4,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,3,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[18, 71, 63],⟨areaIndex (2,6,9),false,(81557/250000)⟩⟩, .regular ⟨.polynomial 1,[67, 63, 30],⟨areaIndex (0,5,9),true,(300533/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 64, 31],⟨areaIndex (0,5,7),false,(434833/1000000)⟩⟩, .regular ⟨.polynomial 2,[38, 36, 31],⟨areaIndex (3,5,9),true,(149343/500000)⟩⟩,
   .regular ⟨.polynomial 3,[77, 52, 74, 55, 25],⟨areaIndex (2,3,7),true,(115191/1000000)⟩⟩, .regular ⟨.polynomial 4,[54, 48, 53, 50, 8],⟨areaIndex (2,5,7),true,(4581/31250)⟩⟩,
   .regular ⟨.polynomial 5,[86, 1, 79, 62, 17],⟨areaIndex (0,3,7),true,(43499/250000)⟩⟩, .regular ⟨.polynomial 6,[79, 45, 75, 58, 10],⟨areaIndex (0,3,4),true,(147451/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 38, 2, 40, 8],⟨areaIndex (2,5,8),true,(73947/500000)⟩⟩, .regular ⟨.polynomial 8,[80, 40, 72, 55, 8],⟨areaIndex (0,5,6),true,(1657/15625)⟩⟩,
   .regular ⟨.polynomial 9,[86, 5, 80, 66, 26],⟨areaIndex (1,2,7),true,(65273/500000)⟩⟩, .regular ⟨.polynomial 10,[81, 37, 73, 54, 13],⟨areaIndex (0,7,8),true,(41087/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(41087/250000)⟩, ⟨areaIndex (1,2,7),true,(65273/500000)⟩, ⟨areaIndex (0,5,6),true,(1657/15625)⟩,
   ⟨areaIndex (2,5,8),true,(73947/500000)⟩, ⟨areaIndex (0,3,4),true,(147451/1000000)⟩, ⟨areaIndex (0,3,7),true,(43499/250000)⟩,
   ⟨areaIndex (2,5,7),true,(4581/31250)⟩, ⟨areaIndex (2,3,7),true,(115191/1000000)⟩, ⟨areaIndex (3,5,9),true,(149343/500000)⟩,
   ⟨areaIndex (0,5,7),false,(434833/1000000)⟩, ⟨areaIndex (0,5,9),true,(300533/1000000)⟩, ⟨areaIndex (2,6,9),false,(81557/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[5, 41, 74, 48, 9],⟨areaIndex (3,7,9),true,(24221/250000)⟩⟩, .regular ⟨.polynomial 12,[87, 42, 75, 66, 25],⟨areaIndex (1,7,9),true,(72877/500000)⟩⟩,
   .regular ⟨.polynomial 13,[73, 84, 53, 95, 70, 86, 36],⟨areaIndex (1,4,7),true,(139769/1000000)⟩⟩, .regular ⟨.polynomial 14,[67, 84, 42, 96, 1, 86, 34],⟨areaIndex (1,6,9),true,(106037/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[51, 83, 44, 8, 12, 84, 30],⟨areaIndex (3,8,9),true,(29597/200000)⟩⟩, .regular ⟨.polynomial 16,[46, 97, 79, 75, 15, 73, 26],⟨areaIndex (0,5,7),true,(44773/200000)⟩⟩,
   .regular ⟨.polynomial 17,[45, 76, 47, 75, 49, 74, 27],⟨areaIndex (5,6,7),true,(169909/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 73, 57, 97, 87, 77, 27],⟨areaIndex (0,3,8),true,(65989/500000)⟩⟩,
   .regular ⟨.polynomial 19,[91, 6, 83, 9, 89, 72, 44],⟨areaIndex (2,6,9),true,(112341/1000000)⟩⟩, .regular ⟨.polynomial 20,[101, 69, 77, 93, 97, 72, 31],⟨areaIndex (0,3,7),true,(194311/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[101, 57, 90, 80, 97, 62, 39],⟨areaIndex (1,4,8),true,(191281/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 91, 1, 70, 93, 61, 45],⟨areaIndex (4,7,8),true,(52393/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(52393/500000)⟩, ⟨areaIndex (1,4,8),true,(191281/1000000)⟩, ⟨areaIndex (0,3,7),true,(194311/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(112341/1000000)⟩, ⟨areaIndex (0,3,8),true,(65989/500000)⟩, ⟨areaIndex (5,6,7),true,(169909/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(44773/200000)⟩, ⟨areaIndex (3,8,9),true,(29597/200000)⟩, ⟨areaIndex (1,6,9),true,(106037/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(139769/1000000)⟩, ⟨areaIndex (1,7,9),true,(72877/500000)⟩, ⟨areaIndex (3,7,9),true,(24221/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[75, 88, 16, 68, 96, 58, 46],⟨areaIndex (4,6,7),true,(20803/200000)⟩⟩, .regular ⟨.polynomial 24,[102, 88, 9],⟨areaIndex (0,1,9),true,(292037/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[97, 16, 72],⟨areaIndex (0,2,5),true,(18253/62500)⟩⟩, .regular ⟨.polynomial 26,[98, 90, 6],⟨areaIndex (0,2,9),true,(298341/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 90, 15],⟨areaIndex (0,3,9),true,(76839/200000)⟩⟩, .regular ⟨.polynomial 28,[11, 91, 58],⟨areaIndex (0,5,9),true,(81973/200000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 92, 56],⟨areaIndex (0,8,9),true,(87587/250000)⟩⟩, .regular ⟨.polynomial 30,[20, 87, 26],⟨areaIndex (1,2,3),true,(338737/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[88, 18, 19],⟨areaIndex (1,3,9),true,(167819/500000)⟩⟩, .regular ⟨.polynomial 32,[88, 85, 14],⟨areaIndex (1,5,7),true,(355909/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[29, 78, 68],⟨areaIndex (2,3,6),true,(301191/1000000)⟩⟩, .regular ⟨.polynomial 34,[83, 78, 11],⟨areaIndex (2,4,8),true,(145393/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(145393/500000)⟩, ⟨areaIndex (2,3,6),true,(301191/1000000)⟩, ⟨areaIndex (1,5,7),true,(355909/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(167819/500000)⟩, ⟨areaIndex (1,2,3),true,(338737/1000000)⟩, ⟨areaIndex (0,8,9),true,(87587/250000)⟩,
   ⟨areaIndex (0,5,9),true,(81973/200000)⟩, ⟨areaIndex (0,3,9),true,(76839/200000)⟩, ⟨areaIndex (0,2,9),true,(298341/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(18253/62500)⟩, ⟨areaIndex (0,1,9),true,(292037/1000000)⟩, ⟨areaIndex (4,6,7),true,(20803/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[30, 78, 65],⟨areaIndex (2,5,9),true,(20787/62500)⟩⟩, .regular ⟨.polynomial 36,[72, 20, 65],⟨areaIndex (3,5,9),true,(66797/200000)⟩⟩,
   .regular ⟨.polynomial 37,[72, 25, 65],⟨areaIndex (3,6,9),true,(70721/250000)⟩⟩, .regular ⟨.polynomial 38,[20, 68, 66],⟨areaIndex (5,6,9),true,(355909/1000000)⟩⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [81, 43] ⟨areaIndex (2,4,9),true,(137521/1000000)⟩, .regular ⟨.polynomial 40,[81],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,5, false⟩,[66, 94, 106, 119, 67, 39],⟨areaIndex (0,5,6),false,(309437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[67, 95, 107, 120, 15, 103, 85],⟨areaIndex (2,6,9),true,(67271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[62, 0, 107, 115, 17, 14],⟨areaIndex (0,5,6),true,(127439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,3, true⟩,[63, 1, 108, 116, 67, 95],⟨areaIndex (2,3,6),false,(535429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[64, 2, 109, 117, 67, 5],⟨areaIndex (2,4,6),false,(530081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[65, 3, 110, 118, 62, 52],⟨areaIndex (3,6,9),false,(507657/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,6,9),false,(507657/1000000)⟩, ⟨areaIndex (2,4,6),false,(530081/1000000)⟩, ⟨areaIndex (2,3,6),false,(535429/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(127439/1000000)⟩, ⟨areaIndex (2,6,9),true,(67271/500000)⟩, ⟨areaIndex (0,5,6),false,(309437/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),true,(137521/1000000)⟩, ⟨areaIndex (5,6,9),true,(355909/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(70721/250000)⟩, ⟨areaIndex (3,5,9),true,(66797/200000)⟩, ⟨areaIndex (2,5,9),true,(20787/62500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[62, 80, 113, 116, 124, 33, 14],⟨areaIndex (1,7,8),true,(200851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[63, 81, 114, 117, 20, 86, 11],⟨areaIndex (3,8,9),true,(184473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[62, 79, 112, 32, 75, 73],⟨areaIndex (0,1,7),false,(44197/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,2, true⟩,[63, 80, 113, 33, 71, 69],⟨areaIndex (0,2,7),false,(89923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[64, 81, 114, 34, 26, 105],⟨areaIndex (1,7,9),true,(147707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[65, 82, 115, 35, 25, 16],⟨areaIndex (2,7,9),true,(5907/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[65, 49, 110, 43, 133, 126, 46],⟨areaIndex (0,4,7),true,(129259/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[66, 50, 111, 44, 32, 19, 93],⟨areaIndex (4,7,8),true,(69197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[66, 104, 41, 45, 23, 106, 93],⟨areaIndex (3,7,9),true,(62133/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[66, 0, 4, 113, 132, 37, 26],⟨areaIndex (0,7,8),true,(17617/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[64, 84, 5, 9, 117, 96, 95],⟨areaIndex (3,4,7),true,(5171/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[12, 34, 103, 107, 109, 96, 20],⟨areaIndex (3,7,9),true,(63157/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(63157/500000)⟩, ⟨areaIndex (3,4,7),true,(5171/50000)⟩, ⟨areaIndex (0,7,8),true,(17617/100000)⟩,
   ⟨areaIndex (3,7,9),true,(62133/500000)⟩, ⟨areaIndex (4,7,8),true,(69197/500000)⟩, ⟨areaIndex (0,4,7),true,(129259/500000)⟩,
   ⟨areaIndex (2,7,9),true,(5907/62500)⟩, ⟨areaIndex (1,7,9),true,(147707/1000000)⟩, ⟨areaIndex (0,2,7),false,(89923/200000)⟩,
   ⟨areaIndex (0,1,7),false,(44197/100000)⟩, ⟨areaIndex (3,8,9),true,(184473/1000000)⟩, ⟨areaIndex (1,7,8),true,(200851/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[63, 4, 103, 108, 109, 51],⟨areaIndex (2,5,7),true,(15093/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[13, 88, 1, 95, 29, 122, 121],⟨areaIndex (1,2,7),true,(138017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[62, 92, 6, 94, 134, 35, 132],⟨areaIndex (0,2,8),true,(355431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[63, 93, 7, 95, 112, 2],⟨areaIndex (2,5,8),true,(148657/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[128, 39],⟨areaIndex (0,2,4),true,(140773/200000)⟩⟩, .regular ⟨.polynomial 42,[136, 20, 111],⟨areaIndex (0,2,5),true,(313439/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[137, 129, 22],⟨areaIndex (0,2,9),true,(160271/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 129, 93],⟨areaIndex (0,8,9),true,(36217/100000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 124, 63],⟨areaIndex (1,2,3),true,(10819/31250)⟩⟩, .regular ⟨.polynomial 45,[117, 112, 13],⟨areaIndex (2,4,8),true,(162197/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 16, 99],⟨areaIndex (2,5,9),true,(169221/500000)⟩⟩, .regular ⟨.polynomial 2,[106, 21, 99],⟨areaIndex (3,5,9),true,(370473/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(370473/1000000)⟩, ⟨areaIndex (2,5,9),true,(169221/500000)⟩, ⟨areaIndex (2,4,8),true,(162197/500000)⟩,
   ⟨areaIndex (1,2,3),true,(10819/31250)⟩, ⟨areaIndex (0,8,9),true,(36217/100000)⟩, ⟨areaIndex (0,2,9),true,(160271/500000)⟩,
   ⟨areaIndex (0,2,5),true,(313439/1000000)⟩, ⟨areaIndex (0,2,4),true,(140773/200000)⟩, ⟨areaIndex (2,5,8),true,(148657/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(355431/1000000)⟩, ⟨areaIndex (1,2,7),true,(138017/1000000)⟩, ⟨areaIndex (2,5,7),true,(15093/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[106, 12, 99],⟨areaIndex (3,6,9),true,(156157/500000)⟩⟩, .regular ⟨.polynomial 48,[146, 141, 10, 65, 94],⟨areaIndex (0,3,8),true,(8387/62500)⟩⟩,
   .regular ⟨.polynomial 49,[8, 137, 145, 44, 92],⟨areaIndex (0,5,6),true,(65661/500000)⟩⟩, .regular ⟨.polynomial 4,[124, 118, 123, 11, 78],⟨areaIndex (2,5,7),true,(151067/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 114, 144, 127, 79],⟨areaIndex (0,3,4),true,(7461/50000)⟩⟩, .regular ⟨.polynomial 7,[126, 107, 1, 109, 77],⟨areaIndex (2,5,8),true,(148681/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[149, 38, 141, 124, 35],⟨areaIndex (2,6,9),true,(134917/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 107, 11, 114, 80],⟨areaIndex (0,5,8),true,(98543/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 109, 142, 9, 92],⟨areaIndex (2,7,9),true,(49357/500000)⟩⟩, .regular ⟨.polynomial 13,[140, 151, 22, 162, 137, 16, 103],⟨areaIndex (1,4,7),true,(28389/200000)⟩⟩,
   .regular ⟨.polynomial 52,[47, 144, 116, 15, 77, 145, 97],⟨areaIndex (2,6,7),true,(94693/1000000)⟩⟩, .regular ⟨.polynomial 16,[112, 163, 145, 141, 53, 139, 92],⟨areaIndex (0,5,7),true,(240389/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(240389/1000000)⟩, ⟨areaIndex (2,6,7),true,(94693/1000000)⟩, ⟨areaIndex (1,4,7),true,(28389/200000)⟩,
   ⟨areaIndex (2,7,9),true,(49357/500000)⟩, ⟨areaIndex (0,5,8),true,(98543/1000000)⟩, ⟨areaIndex (2,6,9),true,(134917/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(148681/1000000)⟩, ⟨areaIndex (0,3,4),true,(7461/50000)⟩, ⟨areaIndex (2,5,7),true,(151067/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(65661/500000)⟩, ⟨areaIndex (0,3,8),true,(8387/62500)⟩, ⟨areaIndex (3,6,9),true,(156157/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[111, 142, 113, 141, 44, 140, 93],⟨areaIndex (5,6,7),true,(181533/1000000)⟩⟩, .regular ⟨.polynomial 53,[114, 162, 147, 140, 55, 137, 82],⟨areaIndex (1,6,9),true,(1593/12500)⟩⟩,
   .regular ⟨.polynomial 54,[166, 115, 142, 56, 162, 14, 93],⟨areaIndex (0,3,7),true,(49279/250000)⟩⟩, .regular ⟨.polynomial 55,[138, 2, 127, 4, 136, 121, 45],⟨areaIndex (4,6,7),true,(21317/200000)⟩⟩,
   .regular ⟨.polynomial 24,[165, 151, 2],⟨areaIndex (0,1,9),true,(1959/6250)⟩⟩, .regular ⟨.polynomial 25,[160, 14, 135],⟨areaIndex (0,2,5),true,(158661/500000)⟩⟩,
   .regular ⟨.polynomial 56,[161, 154, 7],⟨areaIndex (0,2,7),true,(280693/1000000)⟩⟩, .regular ⟨.polynomial 26,[162, 154, 12],⟨areaIndex (0,2,9),true,(320917/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 154, 32],⟨areaIndex (0,3,9),true,(41643/100000)⟩⟩, .regular ⟨.polynomial 28,[9, 155, 122],⟨areaIndex (0,5,9),true,(426389/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 13, 123],⟨areaIndex (2,5,9),true,(342781/1000000)⟩⟩, .regular ⟨.polynomial 57,[138, 14, 121],⟨areaIndex (2,8,9),true,(142357/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(142357/500000)⟩, ⟨areaIndex (2,5,9),true,(342781/1000000)⟩, ⟨areaIndex (0,5,9),true,(426389/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(41643/100000)⟩, ⟨areaIndex (0,2,9),true,(320917/1000000)⟩, ⟨areaIndex (0,2,7),true,(280693/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(158661/500000)⟩, ⟨areaIndex (0,1,9),true,(1959/6250)⟩, ⟨areaIndex (4,6,7),true,(21317/200000)⟩,
   ⟨areaIndex (0,3,7),true,(49279/250000)⟩, ⟨areaIndex (1,6,9),true,(1593/12500)⟩, ⟨areaIndex (5,6,7),true,(181533/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[11, 125, 123],⟨areaIndex (5,6,9),true,(367533/1000000)⟩⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [1, 100] ⟨areaIndex (2,4,9),true,(140337/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[47, 150, 162, 175, 6, 158, 17],⟨areaIndex (2,6,9),true,(1777/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[121, 94, 12, 8, 167, 29, 137],⟨areaIndex (4,7,8),true,(29119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[121, 148, 45, 9, 173, 151],⟨areaIndex (2,3,7),true,(1443/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,4,8, false⟩,[49, 18, 165, 172, 169, 31, 1],⟨areaIndex (4,6,8),true,(151741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[120, 3, 165, 173, 12, 8],⟨areaIndex (0,5,6),true,(33757/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[121, 4, 166, 174, 124, 5],⟨areaIndex (2,4,6),false,(529569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[118, 136, 24, 172, 11, 141, 32],⟨areaIndex (3,8,9),true,(39257/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[117, 134, 167, 21, 13, 10],⟨areaIndex (2,7,9),true,(99421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[117, 5, 162, 44, 185, 41, 29],⟨areaIndex (0,4,7),true,(130599/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[61, 141, 24, 6, 37, 145, 5],⟨areaIndex (4,7,8),true,(2279/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(2279/15625)⟩, ⟨areaIndex (0,4,7),true,(130599/500000)⟩, ⟨areaIndex (2,7,9),true,(99421/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(39257/200000)⟩, ⟨areaIndex (2,4,6),false,(529569/1000000)⟩, ⟨areaIndex (0,5,6),true,(33757/250000)⟩,
   ⟨areaIndex (4,6,8),true,(151741/1000000)⟩, ⟨areaIndex (2,3,7),true,(1443/12500)⟩, ⟨areaIndex (4,7,8),true,(29119/200000)⟩,
   ⟨areaIndex (2,6,9),true,(1777/12500)⟩, ⟨areaIndex (2,4,9),true,(140337/1000000)⟩, ⟨areaIndex (5,6,9),true,(367533/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[4, 20, 25, 156, 158, 145, 35],⟨areaIndex (3,7,9),true,(65757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[112, 1, 152, 157, 158, 31],⟨areaIndex (2,5,7),true,(151071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[62, 137, 1, 144, 41, 171, 170],⟨areaIndex (1,2,7),true,(69693/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[111, 141, 3, 143, 160, 1],⟨areaIndex (2,5,8),true,(74341/500000)⟩⟩,
   .regular ⟨.polynomial 41,[176, 24],⟨areaIndex (0,2,4),true,(141287/200000)⟩⟩, .regular ⟨.polynomial 42,[184, 10, 159],⟨areaIndex (0,2,5),true,(80257/250000)⟩⟩,
   .regular ⟨.polynomial 0,[185, 177, 15],⟨areaIndex (0,2,9),true,(2051/6250)⟩⟩, .regular ⟨.polynomial 58,[4, 33, 163],⟨areaIndex (1,2,4),true,(374331/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 33, 150],⟨areaIndex (2,3,6),true,(303133/1000000)⟩⟩, .regular ⟨.polynomial 45,[165, 160, 9],⟨areaIndex (2,4,8),true,(20741/62500)⟩⟩,
   .regular ⟨.polynomial 46,[8, 12, 147],⟨areaIndex (2,5,9),true,(85873/250000)⟩⟩, .regular ⟨.polynomial 2,[154, 14, 147],⟨areaIndex (3,5,9),true,(76457/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(76457/200000)⟩, ⟨areaIndex (2,5,9),true,(85873/250000)⟩, ⟨areaIndex (2,4,8),true,(20741/62500)⟩,
   ⟨areaIndex (2,3,6),true,(303133/1000000)⟩, ⟨areaIndex (1,2,4),true,(374331/1000000)⟩, ⟨areaIndex (0,2,9),true,(2051/6250)⟩,
   ⟨areaIndex (0,2,5),true,(80257/250000)⟩, ⟨areaIndex (0,2,4),true,(141287/200000)⟩, ⟨areaIndex (2,5,8),true,(74341/500000)⟩,
   ⟨areaIndex (1,2,7),true,(69693/500000)⟩, ⟨areaIndex (2,5,7),true,(151071/1000000)⟩, ⟨areaIndex (3,7,9),true,(65757/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[154, 11, 147],⟨areaIndex (3,6,9),true,(158757/500000)⟩⟩, .regular ⟨.polynomial 49,[7, 184, 192, 27, 139],⟨areaIndex (0,5,6),true,(1357/10000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 160, 190, 173, 125],⟨areaIndex (0,3,4),true,(149681/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 152, 185, 4, 135],⟨areaIndex (2,7,9),true,(25153/250000)⟩⟩,
   .regular ⟨.polynomial 13,[183, 33, 65, 205, 180, 11, 146],⟨areaIndex (1,4,7),true,(35639/250000)⟩⟩, .regular ⟨.polynomial 60,[9, 187, 173, 36, 0, 10, 138],⟨areaIndex (1,2,7),true,(2186/15625)⟩⟩,
   .regular ⟨.polynomial 52,[9, 188, 160, 11, 25, 189, 141],⟨areaIndex (2,6,7),true,(47977/500000)⟩⟩, .regular ⟨.polynomial 16,[156, 207, 189, 185, 33, 183, 136],⟨areaIndex (0,5,7),true,(121443/500000)⟩⟩,
   .regular ⟨.polynomial 17,[155, 186, 157, 185, 31, 184, 137],⟨areaIndex (5,6,7),true,(18329/100000)⟩⟩, .regular ⟨.polynomial 53,[158, 206, 191, 184, 35, 181, 126],⟨areaIndex (1,6,9),true,(65487/500000)⟩⟩,
   .regular ⟨.polynomial 54,[210, 159, 186, 36, 206, 10, 137],⟨areaIndex (0,3,7),true,(202369/1000000)⟩⟩, .regular ⟨.polynomial 55,[182, 2, 171, 4, 180, 165, 89],⟨areaIndex (4,6,7),true,(26741/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(26741/250000)⟩, ⟨areaIndex (0,3,7),true,(202369/1000000)⟩, ⟨areaIndex (1,6,9),true,(65487/500000)⟩,
   ⟨areaIndex (5,6,7),true,(18329/100000)⟩, ⟨areaIndex (0,5,7),true,(121443/500000)⟩, ⟨areaIndex (2,6,7),true,(47977/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2186/15625)⟩, ⟨areaIndex (1,4,7),true,(35639/250000)⟩, ⟨areaIndex (2,7,9),true,(25153/250000)⟩,
   ⟨areaIndex (0,3,4),true,(149681/1000000)⟩, ⟨areaIndex (0,5,6),true,(1357/10000)⟩, ⟨areaIndex (3,6,9),true,(158757/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[209, 195, 2],⟨areaIndex (0,1,9),true,(158487/500000)⟩⟩, .regular ⟨.polynomial 25,[204, 11, 179],⟨areaIndex (0,2,5),true,(3217/10000)⟩⟩,
   .regular ⟨.polynomial 56,[205, 198, 7],⟨areaIndex (0,2,7),true,(140977/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 197, 164],⟨areaIndex (0,5,9),true,(214443/500000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 11, 184],⟨areaIndex (1,2,4),true,(18773/50000)⟩⟩, .regular ⟨.polynomial 35,[27, 13, 166],⟨areaIndex (2,5,9),true,(344683/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[181, 14, 164],⟨areaIndex (2,8,9),true,(71653/250000)⟩⟩, .regular ⟨.polynomial 38,[10, 168, 166],⟨areaIndex (5,6,9),true,(36929/100000)⟩⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [1, 143] ⟨areaIndex (2,4,9),true,(141273/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[90, 193, 205, 218, 26, 201, 17],⟨areaIndex (2,6,9),true,(36021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[164, 41, 11, 7, 210, 24, 180],⟨areaIndex (4,7,8),true,(74369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[164, 191, 36, 8, 216, 194],⟨areaIndex (2,3,7),true,(57813/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(57813/500000)⟩, ⟨areaIndex (4,7,8),true,(74369/500000)⟩, ⟨areaIndex (2,6,9),true,(36021/250000)⟩,
   ⟨areaIndex (2,4,9),true,(141273/1000000)⟩, ⟨areaIndex (5,6,9),true,(36929/100000)⟩, ⟨areaIndex (2,8,9),true,(71653/250000)⟩,
   ⟨areaIndex (2,5,9),true,(344683/1000000)⟩, ⟨areaIndex (1,2,4),true,(18773/50000)⟩, ⟨areaIndex (0,5,9),true,(214443/500000)⟩,
   ⟨areaIndex (0,2,7),true,(140977/500000)⟩, ⟨areaIndex (0,2,5),true,(3217/10000)⟩, ⟨areaIndex (0,1,9),true,(158487/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[162, 2, 207, 215, 10, 8],⟨areaIndex (0,5,6),true,(34069/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[163, 3, 208, 216, 166, 4],⟨areaIndex (2,4,6),false,(529399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[158, 175, 208, 18, 31, 8],⟨areaIndex (2,7,9),true,(100791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[158, 3, 203, 21, 226, 34, 24],⟨areaIndex (0,4,7),true,(26193/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[152, 180, 36, 30, 198, 185, 28],⟨areaIndex (3,8,9),true,(101577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[3, 17, 22, 197, 199, 186, 28],⟨areaIndex (3,7,9),true,(3311/25000)⟩⟩,
   .regular ⟨.polynomial 41,[214, 18],⟨areaIndex (0,2,4),true,(353407/500000)⟩⟩, .regular ⟨.polynomial 42,[222, 6, 197],⟨areaIndex (0,2,5),true,(80569/250000)⟩⟩,
   .regular ⟨.polynomial 0,[223, 215, 10],⟨areaIndex (0,2,9),true,(82521/250000)⟩⟩, .regular ⟨.polynomial 59,[9, 26, 187],⟨areaIndex (2,3,6),true,(15229/50000)⟩⟩,
   .regular ⟨.polynomial 45,[202, 197, 11],⟨areaIndex (2,4,8),true,(167369/500000)⟩⟩, .regular ⟨.polynomial 46,[45, 8, 184],⟨areaIndex (2,5,9),true,(172431/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(172431/500000)⟩, ⟨areaIndex (2,4,8),true,(167369/500000)⟩, ⟨areaIndex (2,3,6),true,(15229/50000)⟩,
   ⟨areaIndex (0,2,9),true,(82521/250000)⟩, ⟨areaIndex (0,2,5),true,(80569/250000)⟩, ⟨areaIndex (0,2,4),true,(353407/500000)⟩,
   ⟨areaIndex (3,7,9),true,(3311/25000)⟩, ⟨areaIndex (3,8,9),true,(101577/500000)⟩, ⟨areaIndex (0,4,7),true,(26193/100000)⟩,
   ⟨areaIndex (2,7,9),true,(100791/1000000)⟩, ⟨areaIndex (2,4,6),false,(529399/1000000)⟩, ⟨areaIndex (0,5,6),true,(34069/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[191, 7, 184],⟨areaIndex (3,5,9),true,(194577/500000)⟩⟩, .regular ⟨.polynomial 47,[191, 7, 184],⟨areaIndex (3,6,9),true,(7961/25000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 221, 229, 22, 176],⟨areaIndex (0,5,6),true,(6819/50000)⟩⟩, .regular ⟨.polynomial 6,[8, 197, 227, 210, 162],⟨areaIndex (0,3,4),true,(37437/250000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 189, 222, 4, 172],⟨areaIndex (2,7,9),true,(50553/500000)⟩⟩, .regular ⟨.polynomial 13,[220, 26, 102, 242, 217, 10, 183],⟨areaIndex (1,4,7),true,(142847/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[25, 224, 210, 29, 0, 9, 175],⟨areaIndex (1,2,7),true,(140919/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 225, 197, 10, 19, 226, 178],⟨areaIndex (2,6,7),true,(96411/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[193, 244, 226, 222, 28, 220, 173],⟨areaIndex (0,5,7),true,(3801/15625)⟩⟩, .regular ⟨.polynomial 17,[192, 223, 194, 222, 25, 221, 174],⟨areaIndex (5,6,7),true,(36711/200000)⟩⟩,
   .regular ⟨.polynomial 53,[195, 243, 228, 221, 30, 218, 163],⟨areaIndex (1,6,9),true,(32877/250000)⟩⟩, .regular ⟨.polynomial 54,[247, 196, 223, 31, 243, 10, 174],⟨areaIndex (0,3,7),true,(40941/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(40941/200000)⟩, ⟨areaIndex (1,6,9),true,(32877/250000)⟩, ⟨areaIndex (5,6,7),true,(36711/200000)⟩,
   ⟨areaIndex (0,5,7),true,(3801/15625)⟩, ⟨areaIndex (2,6,7),true,(96411/1000000)⟩, ⟨areaIndex (1,2,7),true,(140919/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(142847/1000000)⟩, ⟨areaIndex (2,7,9),true,(50553/500000)⟩, ⟨areaIndex (0,3,4),true,(37437/250000)⟩,
   ⟨areaIndex (0,5,6),true,(6819/50000)⟩, ⟨areaIndex (3,6,9),true,(7961/25000)⟩, ⟨areaIndex (3,5,9),true,(194577/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[219, 2, 208, 4, 217, 202, 126],⟨areaIndex (4,6,7),true,(13381/125000)⟩⟩, .regular ⟨.polynomial 24,[246, 232, 2],⟨areaIndex (0,1,9),true,(79377/250000)⟩⟩,
   .regular ⟨.polynomial 25,[241, 11, 216],⟨areaIndex (0,2,5),true,(16119/50000)⟩⟩, .regular ⟨.polynomial 56,[242, 235, 7],⟨areaIndex (0,2,7),true,(282411/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 234, 201],⟨areaIndex (0,5,9),true,(26829/62500)⟩⟩, .regular ⟨.polynomial 61,[10, 11, 221],⟨areaIndex (1,2,4),true,(188383/500000)⟩⟩,
   .regular ⟨.polynomial 35,[64, 13, 203],⟨areaIndex (2,5,9),true,(345177/1000000)⟩⟩, .regular ⟨.polynomial 57,[218, 14, 201],⟨areaIndex (2,8,9),true,(143553/500000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 205, 203],⟨areaIndex (5,6,9),true,(73911/200000)⟩⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [1, 180] ⟨areaIndex (2,4,9),true,(35379/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[127, 230, 242, 255, 25, 238, 17],⟨areaIndex (2,6,9),true,(144593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[201, 35, 11, 7, 247, 24, 217],⟨areaIndex (4,7,8),true,(150061/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(150061/1000000)⟩, ⟨areaIndex (2,6,9),true,(144593/1000000)⟩, ⟨areaIndex (2,4,9),true,(35379/250000)⟩,
   ⟨areaIndex (5,6,9),true,(73911/200000)⟩, ⟨areaIndex (2,8,9),true,(143553/500000)⟩, ⟨areaIndex (2,5,9),true,(345177/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(188383/500000)⟩, ⟨areaIndex (0,5,9),true,(26829/62500)⟩, ⟨areaIndex (0,2,7),true,(282411/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(16119/50000)⟩, ⟨areaIndex (0,1,9),true,(79377/250000)⟩, ⟨areaIndex (4,6,7),true,(13381/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[201, 228, 32, 8, 253, 231],⟨areaIndex (2,3,7),true,(57847/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[199, 2, 244, 252, 10, 8],⟨areaIndex (0,5,6),true,(34117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[200, 3, 245, 253, 203, 4],⟨areaIndex (2,4,6),false,(105871/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[195, 212, 245, 18, 30, 8],⟨areaIndex (2,7,9),true,(101153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[195, 3, 240, 21, 263, 33, 24],⟨areaIndex (0,4,7),true,(262049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[189, 217, 73, 30, 235, 222, 28],⟨areaIndex (3,8,9),true,(206749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[3, 17, 22, 234, 236, 223, 28],⟨areaIndex (3,7,9),true,(66303/500000)⟩⟩, .regular ⟨.polynomial 41,[251, 18],⟨areaIndex (0,2,4),true,(353449/500000)⟩⟩,
   .regular ⟨.polynomial 42,[259, 6, 234],⟨areaIndex (0,2,5),true,(80617/250000)⟩⟩, .regular ⟨.polynomial 0,[260, 252, 10],⟨areaIndex (0,2,9),true,(330593/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 26, 224],⟨areaIndex (2,3,6),true,(61021/200000)⟩⟩, .regular ⟨.polynomial 45,[239, 234, 11],⟨areaIndex (2,4,8),true,(336061/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(336061/1000000)⟩, ⟨areaIndex (2,3,6),true,(61021/200000)⟩, ⟨areaIndex (0,2,9),true,(330593/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(80617/250000)⟩, ⟨areaIndex (0,2,4),true,(353449/500000)⟩, ⟨areaIndex (3,7,9),true,(66303/500000)⟩,
   ⟨areaIndex (3,8,9),true,(206749/1000000)⟩, ⟨areaIndex (0,4,7),true,(262049/1000000)⟩, ⟨areaIndex (2,7,9),true,(101153/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(105871/200000)⟩, ⟨areaIndex (0,5,6),true,(34117/250000)⟩, ⟨areaIndex (2,3,7),true,(57847/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 46,[82, 8, 221],⟨areaIndex (2,5,9),true,(43153/125000)⟩⟩, .regular ⟨.polynomial 2,[228, 7, 221],⟨areaIndex (3,5,9),true,(392749/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[228, 7, 221],⟨areaIndex (3,6,9),true,(159303/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 258, 266, 22, 213],⟨areaIndex (0,5,6),true,(34121/250000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 234, 264, 247, 199],⟨areaIndex (0,3,4),true,(37441/250000)⟩⟩, .regular ⟨.polynomial 51,[7, 226, 259, 4, 209],⟨areaIndex (2,7,9),true,(25309/250000)⟩⟩,
   .regular ⟨.polynomial 13,[257, 26, 139, 279, 254, 10, 220],⟨areaIndex (1,4,7),true,(142947/1000000)⟩⟩, .regular ⟨.polynomial 60,[25, 261, 247, 29, 0, 9, 212],⟨areaIndex (1,2,7),true,(141269/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 262, 234, 10, 19, 263, 215],⟨areaIndex (2,6,7),true,(12069/125000)⟩⟩, .regular ⟨.polynomial 16,[230, 281, 263, 259, 28, 257, 210],⟨areaIndex (0,5,7),true,(243321/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[229, 260, 231, 259, 25, 258, 211],⟨areaIndex (5,6,7),true,(36719/200000)⟩⟩, .regular ⟨.polynomial 53,[232, 280, 265, 258, 30, 255, 200],⟨areaIndex (1,6,9),true,(131589/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(131589/1000000)⟩, ⟨areaIndex (5,6,7),true,(36719/200000)⟩, ⟨areaIndex (0,5,7),true,(243321/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(12069/125000)⟩, ⟨areaIndex (1,2,7),true,(141269/1000000)⟩, ⟨areaIndex (1,4,7),true,(142947/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25309/250000)⟩, ⟨areaIndex (0,3,4),true,(37441/250000)⟩, ⟨areaIndex (0,5,6),true,(34121/250000)⟩,
   ⟨areaIndex (3,6,9),true,(159303/500000)⟩, ⟨areaIndex (3,5,9),true,(392749/1000000)⟩, ⟨areaIndex (2,5,9),true,(43153/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 54,[284, 233, 260, 31, 280, 10, 211],⟨areaIndex (0,3,7),true,(205833/1000000)⟩⟩, .regular ⟨.polynomial 55,[256, 2, 245, 4, 254, 239, 163],⟨areaIndex (4,6,7),true,(26767/250000)⟩⟩,
   .regular ⟨.polynomial 24,[283, 269, 2],⟨areaIndex (0,1,9),true,(317589/1000000)⟩⟩, .regular ⟨.polynomial 25,[278, 11, 253],⟨areaIndex (0,2,5),true,(80621/250000)⟩⟩,
   .regular ⟨.polynomial 56,[279, 272, 7],⟨areaIndex (0,2,7),true,(35319/125000)⟩⟩, .regular ⟨.polynomial 28,[7, 271, 238],⟨areaIndex (0,5,9),true,(429321/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 11, 258],⟨areaIndex (1,2,4),true,(5894/15625)⟩⟩, .regular ⟨.polynomial 35,[101, 13, 240],⟨areaIndex (2,5,9),true,(345307/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[255, 14, 238],⟨areaIndex (2,8,9),true,(71809/250000)⟩⟩, .regular ⟨.polynomial 38,[10, 242, 240],⟨areaIndex (5,6,9),true,(73919/200000)⟩⟩,
   .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [1, 217] ⟨areaIndex (2,4,9),true,(7079/50000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[164, 267, 279, 292, 25, 275, 17],⟨areaIndex (2,6,9),true,(144727/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(144727/1000000)⟩, ⟨areaIndex (2,4,9),true,(7079/50000)⟩, ⟨areaIndex (5,6,9),true,(73919/200000)⟩,
   ⟨areaIndex (2,8,9),true,(71809/250000)⟩, ⟨areaIndex (2,5,9),true,(345307/1000000)⟩, ⟨areaIndex (1,2,4),true,(5894/15625)⟩,
   ⟨areaIndex (0,5,9),true,(429321/1000000)⟩, ⟨areaIndex (0,2,7),true,(35319/125000)⟩, ⟨areaIndex (0,2,5),true,(80621/250000)⟩,
   ⟨areaIndex (0,1,9),true,(317589/1000000)⟩, ⟨areaIndex (4,6,7),true,(26767/250000)⟩, ⟨areaIndex (0,3,7),true,(205833/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[238, 35, 11, 7, 284, 24, 254],⟨areaIndex (4,7,8),true,(15069/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[238, 265, 32, 8, 290, 268],⟨areaIndex (2,3,7),true,(57857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[236, 2, 281, 289, 10, 8],⟨areaIndex (0,5,6),true,(136497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[237, 3, 282, 290, 240, 4],⟨areaIndex (2,4,6),false,(8271/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[232, 249, 282, 18, 30, 8],⟨areaIndex (2,7,9),true,(1582/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[232, 3, 277, 21, 300, 33, 24],⟨areaIndex (0,4,7),true,(131039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[226, 254, 110, 30, 272, 259, 28],⟨areaIndex (3,8,9),true,(41717/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[3, 17, 22, 271, 273, 260, 28],⟨areaIndex (3,7,9),true,(33159/250000)⟩⟩,
   .regular ⟨.polynomial 41,[288, 18],⟨areaIndex (0,2,4),true,(353459/500000)⟩⟩, .regular ⟨.polynomial 42,[296, 6, 271],⟨areaIndex (0,2,5),true,(322497/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[297, 289, 10],⟨areaIndex (0,2,9),true,(330727/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 26, 261],⟨areaIndex (2,3,6),true,(152633/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(152633/500000)⟩, ⟨areaIndex (0,2,9),true,(330727/1000000)⟩, ⟨areaIndex (0,2,5),true,(322497/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(353459/500000)⟩, ⟨areaIndex (3,7,9),true,(33159/250000)⟩, ⟨areaIndex (3,8,9),true,(41717/200000)⟩,
   ⟨areaIndex (0,4,7),true,(131039/500000)⟩, ⟨areaIndex (2,7,9),true,(1582/15625)⟩, ⟨areaIndex (2,4,6),false,(8271/15625)⟩,
   ⟨areaIndex (0,5,6),true,(136497/1000000)⟩, ⟨areaIndex (2,3,7),true,(57857/500000)⟩, ⟨areaIndex (4,7,8),true,(15069/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[276, 271, 11],⟨areaIndex (2,4,8),true,(33669/100000)⟩⟩, .regular ⟨.polynomial 46,[119, 8, 258],⟨areaIndex (2,5,9),true,(345319/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[265, 7, 258],⟨areaIndex (3,5,9),true,(78917/200000)⟩⟩, .regular ⟨.polynomial 47,[265, 7, 258],⟨areaIndex (3,6,9),true,(79659/250000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 295, 303, 22, 250],⟨areaIndex (0,5,6),true,(136499/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 271, 301, 284, 236],⟨areaIndex (0,3,4),true,(149767/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 263, 296, 4, 246],⟨areaIndex (2,7,9),true,(10127/100000)⟩⟩, .regular ⟨.polynomial 13,[294, 26, 176, 316, 291, 10, 257],⟨areaIndex (1,4,7),true,(142977/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[25, 298, 284, 29, 0, 9, 249],⟨areaIndex (1,2,7),true,(17671/125000)⟩⟩, .regular ⟨.polynomial 52,[9, 299, 271, 10, 19, 300, 252],⟨areaIndex (2,6,7),true,(96593/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[267, 318, 300, 296, 28, 294, 247],⟨areaIndex (0,5,7),true,(24333/100000)⟩⟩, .regular ⟨.polynomial 17,[266, 297, 268, 296, 25, 295, 248],⟨areaIndex (5,6,7),true,(183601/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(183601/1000000)⟩, ⟨areaIndex (0,5,7),true,(24333/100000)⟩, ⟨areaIndex (2,6,7),true,(96593/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(17671/125000)⟩, ⟨areaIndex (1,4,7),true,(142977/1000000)⟩, ⟨areaIndex (2,7,9),true,(10127/100000)⟩,
   ⟨areaIndex (0,3,4),true,(149767/1000000)⟩, ⟨areaIndex (0,5,6),true,(136499/1000000)⟩, ⟨areaIndex (3,6,9),true,(79659/250000)⟩,
   ⟨areaIndex (3,5,9),true,(78917/200000)⟩, ⟨areaIndex (2,5,9),true,(345319/1000000)⟩, ⟨areaIndex (2,4,8),true,(33669/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[269, 317, 302, 295, 30, 292, 237],⟨areaIndex (1,6,9),true,(131601/1000000)⟩⟩, .regular ⟨.polynomial 54,[321, 270, 297, 31, 317, 10, 248],⟨areaIndex (0,3,7),true,(51599/250000)⟩⟩,
   .regular ⟨.polynomial 55,[293, 2, 282, 4, 291, 276, 200],⟨areaIndex (4,6,7),true,(107073/1000000)⟩⟩, .regular ⟨.polynomial 24,[320, 306, 2],⟨areaIndex (0,1,9),true,(317601/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[315, 11, 290],⟨areaIndex (0,2,5),true,(322499/1000000)⟩⟩, .regular ⟨.polynomial 56,[316, 309, 7],⟨areaIndex (0,2,7),true,(282593/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 308, 275],⟨areaIndex (0,5,9),true,(42933/100000)⟩⟩, .regular ⟨.polynomial 61,[10, 11, 295],⟨areaIndex (1,2,4),true,(75469/200000)⟩⟩,
   .regular ⟨.polynomial 35,[138, 13, 277],⟨areaIndex (2,5,9),true,(345341/1000000)⟩⟩, .regular ⟨.polynomial 57,[292, 14, 275],⟨areaIndex (2,8,9),true,(28727/100000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 279, 277],⟨areaIndex (5,6,9),true,(369601/1000000)⟩⟩, .support 39 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [1, 254] ⟨areaIndex (2,4,9),true,(141597/1000000)⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(141597/1000000)⟩, ⟨areaIndex (5,6,9),true,(369601/1000000)⟩, ⟨areaIndex (2,8,9),true,(28727/100000)⟩,
   ⟨areaIndex (2,5,9),true,(345341/1000000)⟩, ⟨areaIndex (1,2,4),true,(75469/200000)⟩, ⟨areaIndex (0,5,9),true,(42933/100000)⟩,
   ⟨areaIndex (0,2,7),true,(282593/1000000)⟩, ⟨areaIndex (0,2,5),true,(322499/1000000)⟩, ⟨areaIndex (0,1,9),true,(317601/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(107073/1000000)⟩, ⟨areaIndex (0,3,7),true,(51599/250000)⟩, ⟨areaIndex (1,6,9),true,(131601/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[201, 304, 316, 329, 25, 312, 17],⟨areaIndex (2,6,9),true,(144763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[275, 35, 11, 7, 321, 24, 291],⟨areaIndex (4,7,8),true,(150997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[275, 302, 32, 8, 327, 305],⟨areaIndex (2,3,7),true,(2893/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[273, 2, 318, 326, 10, 8],⟨areaIndex (0,5,6),true,(136501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[274, 3, 319, 327, 277, 4],⟨areaIndex (2,4,6),false,(26467/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[269, 286, 319, 18, 30, 8],⟨areaIndex (2,7,9),true,(50637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[269, 3, 314, 21, 337, 33, 24],⟨areaIndex (0,4,7),true,(52417/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[263, 291, 147, 30, 309, 296, 28],⟨areaIndex (3,8,9),true,(209511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[3, 17, 22, 308, 310, 297, 28],⟨areaIndex (3,7,9),true,(66321/500000)⟩⟩, .regular ⟨.polynomial 41,[325, 18],⟨areaIndex (0,2,4),true,(706923/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[333, 6, 308],⟨areaIndex (0,2,5),true,(322501/1000000)⟩⟩, .regular ⟨.polynomial 0,[334, 326, 10],⟨areaIndex (0,2,9),true,(330763/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(330763/1000000)⟩, ⟨areaIndex (0,2,5),true,(322501/1000000)⟩, ⟨areaIndex (0,2,4),true,(706923/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(66321/500000)⟩, ⟨areaIndex (3,8,9),true,(209511/1000000)⟩, ⟨areaIndex (0,4,7),true,(52417/200000)⟩,
   ⟨areaIndex (2,7,9),true,(50637/500000)⟩, ⟨areaIndex (2,4,6),false,(26467/50000)⟩, ⟨areaIndex (0,5,6),true,(136501/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2893/25000)⟩, ⟨areaIndex (4,7,8),true,(150997/1000000)⟩, ⟨areaIndex (2,6,9),true,(144763/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 59,[9, 26, 298],⟨areaIndex (2,3,6),true,(305313/1000000)⟩⟩, .regular ⟨.polynomial 45,[313, 308, 11],⟨areaIndex (2,4,8),true,(336997/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[156, 8, 295],⟨areaIndex (2,5,9),true,(69069/200000)⟩⟩, .regular ⟨.polynomial 2,[302, 7, 295],⟨areaIndex (3,5,9),true,(395511/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[302, 7, 295],⟨areaIndex (3,6,9),true,(159321/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 332, 340, 22, 287],⟨areaIndex (0,5,6),true,(68251/500000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 308, 338, 321, 273],⟨areaIndex (0,3,4),true,(18721/125000)⟩⟩, .regular ⟨.polynomial 51,[7, 300, 333, 4, 283],⟨areaIndex (2,7,9),true,(633/6250)⟩⟩,
   .regular ⟨.polynomial 13,[331, 26, 213, 353, 328, 10, 294],⟨areaIndex (1,4,7),true,(71493/500000)⟩⟩, .regular ⟨.polynomial 60,[25, 335, 321, 29, 0, 9, 286],⟨areaIndex (1,2,7),true,(28279/200000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 336, 308, 10, 19, 337, 289],⟨areaIndex (2,6,7),true,(24151/250000)⟩⟩, .regular ⟨.polynomial 16,[304, 355, 337, 333, 28, 331, 284],⟨areaIndex (0,5,7),true,(243331/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(243331/1000000)⟩, ⟨areaIndex (2,6,7),true,(24151/250000)⟩, ⟨areaIndex (1,2,7),true,(28279/200000)⟩,
   ⟨areaIndex (1,4,7),true,(71493/500000)⟩, ⟨areaIndex (2,7,9),true,(633/6250)⟩, ⟨areaIndex (0,3,4),true,(18721/125000)⟩,
   ⟨areaIndex (0,5,6),true,(68251/500000)⟩, ⟨areaIndex (3,6,9),true,(159321/500000)⟩, ⟨areaIndex (3,5,9),true,(395511/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(69069/200000)⟩, ⟨areaIndex (2,4,8),true,(336997/1000000)⟩, ⟨areaIndex (2,3,6),true,(305313/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[303, 334, 305, 333, 25, 332, 285],⟨areaIndex (5,6,7),true,(91801/500000)⟩⟩, .regular ⟨.polynomial 54,[357, 306, 333, 30, 353, 9, 284],⟨areaIndex (0,3,7),true,(103339/500000)⟩⟩,
   .regular ⟨.polynomial 55,[329, 1, 318, 3, 327, 312, 236],⟨areaIndex (4,6,7),true,(53537/500000)⟩⟩, .regular ⟨.polynomial 56,[350, 343, 4],⟨areaIndex (0,2,7),true,(70651/250000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 342, 309],⟨areaIndex (0,5,9),true,(429331/1000000)⟩⟩, .regular ⟨.polynomial 35,[171, 9, 310],⟨areaIndex (2,5,9),true,(345351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[231, 334, 346, 359, 18, 342, 10],⟨areaIndex (2,6,9),true,(36193/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[305, 28, 5, 3, 351, 17, 321],⟨areaIndex (4,7,8),true,(3023/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[305, 332, 25, 4, 357, 335],⟨areaIndex (2,3,7),true,(57861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[297, 314, 347, 9, 21, 3],⟨areaIndex (2,7,9),true,(101281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[297, 1, 342, 12, 365, 24, 15],⟨areaIndex (0,4,7),true,(131043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[291, 319, 175, 21, 337, 324, 19],⟨areaIndex (3,8,9),true,(8399/40000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(8399/40000)⟩, ⟨areaIndex (0,4,7),true,(131043/500000)⟩, ⟨areaIndex (2,7,9),true,(101281/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(57861/500000)⟩, ⟨areaIndex (4,7,8),true,(3023/20000)⟩, ⟨areaIndex (2,6,9),true,(36193/250000)⟩,
   ⟨areaIndex (2,5,9),true,(345351/1000000)⟩, ⟨areaIndex (0,5,9),true,(429331/1000000)⟩, ⟨areaIndex (0,2,7),true,(70651/250000)⟩,
   ⟨areaIndex (4,6,7),true,(53537/500000)⟩, ⟨areaIndex (0,3,7),true,(103339/500000)⟩, ⟨areaIndex (5,6,7),true,(91801/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[31, 9, 13, 336, 338, 325, 19],⟨areaIndex (3,7,9),true,(132643/1000000)⟩⟩, .regular ⟨.polynomial 0,[360, 352, 6],⟨areaIndex (0,2,9),true,(82693/250000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 15, 324],⟨areaIndex (2,3,6),true,(152663/500000)⟩⟩, .regular ⟨.polynomial 45,[339, 334, 7],⟨areaIndex (2,4,8),true,(6743/20000)⟩⟩,
   .regular ⟨.polynomial 46,[182, 6, 321],⟨areaIndex (2,5,9),true,(43169/125000)⟩⟩, .regular ⟨.polynomial 2,[328, 5, 321],⟨areaIndex (3,5,9),true,(15839/40000)⟩⟩,
   .regular ⟨.polynomial 47,[328, 5, 321],⟨areaIndex (3,6,9),true,(318643/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 324, 357, 2, 307],⟨areaIndex (2,7,9),true,(50641/500000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 358, 330, 6, 11, 359, 311],⟨areaIndex (2,6,7),true,(96607/1000000)⟩⟩, .regular ⟨.polynomial 53,[326, 374, 359, 352, 16, 349, 294],⟨areaIndex (1,6,9),true,(32901/250000)⟩⟩,
   .regular ⟨.polynomial 54,[378, 327, 354, 17, 374, 4, 305],⟨areaIndex (0,3,7),true,(103409/500000)⟩⟩, .regular ⟨.polynomial 24,[376, 362, 1],⟨areaIndex (0,1,9),true,(79401/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(79401/250000)⟩, ⟨areaIndex (0,3,7),true,(103409/500000)⟩, ⟨areaIndex (1,6,9),true,(32901/250000)⟩,
   ⟨areaIndex (2,6,7),true,(96607/1000000)⟩, ⟨areaIndex (2,7,9),true,(50641/500000)⟩, ⟨areaIndex (3,6,9),true,(318643/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(15839/40000)⟩, ⟨areaIndex (2,5,9),true,(43169/125000)⟩, ⟨areaIndex (2,4,8),true,(6743/20000)⟩,
   ⟨areaIndex (2,3,6),true,(152663/500000)⟩, ⟨areaIndex (0,2,9),true,(82693/250000)⟩, ⟨areaIndex (3,7,9),true,(132643/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 56,[371, 364, 3],⟨areaIndex (0,2,7),true,(282607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[250, 353, 365, 378, 11, 361, 5],⟨areaIndex (2,6,9),true,(5791/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[324, 17, 3, 1, 370, 10, 340],⟨areaIndex (4,7,8),true,(75613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[324, 351, 16, 2, 376, 354],⟨areaIndex (2,3,7),true,(115723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[316, 333, 366, 28, 4, 357],⟨areaIndex (1,7,9),true,(151537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[309, 337, 193, 13, 355, 342, 11],⟨areaIndex (3,8,9),true,(210207/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[377, 369, 4],⟨areaIndex (0,2,9),true,(13231/40000)⟩⟩, .regular ⟨.polynomial 62,[363, 2, 18],⟨areaIndex (1,3,9),true,(18859/50000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 11, 342],⟨areaIndex (2,3,6),true,(30533/100000)⟩⟩, .regular ⟨.polynomial 45,[357, 352, 6],⟨areaIndex (2,4,8),true,(168613/500000)⟩⟩,
   .regular ⟨.polynomial 2,[345, 4, 338],⟨areaIndex (3,5,9),true,(396207/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 373, 345, 4, 7, 374, 326],⟨areaIndex (2,6,7),true,(96609/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(96609/1000000)⟩, ⟨areaIndex (3,5,9),true,(396207/1000000)⟩, ⟨areaIndex (2,4,8),true,(168613/500000)⟩,
   ⟨areaIndex (2,3,6),true,(30533/100000)⟩, ⟨areaIndex (1,3,9),true,(18859/50000)⟩, ⟨areaIndex (0,2,9),true,(13231/40000)⟩,
   ⟨areaIndex (3,8,9),true,(210207/1000000)⟩, ⟨areaIndex (1,7,9),true,(151537/1000000)⟩, ⟨areaIndex (2,3,7),true,(115723/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(75613/500000)⟩, ⟨areaIndex (2,6,9),true,(5791/40000)⟩, ⟨areaIndex (0,2,7),true,(282607/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 54,[392, 341, 368, 31, 388, 1, 319],⟨areaIndex (0,3,7),true,(206889/1000000)⟩⟩, .regular ⟨.polynomial 56,[384, 377, 1],⟨areaIndex (0,2,7),true,(282609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[336, 10, 1, 0, 382, 4, 352],⟨areaIndex (4,7,8),true,(4727/31250)⟩⟩, .regular ⟨.polynomial 45,[363, 358, 0],⟨areaIndex (2,4,8),true,(21079/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(21079/62500)⟩, ⟨areaIndex (4,7,8),true,(4727/31250)⟩, ⟨areaIndex (0,2,7),true,(282609/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(206889/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(13231/40000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(68251/500000)⟩, ⟨areaIndex (0,5,9),true,(429331/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(18859/50000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(21079/62500)⟩, ⟨areaIndex (3,6,9),true,(318643/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhpStage1
