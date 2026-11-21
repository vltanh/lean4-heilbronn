module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHHm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((76529/200000),(298691/500000)), ((75321/500000),(201211/500000)), ((642941/1000000),(440357/500000)), ((159531/250000),(907/1000)), ((642941/1000000),(440357/500000)), ((785263/1000000),(1)), ((218517/1000000),(107301/200000)), ((127879/1000000),(21473/62500)), ((136441/250000),(393857/500000)), ((264951/1000000),(570813/1000000)), ((70551/200000),(108257/200000)), ((91939/125000),(437097/500000)), ((405463/500000),(1)), ((63691/500000),(455367/1000000))]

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
   Bracket.fact (0,2,6) false, Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false, Bracket.fact (0,6,7) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,6,9) true, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(14558642777/62500000000)⟩, ⟨areaIndex (3,5,8),false,(46336357/200000000)⟩, ⟨areaIndex (2,8,9),false,(111069990927/250000000000)⟩,
   ⟨areaIndex (2,5,9),false,(649833114347/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(527959/1000000)⟩, ⟨areaIndex (2,4,5),false,(440357/500000)⟩,
   ⟨areaIndex (2,3,8),false,(145784479621/250000000000)⟩, ⟨areaIndex (1,8,9),false,(358379054643/500000000000)⟩, ⟨areaIndex (1,5,9),false,(458977697807/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(440357/500000)⟩, ⟨areaIndex (1,3,9),false,(165543696311/250000000000)⟩, ⟨areaIndex (1,2,5),false,(91259/125000)⟩,
   ⟨areaIndex (1,2,4),false,(91259/125000)⟩, ⟨areaIndex (1,2,3),false,(82771913/125000000)⟩, ⟨areaIndex (0,5,9),false,(123471/200000)⟩,
   ⟨areaIndex (0,4,5),false,(54371319147/100000000000)⟩, ⟨areaIndex (0,3,5),false,(123471/200000)⟩, ⟨areaIndex (0,2,9),false,(101214946777/200000000000)⟩,
   ⟨areaIndex (0,2,3),false,(217516726813/250000000000)⟩, ⟨areaIndex (0,1,9),false,(57598857637/100000000000)⟩, ⟨areaIndex (0,1,5),false,(24843723381/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(86018128943/125000000000)⟩, ⟨areaIndex (0,1,2),false,(27258241969/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(350166885653/1000000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(7488544723/62500000000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(76083518907/250000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(59643/500000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(15394950629/62500000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(33799975037/125000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(363025514671/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(40941789/250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(25634671521/250000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(417800670383/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(42801985567/250000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(14976946387/50000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(642941/1000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(188136527589/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(67803550171/200000000000)⟩, ⟨areaIndex (0,1,3),true,(210565433759/500000000000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (14558642777/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (46336357/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (111069990927/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (649833114347/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (527959/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440357/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (145784479621/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (358379054643/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (458977697807/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440357/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (165543696311/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (91259/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (91259/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (82771913/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (123471/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (54371319147/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (123471/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (101214946777/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (217516726813/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (57598857637/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (24843723381/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (86018128943/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (27258241969/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (350166885653/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (7488544723/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (76083518907/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59643/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (15394950629/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (33799975037/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (363025514671/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (40941789/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (25634671521/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (417800670383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (42801985567/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (14976946387/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (642941/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (188136527589/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (67803550171/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (210565433759/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 2 1 3 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 3 5 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 3 5 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 6 1 2 3 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 6 1 2 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 2 0 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 0 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 7 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 5 6 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 5 0 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 6 0 5 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 1 3 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 6 0 1 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 5 0 1 4 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 9 2 4 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,1,6,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,5,6)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,5,6,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,5,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,5,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,1,7) 6

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,1,9) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,5,7) 6

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,4,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,9) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 7 1 2 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 7 2 3 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 5 9 0 1 3 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,1,2,6)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,1,2) 6

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,2,5) 6

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 5 1 3 4 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,3,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[67, 65, 26],⟨areaIndex (0,5,9),true,(144269/500000)⟩⟩, .regular ⟨.polynomial 0,[15, 66, 27],⟨areaIndex (0,5,7),false,(86271/200000)⟩⟩,
   .regular ⟨.polynomial 1,[83, 76, 81, 77, 24],⟨areaIndex (0,4,6),true,(209391/1000000)⟩⟩, .regular ⟨.polynomial 2,[83, 74, 81, 75, 24],⟨areaIndex (0,5,7),true,(27251/200000)⟩⟩,
   .regular ⟨.polynomial 3,[87, 57, 84, 65, 23],⟨areaIndex (1,2,5),true,(175589/500000)⟩⟩, .regular ⟨.polynomial 4,[88, 44, 78, 66, 22],⟨areaIndex (1,2,8),true,(104429/500000)⟩⟩,
   .regular ⟨.polynomial 5,[81, 47, 79, 51, 10],⟨areaIndex (0,2,7),true,(166017/1000000)⟩⟩, .regular ⟨.polynomial 6,[53, 48, 52, 50, 11],⟨areaIndex (2,5,7),true,(143353/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[83, 44, 78, 59, 12],⟨areaIndex (0,3,4),true,(67133/500000)⟩⟩, .regular ⟨.polynomial 8,[3, 34, 63, 48, 16],⟨areaIndex (2,5,8),true,(122979/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[86, 36, 75, 63, 24],⟨areaIndex (1,7,9),true,(5863/40000)⟩⟩, .regular ⟨.polynomial 10,[72, 36, 64, 50, 18],⟨areaIndex (2,5,9),true,(8819/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(8819/31250)⟩, ⟨areaIndex (1,7,9),true,(5863/40000)⟩, ⟨areaIndex (2,5,8),true,(122979/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(67133/500000)⟩, ⟨areaIndex (2,5,7),true,(143353/1000000)⟩, ⟨areaIndex (0,2,7),true,(166017/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(104429/500000)⟩, ⟨areaIndex (1,2,5),true,(175589/500000)⟩, ⟨areaIndex (0,5,7),true,(27251/200000)⟩,
   ⟨areaIndex (0,4,6),true,(209391/1000000)⟩, ⟨areaIndex (0,5,7),false,(86271/200000)⟩, ⟨areaIndex (0,5,9),true,(144269/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[72, 5, 49, 95, 69, 87, 30],⟨areaIndex (1,4,7),true,(129793/1000000)⟩⟩, .regular ⟨.polynomial 12,[47, 83, 40, 4, 46, 84, 28],⟨areaIndex (3,7,8),true,(99971/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 83, 39, 5, 46, 84, 29],⟨areaIndex (3,8,9),true,(2843/20000)⟩⟩, .regular ⟨.polynomial 14,[78, 83, 65, 94, 74, 89, 26],⟨areaIndex (0,3,6),true,(216433/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 95, 69, 90, 77, 84, 27],⟨areaIndex (0,6,9),true,(681/5000)⟩⟩, .regular ⟨.polynomial 16,[13, 78, 43, 100, 82, 12, 31],⟨areaIndex (1,2,7),true,(115457/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[44, 100, 83, 77, 17, 75, 28],⟨areaIndex (0,5,7),true,(201641/1000000)⟩⟩, .regular ⟨.polynomial 18,[42, 101, 83, 76, 84, 75, 29],⟨areaIndex (0,7,8),true,(136307/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[44, 79, 46, 78, 48, 77, 30],⟨areaIndex (5,6,7),true,(154217/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 75, 57, 101, 91, 80, 30],⟨areaIndex (0,3,8),true,(3101/25000)⟩⟩,
   .regular ⟨.polynomial 21,[48, 101, 87, 77, 21, 74, 20],⟨areaIndex (1,6,9),true,(10231/100000)⟩⟩, .regular ⟨.polynomial 22,[105, 68, 80, 98, 101, 74, 35],⟨areaIndex (0,3,7),true,(45283/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(45283/250000)⟩, ⟨areaIndex (1,6,9),true,(10231/100000)⟩, ⟨areaIndex (0,3,8),true,(3101/25000)⟩,
   ⟨areaIndex (5,6,7),true,(154217/1000000)⟩, ⟨areaIndex (0,7,8),true,(136307/1000000)⟩, ⟨areaIndex (0,5,7),true,(201641/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(115457/1000000)⟩, ⟨areaIndex (0,6,9),true,(681/5000)⟩, ⟨areaIndex (0,3,6),true,(216433/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2843/20000)⟩, ⟨areaIndex (3,7,8),true,(99971/1000000)⟩, ⟨areaIndex (1,4,7),true,(129793/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[104, 66, 77, 98, 23, 86, 43],⟨areaIndex (2,5,6),true,(86829/500000)⟩⟩, .regular ⟨.polynomial 24,[106, 58, 95, 84, 102, 63, 41],⟨areaIndex (1,4,8),true,(94393/500000)⟩⟩,
   .regular ⟨.polynomial 25,[71, 51, 67, 55, 70, 52, 29],⟨areaIndex (4,7,8),true,(103351/1000000)⟩⟩, .regular ⟨.polynomial 26,[106, 10, 4],⟨areaIndex (0,1,9),true,(33151/100000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 93, 59],⟨areaIndex (0,3,9),true,(91783/250000)⟩⟩, .regular ⟨.polynomial 28,[10, 94, 55],⟨areaIndex (0,5,9),true,(387641/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 95, 53],⟨areaIndex (0,8,9),true,(322307/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 18, 76],⟨areaIndex (1,2,4),true,(1353/4000)⟩⟩,
   .regular ⟨.polynomial 31,[94, 87, 7],⟨areaIndex (1,2,5),true,(179829/500000)⟩⟩, .regular ⟨.polynomial 32,[90, 22, 64],⟨areaIndex (1,3,9),true,(13303/40000)⟩⟩,
   .regular ⟨.polynomial 33,[89, 86, 13],⟨areaIndex (1,5,7),true,(340217/1000000)⟩⟩, .regular ⟨.polynomial 34,[80, 76, 8],⟨areaIndex (2,4,8),true,(289351/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(289351/1000000)⟩, ⟨areaIndex (1,5,7),true,(340217/1000000)⟩, ⟨areaIndex (1,3,9),true,(13303/40000)⟩,
   ⟨areaIndex (1,2,5),true,(179829/500000)⟩, ⟨areaIndex (1,2,4),true,(1353/4000)⟩, ⟨areaIndex (0,8,9),true,(322307/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(387641/1000000)⟩, ⟨areaIndex (0,3,9),true,(91783/250000)⟩, ⟨areaIndex (0,1,9),true,(33151/100000)⟩,
   ⟨areaIndex (4,7,8),true,(103351/1000000)⟩, ⟨areaIndex (1,4,8),true,(94393/500000)⟩, ⟨areaIndex (2,5,6),true,(86829/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[28, 76, 62],⟨areaIndex (2,5,9),true,(329353/1000000)⟩⟩, .regular ⟨.polynomial 36,[70, 23, 64],⟨areaIndex (3,5,7),true,(285971/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[71, 23, 63],⟨areaIndex (3,5,9),true,(6563/20000)⟩⟩, .regular ⟨.polynomial 38,[77],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[62, 102, 114, 119, 21, 5, 32],⟨areaIndex (5,6,7),true,(197761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,8, true⟩,[63, 103, 115, 120, 107, 95, 31],⟨areaIndex (5,6,8),true,(66043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[64, 104, 116, 121, 12, 95, 5],⟨areaIndex (5,6,9),true,(209769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[65, 105, 117, 122, 108, 32, 83],⟨areaIndex (6,7,9),true,(13053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[59, 74, 110, 114, 127, 12, 11],⟨areaIndex (1,2,8),true,(30293/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[60, 75, 111, 115, 123, 32, 10],⟨areaIndex (1,7,8),true,(95653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[61, 76, 112, 116, 22, 83, 8],⟨areaIndex (3,7,8),true,(141081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[62, 77, 113, 117, 18, 82, 8],⟨areaIndex (3,8,9),true,(18011/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(18011/100000)⟩, ⟨areaIndex (3,7,8),true,(141081/1000000)⟩, ⟨areaIndex (1,7,8),true,(95653/500000)⟩,
   ⟨areaIndex (1,2,8),true,(30293/100000)⟩, ⟨areaIndex (6,7,9),true,(13053/125000)⟩, ⟨areaIndex (5,6,9),true,(209769/500000)⟩,
   ⟨areaIndex (5,6,8),true,(66043/500000)⟩, ⟨areaIndex (5,6,7),true,(197761/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),true,(6563/20000)⟩, ⟨areaIndex (3,5,7),true,(285971/1000000)⟩, ⟨areaIndex (2,5,9),true,(329353/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[62, 74, 113, 29, 68, 67],⟨areaIndex (0,1,7),false,(439877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[63, 75, 114, 30, 132, 16, 110],⟨areaIndex (1,2,7),true,(161189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[64, 76, 115, 31, 130, 58],⟨areaIndex (1,5,7),false,(31369/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[65, 77, 116, 32, 23, 104],⟨areaIndex (1,7,9),true,(30897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[65, 101, 109, 2, 26, 16, 88],⟨areaIndex (4,7,8),true,(134029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[65, 98, 40, 3, 19, 100, 88],⟨areaIndex (3,7,9),true,(61759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[64, 0, 2, 111, 131, 32, 23],⟨areaIndex (0,7,8),true,(81921/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[4, 14, 107, 110, 108, 3],⟨areaIndex (1,6,9),true,(5031/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[5, 15, 108, 111, 117, 19, 96],⟨areaIndex (2,6,9),true,(25607/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[64, 80, 5, 11, 117, 93, 92],⟨areaIndex (3,4,7),true,(51091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,6, false⟩,[18, 91, 48, 106, 132, 42, 126],⟨areaIndex (0,6,8),true,(13717/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,6, false⟩,[63, 6, 100, 104, 133, 56, 0],⟨areaIndex (0,6,7),true,(2329/20000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(2329/20000)⟩, ⟨areaIndex (0,6,8),true,(13717/125000)⟩, ⟨areaIndex (3,4,7),true,(51091/500000)⟩,
   ⟨areaIndex (2,6,9),true,(25607/200000)⟩, ⟨areaIndex (1,6,9),true,(5031/40000)⟩, ⟨areaIndex (0,7,8),true,(81921/500000)⟩,
   ⟨areaIndex (3,7,9),true,(61759/500000)⟩, ⟨areaIndex (4,7,8),true,(134029/1000000)⟩, ⟨areaIndex (1,7,9),true,(30897/200000)⟩,
   ⟨areaIndex (1,5,7),false,(31369/50000)⟩, ⟨areaIndex (1,2,7),true,(161189/1000000)⟩, ⟨areaIndex (0,1,7),false,(439877/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[64, 7, 101, 105, 106, 50],⟨areaIndex (2,5,7),true,(14391/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[65, 8, 102, 106, 21, 99, 62],⟨areaIndex (3,5,7),false,(611893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[66, 9, 103, 107, 67, 62],⟨areaIndex (4,5,7),false,(611471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,6, false⟩,[65, 86, 103, 104, 38, 21, 20],⟨areaIndex (5,6,7),true,(200959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[2, 91, 17, 97, 48, 132, 4],⟨areaIndex (0,6,8),true,(28831/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[2, 92, 12, 95, 111, 4],⟨areaIndex (2,5,8),true,(127439/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[118, 22],⟨areaIndex (1,5,9),true,(352137/500000)⟩⟩, .regular ⟨.polynomial 40,[146, 7, 119],⟨areaIndex (0,1,7),true,(6049/20000)⟩⟩,
   .regular ⟨.polynomial 41,[147, 51, 12],⟨areaIndex (0,1,9),true,(14199/40000)⟩⟩, .regular ⟨.polynomial 42,[14, 134, 92],⟨areaIndex (0,8,9),true,(174921/500000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 127, 119],⟨areaIndex (1,2,3),true,(347189/1000000)⟩⟩, .regular ⟨.polynomial 44,[126, 123, 7],⟨areaIndex (1,5,7),true,(386959/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(386959/1000000)⟩, ⟨areaIndex (1,2,3),true,(347189/1000000)⟩, ⟨areaIndex (0,8,9),true,(174921/500000)⟩,
   ⟨areaIndex (0,1,9),true,(14199/40000)⟩, ⟨areaIndex (0,1,7),true,(6049/20000)⟩, ⟨areaIndex (1,5,9),true,(352137/500000)⟩,
   ⟨areaIndex (2,5,8),true,(127439/1000000)⟩, ⟨areaIndex (0,6,8),true,(28831/250000)⟩, ⟨areaIndex (5,6,7),true,(200959/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(611471/1000000)⟩, ⟨areaIndex (3,5,7),false,(611893/1000000)⟩, ⟨areaIndex (2,5,7),true,(14391/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[117, 113, 19],⟨areaIndex (2,4,8),true,(320029/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 113, 99],⟨areaIndex (2,5,9),true,(32991/100000)⟩⟩,
   .regular ⟨.polynomial 47,[107, 27, 101],⟨areaIndex (3,5,7),true,(327081/1000000)⟩⟩, .regular ⟨.polynomial 48,[108, 27, 100],⟨areaIndex (3,5,9),true,(36611/100000)⟩⟩,
   .regular ⟨.polynomial 49,[159, 128, 155, 26, 27],⟨areaIndex (1,2,6),true,(18613/200000)⟩⟩, .regular ⟨.polynomial 50,[132, 25, 10, 129, 26],⟨areaIndex (1,6,9),true,(63649/500000)⟩⟩,
   .regular ⟨.polynomial 6,[124, 119, 123, 12, 82],⟨areaIndex (2,5,7),true,(18087/125000)⟩⟩, .regular ⟨.polynomial 8,[34, 104, 133, 118, 86],⟨areaIndex (2,5,8),true,(27037/200000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 106, 145, 13, 94],⟨areaIndex (1,7,9),true,(9973/62500)⟩⟩, .regular ⟨.polynomial 14,[10, 149, 131, 160, 140, 155, 92],⟨areaIndex (0,3,6),true,(225119/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 161, 15, 156, 143, 150, 93],⟨areaIndex (0,6,9),true,(28717/200000)⟩⟩, .regular ⟨.polynomial 51,[38, 148, 122, 15, 144, 28, 90],⟨areaIndex (0,2,7),true,(178293/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(178293/1000000)⟩, ⟨areaIndex (0,6,9),true,(28717/200000)⟩, ⟨areaIndex (0,3,6),true,(225119/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(9973/62500)⟩, ⟨areaIndex (2,5,8),true,(27037/200000)⟩, ⟨areaIndex (2,5,7),true,(18087/125000)⟩,
   ⟨areaIndex (1,6,9),true,(63649/500000)⟩, ⟨areaIndex (1,2,6),true,(18613/200000)⟩, ⟨areaIndex (3,5,9),true,(36611/100000)⟩,
   ⟨areaIndex (3,5,7),true,(327081/1000000)⟩, ⟨areaIndex (2,5,9),true,(32991/100000)⟩, ⟨areaIndex (2,4,8),true,(320029/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[110, 166, 149, 143, 54, 141, 94],⟨areaIndex (0,5,7),true,(5389/25000)⟩⟩, .regular ⟨.polynomial 52,[136, 13, 123, 35, 131, 142, 45],⟨areaIndex (1,4,7),true,(138579/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[166, 29, 19, 160, 56, 9, 105],⟨areaIndex (2,5,6),true,(98509/500000)⟩⟩, .regular ⟨.polynomial 53,[169, 113, 144, 57, 19, 11, 95],⟨areaIndex (0,3,7),true,(40513/200000)⟩⟩,
   .regular ⟨.polynomial 54,[167, 162, 11],⟨areaIndex (0,1,2),true,(55813/200000)⟩⟩, .regular ⟨.polynomial 26,[168, 6, 11],⟨areaIndex (0,1,9),true,(363883/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 155, 36],⟨areaIndex (0,3,9),true,(419083/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 156, 117],⟨areaIndex (0,5,9),true,(10039/25000)⟩⟩,
   .regular ⟨.polynomial 30,[42, 6, 137],⟨areaIndex (1,2,4),true,(6137/15625)⟩⟩, .regular ⟨.polynomial 31,[16, 148, 6],⟨areaIndex (1,2,5),true,(383083/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[151, 13, 40],⟨areaIndex (1,3,9),true,(188043/500000)⟩⟩, .regular ⟨.polynomial 35,[16, 135, 121],⟨areaIndex (2,5,9),true,(41337/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(41337/125000)⟩, ⟨areaIndex (1,3,9),true,(188043/500000)⟩, ⟨areaIndex (1,2,5),true,(383083/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(6137/15625)⟩, ⟨areaIndex (0,5,9),true,(10039/25000)⟩, ⟨areaIndex (0,3,9),true,(419083/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(363883/1000000)⟩, ⟨areaIndex (0,1,2),true,(55813/200000)⟩, ⟨areaIndex (0,3,7),true,(40513/200000)⟩,
   ⟨areaIndex (2,5,6),true,(98509/500000)⟩, ⟨areaIndex (1,4,7),true,(138579/1000000)⟩, ⟨areaIndex (0,5,7),true,(5389/25000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[118, 19, 170, 175, 11, 24, 17],⟨areaIndex (5,6,7),true,(211477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[119, 20, 171, 176, 162, 16, 137],⟨areaIndex (6,7,9),true,(53597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[49, 150, 38, 177, 9, 48],⟨areaIndex (1,2,6),true,(93079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[117, 148, 11, 15, 169, 26, 135],⟨areaIndex (4,7,8),true,(29171/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[115, 130, 166, 170, 11, 7, 6],⟨areaIndex (1,2,8),true,(63261/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[116, 131, 167, 171, 13, 43, 26],⟨areaIndex (3,7,8),true,(7891/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[117, 132, 168, 172, 11, 137, 26],⟨areaIndex (3,8,9),true,(195489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[117, 129, 168, 18, 14, 9, 164],⟨areaIndex (1,2,7),true,(20591/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[118, 130, 169, 19, 14, 37],⟨areaIndex (1,7,9),true,(16091/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[117, 150, 19, 1, 10, 152, 140],⟨areaIndex (3,7,9),true,(6453/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[116, 0, 1, 163, 183, 84, 36],⟨areaIndex (0,7,8),true,(33649/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[56, 10, 159, 162, 40, 2],⟨areaIndex (1,6,9),true,(513/4000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(513/4000)⟩, ⟨areaIndex (0,7,8),true,(33649/200000)⟩, ⟨areaIndex (3,7,9),true,(6453/50000)⟩,
   ⟨areaIndex (1,7,9),true,(16091/100000)⟩, ⟨areaIndex (1,2,7),true,(20591/125000)⟩, ⟨areaIndex (3,8,9),true,(195489/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(7891/50000)⟩, ⟨areaIndex (1,2,8),true,(63261/200000)⟩, ⟨areaIndex (4,7,8),true,(29171/200000)⟩,
   ⟨areaIndex (1,2,6),true,(93079/1000000)⟩, ⟨areaIndex (6,7,9),true,(53597/500000)⟩, ⟨areaIndex (5,6,7),true,(211477/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[57, 11, 160, 163, 169, 12, 148],⟨areaIndex (2,6,9),true,(64117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[115, 7, 150, 158, 183, 27, 44],⟨areaIndex (0,6,7),true,(11763/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[114, 10, 151, 155, 156, 30],⟨areaIndex (2,5,7),true,(7303/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[49, 138, 9, 144, 29, 179, 1],⟨areaIndex (0,6,8),true,(116823/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[164, 14],⟨areaIndex (1,5,9),true,(176761/250000)⟩⟩, .regular ⟨.polynomial 55,[192, 187, 14],⟨areaIndex (0,1,2),true,(279079/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[193, 4, 166],⟨areaIndex (0,1,7),true,(30363/100000)⟩⟩, .regular ⟨.polynomial 41,[194, 32, 7],⟨areaIndex (0,1,9),true,(72967/200000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 181, 139],⟨areaIndex (0,8,9),true,(70849/200000)⟩⟩, .regular ⟨.polynomial 43,[13, 174, 166],⟨areaIndex (1,2,3),true,(43841/125000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 173, 31],⟨areaIndex (1,2,5),true,(383097/1000000)⟩⟩, .regular ⟨.polynomial 44,[174, 171, 22],⟨areaIndex (1,5,7),true,(397477/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(397477/1000000)⟩, ⟨areaIndex (1,2,5),true,(383097/1000000)⟩, ⟨areaIndex (1,2,3),true,(43841/125000)⟩,
   ⟨areaIndex (0,8,9),true,(70849/200000)⟩, ⟨areaIndex (0,1,9),true,(72967/200000)⟩, ⟨areaIndex (0,1,7),true,(30363/100000)⟩,
   ⟨areaIndex (0,1,2),true,(279079/1000000)⟩, ⟨areaIndex (1,5,9),true,(176761/250000)⟩, ⟨areaIndex (0,6,8),true,(116823/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7303/50000)⟩, ⟨areaIndex (0,6,7),true,(11763/100000)⟩, ⟨areaIndex (2,6,9),true,(64117/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[165, 161, 20],⟨areaIndex (2,4,8),true,(66371/200000)⟩⟩, .regular ⟨.polynomial 46,[10, 161, 147],⟨areaIndex (2,5,9),true,(16603/50000)⟩⟩,
   .regular ⟨.polynomial 47,[155, 20, 149],⟨areaIndex (3,5,7),true,(17191/50000)⟩⟩, .regular ⟨.polynomial 48,[156, 20, 148],⟨areaIndex (3,5,9),true,(381489/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 176, 203, 20, 75],⟨areaIndex (1,2,6),true,(9383/100000)⟩⟩, .regular ⟨.polynomial 50,[180, 20, 12, 177, 74],⟨areaIndex (1,6,9),true,(128661/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[177, 15, 176, 171, 131],⟨areaIndex (2,3,7),true,(46533/500000)⟩⟩, .regular ⟨.polynomial 8,[26, 152, 181, 166, 134],⟨areaIndex (2,5,8),true,(136921/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 154, 193, 15, 142],⟨areaIndex (1,7,9),true,(16147/100000)⟩⟩, .regular ⟨.polynomial 14,[11, 197, 179, 208, 188, 203, 140],⟨areaIndex (0,3,6),true,(22557/100000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 209, 17, 204, 191, 198, 141],⟨areaIndex (0,6,9),true,(36053/250000)⟩⟩, .regular ⟨.polynomial 51,[30, 196, 170, 16, 192, 24, 138],⟨areaIndex (0,2,7),true,(181059/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(181059/1000000)⟩, ⟨areaIndex (0,6,9),true,(36053/250000)⟩, ⟨areaIndex (0,3,6),true,(22557/100000)⟩,
   ⟨areaIndex (1,7,9),true,(16147/100000)⟩, ⟨areaIndex (2,5,8),true,(136921/1000000)⟩, ⟨areaIndex (2,3,7),true,(46533/500000)⟩,
   ⟨areaIndex (1,6,9),true,(128661/1000000)⟩, ⟨areaIndex (1,2,6),true,(9383/100000)⟩, ⟨areaIndex (3,5,9),true,(381489/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(17191/50000)⟩, ⟨areaIndex (2,5,9),true,(16603/50000)⟩, ⟨areaIndex (2,4,8),true,(66371/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[158, 214, 197, 191, 40, 189, 142],⟨areaIndex (0,5,7),true,(43503/200000)⟩⟩, .regular ⟨.polynomial 58,[193, 22, 75, 14, 190, 179, 93],⟨areaIndex (1,4,7),true,(140691/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[214, 25, 21, 208, 42, 9, 153],⟨areaIndex (2,5,6),true,(5007/25000)⟩⟩, .regular ⟨.polynomial 53,[217, 161, 192, 43, 20, 11, 143],⟨areaIndex (0,3,7),true,(52383/250000)⟩⟩,
   .regular ⟨.polynomial 54,[215, 210, 11],⟨areaIndex (0,1,2),true,(27983/100000)⟩⟩, .regular ⟨.polynomial 26,[216, 6, 11],⟨areaIndex (0,1,9),true,(365873/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 203, 164],⟨areaIndex (0,5,9),true,(80703/200000)⟩⟩, .regular ⟨.polynomial 30,[35, 5, 184],⟨areaIndex (1,2,4),true,(398419/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 195, 5],⟨areaIndex (1,2,5),true,(38711/100000)⟩⟩, .regular ⟨.polynomial 32,[198, 12, 35],⟨areaIndex (1,3,9),true,(38353/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[164, 17, 216, 221, 9, 22, 31],⟨areaIndex (5,6,7),true,(53761/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[165, 18, 217, 222, 208, 14, 183],⟨areaIndex (6,7,9),true,(269/2500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(269/2500)⟩, ⟨areaIndex (5,6,7),true,(53761/250000)⟩, ⟨areaIndex (1,3,9),true,(38353/100000)⟩,
   ⟨areaIndex (1,2,5),true,(38711/100000)⟩, ⟨areaIndex (1,2,4),true,(398419/1000000)⟩, ⟨areaIndex (0,5,9),true,(80703/200000)⟩,
   ⟨areaIndex (0,1,9),true,(365873/1000000)⟩, ⟨areaIndex (0,1,2),true,(27983/100000)⟩, ⟨areaIndex (0,3,7),true,(52383/250000)⟩,
   ⟨areaIndex (2,5,6),true,(5007/25000)⟩, ⟨areaIndex (1,4,7),true,(140691/1000000)⟩, ⟨areaIndex (0,5,7),true,(43503/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[95, 196, 34, 223, 7, 40],⟨areaIndex (1,2,6),true,(93989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[163, 18, 9, 13, 215, 24, 181],⟨areaIndex (4,7,8),true,(150521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[161, 176, 212, 216, 9, 6, 5],⟨areaIndex (1,2,8),true,(4976/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[162, 177, 213, 217, 11, 89, 24],⟨areaIndex (3,7,8),true,(259/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[162, 174, 213, 15, 11, 7, 209],⟨areaIndex (1,2,7),true,(3309/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[163, 175, 214, 16, 11, 36],⟨areaIndex (1,7,9),true,(161627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[162, 195, 16, 1, 8, 197, 185],⟨areaIndex (3,7,9),true,(130009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[161, 0, 1, 208, 228, 129, 34],⟨areaIndex (0,7,8),true,(33791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[101, 9, 204, 207, 39, 2],⟨areaIndex (1,6,9),true,(128767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[102, 10, 205, 208, 214, 31, 193],⟨areaIndex (2,6,9),true,(128437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[160, 6, 195, 27, 228, 24, 42],⟨areaIndex (0,6,7),true,(14743/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[160, 185, 27, 34, 202, 190, 31],⟨areaIndex (3,8,9),true,(201703/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(201703/1000000)⟩, ⟨areaIndex (0,6,7),true,(14743/125000)⟩, ⟨areaIndex (2,6,9),true,(128437/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(128767/1000000)⟩, ⟨areaIndex (0,7,8),true,(33791/200000)⟩, ⟨areaIndex (3,7,9),true,(130009/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(161627/1000000)⟩, ⟨areaIndex (1,2,7),true,(3309/20000)⟩, ⟨areaIndex (3,7,8),true,(259/1600)⟩,
   ⟨areaIndex (1,2,8),true,(4976/15625)⟩, ⟨areaIndex (4,7,8),true,(150521/1000000)⟩, ⟨areaIndex (1,2,6),true,(93989/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[160, 10, 197, 201, 202, 28],⟨areaIndex (2,5,7),true,(73183/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[95, 184, 9, 190, 27, 225, 2],⟨areaIndex (0,6,8),true,(5847/50000)⟩⟩,
   .regular ⟨.polynomial 39,[210, 14],⟨areaIndex (1,5,9),true,(14149/20000)⟩⟩, .regular ⟨.polynomial 55,[238, 233, 14],⟨areaIndex (0,1,2),true,(279989/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[239, 5, 212],⟨areaIndex (0,1,7),true,(37993/125000)⟩⟩, .regular ⟨.polynomial 41,[240, 30, 8],⟨areaIndex (0,1,9),true,(365979/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 227, 185],⟨areaIndex (0,8,9),true,(70991/200000)⟩⟩, .regular ⟨.polynomial 43,[14, 220, 36],⟨areaIndex (1,2,3),true,(87879/250000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 219, 29],⟨areaIndex (1,2,5),true,(387269/1000000)⟩⟩, .regular ⟨.polynomial 44,[220, 217, 22],⟨areaIndex (1,5,7),true,(100261/250000)⟩⟩,
   .regular ⟨.polynomial 45,[211, 207, 20],⟨areaIndex (2,4,8),true,(336521/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 207, 193],⟨areaIndex (2,5,9),true,(166183/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(166183/500000)⟩, ⟨areaIndex (2,4,8),true,(336521/1000000)⟩, ⟨areaIndex (1,5,7),true,(100261/250000)⟩,
   ⟨areaIndex (1,2,5),true,(387269/1000000)⟩, ⟨areaIndex (1,2,3),true,(87879/250000)⟩, ⟨areaIndex (0,8,9),true,(70991/200000)⟩,
   ⟨areaIndex (0,1,9),true,(365979/1000000)⟩, ⟨areaIndex (0,1,7),true,(37993/125000)⟩, ⟨areaIndex (0,1,2),true,(279989/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(14149/20000)⟩, ⟨areaIndex (0,6,8),true,(5847/50000)⟩, ⟨areaIndex (2,5,7),true,(73183/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[201, 20, 195],⟨areaIndex (3,5,7),true,(2783/8000)⟩⟩, .regular ⟨.polynomial 48,[202, 13, 194],⟨areaIndex (3,5,9),true,(387703/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 222, 249, 21, 121],⟨areaIndex (1,2,6),true,(3767/40000)⟩⟩, .regular ⟨.polynomial 50,[226, 21, 12, 223, 120],⟨areaIndex (1,6,9),true,(32207/250000)⟩⟩,
   .regular ⟨.polynomial 57,[223, 15, 222, 217, 177],⟨areaIndex (2,3,7),true,(93107/1000000)⟩⟩, .regular ⟨.polynomial 8,[26, 198, 227, 212, 180],⟨areaIndex (2,5,8),true,(137201/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 200, 239, 15, 188],⟨areaIndex (1,7,9),true,(20213/125000)⟩⟩, .regular ⟨.polynomial 14,[11, 243, 225, 254, 234, 249, 186],⟨areaIndex (0,3,6),true,(22567/100000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 255, 17, 250, 237, 244, 187],⟨areaIndex (0,6,9),true,(144303/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 242, 216, 16, 238, 25, 184],⟨areaIndex (0,2,7),true,(90777/500000)⟩⟩,
   .regular ⟨.polynomial 17,[204, 260, 243, 237, 39, 235, 188],⟨areaIndex (0,5,7),true,(217789/1000000)⟩⟩, .regular ⟨.polynomial 58,[239, 22, 121, 14, 236, 225, 139],⟨areaIndex (1,4,7),true,(141217/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(141217/1000000)⟩, ⟨areaIndex (0,5,7),true,(217789/1000000)⟩, ⟨areaIndex (0,2,7),true,(90777/500000)⟩,
   ⟨areaIndex (0,6,9),true,(144303/1000000)⟩, ⟨areaIndex (0,3,6),true,(22567/100000)⟩, ⟨areaIndex (1,7,9),true,(20213/125000)⟩,
   ⟨areaIndex (2,5,8),true,(137201/1000000)⟩, ⟨areaIndex (2,3,7),true,(93107/1000000)⟩, ⟨areaIndex (1,6,9),true,(32207/250000)⟩,
   ⟨areaIndex (1,2,6),true,(3767/40000)⟩, ⟨areaIndex (3,5,9),true,(387703/1000000)⟩, ⟨areaIndex (3,5,7),true,(2783/8000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[260, 26, 21, 254, 41, 9, 199],⟨areaIndex (2,5,6),true,(100469/500000)⟩⟩, .regular ⟨.polynomial 53,[263, 207, 238, 42, 20, 11, 189],⟨areaIndex (0,3,7),true,(105959/500000)⟩⟩,
   .regular ⟨.polynomial 54,[261, 256, 11],⟨areaIndex (0,1,2),true,(11207/40000)⟩⟩, .regular ⟨.polynomial 26,[262, 6, 11],⟨areaIndex (0,1,9),true,(366131/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 249, 210],⟨areaIndex (0,5,9),true,(403789/1000000)⟩⟩, .regular ⟨.polynomial 30,[36, 5, 230],⟨areaIndex (1,2,4),true,(399667/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 241, 5],⟨areaIndex (1,2,5),true,(388113/1000000)⟩⟩, .regular ⟨.polynomial 32,[244, 12, 36],⟨areaIndex (1,3,9),true,(384713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[210, 17, 262, 267, 9, 22, 31],⟨areaIndex (5,6,7),true,(43219/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[211, 18, 263, 268, 254, 14, 229],⟨areaIndex (6,7,9),true,(2153/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[141, 242, 35, 269, 7, 41],⟨areaIndex (1,2,6),true,(18843/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[209, 18, 9, 13, 261, 24, 227],⟨areaIndex (4,7,8),true,(152313/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(152313/1000000)⟩, ⟨areaIndex (1,2,6),true,(18843/200000)⟩, ⟨areaIndex (6,7,9),true,(2153/20000)⟩,
   ⟨areaIndex (5,6,7),true,(43219/200000)⟩, ⟨areaIndex (1,3,9),true,(384713/1000000)⟩, ⟨areaIndex (1,2,5),true,(388113/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(399667/1000000)⟩, ⟨areaIndex (0,5,9),true,(403789/1000000)⟩, ⟨areaIndex (0,1,9),true,(366131/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(11207/40000)⟩, ⟨areaIndex (0,3,7),true,(105959/500000)⟩, ⟨areaIndex (2,5,6),true,(100469/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[207, 222, 258, 262, 9, 6, 5],⟨areaIndex (1,2,8),true,(79769/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[208, 223, 259, 263, 11, 135, 24],⟨areaIndex (3,7,8),true,(5093/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[208, 220, 259, 15, 11, 7, 255],⟨areaIndex (1,2,7),true,(165653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[209, 221, 260, 16, 11, 36],⟨areaIndex (1,7,9),true,(161727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[208, 241, 16, 1, 8, 243, 231],⟨areaIndex (3,7,9),true,(130159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[207, 0, 1, 254, 274, 175, 34],⟨areaIndex (0,7,8),true,(16907/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[147, 9, 250, 253, 39, 2],⟨areaIndex (1,6,9),true,(64421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[148, 10, 251, 254, 260, 31, 239],⟨areaIndex (2,6,9),true,(64241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[206, 6, 241, 27, 274, 24, 42],⟨areaIndex (0,6,7),true,(5899/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[206, 231, 27, 34, 248, 236, 31],⟨areaIndex (3,8,9),true,(102803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[206, 10, 243, 247, 248, 28],⟨areaIndex (2,5,7),true,(9151/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[141, 230, 9, 236, 27, 271, 2],⟨areaIndex (0,6,8),true,(731/6250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(731/6250)⟩, ⟨areaIndex (2,5,7),true,(9151/62500)⟩, ⟨areaIndex (3,8,9),true,(102803/500000)⟩,
   ⟨areaIndex (0,6,7),true,(5899/50000)⟩, ⟨areaIndex (2,6,9),true,(64241/500000)⟩, ⟨areaIndex (1,6,9),true,(64421/500000)⟩,
   ⟨areaIndex (0,7,8),true,(16907/100000)⟩, ⟨areaIndex (3,7,9),true,(130159/1000000)⟩, ⟨areaIndex (1,7,9),true,(161727/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(165653/1000000)⟩, ⟨areaIndex (3,7,8),true,(5093/31250)⟩, ⟨areaIndex (1,2,8),true,(79769/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[256, 14],⟨areaIndex (1,5,9),true,(283/400)⟩⟩, .regular ⟨.polynomial 55,[284, 279, 14],⟨areaIndex (0,1,2),true,(56043/200000)⟩⟩,
   .regular ⟨.polynomial 40,[285, 5, 258],⟨areaIndex (0,1,7),true,(15199/50000)⟩⟩, .regular ⟨.polynomial 41,[286, 30, 8],⟨areaIndex (0,1,9),true,(73229/200000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 273, 231],⟨areaIndex (0,8,9),true,(35507/100000)⟩⟩, .regular ⟨.polynomial 43,[14, 266, 36],⟨areaIndex (1,2,3),true,(4397/12500)⟩⟩,
   .regular ⟨.polynomial 56,[19, 265, 29],⟨areaIndex (1,2,5),true,(388153/1000000)⟩⟩, .regular ⟨.polynomial 44,[266, 263, 22],⟨areaIndex (1,5,7),true,(80419/200000)⟩⟩,
   .regular ⟨.polynomial 45,[257, 253, 20],⟨areaIndex (2,4,8),true,(338313/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 253, 239],⟨areaIndex (2,5,9),true,(5194/15625)⟩⟩,
   .regular ⟨.polynomial 47,[247, 20, 241],⟨areaIndex (3,5,7),true,(21811/62500)⟩⟩, .regular ⟨.polynomial 48,[248, 13, 240],⟨areaIndex (3,5,9),true,(195803/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(195803/500000)⟩, ⟨areaIndex (3,5,7),true,(21811/62500)⟩, ⟨areaIndex (2,5,9),true,(5194/15625)⟩,
   ⟨areaIndex (2,4,8),true,(338313/1000000)⟩, ⟨areaIndex (1,5,7),true,(80419/200000)⟩, ⟨areaIndex (1,2,5),true,(388153/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4397/12500)⟩, ⟨areaIndex (0,8,9),true,(35507/100000)⟩, ⟨areaIndex (0,1,9),true,(73229/200000)⟩,
   ⟨areaIndex (0,1,7),true,(15199/50000)⟩, ⟨areaIndex (0,1,2),true,(56043/200000)⟩, ⟨areaIndex (1,5,9),true,(283/400)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 49,[10, 268, 295, 21, 167],⟨areaIndex (1,2,6),true,(47133/500000)⟩⟩, .regular ⟨.polynomial 50,[272, 21, 12, 269, 166],⟨areaIndex (1,6,9),true,(2577/20000)⟩⟩,
   .regular ⟨.polynomial 57,[269, 15, 268, 263, 223],⟨areaIndex (2,3,7),true,(46557/500000)⟩⟩, .regular ⟨.polynomial 8,[26, 244, 273, 258, 226],⟨areaIndex (2,5,8),true,(429/3125)⟩⟩,
   .regular ⟨.polynomial 9,[12, 246, 285, 15, 234],⟨areaIndex (1,7,9),true,(20217/125000)⟩⟩, .regular ⟨.polynomial 14,[11, 289, 271, 300, 280, 295, 232],⟨areaIndex (0,3,6),true,(225701/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 301, 17, 296, 283, 290, 233],⟨areaIndex (0,6,9),true,(36079/250000)⟩⟩, .regular ⟨.polynomial 51,[30, 288, 262, 16, 284, 25, 230],⟨areaIndex (0,2,7),true,(90831/500000)⟩⟩,
   .regular ⟨.polynomial 17,[250, 306, 289, 283, 39, 281, 234],⟨areaIndex (0,5,7),true,(54457/250000)⟩⟩, .regular ⟨.polynomial 58,[285, 22, 167, 14, 282, 271, 185],⟨areaIndex (1,4,7),true,(5653/40000)⟩⟩,
   .regular ⟨.polynomial 23,[306, 26, 21, 300, 41, 9, 245],⟨areaIndex (2,5,6),true,(100531/500000)⟩⟩, .regular ⟨.polynomial 53,[309, 253, 284, 42, 20, 11, 235],⟨areaIndex (0,3,7),true,(106627/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(106627/500000)⟩, ⟨areaIndex (2,5,6),true,(100531/500000)⟩, ⟨areaIndex (1,4,7),true,(5653/40000)⟩,
   ⟨areaIndex (0,5,7),true,(54457/250000)⟩, ⟨areaIndex (0,2,7),true,(90831/500000)⟩, ⟨areaIndex (0,6,9),true,(36079/250000)⟩,
   ⟨areaIndex (0,3,6),true,(225701/1000000)⟩, ⟨areaIndex (1,7,9),true,(20217/125000)⟩, ⟨areaIndex (2,5,8),true,(429/3125)⟩,
   ⟨areaIndex (2,3,7),true,(46557/500000)⟩, ⟨areaIndex (1,6,9),true,(2577/20000)⟩, ⟨areaIndex (1,2,6),true,(47133/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 54,[307, 302, 11],⟨areaIndex (0,1,2),true,(140133/500000)⟩⟩, .regular ⟨.polynomial 26,[308, 6, 11],⟨areaIndex (0,1,9),true,(183083/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 295, 256],⟨areaIndex (0,5,9),true,(100957/250000)⟩⟩, .regular ⟨.polynomial 30,[36, 5, 276],⟨areaIndex (1,2,4),true,(199989/500000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 287, 5],⟨areaIndex (1,2,5),true,(48541/125000)⟩⟩, .regular ⟨.polynomial 32,[290, 12, 36],⟨areaIndex (1,3,9),true,(76979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[256, 17, 308, 313, 9, 22, 31],⟨areaIndex (5,6,7),true,(216371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[257, 18, 309, 314, 300, 14, 275],⟨areaIndex (6,7,9),true,(107657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[187, 288, 35, 315, 7, 41],⟨areaIndex (1,2,6),true,(94277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[255, 18, 9, 13, 307, 24, 273],⟨areaIndex (4,7,8),true,(76563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[253, 268, 304, 308, 9, 6, 5],⟨areaIndex (1,2,8),true,(12769/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[254, 269, 305, 309, 11, 181, 24],⟨areaIndex (3,7,8),true,(163393/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(163393/1000000)⟩, ⟨areaIndex (1,2,8),true,(12769/40000)⟩, ⟨areaIndex (4,7,8),true,(76563/500000)⟩,
   ⟨areaIndex (1,2,6),true,(94277/1000000)⟩, ⟨areaIndex (6,7,9),true,(107657/1000000)⟩, ⟨areaIndex (5,6,7),true,(216371/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(76979/200000)⟩, ⟨areaIndex (1,2,5),true,(48541/125000)⟩, ⟨areaIndex (1,2,4),true,(199989/500000)⟩,
   ⟨areaIndex (0,5,9),true,(100957/250000)⟩, ⟨areaIndex (0,1,9),true,(183083/500000)⟩, ⟨areaIndex (0,1,2),true,(140133/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[254, 266, 305, 15, 11, 7, 301],⟨areaIndex (1,2,7),true,(165699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[255, 267, 306, 16, 11, 36],⟨areaIndex (1,7,9),true,(161739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[254, 287, 16, 1, 8, 289, 277],⟨areaIndex (3,7,9),true,(65091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[253, 0, 1, 300, 320, 221, 34],⟨areaIndex (0,7,8),true,(2642/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[193, 9, 296, 299, 39, 2],⟨areaIndex (1,6,9),true,(32213/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[194, 10, 297, 300, 306, 31, 285],⟨areaIndex (2,6,9),true,(128489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[252, 6, 287, 27, 320, 24, 42],⟨areaIndex (0,6,7),true,(117989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[252, 277, 27, 34, 294, 282, 31],⟨areaIndex (3,8,9),true,(25963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[252, 10, 289, 293, 294, 28],⟨areaIndex (2,5,7),true,(14643/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[187, 276, 9, 282, 27, 317, 2],⟨areaIndex (0,6,8),true,(58483/500000)⟩⟩,
   .regular ⟨.polynomial 39,[302, 14],⟨areaIndex (1,5,9),true,(707507/1000000)⟩⟩, .regular ⟨.polynomial 55,[330, 325, 14],⟨areaIndex (0,1,2),true,(280277/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(280277/1000000)⟩, ⟨areaIndex (1,5,9),true,(707507/1000000)⟩, ⟨areaIndex (0,6,8),true,(58483/500000)⟩,
   ⟨areaIndex (2,5,7),true,(14643/100000)⟩, ⟨areaIndex (3,8,9),true,(25963/125000)⟩, ⟨areaIndex (0,6,7),true,(117989/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(128489/1000000)⟩, ⟨areaIndex (1,6,9),true,(32213/250000)⟩, ⟨areaIndex (0,7,8),true,(2642/15625)⟩,
   ⟨areaIndex (3,7,9),true,(65091/500000)⟩, ⟨areaIndex (1,7,9),true,(161739/1000000)⟩, ⟨areaIndex (1,2,7),true,(165699/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 40,[331, 5, 304],⟨areaIndex (0,1,7),true,(303989/1000000)⟩⟩, .regular ⟨.polynomial 41,[332, 30, 8],⟨areaIndex (0,1,9),true,(45771/125000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 319, 277],⟨areaIndex (0,8,9),true,(22193/62500)⟩⟩, .regular ⟨.polynomial 43,[14, 312, 36],⟨areaIndex (1,2,3),true,(351813/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 311, 29],⟨areaIndex (1,2,5),true,(388339/1000000)⟩⟩, .regular ⟨.polynomial 44,[312, 309, 22],⟨areaIndex (1,5,7),true,(402371/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[303, 299, 20],⟨areaIndex (2,4,8),true,(169563/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 299, 285],⟨areaIndex (2,5,9),true,(33243/100000)⟩⟩,
   .regular ⟨.polynomial 47,[293, 20, 287],⟨areaIndex (3,5,7),true,(349393/1000000)⟩⟩, .regular ⟨.polynomial 48,[294, 13, 286],⟨areaIndex (3,5,9),true,(49213/125000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 314, 341, 21, 213],⟨areaIndex (1,2,6),true,(94289/1000000)⟩⟩, .regular ⟨.polynomial 50,[318, 21, 12, 315, 212],⟨areaIndex (1,6,9),true,(128853/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(128853/1000000)⟩, ⟨areaIndex (1,2,6),true,(94289/1000000)⟩, ⟨areaIndex (3,5,9),true,(49213/125000)⟩,
   ⟨areaIndex (3,5,7),true,(349393/1000000)⟩, ⟨areaIndex (2,5,9),true,(33243/100000)⟩, ⟨areaIndex (2,4,8),true,(169563/500000)⟩,
   ⟨areaIndex (1,5,7),true,(402371/1000000)⟩, ⟨areaIndex (1,2,5),true,(388339/1000000)⟩, ⟨areaIndex (1,2,3),true,(351813/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(22193/62500)⟩, ⟨areaIndex (0,1,9),true,(45771/125000)⟩, ⟨areaIndex (0,1,7),true,(303989/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 57,[315, 15, 314, 309, 269],⟨areaIndex (2,3,7),true,(23279/250000)⟩⟩, .regular ⟨.polynomial 8,[26, 290, 319, 304, 272],⟨areaIndex (2,5,8),true,(1373/10000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 292, 331, 15, 280],⟨areaIndex (1,7,9),true,(161741/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 335, 317, 346, 326, 341, 278],⟨areaIndex (0,3,6),true,(56427/250000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 333, 307, 15, 329, 24, 275],⟨areaIndex (0,2,7),true,(181687/1000000)⟩⟩, .regular ⟨.polynomial 17,[295, 351, 334, 328, 38, 326, 279],⟨areaIndex (0,5,7),true,(217833/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[330, 21, 212, 13, 327, 316, 230],⟨areaIndex (1,4,7),true,(141349/1000000)⟩⟩, .regular ⟨.polynomial 23,[351, 25, 20, 345, 40, 8, 290],⟨areaIndex (2,5,6),true,(201087/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[354, 298, 329, 41, 19, 10, 280],⟨areaIndex (0,3,7),true,(53489/250000)⟩⟩, .regular ⟨.polynomial 54,[352, 347, 10],⟨areaIndex (0,1,2),true,(280289/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 339, 300],⟨areaIndex (0,5,9),true,(403833/1000000)⟩⟩, .regular ⟨.polynomial 30,[34, 4, 320],⟨areaIndex (1,2,4),true,(25003/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(25003/62500)⟩, ⟨areaIndex (0,5,9),true,(403833/1000000)⟩, ⟨areaIndex (0,1,2),true,(280289/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(53489/250000)⟩, ⟨areaIndex (2,5,6),true,(201087/1000000)⟩, ⟨areaIndex (1,4,7),true,(141349/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(217833/1000000)⟩, ⟨areaIndex (0,2,7),true,(181687/1000000)⟩, ⟨areaIndex (0,3,6),true,(56427/250000)⟩,
   ⟨areaIndex (1,7,9),true,(161741/1000000)⟩, ⟨areaIndex (2,5,8),true,(1373/10000)⟩, ⟨areaIndex (2,3,7),true,(23279/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[13, 331, 4],⟨areaIndex (1,2,5),true,(48547/125000)⟩⟩, .regular ⟨.polynomial 32,[334, 10, 34],⟨areaIndex (1,3,9),true,(384923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[300, 15, 352, 357, 8, 20, 29],⟨areaIndex (5,6,7),true,(216443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[301, 16, 353, 358, 344, 12, 319],⟨areaIndex (6,7,9),true,(53829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[231, 332, 33, 359, 6, 39],⟨areaIndex (1,2,6),true,(23573/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[299, 16, 8, 12, 351, 22, 317],⟨areaIndex (4,7,8),true,(38381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[297, 312, 348, 352, 8, 6, 5],⟨areaIndex (1,2,8),true,(319261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[298, 313, 349, 353, 10, 225, 22],⟨areaIndex (3,7,8),true,(2556/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[298, 310, 349, 14, 10, 7, 345],⟨areaIndex (1,2,7),true,(165709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[297, 330, 14, 0, 7, 332, 320],⟨areaIndex (3,7,9),true,(65093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[296, 0, 19, 343, 363, 264, 31],⟨areaIndex (0,7,8),true,(169091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[236, 8, 339, 342, 348, 27, 327],⟨areaIndex (2,6,9),true,(32123/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(32123/250000)⟩, ⟨areaIndex (0,7,8),true,(169091/1000000)⟩, ⟨areaIndex (3,7,9),true,(65093/500000)⟩,
   ⟨areaIndex (1,2,7),true,(165709/1000000)⟩, ⟨areaIndex (3,7,8),true,(2556/15625)⟩, ⟨areaIndex (1,2,8),true,(319261/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(38381/250000)⟩, ⟨areaIndex (1,2,6),true,(23573/250000)⟩, ⟨areaIndex (6,7,9),true,(53829/500000)⟩,
   ⟨areaIndex (5,6,7),true,(216443/1000000)⟩, ⟨areaIndex (1,3,9),true,(384923/1000000)⟩, ⟨areaIndex (1,2,5),true,(48547/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[294, 4, 329, 23, 362, 20, 38],⟨areaIndex (0,6,7),true,(117991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[294, 319, 23, 30, 336, 324, 27],⟨areaIndex (3,8,9),true,(52197/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[294, 8, 331, 335, 336, 24],⟨areaIndex (2,5,7),true,(146433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[229, 318, 7, 324, 23, 359, 2],⟨areaIndex (0,6,8),true,(14621/125000)⟩⟩,
   .regular ⟨.polynomial 39,[344, 12],⟨areaIndex (1,5,9),true,(176877/250000)⟩⟩, .regular ⟨.polynomial 55,[372, 367, 12],⟨areaIndex (0,1,2),true,(70073/250000)⟩⟩,
   .regular ⟨.polynomial 40,[373, 5, 346],⟨areaIndex (0,1,7),true,(303991/1000000)⟩⟩, .regular ⟨.polynomial 56,[14, 350, 23],⟨areaIndex (1,2,5),true,(388379/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[353, 29, 10],⟨areaIndex (1,3,9),true,(384927/1000000)⟩⟩, .regular ⟨.polynomial 45,[342, 338, 15],⟨areaIndex (2,4,8),true,(84881/250000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 338, 324],⟨areaIndex (2,5,9),true,(332433/1000000)⟩⟩, .regular ⟨.polynomial 47,[332, 15, 326],⟨areaIndex (3,5,7),true,(21849/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(21849/62500)⟩, ⟨areaIndex (2,5,9),true,(332433/1000000)⟩, ⟨areaIndex (2,4,8),true,(84881/250000)⟩,
   ⟨areaIndex (1,3,9),true,(384927/1000000)⟩, ⟨areaIndex (1,2,5),true,(388379/1000000)⟩, ⟨areaIndex (0,1,7),true,(303991/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(70073/250000)⟩, ⟨areaIndex (1,5,9),true,(176877/250000)⟩, ⟨areaIndex (0,6,8),true,(14621/125000)⟩,
   ⟨areaIndex (2,5,7),true,(146433/1000000)⟩, ⟨areaIndex (3,8,9),true,(52197/250000)⟩, ⟨areaIndex (0,6,7),true,(117991/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 48,[333, 10, 325],⟨areaIndex (3,5,9),true,(98697/250000)⟩⟩, .regular ⟨.polynomial 49,[7, 353, 380, 16, 252],⟨areaIndex (1,2,6),true,(47147/500000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 327, 356, 341, 309],⟨areaIndex (2,5,8),true,(17163/125000)⟩⟩, .regular ⟨.polynomial 15,[4, 382, 10, 377, 364, 371, 314],⟨areaIndex (0,6,9),true,(144319/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 369, 343, 9, 365, 17, 311],⟨areaIndex (0,2,7),true,(181693/1000000)⟩⟩, .regular ⟨.polynomial 17,[331, 387, 370, 364, 30, 362, 315],⟨areaIndex (0,5,7),true,(108917/500000)⟩⟩,
   .regular ⟨.polynomial 58,[366, 15, 248, 10, 363, 352, 266],⟨areaIndex (1,4,7),true,(70677/500000)⟩⟩, .regular ⟨.polynomial 23,[387, 19, 14, 381, 32, 5, 326],⟨areaIndex (2,5,6),true,(50273/250000)⟩⟩,
   .regular ⟨.polynomial 53,[390, 334, 365, 33, 13, 7, 316],⟨areaIndex (0,3,7),true,(214317/1000000)⟩⟩, .regular ⟨.polynomial 54,[388, 383, 7],⟨areaIndex (0,1,2),true,(140147/500000)⟩⟩,
   .regular ⟨.polynomial 26,[389, 6, 46],⟨areaIndex (0,1,9),true,(91543/250000)⟩⟩, .regular ⟨.polynomial 28,[5, 376, 337],⟨areaIndex (0,5,9),true,(201917/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(201917/500000)⟩, ⟨areaIndex (0,1,9),true,(91543/250000)⟩, ⟨areaIndex (0,1,2),true,(140147/500000)⟩,
   ⟨areaIndex (0,3,7),true,(214317/1000000)⟩, ⟨areaIndex (2,5,6),true,(50273/250000)⟩, ⟨areaIndex (1,4,7),true,(70677/500000)⟩,
   ⟨areaIndex (0,5,7),true,(108917/500000)⟩, ⟨areaIndex (0,2,7),true,(181693/1000000)⟩, ⟨areaIndex (0,6,9),true,(144319/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(17163/125000)⟩, ⟨areaIndex (1,2,6),true,(47147/500000)⟩, ⟨areaIndex (3,5,9),true,(98697/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 30,[27, 5, 357],⟨areaIndex (1,2,4),true,(400063/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 368, 5],⟨areaIndex (1,2,5),true,(194193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[265, 366, 25, 393, 4, 29],⟨areaIndex (1,2,6),true,(18859/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[333, 50, 6, 10, 385, 17, 351],⟨areaIndex (4,7,8),true,(38431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[331, 346, 382, 386, 6, 3, 2],⟨areaIndex (1,2,8),true,(79817/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[332, 347, 383, 387, 8, 259, 17],⟨areaIndex (3,7,8),true,(163679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[332, 344, 383, 12, 8, 4, 379],⟨areaIndex (1,2,7),true,(10357/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[333, 345, 384, 13, 8, 26],⟨areaIndex (1,7,9),true,(80871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[332, 365, 13, 1, 23, 367, 355],⟨areaIndex (3,7,9),true,(130187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[326, 351, 18, 23, 368, 356, 20],⟨areaIndex (3,8,9),true,(104671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[326, 6, 363, 367, 368, 19],⟨areaIndex (2,5,7),true,(73217/500000)⟩⟩, .regular ⟨.polynomial 55,[402, 397, 8],⟨areaIndex (0,1,2),true,(56059/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(56059/200000)⟩, ⟨areaIndex (2,5,7),true,(73217/500000)⟩, ⟨areaIndex (3,8,9),true,(104671/500000)⟩,
   ⟨areaIndex (3,7,9),true,(130187/1000000)⟩, ⟨areaIndex (1,7,9),true,(80871/500000)⟩, ⟨areaIndex (1,2,7),true,(10357/62500)⟩,
   ⟨areaIndex (3,7,8),true,(163679/1000000)⟩, ⟨areaIndex (1,2,8),true,(79817/250000)⟩, ⟨areaIndex (4,7,8),true,(38431/250000)⟩,
   ⟨areaIndex (1,2,6),true,(18859/200000)⟩, ⟨areaIndex (1,2,5),true,(194193/500000)⟩, ⟨areaIndex (1,2,4),true,(400063/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[5, 381, 59],⟨areaIndex (1,2,3),true,(87957/250000)⟩⟩, .regular ⟨.polynomial 56,[10, 380, 17],⟨areaIndex (1,2,5),true,(388387/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[383, 6, 5],⟨areaIndex (1,3,9),true,(384929/1000000)⟩⟩, .regular ⟨.polynomial 45,[372, 368, 11],⟨areaIndex (2,4,8),true,(84931/250000)⟩⟩,
   .regular ⟨.polynomial 47,[361, 10, 355],⟨areaIndex (3,5,7),true,(349679/1000000)⟩⟩, .regular ⟨.polynomial 48,[362, 7, 354],⟨areaIndex (3,5,9),true,(197671/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 382, 409, 11, 281],⟨areaIndex (1,2,6),true,(11787/125000)⟩⟩, .regular ⟨.polynomial 57,[382, 8, 381, 376, 336],⟨areaIndex (2,3,7),true,(93117/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[15, 357, 386, 371, 339],⟨areaIndex (2,5,8),true,(27461/200000)⟩⟩, .regular ⟨.polynomial 14,[8, 401, 383, 412, 392, 407, 344],⟨areaIndex (0,3,6),true,(22571/100000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 399, 373, 39, 395, 47, 341],⟨areaIndex (0,2,7),true,(90847/500000)⟩⟩, .regular ⟨.polynomial 58,[395, 12, 277, 9, 392, 381, 295],⟨areaIndex (1,4,7),true,(28271/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(28271/200000)⟩, ⟨areaIndex (0,2,7),true,(90847/500000)⟩, ⟨areaIndex (0,3,6),true,(22571/100000)⟩,
   ⟨areaIndex (2,5,8),true,(27461/200000)⟩, ⟨areaIndex (2,3,7),true,(93117/1000000)⟩, ⟨areaIndex (1,2,6),true,(11787/125000)⟩,
   ⟨areaIndex (3,5,9),true,(197671/500000)⟩, ⟨areaIndex (3,5,7),true,(349679/1000000)⟩, ⟨areaIndex (2,4,8),true,(84931/250000)⟩,
   ⟨areaIndex (1,3,9),true,(384929/1000000)⟩, ⟨areaIndex (1,2,5),true,(388387/1000000)⟩, ⟨areaIndex (1,2,3),true,(87957/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 23,[416, 48, 43, 410, 24, 5, 355],⟨areaIndex (2,5,6),true,(100547/500000)⟩⟩, .regular ⟨.polynomial 53,[419, 363, 394, 25, 42, 7, 345],⟨areaIndex (0,3,7),true,(429/2000)⟩⟩,
   .regular ⟨.polynomial 54,[417, 412, 7],⟨areaIndex (0,1,2),true,(35037/125000)⟩⟩, .regular ⟨.polynomial 30,[20, 3, 384],⟨areaIndex (1,2,4),true,(400067/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 395, 3],⟨areaIndex (1,2,5),true,(38839/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[359, 9, 3, 6, 411, 13, 377],⟨areaIndex (4,7,8),true,(6153/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[357, 372, 408, 412, 3, 2, 1],⟨areaIndex (1,2,8),true,(319271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[358, 373, 409, 413, 5, 285, 14],⟨areaIndex (3,7,8),true,(81863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[350, 0, 385, 12, 418, 10, 52],⟨areaIndex (0,6,7),true,(14749/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[350, 375, 12, 17, 392, 380, 15],⟨areaIndex (3,8,9),true,(26203/125000)⟩⟩,
   .regular ⟨.polynomial 40,[425, 1, 398],⟨areaIndex (0,1,7),true,(37999/125000)⟩⟩, .regular ⟨.polynomial 45,[392, 388, 5],⟨areaIndex (2,4,8),true,(13593/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(13593/40000)⟩, ⟨areaIndex (0,1,7),true,(37999/125000)⟩, ⟨areaIndex (3,8,9),true,(26203/125000)⟩,
   ⟨areaIndex (0,6,7),true,(14749/125000)⟩, ⟨areaIndex (3,7,8),true,(81863/500000)⟩, ⟨areaIndex (1,2,8),true,(319271/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6153/40000)⟩, ⟨areaIndex (1,2,5),true,(38839/100000)⟩, ⟨areaIndex (1,2,4),true,(400067/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(35037/125000)⟩, ⟨areaIndex (0,3,7),true,(429/2000)⟩, ⟨areaIndex (2,5,6),true,(100547/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 48,[381, 2, 373],⟨areaIndex (3,5,9),true,(49453/125000)⟩⟩, .regular ⟨.polynomial 51,[6, 414, 388, 2, 410, 62, 356],⟨areaIndex (0,2,7),true,(36339/200000)⟩⟩,
   .regular ⟨.polynomial 53,[432, 376, 407, 38, 3, 1, 358],⟨areaIndex (0,3,7),true,(107297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[369, 19, 0, 1, 421, 3, 387],⟨areaIndex (4,7,8),true,(153877/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[397, 393, 0],⟨areaIndex (2,4,8),true,(339877/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(339877/1000000)⟩, ⟨areaIndex (4,7,8),true,(153877/1000000)⟩, ⟨areaIndex (0,3,7),true,(107297/500000)⟩,
   ⟨areaIndex (0,2,7),true,(36339/200000)⟩, ⟨areaIndex (3,5,9),true,(49453/125000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(35037/125000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(37999/125000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(201917/500000)⟩, ⟨areaIndex (1,2,6),true,(11787/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(384929/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(339877/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,7),false,(611893/1000000)⟩, ⟨areaIndex (6,7,9),true,(53829/500000)⟩]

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
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhhmStage1
