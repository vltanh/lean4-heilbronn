module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhlStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(83101/200000)), ((21139/200000),(201211/500000)), ((281507/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((281507/500000),(361947/500000)), ((352179/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((328007/500000),(855991/1000000)), ((212863/1000000),(117827/200000)), ((750337/2000000),(256287/500000)), ((70447/100000),(87153/100000)), ((106177/125000),(1)), ((119863/1000000),(170023/500000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(157109164661/250000000000)⟩, ⟨areaIndex (2,4,9),false,(218493/500000)⟩, ⟨areaIndex (2,4,5),false,(385255858743/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(473819849/500000000)⟩, ⟨areaIndex (2,3,4),false,(218493/500000)⟩, ⟨areaIndex (1,5,9),false,(93024616197/100000000000)⟩,
   ⟨areaIndex (1,4,5),false,(361947/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(318562946739/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(169759137523/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(92890835339/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(12966262739/100000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(281507/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(12812036317/50000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(332400562333/500000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(216737093461/2000000000000)⟩, ⟨areaIndex (0,5,7),true,(94745805971/500000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(269481939173/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(22870471847/100000000000)⟩,
   ⟨areaIndex (0,2,8),true,(127430291241/400000000000)⟩, ⟨areaIndex (0,2,4),true,(281507/500000)⟩, ⟨areaIndex (0,2,3),true,(98399820193/250000000000)⟩,
   ⟨areaIndex (0,1,8),true,(213517717561/2000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(160510627297/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (157109164661/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (218493/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (385255858743/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (473819849/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (218493/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (93024616197/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (361947/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (318562946739/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (169759137523/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (92890835339/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (12966262739/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (281507/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (12812036317/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (332400562333/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (216737093461/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (94745805971/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (269481939173/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (22870471847/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (127430291241/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (281507/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (98399820193/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (213517717561/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (160510627297/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (3,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 4 3 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 5 0 3 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 3 7 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 5 0 1 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 5 0 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 7 0 1 2 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 8 2 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 2 3 4 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 6 8 2 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,6,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,6,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,5,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,6) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (4,5,6) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,5,7) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,4,6,7,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 8 2 3 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 3 4 5 7 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 4 3 5 8 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 9 0 1 3 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 9 2 3 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (4,5,6,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,5,6) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,5,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,2,4,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,8,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,2,5,6,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[52, 48, 20],⟨areaIndex (0,4,5),true,(9199/31250)⟩⟩, .regular ⟨.polynomial 1,[50, 48, 16],⟨areaIndex (0,5,9),true,(375491/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 39, 36],⟨areaIndex (3,4,7),false,(125493/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 33, 18],⟨areaIndex (2,5,7),false,(442437/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 27, 18],⟨areaIndex (3,5,9),true,(157831/500000)⟩⟩, .regular ⟨.polynomial 5,[66, 45, 60, 51, 17],⟨areaIndex (1,2,4),true,(13477/62500)⟩⟩,
   .regular ⟨.polynomial 6,[62, 40, 61, 43, 10],⟨areaIndex (0,2,7),true,(203587/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 41, 1, 44, 11],⟨areaIndex (1,2,7),true,(26317/250000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 40, 46, 43, 11],⟨areaIndex (2,4,6),true,(9657/50000)⟩⟩, .regular ⟨.polynomial 9,[48, 43, 46, 44, 13],⟨areaIndex (2,5,7),true,(267519/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 44, 47, 1, 14],⟨areaIndex (2,6,7),true,(100481/1000000)⟩⟩, .regular ⟨.polynomial 11,[66, 31, 63, 46, 20],⟨areaIndex (2,4,8),true,(41091/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(41091/250000)⟩, ⟨areaIndex (2,6,7),true,(100481/1000000)⟩, ⟨areaIndex (2,5,7),true,(267519/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(9657/50000)⟩, ⟨areaIndex (1,2,7),true,(26317/250000)⟩, ⟨areaIndex (0,2,7),true,(203587/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(13477/62500)⟩, ⟨areaIndex (3,5,9),true,(157831/500000)⟩, ⟨areaIndex (2,5,7),false,(442437/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(125493/500000)⟩, ⟨areaIndex (0,5,9),true,(375491/1000000)⟩, ⟨areaIndex (0,4,5),true,(9199/31250)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 32, 11, 53, 18],⟨areaIndex (0,5,8),true,(58073/500000)⟩⟩, .regular ⟨.polynomial 13,[50, 34, 47, 40, 9],⟨areaIndex (3,4,7),true,(117291/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 29, 44, 33, 14],⟨areaIndex (4,7,9),true,(48137/500000)⟩⟩, .regular ⟨.polynomial 15,[41, 66, 29, 68, 10, 67, 24],⟨areaIndex (3,8,9),true,(158131/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 57, 44, 74, 68, 59, 22],⟨areaIndex (0,3,8),true,(178311/1000000)⟩⟩, .regular ⟨.polynomial 17,[32, 72, 64, 52, 15, 51, 18],⟨areaIndex (0,5,7),true,(63911/200000)⟩⟩,
   .regular ⟨.polynomial 18,[31, 58, 2, 52, 42, 6, 19],⟨areaIndex (3,7,8),true,(128011/1000000)⟩⟩, .regular ⟨.polynomial 19,[78, 45, 71, 62, 76, 48, 30],⟨areaIndex (1,4,8),true,(98487/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[75, 46, 72, 59, 74, 49, 31],⟨areaIndex (2,4,8),true,(33297/200000)⟩⟩, .regular ⟨.polynomial 21,[82, 7, 76, 63, 80, 58, 28],⟨areaIndex (0,3,7),true,(100783/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[62, 38, 56, 48, 59, 42, 19],⟨areaIndex (2,5,8),true,(1723/10000)⟩⟩, .regular ⟨.polynomial 23,[63, 38, 57, 18, 60, 42, 23],⟨areaIndex (3,4,7),true,(35747/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(35747/250000)⟩, ⟨areaIndex (2,5,8),true,(1723/10000)⟩, ⟨areaIndex (0,3,7),true,(100783/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(33297/200000)⟩, ⟨areaIndex (1,4,8),true,(98487/1000000)⟩, ⟨areaIndex (3,7,8),true,(128011/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(63911/200000)⟩, ⟨areaIndex (0,3,8),true,(178311/1000000)⟩, ⟨areaIndex (3,8,9),true,(158131/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(48137/500000)⟩, ⟨areaIndex (3,4,7),true,(117291/1000000)⟩, ⟨areaIndex (0,5,8),true,(58073/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[64, 41, 53, 55, 63, 42, 26],⟨areaIndex (3,6,8),true,(25733/200000)⟩⟩, .regular ⟨.polynomial 25,[18, 3, 62],⟨areaIndex (0,2,3),true,(39737/100000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 13, 52],⟨areaIndex (0,3,5),true,(387457/1000000)⟩⟩, .regular ⟨.polynomial 27,[79, 14, 47],⟨areaIndex (0,4,5),true,(151073/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 75, 43],⟨areaIndex (0,5,9),true,(101111/200000)⟩⟩, .regular ⟨.polynomial 29,[21, 71, 66],⟨areaIndex (1,2,3),true,(72817/250000)⟩⟩,
   .regular ⟨.polynomial 30,[67, 64, 6],⟨areaIndex (2,3,4),true,(82247/250000)⟩⟩, .regular ⟨.polynomial 31,[68, 20, 56],⟨areaIndex (2,3,6),true,(286481/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[66, 62, 17],⟨areaIndex (2,4,9),true,(141137/500000)⟩⟩, .regular ⟨.polynomial 33,[59, 8, 50],⟨areaIndex (3,5,6),true,(62933/200000)⟩⟩,
   .regular ⟨.polynomial 34,[60, 15, 50],⟨areaIndex (3,5,7),true,(314011/1000000)⟩⟩, .regular ⟨.polynomial 35,[61, 19, 49],⟨areaIndex (3,5,9),true,(344131/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(344131/1000000)⟩, ⟨areaIndex (3,5,7),true,(314011/1000000)⟩, ⟨areaIndex (3,5,6),true,(62933/200000)⟩,
   ⟨areaIndex (2,4,9),true,(141137/500000)⟩, ⟨areaIndex (2,3,6),true,(286481/1000000)⟩, ⟨areaIndex (2,3,4),true,(82247/250000)⟩,
   ⟨areaIndex (1,2,3),true,(72817/250000)⟩, ⟨areaIndex (0,5,9),true,(101111/200000)⟩, ⟨areaIndex (0,4,5),true,(151073/500000)⟩,
   ⟨areaIndex (0,3,5),true,(387457/1000000)⟩, ⟨areaIndex (0,2,3),true,(39737/100000)⟩, ⟨areaIndex (3,6,8),true,(25733/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[6],⟨areaIndex (1,2,5),true,(72817/250000)⟩⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (0,2,5),true,(151073/500000)⟩⟩,
   .regular ⟨.polynomial 38,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 38,[78],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 39,[9],⟨areaIndex (2,4,5),false,(167753/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[51, 65, 88, 19, 102, 11, 85],⟨areaIndex (1,2,7),true,(4657/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[51, 62, 29, 94, 16, 11, 81],⟨areaIndex (2,3,8),true,(392249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[52, 63, 30, 95, 36, 77, 33],⟨areaIndex (2,7,8),true,(16827/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[52, 81, 86, 2, 24, 23, 72],⟨areaIndex (4,7,8),true,(51791/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[51, 65, 86, 25, 87, 21, 10],⟨areaIndex (3,7,8),true,(140763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[50, 22, 80, 83, 107, 106, 105],⟨areaIndex (0,1,7),true,(124021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[51, 23, 81, 84, 21, 102],⟨areaIndex (0,2,7),true,(20439/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(20439/100000)⟩, ⟨areaIndex (0,1,7),true,(124021/1000000)⟩, ⟨areaIndex (3,7,8),true,(140763/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(51791/500000)⟩, ⟨areaIndex (2,7,8),true,(16827/125000)⟩, ⟨areaIndex (2,3,8),true,(392249/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4657/40000)⟩, ⟨areaIndex (2,4,5),false,(167753/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(151073/500000)⟩, ⟨areaIndex (1,2,5),true,(72817/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[52, 24, 82, 85, 16, 39],⟨areaIndex (2,6,7),true,(102073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[53, 25, 83, 86, 10, 78],⟨areaIndex (3,5,7),false,(10023/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[54, 26, 84, 87, 9, 10],⟨areaIndex (4,5,7),false,(112631/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[55, 27, 85, 88, 83, 17, 73],⟨areaIndex (5,6,7),true,(179759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[13, 78, 29, 9, 88, 16],⟨areaIndex (3,8,9),true,(158361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[54, 38, 83, 87, 15, 25, 24],⟨areaIndex (0,5,7),true,(69087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[54, 69, 84, 44, 21, 73],⟨areaIndex (4,7,9),true,(48379/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[5, 71, 9, 81, 28, 1],⟨areaIndex (0,5,8),true,(27201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[6, 72, 10, 82, 24, 88, 7],⟨areaIndex (2,6,8),true,(32647/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 73, 12, 77, 116, 115, 10],⟨areaIndex (0,1,8),true,(113339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,6, false⟩,[7, 74, 13, 78, 80, 6],⟨areaIndex (5,6,8),true,(94699/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 75],⟨areaIndex (2,3,5),true,(367233/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(367233/500000)⟩, ⟨areaIndex (5,6,8),true,(94699/1000000)⟩, ⟨areaIndex (0,1,8),true,(113339/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(32647/250000)⟩, ⟨areaIndex (0,5,8),true,(27201/200000)⟩, ⟨areaIndex (4,7,9),true,(48379/500000)⟩,
   ⟨areaIndex (0,5,7),true,(69087/200000)⟩, ⟨areaIndex (3,8,9),true,(158361/1000000)⟩, ⟨areaIndex (5,6,7),true,(179759/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(112631/250000)⟩, ⟨areaIndex (3,5,7),false,(10023/20000)⟩, ⟨areaIndex (2,6,7),true,(102073/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[12, 38, 97],⟨areaIndex (0,2,3),true,(398173/1000000)⟩⟩, .regular ⟨.polynomial 42,[44, 5, 87],⟨areaIndex (0,3,5),true,(101829/250000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 109, 77],⟨areaIndex (0,5,9),true,(106287/200000)⟩⟩, .regular ⟨.polynomial 43,[21, 105, 100],⟨areaIndex (1,2,3),true,(12097/40000)⟩⟩,
   .regular ⟨.polynomial 44,[101, 15, 89],⟨areaIndex (2,3,6),true,(288073/1000000)⟩⟩, .regular ⟨.polynomial 45,[99, 95, 10],⟨areaIndex (2,4,9),true,(141379/500000)⟩⟩,
   .regular ⟨.polynomial 4,[92, 13, 80],⟨areaIndex (3,5,9),true,(344361/1000000)⟩⟩, .regular ⟨.polynomial 46,[87, 85, 8],⟨areaIndex (4,5,6),true,(280699/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[88, 23, 84],⟨areaIndex (4,5,7),true,(144791/500000)⟩⟩, .regular ⟨.polynomial 6,[8, 103, 124, 106, 73],⟨areaIndex (0,2,7),true,(204561/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 105, 33, 39, 31],⟨areaIndex (1,2,4),true,(293377/1000000)⟩⟩, .regular ⟨.polynomial 7,[7, 105, 0, 108, 75],⟨areaIndex (1,2,7),true,(126799/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(126799/1000000)⟩, ⟨areaIndex (1,2,4),true,(293377/1000000)⟩, ⟨areaIndex (0,2,7),true,(204561/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(144791/500000)⟩, ⟨areaIndex (4,5,6),true,(280699/1000000)⟩, ⟨areaIndex (3,5,9),true,(344361/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(141379/500000)⟩, ⟨areaIndex (2,3,6),true,(288073/1000000)⟩, ⟨areaIndex (1,2,3),true,(12097/40000)⟩,
   ⟨areaIndex (0,5,9),true,(106287/200000)⟩, ⟨areaIndex (0,3,5),true,(101829/250000)⟩, ⟨areaIndex (0,2,3),true,(398173/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[41, 104, 7, 107, 33],⟨areaIndex (2,4,6),true,(26569/125000)⟩⟩, .regular ⟨.polynomial 9,[13, 107, 110, 108, 77],⟨areaIndex (2,5,7),true,(276131/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 108, 111, 1, 78],⟨areaIndex (2,6,7),true,(106543/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 91, 21, 101, 25],⟨areaIndex (0,5,8),true,(13969/100000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 92, 96, 24, 25],⟨areaIndex (5,6,8),true,(1901/20000)⟩⟩, .regular ⟨.polynomial 51,[46, 1, 106, 131, 17, 129, 36],⟨areaIndex (0,3,8),true,(53609/250000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 114, 93, 47, 97, 115, 39],⟨areaIndex (4,7,9),true,(25381/250000)⟩⟩, .regular ⟨.polynomial 17,[94, 134, 126, 114, 16, 113, 80],⟨areaIndex (0,5,7),true,(352743/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[106, 14, 94, 49, 13, 59, 39],⟨areaIndex (3,8,9),true,(6809/40000)⟩⟩, .regular ⟨.polynomial 19,[140, 107, 133, 124, 23, 110, 92],⟨areaIndex (1,4,8),true,(49591/500000)⟩⟩,
   .regular ⟨.polynomial 20,[137, 108, 134, 22, 136, 111, 93],⟨areaIndex (2,4,8),true,(170761/1000000)⟩⟩, .regular ⟨.polynomial 54,[143, 98, 125, 20, 36, 16, 88],⟨areaIndex (0,3,7),true,(363/3125)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(363/3125)⟩, ⟨areaIndex (2,4,8),true,(170761/1000000)⟩, ⟨areaIndex (1,4,8),true,(49591/500000)⟩,
   ⟨areaIndex (3,8,9),true,(6809/40000)⟩, ⟨areaIndex (0,5,7),true,(352743/1000000)⟩, ⟨areaIndex (4,7,9),true,(25381/250000)⟩,
   ⟨areaIndex (0,3,8),true,(53609/250000)⟩, ⟨areaIndex (5,6,8),true,(1901/20000)⟩, ⟨areaIndex (0,5,8),true,(13969/100000)⟩,
   ⟨areaIndex (2,6,7),true,(106543/1000000)⟩, ⟨areaIndex (2,5,7),true,(276131/1000000)⟩, ⟨areaIndex (2,4,6),true,(26569/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[53, 99, 118, 17, 121, 103, 84],⟨areaIndex (3,4,7),true,(19329/125000)⟩⟩, .regular ⟨.polynomial 55,[122, 99, 41, 18, 42, 100, 85],⟨areaIndex (3,7,8),true,(72787/500000)⟩⟩,
   .regular ⟨.polynomial 24,[55, 9, 115, 29, 26, 104, 45],⟨areaIndex (3,6,8),true,(33299/200000)⟩⟩, .regular ⟨.polynomial 25,[17, 3, 124],⟨areaIndex (0,2,3),true,(413721/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 12, 114],⟨areaIndex (0,3,5),true,(223563/500000)⟩⟩, .regular ⟨.polynomial 27,[141, 13, 109],⟨areaIndex (0,4,5),true,(32569/100000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 137, 105],⟨areaIndex (0,5,9),true,(538743/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 133, 128],⟨areaIndex (1,2,3),true,(312799/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[129, 126, 7],⟨areaIndex (2,3,4),true,(42579/125000)⟩⟩, .regular ⟨.polynomial 31,[130, 18, 118],⟨areaIndex (2,3,6),true,(292543/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[128, 124, 15],⟨areaIndex (2,4,9),true,(71881/250000)⟩⟩, .regular ⟨.polynomial 33,[121, 8, 18],⟨areaIndex (3,5,6),true,(70909/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(70909/200000)⟩, ⟨areaIndex (2,4,9),true,(71881/250000)⟩, ⟨areaIndex (2,3,6),true,(292543/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(42579/125000)⟩, ⟨areaIndex (1,2,3),true,(312799/1000000)⟩, ⟨areaIndex (0,5,9),true,(538743/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(32569/100000)⟩, ⟨areaIndex (0,3,5),true,(223563/500000)⟩, ⟨areaIndex (0,2,3),true,(413721/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(33299/200000)⟩, ⟨areaIndex (3,7,8),true,(72787/500000)⟩, ⟨areaIndex (3,4,7),true,(19329/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[122, 10, 112],⟨areaIndex (3,5,7),true,(165787/500000)⟩⟩, .regular ⟨.polynomial 35,[123, 16, 111],⟨areaIndex (3,5,9),true,(14249/40000)⟩⟩,
   .regular ⟨.polynomial 56,[118, 116, 21],⟨areaIndex (4,5,6),true,(5621/20000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (1,2,5),true,(312799/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10],⟨areaIndex (0,2,5),true,(32569/100000)⟩⟩, .regular ⟨.polynomial 38,[41],⟨areaIndex (3,4,5),false,(132767/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9],⟨areaIndex (2,4,5),false,(82421/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[112, 123, 27, 155, 33, 137, 29],⟨areaIndex (2,7,8),true,(27203/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[113, 124, 28, 156, 20, 19, 7],⟨areaIndex (3,7,8),true,(78019/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[113, 142, 147, 33, 23, 22, 133],⟨areaIndex (4,7,8),true,(13031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[110, 21, 140, 143, 18, 161],⟨areaIndex (0,2,7),true,(20787/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[111, 22, 141, 144, 15, 36],⟨areaIndex (1,2,7),true,(129007/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(129007/1000000)⟩, ⟨areaIndex (0,2,7),true,(20787/100000)⟩, ⟨areaIndex (4,7,8),true,(13031/125000)⟩,
   ⟨areaIndex (3,7,8),true,(78019/500000)⟩, ⟨areaIndex (2,7,8),true,(27203/200000)⟩, ⟨areaIndex (2,4,5),false,(82421/125000)⟩,
   ⟨areaIndex (3,4,5),false,(132767/500000)⟩, ⟨areaIndex (0,2,5),true,(32569/100000)⟩, ⟨areaIndex (1,2,5),true,(312799/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(5621/20000)⟩, ⟨areaIndex (3,5,9),true,(14249/40000)⟩, ⟨areaIndex (3,5,7),true,(165787/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[112, 23, 142, 145, 14, 35],⟨areaIndex (2,6,7),true,(21499/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[113, 24, 143, 146, 6, 7],⟨areaIndex (4,5,7),false,(17409/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[114, 25, 144, 147, 142, 14, 11],⟨areaIndex (5,6,7),true,(188683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[112, 32, 141, 145, 10, 21, 20],⟨areaIndex (0,5,7),true,(46379/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[62, 128, 7, 138, 23, 0],⟨areaIndex (0,5,8),true,(37957/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[63, 129, 8, 139, 20, 10, 147],⟨areaIndex (2,4,8),false,(10443/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[64, 130, 9, 140, 20, 146, 5],⟨areaIndex (2,6,8),true,(132719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[65, 131, 10, 141, 19, 4],⟨areaIndex (5,6,8),true,(12601/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 132, 10, 136, 175, 174, 69],⟨areaIndex (0,1,8),true,(57027/500000)⟩⟩, .regular ⟨.polynomial 40,[13, 133],⟨areaIndex (2,3,5),true,(147173/200000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 34, 155],⟨areaIndex (0,2,3),true,(41703/100000)⟩⟩, .regular ⟨.polynomial 42,[41, 6, 145],⟨areaIndex (0,3,5),true,(7176/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(7176/15625)⟩, ⟨areaIndex (0,2,3),true,(41703/100000)⟩, ⟨areaIndex (2,3,5),true,(147173/200000)⟩,
   ⟨areaIndex (0,1,8),true,(57027/500000)⟩, ⟨areaIndex (5,6,8),true,(12601/125000)⟩, ⟨areaIndex (2,6,8),true,(132719/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(10443/31250)⟩, ⟨areaIndex (0,5,8),true,(37957/250000)⟩, ⟨areaIndex (0,5,7),true,(46379/125000)⟩,
   ⟨areaIndex (5,6,7),true,(188683/1000000)⟩, ⟨areaIndex (4,5,7),false,(17409/40000)⟩, ⟨areaIndex (2,6,7),true,(21499/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 1,[8, 167, 135],⟨areaIndex (0,5,9),true,(69629/125000)⟩⟩, .regular ⟨.polynomial 43,[13, 163, 158],⟨areaIndex (1,2,3),true,(315007/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[159, 13, 147],⟨areaIndex (2,3,6),true,(58699/200000)⟩⟩, .regular ⟨.polynomial 57,[149, 36, 7],⟨areaIndex (3,5,6),true,(360303/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[150, 19, 140],⟨areaIndex (3,5,7),true,(171019/500000)⟩⟩, .regular ⟨.polynomial 47,[145, 19, 141],⟨areaIndex (4,5,7),true,(36281/125000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 160, 181, 163, 130],⟨areaIndex (0,2,7),true,(104287/500000)⟩⟩, .regular ⟨.polynomial 48,[5, 162, 27, 34, 88],⟨areaIndex (1,2,4),true,(78253/250000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 162, 0, 165, 132],⟨areaIndex (1,2,7),true,(26731/200000)⟩⟩, .regular ⟨.polynomial 8,[36, 161, 6, 164, 90],⟨areaIndex (2,4,6),true,(217111/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 164, 167, 165, 134],⟨areaIndex (2,5,7),true,(276429/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 165, 168, 1, 135],⟨areaIndex (2,6,7),true,(108667/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(108667/1000000)⟩, ⟨areaIndex (2,5,7),true,(276429/1000000)⟩, ⟨areaIndex (2,4,6),true,(217111/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26731/200000)⟩, ⟨areaIndex (1,2,4),true,(78253/250000)⟩, ⟨areaIndex (0,2,7),true,(104287/500000)⟩,
   ⟨areaIndex (4,5,7),true,(36281/125000)⟩, ⟨areaIndex (3,5,7),true,(171019/500000)⟩, ⟨areaIndex (3,5,6),true,(360303/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(58699/200000)⟩, ⟨areaIndex (1,2,3),true,(315007/1000000)⟩, ⟨areaIndex (0,5,9),true,(69629/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[12, 148, 20, 158, 82],⟨areaIndex (0,5,8),true,(963/6250)⟩⟩, .regular ⟨.polynomial 59,[9, 149, 159, 22, 83],⟨areaIndex (5,6,8),true,(101877/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[41, 1, 163, 188, 16, 186, 31],⟨areaIndex (0,3,8),true,(228321/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 171, 150, 42, 154, 172, 96],⟨areaIndex (4,7,9),true,(51393/500000)⟩⟩,
   .regular ⟨.polynomial 53,[162, 41, 150, 43, 38, 53, 33],⟨areaIndex (3,8,9),true,(180851/1000000)⟩⟩, .regular ⟨.polynomial 19,[196, 163, 189, 180, 20, 166, 148],⟨areaIndex (1,4,8),true,(49629/500000)⟩⟩,
   .regular ⟨.polynomial 20,[193, 164, 190, 20, 192, 167, 149],⟨areaIndex (2,4,8),true,(42727/250000)⟩⟩, .regular ⟨.polynomial 54,[199, 154, 181, 18, 92, 41, 144],⟨areaIndex (0,3,7),true,(120301/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[47, 155, 174, 42, 177, 159, 140],⟨areaIndex (3,4,7),true,(158111/1000000)⟩⟩, .regular ⟨.polynomial 24,[48, 7, 170, 26, 23, 159, 38],⟨areaIndex (3,6,8),true,(87569/500000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 2, 179],⟨areaIndex (0,2,3),true,(27/64)⟩⟩, .regular ⟨.polynomial 60,[198, 195, 29],⟨areaIndex (0,2,8),true,(160919/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(160919/500000)⟩, ⟨areaIndex (0,2,3),true,(27/64)⟩, ⟨areaIndex (3,6,8),true,(87569/500000)⟩,
   ⟨areaIndex (3,4,7),true,(158111/1000000)⟩, ⟨areaIndex (0,3,7),true,(120301/1000000)⟩, ⟨areaIndex (2,4,8),true,(42727/250000)⟩,
   ⟨areaIndex (1,4,8),true,(49629/500000)⟩, ⟨areaIndex (3,8,9),true,(180851/1000000)⟩, ⟨areaIndex (4,7,9),true,(51393/500000)⟩,
   ⟨areaIndex (0,3,8),true,(228321/1000000)⟩, ⟨areaIndex (5,6,8),true,(101877/1000000)⟩, ⟨areaIndex (0,5,8),true,(963/6250)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[9, 11, 170],⟨areaIndex (0,3,5),true,(475401/1000000)⟩⟩, .regular ⟨.polynomial 27,[197, 12, 165],⟨areaIndex (0,4,5),true,(4251/12500)⟩⟩,
   .regular ⟨.polynomial 30,[183, 180, 5],⟨areaIndex (2,3,4),true,(344111/1000000)⟩⟩, .regular ⟨.polynomial 31,[184, 15, 172],⟨areaIndex (2,3,6),true,(294667/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[182, 178, 12],⟨areaIndex (2,4,9),true,(144393/500000)⟩⟩, .regular ⟨.polynomial 33,[175, 7, 15],⟨areaIndex (3,5,6),true,(74003/200000)⟩⟩,
   .regular ⟨.polynomial 35,[176, 13, 164],⟨areaIndex (3,5,9),true,(366851/1000000)⟩⟩, .regular ⟨.polynomial 56,[171, 169, 17],⟨areaIndex (4,5,6),true,(287877/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (0,2,5),true,(4251/12500)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (2,4,5),false,(655889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[163, 174, 21, 206, 27, 188, 23],⟨areaIndex (2,7,8),true,(34161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[164, 175, 22, 207, 15, 14, 30],⟨areaIndex (3,7,8),true,(161811/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(161811/1000000)⟩, ⟨areaIndex (2,7,8),true,(34161/250000)⟩, ⟨areaIndex (2,4,5),false,(655889/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4251/12500)⟩, ⟨areaIndex (4,5,6),true,(287877/1000000)⟩, ⟨areaIndex (3,5,9),true,(366851/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(74003/200000)⟩, ⟨areaIndex (2,4,9),true,(144393/500000)⟩, ⟨areaIndex (2,3,6),true,(294667/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(344111/1000000)⟩, ⟨areaIndex (0,4,5),true,(4251/12500)⟩, ⟨areaIndex (0,3,5),true,(475401/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[164, 193, 198, 27, 18, 17, 184],⟨areaIndex (4,7,8),true,(52139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[161, 16, 191, 194, 14, 212],⟨areaIndex (0,2,7),true,(41921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[162, 17, 192, 195, 10, 28],⟨areaIndex (2,6,7),true,(108917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[163, 18, 193, 196, 191, 9, 7],⟨areaIndex (5,6,7),true,(48357/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[161, 24, 190, 194, 7, 14, 39],⟨areaIndex (0,5,7),true,(96563/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[111, 177, 5, 187, 16, 0],⟨areaIndex (0,5,8),true,(159899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[112, 178, 6, 188, 15, 8, 196],⟨areaIndex (2,4,8),false,(331343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[113, 179, 7, 189, 15, 195, 4],⟨areaIndex (2,6,8),true,(133377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[114, 180, 8, 190, 14, 4],⟨areaIndex (5,6,8),true,(104559/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 181],⟨areaIndex (2,3,5),true,(368247/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 26, 203],⟨areaIndex (0,2,3),true,(211453/500000)⟩⟩, .regular ⟨.polynomial 42,[32, 5, 193],⟨areaIndex (0,3,5),true,(24061/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(24061/50000)⟩, ⟨areaIndex (0,2,3),true,(211453/500000)⟩, ⟨areaIndex (2,3,5),true,(368247/500000)⟩,
   ⟨areaIndex (5,6,8),true,(104559/1000000)⟩, ⟨areaIndex (2,6,8),true,(133377/1000000)⟩, ⟨areaIndex (2,4,8),false,(331343/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(159899/1000000)⟩, ⟨areaIndex (0,5,7),true,(96563/250000)⟩, ⟨areaIndex (5,6,7),true,(48357/250000)⟩,
   ⟨areaIndex (2,6,7),true,(108917/1000000)⟩, ⟨areaIndex (0,2,7),true,(41921/200000)⟩, ⟨areaIndex (4,7,8),true,(52139/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[7, 215, 183],⟨areaIndex (0,5,9),true,(143063/250000)⟩⟩, .regular ⟨.polynomial 44,[206, 10, 194],⟨areaIndex (2,3,6),true,(294917/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[196, 28, 5],⟨areaIndex (3,5,6),true,(372697/1000000)⟩⟩, .regular ⟨.polynomial 58,[197, 15, 187],⟨areaIndex (3,5,7),true,(347811/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[192, 15, 188],⟨areaIndex (4,5,7),true,(145139/500000)⟩⟩, .regular ⟨.polynomial 6,[6, 207, 228, 210, 177],⟨areaIndex (0,2,7),true,(6557/31250)⟩⟩,
   .regular ⟨.polynomial 8,[27, 206, 4, 209, 135],⟨areaIndex (2,4,6),true,(218351/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 209, 212, 210, 179],⟨areaIndex (2,5,7),true,(276563/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 210, 213, 1, 180],⟨areaIndex (2,6,7),true,(54617/500000)⟩⟩, .regular ⟨.polynomial 49,[9, 193, 16, 203, 127],⟨areaIndex (0,5,8),true,(160979/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 194, 204, 18, 128],⟨areaIndex (5,6,8),true,(105057/1000000)⟩⟩, .regular ⟨.polynomial 51,[32, 1, 208, 35, 13, 231, 25],⟨areaIndex (0,3,8),true,(5863/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(5863/25000)⟩, ⟨areaIndex (5,6,8),true,(105057/1000000)⟩, ⟨areaIndex (0,5,8),true,(160979/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(54617/500000)⟩, ⟨areaIndex (2,5,7),true,(276563/1000000)⟩, ⟨areaIndex (2,4,6),true,(218351/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6557/31250)⟩, ⟨areaIndex (4,5,7),true,(145139/500000)⟩, ⟨areaIndex (3,5,7),true,(347811/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(372697/1000000)⟩, ⟨areaIndex (2,3,6),true,(294917/1000000)⟩, ⟨areaIndex (0,5,9),true,(143063/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 52,[7, 216, 195, 33, 199, 217, 141],⟨areaIndex (4,7,9),true,(51573/500000)⟩⟩, .regular ⟨.polynomial 53,[207, 32, 195, 34, 30, 42, 27],⟨areaIndex (3,8,9),true,(185331/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[237, 208, 234, 16, 38, 211, 193],⟨areaIndex (2,4,8),true,(4283/25000)⟩⟩, .regular ⟨.polynomial 54,[243, 198, 225, 14, 136, 32, 188],⟨areaIndex (0,3,7),true,(123239/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[37, 199, 218, 33, 221, 203, 184],⟨areaIndex (3,4,7),true,(80099/500000)⟩⟩, .regular ⟨.polynomial 24,[38, 6, 214, 21, 19, 203, 31],⟨areaIndex (3,6,8),true,(89229/500000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 2, 223],⟨areaIndex (0,2,3),true,(426063/1000000)⟩⟩, .regular ⟨.polynomial 60,[242, 239, 24],⟨areaIndex (0,2,8),true,(324671/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 10, 214],⟨areaIndex (0,3,5),true,(488499/1000000)⟩⟩, .regular ⟨.polynomial 27,[241, 11, 209],⟨areaIndex (0,4,5),true,(346979/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[227, 224, 5],⟨areaIndex (2,3,4),true,(173099/500000)⟩⟩, .regular ⟨.polynomial 31,[228, 14, 216],⟨areaIndex (2,3,6),true,(147617/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(147617/500000)⟩, ⟨areaIndex (2,3,4),true,(173099/500000)⟩, ⟨areaIndex (0,4,5),true,(346979/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(488499/1000000)⟩, ⟨areaIndex (0,2,8),true,(324671/1000000)⟩, ⟨areaIndex (0,2,3),true,(426063/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(89229/500000)⟩, ⟨areaIndex (3,4,7),true,(80099/500000)⟩, ⟨areaIndex (0,3,7),true,(123239/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(4283/25000)⟩, ⟨areaIndex (3,8,9),true,(185331/1000000)⟩, ⟨areaIndex (4,7,9),true,(51573/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[226, 222, 11],⟨areaIndex (2,4,9),true,(144573/500000)⟩⟩, .regular ⟨.polynomial 33,[219, 7, 14],⟨areaIndex (3,5,6),true,(75303/200000)⟩⟩,
   .regular ⟨.polynomial 35,[220, 12, 208],⟨areaIndex (3,5,9),true,(371331/1000000)⟩⟩, .regular ⟨.polynomial 56,[215, 213, 16],⟨areaIndex (4,5,6),true,(291057/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (0,2,5),true,(346979/1000000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (2,4,5),false,(326901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[210, 235, 14, 24, 250, 15, 226],⟨areaIndex (4,7,8),true,(104371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[208, 219, 21, 251, 25, 233, 23],⟨areaIndex (2,7,8),true,(68423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[209, 220, 22, 252, 16, 15, 28],⟨areaIndex (3,7,8),true,(165357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[205, 16, 235, 238, 14, 256],⟨areaIndex (0,2,7),true,(3289/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[206, 17, 236, 239, 10, 27],⟨areaIndex (2,6,7),true,(109301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[207, 18, 237, 240, 235, 9, 7],⟨areaIndex (5,6,7),true,(6109/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(6109/31250)⟩, ⟨areaIndex (2,6,7),true,(109301/1000000)⟩, ⟨areaIndex (0,2,7),true,(3289/15625)⟩,
   ⟨areaIndex (3,7,8),true,(165357/1000000)⟩, ⟨areaIndex (2,7,8),true,(68423/500000)⟩, ⟨areaIndex (4,7,8),true,(104371/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(326901/500000)⟩, ⟨areaIndex (0,2,5),true,(346979/1000000)⟩, ⟨areaIndex (4,5,6),true,(291057/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(371331/1000000)⟩, ⟨areaIndex (3,5,6),true,(75303/200000)⟩, ⟨areaIndex (2,4,9),true,(144573/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[205, 23, 234, 238, 7, 14, 35],⟨areaIndex (0,5,7),true,(394921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[155, 221, 4, 231, 16, 0],⟨areaIndex (0,5,8),true,(163939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[156, 222, 5, 232, 15, 8, 240],⟨areaIndex (2,4,8),false,(329643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[157, 223, 6, 233, 15, 239, 4],⟨areaIndex (2,6,8),true,(66777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[158, 224, 7, 234, 14, 4],⟨areaIndex (5,6,8),true,(26537/250000)⟩⟩, .regular ⟨.polynomial 40,[9, 225],⟨areaIndex (2,3,5),true,(92087/125000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 26, 247],⟨areaIndex (0,2,3),true,(85347/200000)⟩⟩, .regular ⟨.polynomial 42,[31, 5, 237],⟨areaIndex (0,3,5),true,(491459/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 259, 227],⟨areaIndex (0,5,9),true,(580921/1000000)⟩⟩, .regular ⟨.polynomial 44,[250, 10, 238],⟨areaIndex (2,3,6),true,(295301/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[240, 28, 5],⟨areaIndex (3,5,6),true,(188803/500000)⟩⟩, .regular ⟨.polynomial 58,[241, 14, 231],⟨areaIndex (3,5,7),true,(351357/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(351357/1000000)⟩, ⟨areaIndex (3,5,6),true,(188803/500000)⟩, ⟨areaIndex (2,3,6),true,(295301/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(580921/1000000)⟩, ⟨areaIndex (0,3,5),true,(491459/1000000)⟩, ⟨areaIndex (0,2,3),true,(85347/200000)⟩,
   ⟨areaIndex (2,3,5),true,(92087/125000)⟩, ⟨areaIndex (5,6,8),true,(26537/250000)⟩, ⟨areaIndex (2,6,8),true,(66777/500000)⟩,
   ⟨areaIndex (2,4,8),false,(329643/1000000)⟩, ⟨areaIndex (0,5,8),true,(163939/1000000)⟩, ⟨areaIndex (0,5,7),true,(394921/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[236, 17, 232],⟨areaIndex (4,5,7),true,(290371/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 251, 272, 254, 221],⟨areaIndex (0,2,7),true,(210639/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 250, 4, 253, 179],⟨areaIndex (2,4,6),true,(218803/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 253, 256, 254, 223],⟨areaIndex (2,5,7),true,(138303/500000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 254, 257, 1, 224],⟨areaIndex (2,6,7),true,(27353/250000)⟩⟩, .regular ⟨.polynomial 49,[9, 237, 16, 247, 171],⟨areaIndex (0,5,8),true,(20561/125000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 238, 248, 18, 172],⟨areaIndex (5,6,8),true,(2127/20000)⟩⟩, .regular ⟨.polynomial 51,[32, 1, 252, 35, 13, 275, 25],⟨areaIndex (0,3,8),true,(29759/125000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 260, 239, 33, 243, 261, 185],⟨areaIndex (4,7,9),true,(103369/1000000)⟩⟩, .regular ⟨.polynomial 53,[251, 32, 239, 34, 30, 42, 27],⟨areaIndex (3,8,9),true,(46919/250000)⟩⟩,
   .regular ⟨.polynomial 20,[281, 252, 278, 16, 38, 255, 237],⟨areaIndex (2,4,8),true,(4291/25000)⟩⟩, .regular ⟨.polynomial 54,[287, 242, 269, 14, 180, 32, 232],⟨areaIndex (0,3,7),true,(124703/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(124703/1000000)⟩, ⟨areaIndex (2,4,8),true,(4291/25000)⟩, ⟨areaIndex (3,8,9),true,(46919/250000)⟩,
   ⟨areaIndex (4,7,9),true,(103369/1000000)⟩, ⟨areaIndex (0,3,8),true,(29759/125000)⟩, ⟨areaIndex (5,6,8),true,(2127/20000)⟩,
   ⟨areaIndex (0,5,8),true,(20561/125000)⟩, ⟨areaIndex (2,6,7),true,(27353/250000)⟩, ⟨areaIndex (2,5,7),true,(138303/500000)⟩,
   ⟨areaIndex (2,4,6),true,(218803/1000000)⟩, ⟨areaIndex (0,2,7),true,(210639/1000000)⟩, ⟨areaIndex (4,5,7),true,(290371/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[37, 243, 262, 33, 265, 247, 228],⟨areaIndex (3,4,7),true,(16117/100000)⟩⟩, .regular ⟨.polynomial 24,[38, 6, 258, 21, 19, 247, 31],⟨areaIndex (3,6,8),true,(90051/500000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 2, 267],⟨areaIndex (0,2,3),true,(214171/500000)⟩⟩, .regular ⟨.polynomial 60,[286, 283, 24],⟨areaIndex (0,2,8),true,(326371/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 10, 258],⟨areaIndex (0,3,5),true,(12389/25000)⟩⟩, .regular ⟨.polynomial 27,[285, 11, 253],⟨areaIndex (0,4,5),true,(43811/125000)⟩⟩,
   .regular ⟨.polynomial 30,[271, 268, 5],⟨areaIndex (2,3,4),true,(34717/100000)⟩⟩, .regular ⟨.polynomial 31,[272, 14, 260],⟨areaIndex (2,3,6),true,(73853/250000)⟩⟩,
   .regular ⟨.polynomial 32,[270, 266, 11],⟨areaIndex (2,4,9),true,(289369/1000000)⟩⟩, .regular ⟨.polynomial 33,[263, 7, 14],⟨areaIndex (3,5,6),true,(94863/250000)⟩⟩,
   .regular ⟨.polynomial 35,[264, 12, 252],⟨areaIndex (3,5,9),true,(93419/250000)⟩⟩, .regular ⟨.polynomial 56,[259, 257, 16],⟨areaIndex (4,5,6),true,(5847/20000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(5847/20000)⟩, ⟨areaIndex (3,5,9),true,(93419/250000)⟩, ⟨areaIndex (3,5,6),true,(94863/250000)⟩,
   ⟨areaIndex (2,4,9),true,(289369/1000000)⟩, ⟨areaIndex (2,3,6),true,(73853/250000)⟩, ⟨areaIndex (2,3,4),true,(34717/100000)⟩,
   ⟨areaIndex (0,4,5),true,(43811/125000)⟩, ⟨areaIndex (0,3,5),true,(12389/25000)⟩, ⟨areaIndex (0,2,8),true,(326371/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(214171/500000)⟩, ⟨areaIndex (3,6,8),true,(90051/500000)⟩, ⟨areaIndex (3,4,7),true,(16117/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[6],⟨areaIndex (0,2,5),true,(43811/125000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (2,4,5),false,(65283/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[254, 279, 14, 24, 294, 15, 270],⟨areaIndex (4,7,8),true,(104553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[252, 263, 21, 295, 25, 277, 23],⟨areaIndex (2,7,8),true,(34243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[253, 264, 22, 296, 16, 15, 28],⟨areaIndex (3,7,8),true,(167201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[249, 16, 279, 282, 14, 300],⟨areaIndex (0,2,7),true,(210981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[250, 17, 280, 283, 10, 27],⟨areaIndex (2,6,7),true,(21887/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[251, 18, 281, 284, 279, 9, 7],⟨areaIndex (5,6,7),true,(196389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[249, 23, 278, 282, 7, 14, 35],⟨areaIndex (0,5,7),true,(399529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[199, 265, 4, 275, 16, 0],⟨areaIndex (0,5,8),true,(20763/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[200, 266, 5, 276, 15, 8, 284],⟨areaIndex (2,4,8),false,(328851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[201, 267, 6, 277, 15, 283, 4],⟨areaIndex (2,6,8),true,(33403/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(33403/250000)⟩, ⟨areaIndex (2,4,8),false,(328851/1000000)⟩, ⟨areaIndex (0,5,8),true,(20763/125000)⟩,
   ⟨areaIndex (0,5,7),true,(399529/1000000)⟩, ⟨areaIndex (5,6,7),true,(196389/1000000)⟩, ⟨areaIndex (2,6,7),true,(21887/200000)⟩,
   ⟨areaIndex (0,2,7),true,(210981/1000000)⟩, ⟨areaIndex (3,7,8),true,(167201/1000000)⟩, ⟨areaIndex (2,7,8),true,(34243/250000)⟩,
   ⟨areaIndex (4,7,8),true,(104553/1000000)⟩, ⟨areaIndex (2,4,5),false,(65283/100000)⟩, ⟨areaIndex (0,2,5),true,(43811/125000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[202, 268, 7, 278, 14, 4],⟨areaIndex (5,6,8),true,(5343/50000)⟩⟩, .regular ⟨.polynomial 40,[9, 269],⟨areaIndex (2,3,5),true,(368411/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 26, 291],⟨areaIndex (0,2,3),true,(107171/250000)⟩⟩, .regular ⟨.polynomial 42,[31, 5, 281],⟨areaIndex (0,3,5),true,(62147/125000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 303, 271],⟨areaIndex (0,5,9),true,(585529/1000000)⟩⟩, .regular ⟨.polynomial 44,[294, 10, 282],⟨areaIndex (2,3,6),true,(59087/200000)⟩⟩,
   .regular ⟨.polynomial 57,[284, 28, 5],⟨areaIndex (3,5,6),true,(189981/500000)⟩⟩, .regular ⟨.polynomial 58,[285, 14, 275],⟨areaIndex (3,5,7),true,(353201/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[280, 17, 276],⟨areaIndex (4,5,7),true,(290553/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 295, 316, 298, 265],⟨areaIndex (0,2,7),true,(105527/500000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 294, 4, 297, 223],⟨areaIndex (2,4,6),true,(109493/500000)⟩⟩, .regular ⟨.polynomial 9,[9, 297, 300, 298, 267],⟨areaIndex (2,5,7),true,(34579/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(34579/125000)⟩, ⟨areaIndex (2,4,6),true,(109493/500000)⟩, ⟨areaIndex (0,2,7),true,(105527/500000)⟩,
   ⟨areaIndex (4,5,7),true,(290553/1000000)⟩, ⟨areaIndex (3,5,7),true,(353201/1000000)⟩, ⟨areaIndex (3,5,6),true,(189981/500000)⟩,
   ⟨areaIndex (2,3,6),true,(59087/200000)⟩, ⟨areaIndex (0,5,9),true,(585529/1000000)⟩, ⟨areaIndex (0,3,5),true,(62147/125000)⟩,
   ⟨areaIndex (0,2,3),true,(107171/250000)⟩, ⟨areaIndex (2,3,5),true,(368411/500000)⟩, ⟨areaIndex (5,6,8),true,(5343/50000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 10,[6, 298, 301, 1, 268],⟨areaIndex (2,6,7),true,(109479/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 281, 16, 291, 215],⟨areaIndex (0,5,8),true,(41601/250000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 282, 292, 18, 216],⟨areaIndex (5,6,8),true,(21391/200000)⟩⟩, .regular ⟨.polynomial 51,[32, 1, 296, 35, 13, 319, 25],⟨areaIndex (0,3,8),true,(239951/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 304, 283, 33, 287, 305, 229],⟨areaIndex (4,7,9),true,(1617/15625)⟩⟩, .regular ⟨.polynomial 53,[295, 32, 283, 34, 30, 42, 27],⟨areaIndex (3,8,9),true,(47231/250000)⟩⟩,
   .regular ⟨.polynomial 20,[325, 296, 322, 16, 38, 299, 281],⟨areaIndex (2,4,8),true,(171833/1000000)⟩⟩, .regular ⟨.polynomial 54,[331, 286, 313, 14, 224, 32, 276],⟨areaIndex (0,3,7),true,(31369/250000)⟩⟩,
   .regular ⟨.polynomial 23,[37, 287, 306, 33, 309, 291, 272],⟨areaIndex (3,4,7),true,(161661/1000000)⟩⟩, .regular ⟨.polynomial 24,[38, 6, 302, 21, 19, 291, 31],⟨areaIndex (3,6,8),true,(45219/250000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 2, 311],⟨areaIndex (0,2,3),true,(42953/100000)⟩⟩, .regular ⟨.polynomial 60,[330, 327, 24],⟨areaIndex (0,2,8),true,(327163/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(327163/1000000)⟩, ⟨areaIndex (0,2,3),true,(42953/100000)⟩, ⟨areaIndex (3,6,8),true,(45219/250000)⟩,
   ⟨areaIndex (3,4,7),true,(161661/1000000)⟩, ⟨areaIndex (0,3,7),true,(31369/250000)⟩, ⟨areaIndex (2,4,8),true,(171833/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47231/250000)⟩, ⟨areaIndex (4,7,9),true,(1617/15625)⟩, ⟨areaIndex (0,3,8),true,(239951/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(21391/200000)⟩, ⟨areaIndex (0,5,8),true,(41601/250000)⟩, ⟨areaIndex (2,6,7),true,(109479/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 26,[8, 10, 302],⟨areaIndex (0,3,5),true,(99871/200000)⟩⟩, .regular ⟨.polynomial 27,[329, 11, 297],⟨areaIndex (0,4,5),true,(88101/250000)⟩⟩,
   .regular ⟨.polynomial 30,[315, 312, 5],⟨areaIndex (2,3,4),true,(347661/1000000)⟩⟩, .regular ⟨.polynomial 31,[316, 14, 304],⟨areaIndex (2,3,6),true,(295479/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[314, 310, 11],⟨areaIndex (2,4,9),true,(18093/62500)⟩⟩, .regular ⟨.polynomial 33,[307, 7, 14],⟨areaIndex (3,5,6),true,(380831/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[308, 12, 296],⟨areaIndex (3,5,9),true,(93731/250000)⟩⟩, .regular ⟨.polynomial 56,[303, 301, 16],⟨areaIndex (4,5,6),true,(58591/200000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (0,2,5),true,(88101/250000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (2,4,5),false,(652339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[298, 323, 14, 24, 338, 15, 314],⟨areaIndex (4,7,8),true,(104653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[296, 307, 21, 339, 25, 321, 23],⟨areaIndex (2,7,8),true,(34259/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(34259/250000)⟩, ⟨areaIndex (4,7,8),true,(104653/1000000)⟩, ⟨areaIndex (2,4,5),false,(652339/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(88101/250000)⟩, ⟨areaIndex (4,5,6),true,(58591/200000)⟩, ⟨areaIndex (3,5,9),true,(93731/250000)⟩,
   ⟨areaIndex (3,5,6),true,(380831/1000000)⟩, ⟨areaIndex (2,4,9),true,(18093/62500)⟩, ⟨areaIndex (2,3,6),true,(295479/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347661/1000000)⟩, ⟨areaIndex (0,4,5),true,(88101/250000)⟩, ⟨areaIndex (0,3,5),true,(99871/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[297, 308, 22, 340, 16, 15, 28],⟨areaIndex (3,7,8),true,(168167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[293, 16, 323, 326, 14, 344],⟨areaIndex (0,2,7),true,(105617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[294, 17, 324, 327, 10, 27],⟨areaIndex (2,6,7),true,(109489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[295, 18, 325, 328, 323, 9, 7],⟨areaIndex (5,6,7),true,(196811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[293, 23, 322, 326, 7, 14, 35],⟨areaIndex (0,5,7),true,(201009/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[243, 309, 4, 319, 16, 0],⟨areaIndex (0,5,8),true,(16727/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[244, 310, 5, 320, 15, 8, 328],⟨areaIndex (2,4,8),false,(328451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[245, 311, 6, 321, 15, 327, 4],⟨areaIndex (2,6,8),true,(66817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[246, 312, 7, 322, 14, 4],⟨areaIndex (5,6,8),true,(53597/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 313],⟨areaIndex (2,3,5),true,(368443/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 26, 335],⟨areaIndex (0,2,3),true,(42971/100000)⟩⟩, .regular ⟨.polynomial 42,[31, 5, 325],⟨areaIndex (0,3,5),true,(500221/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(500221/1000000)⟩, ⟨areaIndex (0,2,3),true,(42971/100000)⟩, ⟨areaIndex (2,3,5),true,(368443/500000)⟩,
   ⟨areaIndex (5,6,8),true,(53597/500000)⟩, ⟨areaIndex (2,6,8),true,(66817/500000)⟩, ⟨areaIndex (2,4,8),false,(328451/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(16727/100000)⟩, ⟨areaIndex (0,5,7),true,(201009/500000)⟩, ⟨areaIndex (5,6,7),true,(196811/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(109489/1000000)⟩, ⟨areaIndex (0,2,7),true,(105617/500000)⟩, ⟨areaIndex (3,7,8),true,(168167/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 1,[7, 347, 315],⟨areaIndex (0,5,9),true,(294009/500000)⟩⟩, .regular ⟨.polynomial 44,[338, 10, 326],⟨areaIndex (2,3,6),true,(295489/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[328, 28, 5],⟨areaIndex (3,5,6),true,(38107/100000)⟩⟩, .regular ⟨.polynomial 58,[329, 14, 319],⟨areaIndex (3,5,7),true,(354167/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[324, 17, 320],⟨areaIndex (4,5,7),true,(290653/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 339, 360, 342, 309],⟨areaIndex (0,2,7),true,(26409/125000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 338, 4, 341, 267],⟨areaIndex (2,4,6),true,(21907/100000)⟩⟩, .regular ⟨.polynomial 9,[9, 341, 344, 342, 311],⟨areaIndex (2,5,7),true,(138323/500000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 342, 345, 1, 312],⟨areaIndex (2,6,7),true,(109509/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 325, 16, 335, 259],⟨areaIndex (0,5,8),true,(167431/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 326, 336, 18, 260],⟨areaIndex (5,6,8),true,(107239/1000000)⟩⟩, .regular ⟨.polynomial 51,[32, 1, 340, 35, 13, 363, 25],⟨areaIndex (0,3,8),true,(120463/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(120463/500000)⟩, ⟨areaIndex (5,6,8),true,(107239/1000000)⟩, ⟨areaIndex (0,5,8),true,(167431/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(109509/1000000)⟩, ⟨areaIndex (2,5,7),true,(138323/500000)⟩, ⟨areaIndex (2,4,6),true,(21907/100000)⟩,
   ⟨areaIndex (0,2,7),true,(26409/125000)⟩, ⟨areaIndex (4,5,7),true,(290653/1000000)⟩, ⟨areaIndex (3,5,7),true,(354167/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(38107/100000)⟩, ⟨areaIndex (2,3,6),true,(295489/1000000)⟩, ⟨areaIndex (0,5,9),true,(294009/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 52,[7, 348, 327, 33, 331, 349, 273],⟨areaIndex (4,7,9),true,(25887/250000)⟩⟩, .regular ⟨.polynomial 53,[339, 32, 327, 34, 30, 42, 27],⟨areaIndex (3,8,9),true,(189593/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[369, 340, 366, 16, 38, 343, 325],⟨areaIndex (2,4,8),true,(42981/250000)⟩⟩, .regular ⟨.polynomial 54,[375, 330, 357, 14, 268, 32, 320],⟨areaIndex (0,3,7),true,(125891/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[37, 331, 350, 33, 353, 335, 316],⟨areaIndex (3,4,7),true,(80959/500000)⟩⟩, .regular ⟨.polynomial 24,[38, 6, 346, 21, 19, 335, 31],⟨areaIndex (3,6,8),true,(181257/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 2, 355],⟨areaIndex (0,2,3),true,(430163/1000000)⟩⟩, .regular ⟨.polynomial 60,[374, 371, 24],⟨areaIndex (0,2,8),true,(327563/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 10, 346],⟨areaIndex (0,3,5),true,(501357/1000000)⟩⟩, .regular ⟨.polynomial 27,[373, 11, 341],⟨areaIndex (0,4,5),true,(353431/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[359, 356, 5],⟨areaIndex (2,3,4),true,(173959/500000)⟩⟩, .regular ⟨.polynomial 31,[360, 14, 348],⟨areaIndex (2,3,6),true,(295509/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(295509/1000000)⟩, ⟨areaIndex (2,3,4),true,(173959/500000)⟩, ⟨areaIndex (0,4,5),true,(353431/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(501357/1000000)⟩, ⟨areaIndex (0,2,8),true,(327563/1000000)⟩, ⟨areaIndex (0,2,3),true,(430163/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(181257/1000000)⟩, ⟨areaIndex (3,4,7),true,(80959/500000)⟩, ⟨areaIndex (0,3,7),true,(125891/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(42981/250000)⟩, ⟨areaIndex (3,8,9),true,(189593/1000000)⟩, ⟨areaIndex (4,7,9),true,(25887/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[358, 354, 11],⟨areaIndex (2,4,9),true,(72387/250000)⟩⟩, .regular ⟨.polynomial 33,[351, 7, 14],⟨areaIndex (3,5,6),true,(47687/125000)⟩⟩,
   .regular ⟨.polynomial 35,[352, 12, 340],⟨areaIndex (3,5,9),true,(375593/1000000)⟩⟩, .regular ⟨.polynomial 56,[347, 345, 16],⟨areaIndex (4,5,6),true,(293239/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (0,2,5),true,(353431/1000000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (2,4,5),false,(326041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[342, 367, 14, 24, 382, 15, 358],⟨areaIndex (4,7,8),true,(20941/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[340, 351, 21, 383, 25, 365, 23],⟨areaIndex (2,7,8),true,(13707/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[341, 352, 22, 384, 16, 15, 28],⟨areaIndex (3,7,8),true,(168679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[337, 16, 367, 370, 14, 388],⟨areaIndex (0,2,7),true,(211369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[338, 17, 368, 371, 10, 27],⟨areaIndex (2,6,7),true,(109513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[339, 18, 369, 372, 367, 9, 7],⟨areaIndex (5,6,7),true,(197013/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(197013/1000000)⟩, ⟨areaIndex (2,6,7),true,(109513/1000000)⟩, ⟨areaIndex (0,2,7),true,(211369/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(168679/1000000)⟩, ⟨areaIndex (2,7,8),true,(13707/100000)⟩, ⟨areaIndex (4,7,8),true,(20941/200000)⟩,
   ⟨areaIndex (2,4,5),false,(326041/500000)⟩, ⟨areaIndex (0,2,5),true,(353431/1000000)⟩, ⟨areaIndex (4,5,6),true,(293239/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(375593/1000000)⟩, ⟨areaIndex (3,5,6),true,(47687/125000)⟩, ⟨areaIndex (2,4,9),true,(72387/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[337, 23, 366, 370, 7, 14, 35],⟨areaIndex (0,5,7),true,(100839/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[287, 353, 4, 363, 16, 0],⟨areaIndex (0,5,8),true,(16789/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[288, 354, 5, 364, 15, 8, 372],⟨areaIndex (2,4,8),false,(164121/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[289, 355, 6, 365, 15, 371, 4],⟨areaIndex (2,6,8),true,(33411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[290, 356, 7, 366, 14, 4],⟨areaIndex (5,6,8),true,(21471/200000)⟩⟩, .regular ⟨.polynomial 40,[9, 357],⟨areaIndex (2,3,5),true,(18423/25000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 26, 379],⟨areaIndex (0,2,3),true,(21513/50000)⟩⟩, .regular ⟨.polynomial 42,[31, 5, 369],⟨areaIndex (0,3,5),true,(62727/125000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 391, 359],⟨areaIndex (0,5,9),true,(147339/250000)⟩⟩, .regular ⟨.polynomial 44,[382, 10, 370],⟨areaIndex (2,3,6),true,(295513/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[372, 28, 5],⟨areaIndex (3,5,6),true,(95403/250000)⟩⟩, .regular ⟨.polynomial 58,[373, 14, 363],⟨areaIndex (3,5,7),true,(354679/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(354679/1000000)⟩, ⟨areaIndex (3,5,6),true,(95403/250000)⟩, ⟨areaIndex (2,3,6),true,(295513/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(147339/250000)⟩, ⟨areaIndex (0,3,5),true,(62727/125000)⟩, ⟨areaIndex (0,2,3),true,(21513/50000)⟩,
   ⟨areaIndex (2,3,5),true,(18423/25000)⟩, ⟨areaIndex (5,6,8),true,(21471/200000)⟩, ⟨areaIndex (2,6,8),true,(33411/250000)⟩,
   ⟨areaIndex (2,4,8),false,(164121/500000)⟩, ⟨areaIndex (0,5,8),true,(16789/100000)⟩, ⟨areaIndex (0,5,7),true,(100839/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 47,[368, 17, 364],⟨areaIndex (4,5,7),true,(58141/200000)⟩⟩, .regular ⟨.polynomial 6,[6, 383, 404, 386, 353],⟨areaIndex (0,2,7),true,(21139/100000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 382, 4, 385, 311],⟨areaIndex (2,4,6),true,(219111/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 385, 388, 386, 355],⟨areaIndex (2,5,7),true,(276653/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 386, 389, 1, 356],⟨areaIndex (2,6,7),true,(109523/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 369, 16, 379, 303],⟨areaIndex (0,5,8),true,(6719/40000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 370, 380, 18, 304],⟨areaIndex (5,6,8),true,(107377/1000000)⟩⟩, .regular ⟨.polynomial 51,[32, 1, 384, 35, 13, 407, 25],⟨areaIndex (0,3,8),true,(241439/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 392, 371, 33, 375, 393, 317],⟨areaIndex (4,7,9),true,(5179/50000)⟩⟩, .regular ⟨.polynomial 53,[383, 32, 371, 34, 30, 42, 27],⟨areaIndex (3,8,9),true,(94971/500000)⟩⟩,
   .regular ⟨.polynomial 20,[413, 384, 410, 16, 38, 387, 369],⟨areaIndex (2,4,8),true,(17197/100000)⟩⟩, .regular ⟨.polynomial 54,[419, 374, 401, 14, 312, 32, 364],⟨areaIndex (0,3,7),true,(63057/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(63057/500000)⟩, ⟨areaIndex (2,4,8),true,(17197/100000)⟩, ⟨areaIndex (3,8,9),true,(94971/500000)⟩,
   ⟨areaIndex (4,7,9),true,(5179/50000)⟩, ⟨areaIndex (0,3,8),true,(241439/1000000)⟩, ⟨areaIndex (5,6,8),true,(107377/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(6719/40000)⟩, ⟨areaIndex (2,6,7),true,(109523/1000000)⟩, ⟨areaIndex (2,5,7),true,(276653/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(219111/1000000)⟩, ⟨areaIndex (0,2,7),true,(21139/100000)⟩, ⟨areaIndex (4,5,7),true,(58141/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[37, 375, 394, 33, 397, 379, 360],⟨areaIndex (3,4,7),true,(32411/200000)⟩⟩, .regular ⟨.polynomial 24,[38, 6, 390, 21, 19, 379, 31],⟨areaIndex (3,6,8),true,(3629/20000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 2, 399],⟨areaIndex (0,2,3),true,(53813/125000)⟩⟩, .regular ⟨.polynomial 60,[418, 415, 24],⟨areaIndex (0,2,8),true,(81943/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 10, 390],⟨areaIndex (0,3,5),true,(251207/500000)⟩⟩, .regular ⟨.polynomial 27,[417, 11, 385],⟨areaIndex (0,4,5),true,(14159/40000)⟩⟩,
   .regular ⟨.polynomial 30,[403, 400, 5],⟨areaIndex (2,3,4),true,(69611/200000)⟩⟩, .regular ⟨.polynomial 31,[404, 14, 392],⟨areaIndex (2,3,6),true,(295523/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[402, 398, 11],⟨areaIndex (2,4,9),true,(14479/50000)⟩⟩, .regular ⟨.polynomial 33,[395, 7, 14],⟨areaIndex (3,5,6),true,(381827/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[396, 12, 384],⟨areaIndex (3,5,9),true,(187971/500000)⟩⟩, .regular ⟨.polynomial 56,[391, 389, 16],⟨areaIndex (4,5,6),true,(293377/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(293377/1000000)⟩, ⟨areaIndex (3,5,9),true,(187971/500000)⟩, ⟨areaIndex (3,5,6),true,(381827/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(14479/50000)⟩, ⟨areaIndex (2,3,6),true,(295523/1000000)⟩, ⟨areaIndex (2,3,4),true,(69611/200000)⟩,
   ⟨areaIndex (0,4,5),true,(14159/40000)⟩, ⟨areaIndex (0,3,5),true,(251207/500000)⟩, ⟨areaIndex (0,2,8),true,(81943/250000)⟩,
   ⟨areaIndex (0,2,3),true,(53813/125000)⟩, ⟨areaIndex (3,6,8),true,(3629/20000)⟩, ⟨areaIndex (3,4,7),true,(32411/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 37,[6],⟨areaIndex (0,2,5),true,(14159/40000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (2,4,5),false,(130389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[386, 411, 14, 24, 426, 15, 402],⟨areaIndex (4,7,8),true,(104733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[384, 395, 21, 427, 25, 409, 23],⟨areaIndex (2,7,8),true,(2142/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[385, 396, 22, 428, 16, 15, 28],⟨areaIndex (3,7,8),true,(21119/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[381, 16, 411, 414, 14, 432],⟨areaIndex (0,2,7),true,(211441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[382, 17, 412, 415, 10, 27],⟨areaIndex (2,6,7),true,(4381/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[383, 18, 413, 416, 411, 9, 7],⟨areaIndex (5,6,7),true,(197113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[381, 23, 410, 414, 7, 14, 35],⟨areaIndex (0,5,7),true,(404069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[331, 397, 4, 407, 16, 0],⟨areaIndex (0,5,8),true,(84109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[332, 398, 5, 408, 14, 414, 3],⟨areaIndex (2,6,8),true,(133649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[333, 399, 6, 409, 13, 3],⟨areaIndex (5,6,8),true,(21487/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(21487/200000)⟩, ⟨areaIndex (2,6,8),true,(133649/1000000)⟩, ⟨areaIndex (0,5,8),true,(84109/500000)⟩,
   ⟨areaIndex (0,5,7),true,(404069/1000000)⟩, ⟨areaIndex (5,6,7),true,(197113/1000000)⟩, ⟨areaIndex (2,6,7),true,(4381/40000)⟩,
   ⟨areaIndex (0,2,7),true,(211441/1000000)⟩, ⟨areaIndex (3,7,8),true,(21119/125000)⟩, ⟨areaIndex (2,7,8),true,(2142/15625)⟩,
   ⟨areaIndex (4,7,8),true,(104733/1000000)⟩, ⟨areaIndex (2,4,5),false,(130389/200000)⟩, ⟨areaIndex (0,2,5),true,(14159/40000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 40,[8, 400],⟨areaIndex (2,3,5),true,(368469/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 25, 422],⟨areaIndex (0,2,3),true,(86111/200000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 4, 412],⟨areaIndex (0,3,5),true,(502657/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 434, 402],⟨areaIndex (0,5,9),true,(590069/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[425, 9, 413],⟨areaIndex (2,3,6),true,(11821/40000)⟩⟩, .regular ⟨.polynomial 57,[415, 27, 5],⟨areaIndex (3,5,6),true,(76377/200000)⟩⟩,
   .regular ⟨.polynomial 58,[416, 13, 406],⟨areaIndex (3,5,7),true,(44369/125000)⟩⟩, .regular ⟨.polynomial 47,[411, 16, 407],⟨areaIndex (4,5,7),true,(290733/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 426, 447, 429, 396],⟨areaIndex (0,2,7),true,(52863/250000)⟩⟩, .regular ⟨.polynomial 8,[26, 425, 4, 428, 354],⟨areaIndex (2,4,6),true,(219133/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 428, 431, 429, 398],⟨areaIndex (2,5,7),true,(276657/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 429, 432, 1, 399],⟨areaIndex (2,6,7),true,(10953/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(10953/100000)⟩, ⟨areaIndex (2,5,7),true,(276657/1000000)⟩, ⟨areaIndex (2,4,6),true,(219133/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(52863/250000)⟩, ⟨areaIndex (4,5,7),true,(290733/1000000)⟩, ⟨areaIndex (3,5,7),true,(44369/125000)⟩,
   ⟨areaIndex (3,5,6),true,(76377/200000)⟩, ⟨areaIndex (2,3,6),true,(11821/40000)⟩, ⟨areaIndex (0,5,9),true,(590069/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(502657/1000000)⟩, ⟨areaIndex (0,2,3),true,(86111/200000)⟩, ⟨areaIndex (2,3,5),true,(368469/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 49,[9, 412, 15, 422, 346],⟨areaIndex (0,5,8),true,(21033/125000)⟩⟩, .regular ⟨.polynomial 59,[7, 413, 423, 17, 347],⟨areaIndex (5,6,8),true,(53723/500000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 434, 413, 31, 417, 435, 359],⟨areaIndex (4,7,9),true,(103597/1000000)⟩⟩, .regular ⟨.polynomial 53,[425, 30, 413, 32, 28, 40, 25],⟨areaIndex (3,8,9),true,(47531/250000)⟩⟩,
   .regular ⟨.polynomial 20,[455, 426, 452, 15, 36, 429, 411],⟨areaIndex (2,4,8),true,(85997/500000)⟩⟩, .regular ⟨.polynomial 54,[461, 416, 443, 13, 354, 30, 406],⟨areaIndex (0,3,7),true,(15779/125000)⟩⟩,
   .regular ⟨.polynomial 23,[35, 417, 436, 31, 439, 421, 402],⟨areaIndex (3,4,7),true,(162127/1000000)⟩⟩, .regular ⟨.polynomial 24,[36, 5, 432, 20, 18, 421, 29],⟨areaIndex (3,6,8),true,(181551/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[456, 7, 424],⟨areaIndex (0,4,5),true,(44283/125000)⟩⟩, .regular ⟨.polynomial 30,[442, 439, 2],⟨areaIndex (2,3,4),true,(348127/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[443, 10, 431],⟨areaIndex (2,3,6),true,(29553/100000)⟩⟩, .regular ⟨.polynomial 33,[433, 3, 9],⟨areaIndex (3,5,6),true,(381997/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(381997/1000000)⟩, ⟨areaIndex (2,3,6),true,(29553/100000)⟩, ⟨areaIndex (2,3,4),true,(348127/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(44283/125000)⟩, ⟨areaIndex (3,6,8),true,(181551/1000000)⟩, ⟨areaIndex (3,4,7),true,(162127/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(15779/125000)⟩, ⟨areaIndex (2,4,8),true,(85997/500000)⟩, ⟨areaIndex (3,8,9),true,(47531/250000)⟩,
   ⟨areaIndex (4,7,9),true,(103597/1000000)⟩, ⟨areaIndex (5,6,8),true,(53723/500000)⟩, ⟨areaIndex (0,5,8),true,(21033/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 35,[434, 8, 422],⟨areaIndex (3,5,9),true,(94031/250000)⟩⟩, .regular ⟨.polynomial 56,[429, 427, 11],⟨areaIndex (4,5,6),true,(146723/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5],⟨areaIndex (0,2,5),true,(44283/125000)⟩⟩, .regular ⟨.polynomial 39,[5],⟨areaIndex (2,4,5),false,(651873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[424, 449, 10, 19, 464, 11, 440],⟨areaIndex (4,7,8),true,(104747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[422, 433, 16, 465, 20, 447, 18],⟨areaIndex (2,7,8),true,(68549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[423, 434, 17, 466, 12, 11, 23],⟨areaIndex (3,7,8),true,(169097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[419, 12, 449, 452, 8, 21],⟨areaIndex (2,6,7),true,(109531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[420, 13, 450, 453, 448, 8, 6],⟨areaIndex (5,6,7),true,(197163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[418, 18, 447, 451, 6, 12, 29],⟨areaIndex (0,5,7),true,(12639/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[368, 434, 3, 444, 11, 450, 2],⟨areaIndex (2,6,8),true,(133651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[369, 435, 4, 445, 11, 2],⟨areaIndex (5,6,8),true,(26869/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(26869/250000)⟩, ⟨areaIndex (2,6,8),true,(133651/1000000)⟩, ⟨areaIndex (0,5,7),true,(12639/31250)⟩,
   ⟨areaIndex (5,6,7),true,(197163/1000000)⟩, ⟨areaIndex (2,6,7),true,(109531/1000000)⟩, ⟨areaIndex (3,7,8),true,(169097/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(68549/500000)⟩, ⟨areaIndex (4,7,8),true,(104747/1000000)⟩, ⟨areaIndex (2,4,5),false,(651873/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(44283/125000)⟩, ⟨areaIndex (4,5,6),true,(146723/500000)⟩, ⟨areaIndex (3,5,9),true,(94031/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[6, 436],⟨areaIndex (2,3,5),true,(184237/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 468, 436],⟨areaIndex (0,5,9),true,(36903/62500)⟩⟩,
   .regular ⟨.polynomial 44,[459, 6, 447],⟨areaIndex (2,3,6),true,(295531/1000000)⟩⟩, .regular ⟨.polynomial 61,[9, 453, 436],⟨areaIndex (2,8,9),true,(161549/500000)⟩⟩,
   .regular ⟨.polynomial 57,[450, 20, 4],⟨areaIndex (3,5,6),true,(382027/1000000)⟩⟩, .regular ⟨.polynomial 47,[445, 12, 441],⟨areaIndex (4,5,7),true,(290747/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 458, 3, 461, 387],⟨areaIndex (2,4,6),true,(27393/125000)⟩⟩, .regular ⟨.polynomial 62,[4, 18, 463, 2, 388],⟨areaIndex (3,6,9),true,(6469/40000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 444, 454, 11, 378],⟨areaIndex (5,6,8),true,(53741/500000)⟩⟩, .regular ⟨.polynomial 52,[3, 465, 444, 23, 448, 466, 390],⟨areaIndex (4,7,9),true,(51803/500000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 445, 464, 21, 467, 449, 430],⟨areaIndex (3,4,7),true,(32433/200000)⟩⟩, .regular ⟨.polynomial 24,[25, 2, 460, 12, 10, 449, 19],⟨areaIndex (3,6,8),true,(45401/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(45401/250000)⟩, ⟨areaIndex (3,4,7),true,(32433/200000)⟩, ⟨areaIndex (4,7,9),true,(51803/500000)⟩,
   ⟨areaIndex (5,6,8),true,(53741/500000)⟩, ⟨areaIndex (3,6,9),true,(6469/40000)⟩, ⟨areaIndex (2,4,6),true,(27393/125000)⟩,
   ⟨areaIndex (4,5,7),true,(290747/1000000)⟩, ⟨areaIndex (3,5,6),true,(382027/1000000)⟩, ⟨areaIndex (2,8,9),true,(161549/500000)⟩,
   ⟨areaIndex (2,3,6),true,(295531/1000000)⟩, ⟨areaIndex (0,5,9),true,(36903/62500)⟩, ⟨areaIndex (2,3,5),true,(184237/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 30,[469, 466, 1],⟨areaIndex (2,3,4),true,(69633/200000)⟩⟩, .regular ⟨.polynomial 32,[467, 463, 3],⟨areaIndex (2,4,9),true,(144803/500000)⟩⟩,
   .regular ⟨.polynomial 33,[460, 2, 5],⟨areaIndex (3,5,6),true,(191043/500000)⟩⟩, .regular ⟨.polynomial 56,[455, 453, 6],⟨areaIndex (4,5,6),true,(146741/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15],⟨areaIndex (3,4,5),false,(65763/250000)⟩⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (2,4,5),false,(130367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[442, 7, 472, 475, 0, 1],⟨areaIndex (4,5,7),false,(43037/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(43037/100000)⟩, ⟨areaIndex (2,4,5),false,(130367/200000)⟩, ⟨areaIndex (3,4,5),false,(65763/250000)⟩,
   ⟨areaIndex (4,5,6),true,(146741/500000)⟩, ⟨areaIndex (3,5,6),true,(191043/500000)⟩, ⟨areaIndex (2,4,9),true,(144803/500000)⟩,
   ⟨areaIndex (2,3,4),true,(69633/200000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(36903/62500)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(69633/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(130367/200000)⟩, ⟨areaIndex (2,4,6),true,(27393/125000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(144803/500000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(161549/500000)⟩, ⟨areaIndex (3,5,6),true,(191043/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(6469/40000)⟩, ⟨areaIndex (4,5,6),true,(146741/500000)⟩, ⟨areaIndex (4,5,7),false,(43037/100000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhlStage0
