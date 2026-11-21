module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhhStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(83101/200000)), ((21139/200000),(201211/500000)), ((281507/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((281507/500000),(361947/500000)), ((352179/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((328007/500000),(855991/1000000)), ((212863/1000000),(117827/200000)), ((750337/2000000),(256287/500000)), ((70447/100000),(87153/100000)), ((106177/125000),(1)), ((170023/500000),(560229/1000000))]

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
   Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (1,6,8) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (1,4,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false, Bracket.fact (3,6,8) false,
   Bracket.fact (0,6,9) true, Bracket.fact (0,3,6) false, Bracket.fact (0,6,7) true,
   Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(354250718251/1000000000000)⟩, ⟨areaIndex (2,8,9),false,(972165810399/2000000000000)⟩, ⟨areaIndex (2,5,9),false,(376201385103/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(218493/500000)⟩, ⟨areaIndex (2,4,5),false,(385255858743/500000000000)⟩, ⟨areaIndex (2,3,4),false,(218493/500000)⟩,
   ⟨areaIndex (1,8,9),false,(687780250869/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(190703680831/200000000000)⟩, ⟨areaIndex (1,4,8),false,(1921412451/6250000000)⟩,
   ⟨areaIndex (1,4,5),false,(361947/500000)⟩, ⟨areaIndex (1,3,9),false,(50702979697/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(1338122548329/2000000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(318562946739/500000000000)⟩, ⟨areaIndex (0,3,9),false,(283477/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(724090996221/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(169759137523/200000000000)⟩, ⟨areaIndex (0,1,9),false,(59218140191/125000000000)⟩,
   ⟨areaIndex (0,1,8),false,(19824577621/50000000000)⟩, ⟨areaIndex (0,1,4),false,(1674985073/3125000000)⟩, ⟨areaIndex (0,1,3),false,(61329340089/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(279/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(281507/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(307063777993/1000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(14115180977/31250000000)⟩, ⟨areaIndex (1,5,8),true,(12812036317/50000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(5219435807/20000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(332400562333/500000000000)⟩, ⟨areaIndex (1,3,4),true,(19125181/62500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(10056686189/100000000000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(216737093461/2000000000000)⟩, ⟨areaIndex (0,5,7),true,(94745805971/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(190143207/800000000)⟩, ⟨areaIndex (0,3,4),true,(22870471847/100000000000)⟩, ⟨areaIndex (0,2,9),true,(22577966157/100000000000)⟩,
   ⟨areaIndex (0,2,8),true,(127430291241/400000000000)⟩, ⟨areaIndex (0,2,4),true,(281507/500000)⟩, ⟨areaIndex (0,2,3),true,(98399820193/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (354250718251/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (972165810399/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (376201385103/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (218493/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (687780250869/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190703680831/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (1921412451/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (50702979697/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (1338122548329/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (318562946739/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (283477/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (724090996221/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (59218140191/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (19824577621/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1674985073/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (61329340089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (281507/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (307063777993/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (14115180977/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (12812036317/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (5219435807/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (19125181/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (10056686189/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (190143207/800000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (22870471847/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (22577966157/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,8) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,9) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (0,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (0,8,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,4,6,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,0,3,6,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨1,0,6,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨6,0,1,3,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨6,0,1,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 3 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 8 1 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 1 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 6 0 2 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 7 0 2 3 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 7 0 2 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 4 0 1 6 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 0 5 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 4 0 7 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 4 3 7 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 4 5 6 7 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 4 6 7 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 5 0 1 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 3 5 0 2 4 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 4 8 1 3 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 0 1 3 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 9 2 3 4 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,3,6)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,1,4,6)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,6,7)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,1,6,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,1,6,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,2,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,4,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,5,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,7,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,3,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,4,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,7,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,3,4,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (3,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (3,5,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (6,7,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((1),[(6,8,9),(2,8,9)]), ((1023/1000),[(6,8,9)]), ((-1023/1000),[(2,6,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,1,3) 6

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,1,4) 6

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,1,7) 6

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,2,3) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,2,3) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,3,5) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,3,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (1,5,9) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (2,3,4) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (3,5,7) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (3,5,9) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (3,6,9) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (4,5,7) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (6,8,9) 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨0,1,6,8,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨6,0,1,4,8⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨9,1,5,6,7⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 8 1 2 4 5

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 8 2 3 4 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 3 7 0 1 5 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 3 7 0 1 6 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 4 7 1 2 3 5

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 6 8 0 1 2 4

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 7 9 2 3 4 5

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,6,8,9)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (1,4,7,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (1,5,7,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (3,6,7,9)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .fan (1,8,9) 7

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (2,8,9) 7

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 0 8 1 2 3 5

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 0 9 1 3 5 7

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 1 7 2 3 4 5

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨1,0,6,8,9⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨7,3,5,6,9⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 2 7 0 1 8 9

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 6 8 0 1 4 7

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .affine (0,3,5,8)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨0,1,3,6,9⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨9,2,6,7,8⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 4 8 1 2 3 5

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 6 7 0 3 5 9

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 6 7 2 3 4 5

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .affine (2,3,5,7)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (2,7,8,9)

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .affine (4,6,7,9)

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .fan (2,3,5) 7

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .fan (2,4,9) 7

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .fan (4,6,9) 7

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .plucker ⟨9,4,6,7,8⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 2 4 3 5 8 9

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 5 8 0 1 3 7

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .affine (1,3,5,8)

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨7,3,6,8,9⟩

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 5 8 0 1 3 9

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .fan (2,3,8) 7

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 1 6 0 4 8 9

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .six 0 4 1 2 3 5

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .affine (4,5,8,9)

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause127 : Clause := [(relation127.index facts false).getD []]

def relation128 : Relation := .six 4 8 1 3 5 7

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .affine (0,1,5,8)

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .affine (1,3,7,9)

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .affine (2,4,7,9)

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .affine (4,5,7,8)

def clause132 : Clause := [(relation132.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 78, 51],⟨areaIndex (0,6,8),false,(52623/250000)⟩⟩, .regular ⟨.polynomial 1,[21, 79, 65],⟨areaIndex (1,6,9),false,(143873/500000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 68, 35],⟨areaIndex (0,4,5),true,(9199/31250)⟩⟩, .regular ⟨.polynomial 3,[72, 65, 34],⟨areaIndex (0,4,9),true,(423679/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 66, 32],⟨areaIndex (0,5,9),true,(375491/1000000)⟩⟩, .regular ⟨.polynomial 5,[68, 67, 29],⟨areaIndex (0,8,9),true,(143283/500000)⟩⟩,
   .regular ⟨.polynomial 6,[86, 70, 84, 2, 26],⟨areaIndex (0,4,6),true,(137941/1000000)⟩⟩, .regular ⟨.polynomial 7,[86, 63, 84, 64, 30],⟨areaIndex (1,5,7),true,(158267/500000)⟩⟩,
   .regular ⟨.polynomial 8,[89, 59, 86, 63, 29],⟨areaIndex (1,3,6),true,(63327/500000)⟩⟩, .regular ⟨.polynomial 9,[86, 64, 85, 65, 32],⟨areaIndex (1,7,8),true,(161029/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[88, 0, 87, 61, 31],⟨areaIndex (1,6,7),true,(25803/250000)⟩⟩, .regular ⟨.polynomial 11,[93, 60, 84, 72, 30],⟨areaIndex (1,2,4),true,(13477/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(13477/62500)⟩, ⟨areaIndex (1,6,7),true,(25803/250000)⟩, ⟨areaIndex (1,7,8),true,(161029/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(63327/500000)⟩, ⟨areaIndex (1,5,7),true,(158267/500000)⟩, ⟨areaIndex (0,4,6),true,(137941/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(143283/500000)⟩, ⟨areaIndex (0,5,9),true,(375491/1000000)⟩, ⟨areaIndex (0,4,9),true,(423679/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(9199/31250)⟩, ⟨areaIndex (1,6,9),false,(143873/500000)⟩, ⟨areaIndex (0,6,8),false,(52623/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[86, 55, 85, 59, 17],⟨areaIndex (0,2,7),true,(203587/1000000)⟩⟩, .regular ⟨.polynomial 13,[61, 56, 60, 57, 18],⟨areaIndex (2,5,7),true,(267519/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[87, 48, 11, 57, 18],⟨areaIndex (0,4,7),true,(47879/200000)⟩⟩, .regular ⟨.polynomial 15,[88, 48, 83, 59, 30],⟨areaIndex (2,4,8),true,(41091/250000)⟩⟩,
   .regular ⟨.polynomial 16,[94, 52, 80, 7, 14],⟨areaIndex (0,3,6),true,(32777/250000)⟩⟩, .regular ⟨.polynomial 17,[95, 42, 81, 68, 15],⟨areaIndex (0,6,8),true,(120231/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[96, 43, 82, 69, 17],⟨areaIndex (1,6,9),true,(164357/1000000)⟩⟩, .regular ⟨.polynomial 18,[95, 52, 87, 72, 27],⟨areaIndex (0,5,8),true,(40479/250000)⟩⟩,
   .regular ⟨.polynomial 19,[58, 16, 47, 90, 57, 88, 35],⟨areaIndex (3,8,9),true,(8497/62500)⟩⟩, .regular ⟨.polynomial 20,[79, 1, 62, 97, 78, 89, 30],⟨areaIndex (0,3,8),true,(2964/15625)⟩⟩,
   .regular ⟨.polynomial 21,[83, 84, 69, 97, 78, 93, 38],⟨areaIndex (1,2,7),true,(64283/500000)⟩⟩, .regular ⟨.polynomial 22,[96, 74, 7, 101, 91, 83, 41],⟨areaIndex (1,4,6),true,(52683/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(52683/500000)⟩, ⟨areaIndex (1,2,7),true,(64283/500000)⟩, ⟨areaIndex (0,3,8),true,(2964/15625)⟩,
   ⟨areaIndex (3,8,9),true,(8497/62500)⟩, ⟨areaIndex (0,5,8),true,(40479/250000)⟩, ⟨areaIndex (1,6,9),true,(164357/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(120231/1000000)⟩, ⟨areaIndex (0,3,6),true,(32777/250000)⟩, ⟨areaIndex (2,4,8),true,(41091/250000)⟩,
   ⟨areaIndex (0,4,7),true,(47879/200000)⟩, ⟨areaIndex (2,5,7),true,(267519/1000000)⟩, ⟨areaIndex (0,2,7),true,(203587/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[73, 101, 94, 1, 97, 80, 43],⟨areaIndex (1,4,7),true,(47009/250000)⟩⟩, .regular ⟨.polynomial 24,[71, 102, 3, 2, 97, 81, 44],⟨areaIndex (1,7,8),true,(16457/100000)⟩⟩,
   .regular ⟨.polynomial 25,[104, 10, 77, 99, 8, 14, 47],⟨areaIndex (2,4,6),true,(235999/1000000)⟩⟩, .regular ⟨.polynomial 26,[55, 100, 89, 71, 22, 70, 30],⟨areaIndex (0,5,7),true,(63911/200000)⟩⟩,
   .regular ⟨.polynomial 27,[52, 101, 22, 71, 90, 12, 31],⟨areaIndex (0,7,8),true,(215789/1000000)⟩⟩, .regular ⟨.polynomial 28,[53, 78, 8, 72, 64, 13, 32],⟨areaIndex (3,7,8),true,(12329/100000)⟩⟩,
   .regular ⟨.polynomial 29,[56, 74, 58, 3, 60, 73, 33],⟨areaIndex (5,6,7),true,(14339/62500)⟩⟩, .regular ⟨.polynomial 30,[55, 4, 56, 74, 57, 15, 34],⟨areaIndex (6,7,8),true,(144583/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[112, 70, 100, 89, 108, 73, 49],⟨areaIndex (1,4,8),true,(129207/1000000)⟩⟩, .regular ⟨.polynomial 32,[106, 71, 101, 81, 105, 74, 50],⟨areaIndex (2,4,8),true,(33297/200000)⟩⟩,
   .regular ⟨.polynomial 33,[71, 1, 86, 74, 88, 67, 45],⟨areaIndex (4,8,9),true,(52517/500000)⟩⟩, .regular ⟨.polynomial 34,[116, 63, 91, 30, 112, 72, 42],⟨areaIndex (0,3,7),true,(14547/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(14547/100000)⟩, ⟨areaIndex (4,8,9),true,(52517/500000)⟩, ⟨areaIndex (2,4,8),true,(33297/200000)⟩,
   ⟨areaIndex (1,4,8),true,(129207/1000000)⟩, ⟨areaIndex (6,7,8),true,(144583/1000000)⟩, ⟨areaIndex (5,6,7),true,(14339/62500)⟩,
   ⟨areaIndex (3,7,8),true,(12329/100000)⟩, ⟨areaIndex (0,7,8),true,(215789/1000000)⟩, ⟨areaIndex (0,5,7),true,(63911/200000)⟩,
   ⟨areaIndex (2,4,6),true,(235999/1000000)⟩, ⟨areaIndex (1,7,8),true,(16457/100000)⟩, ⟨areaIndex (1,4,7),true,(47009/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[85, 64, 79, 73, 83, 68, 38],⟨areaIndex (3,4,7),true,(3233/31250)⟩⟩, .regular ⟨.polynomial 36,[115, 20, 28],⟨areaIndex (0,1,3),true,(175381/500000)⟩⟩,
   .regular ⟨.polynomial 37,[116, 31, 14],⟨areaIndex (0,1,4),true,(336307/1000000)⟩⟩, .regular ⟨.polynomial 38,[117, 104, 28],⟨areaIndex (0,1,7),true,(72303/250000)⟩⟩,
   .regular ⟨.polynomial 39,[118, 22, 91],⟨areaIndex (0,1,8),true,(306231/1000000)⟩⟩, .regular ⟨.polynomial 40,[119, 105, 22],⟨areaIndex (0,1,9),true,(350357/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[29, 6, 89],⟨areaIndex (0,2,3),true,(442057/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 105, 78],⟨areaIndex (0,3,9),true,(33147/100000)⟩⟩,
   .regular ⟨.polynomial 43,[112, 24, 77],⟨areaIndex (0,4,5),true,(86979/250000)⟩⟩, .regular ⟨.polynomial 44,[30, 107, 76],⟨areaIndex (0,4,9),true,(85079/200000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 108, 74],⟨areaIndex (0,5,9),true,(101111/200000)⟩⟩, .regular ⟨.polynomial 46,[18, 109, 71],⟨areaIndex (0,8,9),true,(401789/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(401789/1000000)⟩, ⟨areaIndex (0,5,9),true,(101111/200000)⟩, ⟨areaIndex (0,4,9),true,(85079/200000)⟩,
   ⟨areaIndex (0,4,5),true,(86979/250000)⟩, ⟨areaIndex (0,3,9),true,(33147/100000)⟩, ⟨areaIndex (0,2,3),true,(442057/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(350357/1000000)⟩, ⟨areaIndex (0,1,8),true,(306231/1000000)⟩, ⟨areaIndex (0,1,7),true,(72303/250000)⟩,
   ⟨areaIndex (0,1,4),true,(336307/1000000)⟩, ⟨areaIndex (0,1,3),true,(175381/500000)⟩, ⟨areaIndex (3,4,7),true,(3233/31250)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[25, 104, 95],⟨areaIndex (1,2,3),true,(157283/500000)⟩⟩, .regular ⟨.polynomial 48,[16, 102, 82],⟨areaIndex (1,4,5),true,(478447/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 100, 74],⟨areaIndex (1,8,9),true,(35057/100000)⟩⟩, .regular ⟨.polynomial 50,[98, 94, 14],⟨areaIndex (2,3,4),true,(18091/62500)⟩⟩,
   .regular ⟨.polynomial 51,[90, 22, 81],⟨areaIndex (3,5,7),true,(30929/100000)⟩⟩, .regular ⟨.polynomial 52,[91, 32, 80],⟨areaIndex (3,5,9),true,(10061/31250)⟩⟩,
   .regular ⟨.polynomial 53,[22, 80, 78],⟨areaIndex (6,8,9),true,(330583/1000000)⟩⟩, .support 54 ⟨areaIndex (6,8,9), areaIndex (2,8,9), areaIndex (2,6,8), (1023/1000)⟩ [0, 56] ⟨areaIndex (2,6,8),true,(34701/200000)⟩,
   .regular ⟨.polynomial 55,[7],⟨areaIndex (1,2,5),true,(157283/500000)⟩⟩, .regular ⟨.polynomial 56,[12],⟨areaIndex (0,2,5),true,(86979/250000)⟩⟩,
   .regular ⟨.polynomial 57,[99],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 58,[7],⟨areaIndex (2,4,5),false,(44409/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(44409/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(86979/250000)⟩,
   ⟨areaIndex (1,2,5),true,(157283/500000)⟩, ⟨areaIndex (2,6,8),true,(34701/200000)⟩, ⟨areaIndex (6,8,9),true,(330583/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(10061/31250)⟩, ⟨areaIndex (3,5,7),true,(30929/100000)⟩, ⟨areaIndex (2,3,4),true,(18091/62500)⟩,
   ⟨areaIndex (1,8,9),true,(35057/100000)⟩, ⟨areaIndex (1,4,5),true,(478447/1000000)⟩, ⟨areaIndex (1,2,3),true,(157283/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 6,4,5, true⟩,[82, 36, 53, 138, 75, 69],⟨areaIndex (4,5,6),false,(116247/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,3, false⟩,[82, 112, 43, 139, 23, 116],⟨areaIndex (1,3,6),true,(71743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,4, false⟩,[83, 113, 44, 140, 23, 29],⟨areaIndex (1,4,6),true,(109189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,9, false⟩,[84, 114, 45, 141, 21, 12],⟨areaIndex (1,6,9),true,(164407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[85, 115, 46, 142, 28, 120, 34],⟨areaIndex (3,6,7),true,(112411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,5,9, false⟩,[86, 116, 47, 143, 79, 72, 92],⟨areaIndex (5,6,9),false,(345419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, false⟩,[87, 117, 48, 144, 79, 72],⟨areaIndex (6,8,9),false,(261033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,3, true⟩,[87, 3, 131, 145, 29, 23],⟨areaIndex (0,3,6),true,(133927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,4, true⟩,[88, 4, 132, 146, 29, 22],⟨areaIndex (0,4,6),true,(18691/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,8, true⟩,[89, 5, 133, 147, 28, 21],⟨areaIndex (0,6,8),true,(13899/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,3,9, false⟩,[90, 6, 134, 148, 86, 80],⟨areaIndex (3,6,9),false,(443893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,4,8, false⟩,[91, 7, 135, 149, 139, 38, 36],⟨areaIndex (4,6,8),true,(10247/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(10247/100000)⟩, ⟨areaIndex (3,6,9),false,(443893/1000000)⟩, ⟨areaIndex (0,6,8),true,(13899/100000)⟩,
   ⟨areaIndex (0,4,6),true,(18691/125000)⟩, ⟨areaIndex (0,3,6),true,(133927/1000000)⟩, ⟨areaIndex (6,8,9),false,(261033/500000)⟩,
   ⟨areaIndex (5,6,9),false,(345419/500000)⟩, ⟨areaIndex (3,6,7),true,(112411/1000000)⟩, ⟨areaIndex (1,6,9),true,(164407/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(109189/1000000)⟩, ⟨areaIndex (1,3,6),true,(71743/500000)⟩, ⟨areaIndex (4,5,6),false,(116247/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 6,5,8, true⟩,[92, 8, 136, 150, 52, 125, 99],⟨areaIndex (5,6,8),true,(148961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[89, 108, 135, 37, 155, 24, 132],⟨areaIndex (1,2,7),true,(2021/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,9, false⟩,[90, 109, 136, 38, 32, 128],⟨areaIndex (1,7,9),true,(25809/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[90, 108, 55, 143, 37, 133, 132],⟨areaIndex (1,3,8),true,(364909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[91, 109, 56, 144, 36, 51, 68],⟨areaIndex (1,7,8),true,(221561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[92, 110, 57, 145, 64, 120, 63],⟨areaIndex (2,7,8),true,(16827/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[90, 125, 134, 4, 39, 151, 148],⟨areaIndex (0,4,7),true,(287923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[91, 126, 135, 5, 46, 45, 119],⟨areaIndex (4,7,8),true,(107699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[90, 115, 5, 136, 39, 58, 32],⟨areaIndex (0,7,8),true,(249973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[87, 105, 6, 4, 139, 121, 120],⟨areaIndex (3,4,7),true,(121801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[87, 0, 125, 129, 39, 155],⟨areaIndex (0,2,7),true,(2139/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[88, 1, 126, 130, 26, 140, 33],⟨areaIndex (1,5,7),true,(21199/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(21199/50000)⟩, ⟨areaIndex (0,2,7),true,(2139/10000)⟩, ⟨areaIndex (3,4,7),true,(121801/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(249973/1000000)⟩, ⟨areaIndex (4,7,8),true,(107699/1000000)⟩, ⟨areaIndex (0,4,7),true,(287923/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(16827/125000)⟩, ⟨areaIndex (1,7,8),true,(221561/1000000)⟩, ⟨areaIndex (1,3,8),true,(364909/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(25809/250000)⟩, ⟨areaIndex (1,2,7),true,(2021/15625)⟩, ⟨areaIndex (5,6,8),true,(148961/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[89, 2, 127, 131, 25, 125],⟨areaIndex (3,5,7),false,(10023/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[88, 116, 127, 128, 27, 40, 38],⟨areaIndex (0,5,7),true,(47683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[89, 117, 128, 129, 30, 14, 31],⟨areaIndex (6,7,8),true,(33227/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,6, true⟩,[88, 111, 129, 9, 147, 138, 23],⟨areaIndex (1,6,7),true,(4511/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[89, 112, 130, 10, 36, 128, 127],⟨areaIndex (3,4,7),true,(130587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[18, 115, 124, 24, 40, 149, 148],⟨areaIndex (1,2,7),true,(6971/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[29, 17, 18, 123, 1, 37, 25],⟨areaIndex (3,7,8),true,(75889/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,9, true⟩,[30, 18, 19, 124, 130, 37, 127],⟨areaIndex (3,8,9),true,(40781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,5,6, true⟩,[26, 118, 120, 61, 26],⟨areaIndex (5,6,7),false,(252419/500000)⟩⟩, .regular ⟨.polynomial 59,[15, 122],⟨areaIndex (2,3,5),true,(367233/500000)⟩⟩,
   .regular ⟨.polynomial 60,[172, 26, 32],⟨areaIndex (0,1,3),true,(370413/1000000)⟩⟩, .regular ⟨.polynomial 61,[173, 26, 32],⟨areaIndex (0,1,4),true,(351717/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(351717/1000000)⟩, ⟨areaIndex (0,1,3),true,(370413/1000000)⟩, ⟨areaIndex (2,3,5),true,(367233/500000)⟩,
   ⟨areaIndex (5,6,7),false,(252419/500000)⟩, ⟨areaIndex (3,8,9),true,(40781/250000)⟩, ⟨areaIndex (3,7,8),true,(75889/500000)⟩,
   ⟨areaIndex (1,2,7),true,(6971/50000)⟩, ⟨areaIndex (3,4,7),true,(130587/1000000)⟩, ⟨areaIndex (1,6,7),true,(4511/40000)⟩,
   ⟨areaIndex (6,7,8),true,(33227/200000)⟩, ⟨areaIndex (0,5,7),true,(47683/125000)⟩, ⟨areaIndex (3,5,7),false,(10023/20000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[174, 161, 8],⟨areaIndex (0,1,7),true,(11951/40000)⟩⟩, .regular ⟨.polynomial 0,[175, 27, 148],⟨areaIndex (0,1,8),true,(32499/100000)⟩⟩,
   .regular ⟨.polynomial 1,[176, 162, 34],⟨areaIndex (0,1,9),true,(350407/1000000)⟩⟩, .regular ⟨.polynomial 63,[16, 63, 146],⟨areaIndex (0,2,3),true,(45237/100000)⟩⟩,
   .regular ⟨.polynomial 3,[21, 162, 131],⟨areaIndex (0,4,9),true,(473923/1000000)⟩⟩, .regular ⟨.polynomial 4,[15, 163, 129],⟨areaIndex (0,5,9),true,(70933/125000)⟩⟩,
   .regular ⟨.polynomial 5,[21, 164, 126],⟨areaIndex (0,8,9),true,(435973/1000000)⟩⟩, .regular ⟨.polynomial 64,[13, 159, 150],⟨areaIndex (1,2,3),true,(16271/50000)⟩⟩,
   .regular ⟨.polynomial 65,[28, 157, 142],⟨areaIndex (1,3,5),true,(714149/1000000)⟩⟩, .regular ⟨.polynomial 66,[161, 30, 140],⟨areaIndex (1,3,9),true,(72309/250000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 31, 134],⟨areaIndex (1,5,9),true,(77527/125000)⟩⟩, .regular ⟨.polynomial 68,[154, 150, 18],⟨areaIndex (2,3,4),true,(316587/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(316587/1000000)⟩, ⟨areaIndex (1,5,9),true,(77527/125000)⟩, ⟨areaIndex (1,3,9),true,(72309/250000)⟩,
   ⟨areaIndex (1,3,5),true,(714149/1000000)⟩, ⟨areaIndex (1,2,3),true,(16271/50000)⟩, ⟨areaIndex (0,8,9),true,(435973/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(70933/125000)⟩, ⟨areaIndex (0,4,9),true,(473923/1000000)⟩, ⟨areaIndex (0,2,3),true,(45237/100000)⟩,
   ⟨areaIndex (0,1,9),true,(350407/1000000)⟩, ⟨areaIndex (0,1,8),true,(32499/100000)⟩, ⟨areaIndex (0,1,7),true,(11951/40000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 69,[146, 17, 137],⟨areaIndex (3,5,7),true,(168889/500000)⟩⟩, .regular ⟨.polynomial 70,[147, 17, 136],⟨areaIndex (3,5,9),true,(87281/250000)⟩⟩,
   .regular ⟨.polynomial 71,[45, 145, 136],⟨areaIndex (3,6,9),true,(298411/1000000)⟩⟩, .regular ⟨.polynomial 72,[144, 31, 140],⟨areaIndex (4,5,7),true,(293699/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[25, 138, 136],⟨areaIndex (6,8,9),true,(70427/200000)⟩⟩, .regular ⟨.polynomial 6,[17, 177, 191, 12, 133],⟨areaIndex (0,4,6),true,(162079/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[192, 11, 16, 178, 134],⟨areaIndex (0,6,8),true,(149383/1000000)⟩⟩, .regular ⟨.polynomial 8,[20, 166, 193, 39, 136],⟨areaIndex (1,3,6),true,(6899/40000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 40, 18, 172, 139],⟨areaIndex (1,7,8),true,(56763/250000)⟩⟩, .regular ⟨.polynomial 10,[195, 0, 20, 168, 138],⟨areaIndex (1,6,7),true,(15417/125000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 161, 191, 165, 123],⟨areaIndex (0,2,7),true,(43219/200000)⟩⟩, .regular ⟨.polynomial 75,[15, 163, 62, 11, 60],⟨areaIndex (1,2,4),true,(311801/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(311801/1000000)⟩, ⟨areaIndex (0,2,7),true,(43219/200000)⟩, ⟨areaIndex (1,6,7),true,(15417/125000)⟩,
   ⟨areaIndex (1,7,8),true,(56763/250000)⟩, ⟨areaIndex (1,3,6),true,(6899/40000)⟩, ⟨areaIndex (0,6,8),true,(149383/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(162079/1000000)⟩, ⟨areaIndex (6,8,9),true,(70427/200000)⟩, ⟨areaIndex (4,5,7),true,(293699/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(298411/1000000)⟩, ⟨areaIndex (3,5,9),true,(87281/250000)⟩, ⟨areaIndex (3,5,7),true,(168889/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[26, 163, 167, 164, 125],⟨areaIndex (2,5,7),true,(276131/1000000)⟩⟩, .regular ⟨.polynomial 76,[194, 162, 76, 13, 61],⟨areaIndex (0,3,4),true,(114353/500000)⟩⟩,
   .regular ⟨.polynomial 16,[200, 11, 186, 6, 120],⟨areaIndex (0,3,6),true,(152191/1000000)⟩⟩, .regular ⟨.polynomial 77,[201, 51, 9, 174, 122],⟨areaIndex (1,4,6),true,(116883/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[202, 11, 188, 175, 123],⟨areaIndex (1,6,9),true,(19667/100000)⟩⟩, .regular ⟨.polynomial 18,[27, 158, 193, 178, 133],⟨areaIndex (0,5,8),true,(175829/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[19, 152, 1, 154, 60],⟨areaIndex (1,7,9),true,(6873/62500)⟩⟩, .regular ⟨.polynomial 79,[7, 1, 171, 29, 70, 195, 136],⟨areaIndex (0,2,8),true,(36891/100000)⟩⟩,
   .regular ⟨.polynomial 80,[20, 2, 169, 0, 34, 196, 68],⟨areaIndex (0,3,8),true,(222757/1000000)⟩⟩, .regular ⟨.polynomial 21,[25, 191, 176, 30, 185, 200, 145],⟨areaIndex (1,2,7),true,(73947/500000)⟩⟩,
   .regular ⟨.polynomial 25,[208, 96, 181, 203, 15, 10, 151],⟨areaIndex (2,4,6),true,(36073/125000)⟩⟩, .regular ⟨.polynomial 30,[155, 0, 18, 174, 157, 97, 134],⟨areaIndex (6,7,8),true,(17179/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(17179/100000)⟩, ⟨areaIndex (2,4,6),true,(36073/125000)⟩, ⟨areaIndex (1,2,7),true,(73947/500000)⟩,
   ⟨areaIndex (0,3,8),true,(222757/1000000)⟩, ⟨areaIndex (0,2,8),true,(36891/100000)⟩, ⟨areaIndex (1,7,9),true,(6873/62500)⟩,
   ⟨areaIndex (0,5,8),true,(175829/1000000)⟩, ⟨areaIndex (1,6,9),true,(19667/100000)⟩, ⟨areaIndex (1,4,6),true,(116883/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(152191/1000000)⟩, ⟨areaIndex (0,3,4),true,(114353/500000)⟩, ⟨areaIndex (2,5,7),true,(276131/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[36, 170, 200, 27, 34, 173, 149],⟨areaIndex (1,4,8),true,(29393/200000)⟩⟩, .regular ⟨.polynomial 81,[212, 168, 31, 189, 34, 24, 140],⟨areaIndex (0,3,7),true,(94273/500000)⟩⟩,
   .regular ⟨.polynomial 82,[212, 43, 185, 0, 19, 190, 155],⟨areaIndex (3,6,7),true,(7179/62500)⟩⟩, .regular ⟨.polynomial 83,[31, 23, 30, 178, 78, 46, 76],⟨areaIndex (1,4,7),true,(223891/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 3, 29, 176, 30, 169, 147],⟨areaIndex (4,8,9),true,(137237/1000000)⟩⟩, .regular ⟨.polynomial 34,[42, 165, 193, 35, 40, 27, 144],⟨areaIndex (0,3,7),true,(50217/250000)⟩⟩,
   .regular ⟨.polynomial 84,[220, 66, 18, 23, 211, 189, 160],⟨areaIndex (2,6,8),true,(202367/1000000)⟩⟩, .regular ⟨.polynomial 85,[31, 167, 180, 181, 183, 174, 80],⟨areaIndex (4,7,9),true,(49863/500000)⟩⟩,
   .regular ⟨.polynomial 36,[218, 17, 24],⟨areaIndex (0,1,3),true,(208833/500000)⟩⟩, .regular ⟨.polynomial 37,[219, 27, 17],⟨areaIndex (0,1,4),true,(185981/500000)⟩⟩,
   .regular ⟨.polynomial 38,[220, 207, 24],⟨areaIndex (0,1,7),true,(38667/125000)⟩⟩, .regular ⟨.polynomial 39,[221, 28, 194],⟨areaIndex (0,1,8),true,(335383/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(335383/1000000)⟩, ⟨areaIndex (0,1,7),true,(38667/125000)⟩, ⟨areaIndex (0,1,4),true,(185981/500000)⟩,
   ⟨areaIndex (0,1,3),true,(208833/500000)⟩, ⟨areaIndex (4,7,9),true,(49863/500000)⟩, ⟨areaIndex (2,6,8),true,(202367/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(50217/250000)⟩, ⟨areaIndex (4,8,9),true,(137237/1000000)⟩, ⟨areaIndex (1,4,7),true,(223891/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(7179/62500)⟩, ⟨areaIndex (0,3,7),true,(94273/500000)⟩, ⟨areaIndex (1,4,8),true,(29393/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[222, 208, 19],⟨areaIndex (0,1,9),true,(38267/100000)⟩⟩, .regular ⟨.polynomial 41,[26, 7, 192],⟨areaIndex (0,2,3),true,(509963/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 208, 181],⟨areaIndex (0,3,9),true,(96717/250000)⟩⟩, .regular ⟨.polynomial 43,[215, 21, 180],⟨areaIndex (0,4,5),true,(361829/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[69, 210, 8],⟨areaIndex (0,4,9),true,(480649/1000000)⟩⟩, .regular ⟨.polynomial 86,[148, 213, 82],⟨areaIndex (0,8,9),false,(319779/500000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 206, 197],⟨areaIndex (1,2,3),true,(166947/500000)⟩⟩, .regular ⟨.polynomial 48,[18, 204, 184],⟨areaIndex (1,4,5),true,(99241/200000)⟩⟩,
   .regular ⟨.polynomial 87,[16, 25, 12],⟨areaIndex (1,4,9),true,(86717/200000)⟩⟩, .regular ⟨.polynomial 88,[69, 26, 181],⟨areaIndex (1,5,9),true,(156737/250000)⟩⟩,
   .regular ⟨.polynomial 89,[19, 189, 180],⟨areaIndex (3,6,9),true,(4701/15625)⟩⟩, .regular ⟨.polynomial 53,[23, 181, 179],⟨areaIndex (6,8,9),true,(35779/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (6,8,9),true,(35779/100000)⟩, ⟨areaIndex (3,6,9),true,(4701/15625)⟩, ⟨areaIndex (1,5,9),true,(156737/250000)⟩,
   ⟨areaIndex (1,4,9),true,(86717/200000)⟩, ⟨areaIndex (1,4,5),true,(99241/200000)⟩, ⟨areaIndex (1,2,3),true,(166947/500000)⟩,
   ⟨areaIndex (0,8,9),false,(319779/500000)⟩, ⟨areaIndex (0,4,9),true,(480649/1000000)⟩, ⟨areaIndex (0,4,5),true,(361829/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(96717/250000)⟩, ⟨areaIndex (0,2,3),true,(509963/1000000)⟩, ⟨areaIndex (0,1,9),true,(38267/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 55,[5],⟨areaIndex (1,2,5),true,(166947/500000)⟩⟩, .regular ⟨.polynomial 56,[9],⟨areaIndex (0,2,5),true,(361829/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[50],⟨areaIndex (2,4,5),false,(683413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,4,5, true⟩,[181, 35, 45, 237, 174, 168],⟨areaIndex (4,5,6),false,(579371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,3, false⟩,[181, 211, 45, 238, 19, 84],⟨areaIndex (1,3,6),true,(91779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,4, false⟩,[182, 212, 46, 239, 19, 28],⟨areaIndex (1,4,6),true,(60859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[183, 213, 47, 240, 19, 45],⟨areaIndex (1,6,7),true,(125813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[184, 214, 48, 241, 44, 33, 85],⟨areaIndex (2,6,7),true,(15873/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[185, 215, 49, 242, 26, 220, 73],⟨areaIndex (3,6,7),true,(16511/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, false⟩,[186, 216, 50, 243, 15, 171],⟨areaIndex (6,8,9),false,(257573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,3, true⟩,[186, 41, 230, 244, 25, 19],⟨areaIndex (0,3,6),true,(9871/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,4, true⟩,[187, 42, 231, 245, 25, 18],⟨areaIndex (0,4,6),true,(83687/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(83687/500000)⟩, ⟨areaIndex (0,3,6),true,(9871/62500)⟩, ⟨areaIndex (6,8,9),false,(257573/500000)⟩,
   ⟨areaIndex (3,6,7),true,(16511/125000)⟩, ⟨areaIndex (2,6,7),true,(15873/100000)⟩, ⟨areaIndex (1,6,7),true,(125813/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(60859/500000)⟩, ⟨areaIndex (1,3,6),true,(91779/500000)⟩, ⟨areaIndex (4,5,6),false,(579371/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(683413/1000000)⟩, ⟨areaIndex (0,2,5),true,(361829/1000000)⟩, ⟨areaIndex (1,2,5),true,(166947/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 6,0,8, true⟩,[188, 43, 232, 246, 24, 65],⟨areaIndex (0,6,8),true,(151423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,4,8, false⟩,[189, 44, 233, 247, 237, 36, 32],⟨areaIndex (4,6,8),true,(112277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,5,8, true⟩,[190, 45, 234, 248, 44, 223, 197],⟨areaIndex (5,6,8),true,(159431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[186, 204, 45, 239, 30, 229, 66],⟨areaIndex (1,3,8),true,(190939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[187, 205, 46, 240, 29, 36, 88],⟨areaIndex (1,7,8),true,(265569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[188, 206, 47, 241, 28, 20, 19],⟨areaIndex (1,8,9),true,(432377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[189, 207, 48, 242, 55, 217, 53],⟨areaIndex (2,7,8),true,(137699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[25, 199, 237, 94, 30, 1],⟨areaIndex (1,7,9),true,(59259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[186, 211, 0, 232, 34, 54, 27],⟨areaIndex (0,4,7),true,(301193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[187, 212, 1, 233, 33, 48, 74],⟨areaIndex (0,7,8),true,(282523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[183, 89, 221, 225, 32, 251],⟨areaIndex (0,2,7),true,(3568/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[184, 90, 222, 226, 22, 74, 27],⟨areaIndex (1,5,7),true,(449363/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(449363/1000000)⟩, ⟨areaIndex (0,2,7),true,(3568/15625)⟩, ⟨areaIndex (0,7,8),true,(282523/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(301193/1000000)⟩, ⟨areaIndex (1,7,9),true,(59259/500000)⟩, ⟨areaIndex (2,7,8),true,(137699/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(432377/1000000)⟩, ⟨areaIndex (1,7,8),true,(265569/1000000)⟩, ⟨areaIndex (1,3,8),true,(190939/500000)⟩,
   ⟨areaIndex (5,6,8),true,(159431/1000000)⟩, ⟨areaIndex (4,6,8),true,(112277/1000000)⟩, ⟨areaIndex (0,6,8),true,(151423/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[183, 40, 222, 223, 22, 32, 78],⟨areaIndex (0,5,7),true,(50699/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[184, 41, 223, 224, 42, 11, 25],⟨areaIndex (6,7,8),true,(185087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[183, 206, 224, 7, 74, 222, 221],⟨areaIndex (3,4,7),true,(135777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[23, 12, 13, 216, 226, 62, 19],⟨areaIndex (2,7,8),true,(869/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[24, 13, 14, 217, 1, 75, 19],⟨areaIndex (3,7,8),true,(43241/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,9, true⟩,[25, 14, 15, 218, 224, 75, 30],⟨areaIndex (3,8,9),true,(22/125)⟩⟩,
   .regular ⟨.polynomial 59,[2, 215],⟨areaIndex (2,3,5),true,(73889/100000)⟩⟩, .regular ⟨.polynomial 60,[265, 20, 26],⟨areaIndex (0,1,3),true,(217247/500000)⟩⟩,
   .regular ⟨.polynomial 61,[266, 20, 26],⟨areaIndex (0,1,4),true,(95523/250000)⟩⟩, .regular ⟨.polynomial 62,[267, 254, 26],⟨areaIndex (0,1,7),true,(311813/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[268, 21, 241],⟨areaIndex (0,1,8),true,(337423/1000000)⟩⟩, .regular ⟨.polynomial 63,[12, 53, 238],⟨areaIndex (0,2,3),true,(26111/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(26111/50000)⟩, ⟨areaIndex (0,1,8),true,(337423/1000000)⟩, ⟨areaIndex (0,1,7),true,(311813/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(95523/250000)⟩, ⟨areaIndex (0,1,3),true,(217247/500000)⟩, ⟨areaIndex (2,3,5),true,(73889/100000)⟩,
   ⟨areaIndex (3,8,9),true,(22/125)⟩, ⟨areaIndex (3,7,8),true,(43241/250000)⟩, ⟨areaIndex (2,7,8),true,(869/6250)⟩,
   ⟨areaIndex (3,4,7),true,(135777/1000000)⟩, ⟨areaIndex (6,7,8),true,(185087/1000000)⟩, ⟨areaIndex (0,5,7),true,(50699/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 3,[15, 254, 52],⟨areaIndex (0,4,9),true,(493919/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 255, 221],⟨areaIndex (0,5,9),true,(73949/125000)⟩⟩,
   .regular ⟨.polynomial 5,[16, 256, 218],⟨areaIndex (0,8,9),true,(468523/1000000)⟩⟩, .regular ⟨.polynomial 65,[23, 248, 233],⟨areaIndex (1,3,5),true,(365559/500000)⟩⟩,
   .regular ⟨.polynomial 66,[252, 20, 231],⟨areaIndex (1,3,9),true,(152259/500000)⟩⟩, .regular ⟨.polynomial 67,[17, 21, 225],⟨areaIndex (1,5,9),true,(660881/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[25, 22, 222],⟨areaIndex (1,8,9),true,(477087/1000000)⟩⟩, .regular ⟨.polynomial 68,[246, 242, 16],⟨areaIndex (2,3,4),true,(321777/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[16, 242, 224],⟨areaIndex (2,8,9),true,(4063/12500)⟩⟩, .regular ⟨.polynomial 69,[239, 16, 230],⟨areaIndex (3,5,7),true,(89741/250000)⟩⟩,
   .regular ⟨.polynomial 70,[240, 16, 229],⟨areaIndex (3,5,9),true,(181/500)⟩⟩, .regular ⟨.polynomial 71,[38, 238, 229],⟨areaIndex (3,6,9),true,(39761/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(39761/125000)⟩, ⟨areaIndex (3,5,9),true,(181/500)⟩, ⟨areaIndex (3,5,7),true,(89741/250000)⟩,
   ⟨areaIndex (2,8,9),true,(4063/12500)⟩, ⟨areaIndex (2,3,4),true,(321777/1000000)⟩, ⟨areaIndex (1,8,9),true,(477087/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(660881/1000000)⟩, ⟨areaIndex (1,3,9),true,(152259/500000)⟩, ⟨areaIndex (1,3,5),true,(365559/500000)⟩,
   ⟨areaIndex (0,8,9),true,(468523/1000000)⟩, ⟨areaIndex (0,5,9),true,(73949/125000)⟩, ⟨areaIndex (0,4,9),true,(493919/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 73,[22, 230, 228],⟨areaIndex (6,8,9),true,(371087/1000000)⟩⟩, .regular ⟨.polynomial 6,[16, 269, 283, 12, 225],⟨areaIndex (0,4,6),true,(2687/15625)⟩⟩,
   .regular ⟨.polynomial 74,[284, 11, 15, 270, 226],⟨areaIndex (0,6,8),true,(158213/1000000)⟩⟩, .regular ⟨.polynomial 8,[19, 258, 285, 35, 228],⟨areaIndex (1,3,6),true,(95743/500000)⟩⟩,
   .regular ⟨.polynomial 10,[286, 35, 18, 259, 229],⟨areaIndex (1,6,7),true,(135429/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 252, 282, 256, 214],⟨areaIndex (0,2,7),true,(230961/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 253, 257, 254, 215],⟨areaIndex (2,5,7),true,(277073/1000000)⟩⟩, .regular ⟨.polynomial 92,[11, 9, 258, 252, 152],⟨areaIndex (3,4,7),true,(27377/200000)⟩⟩,
   .regular ⟨.polynomial 76,[285, 253, 64, 12, 53],⟨areaIndex (0,3,4),true,(123489/500000)⟩⟩, .regular ⟨.polynomial 16,[291, 9, 277, 5, 211],⟨areaIndex (0,3,6),true,(32939/200000)⟩⟩,
   .regular ⟨.polynomial 77,[292, 44, 8, 265, 213],⟨areaIndex (1,4,6),true,(25117/200000)⟩⟩, .regular ⟨.polynomial 17,[293, 10, 279, 266, 214],⟨areaIndex (1,6,9),true,(205043/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(205043/1000000)⟩, ⟨areaIndex (1,4,6),true,(25117/200000)⟩, ⟨areaIndex (0,3,6),true,(32939/200000)⟩,
   ⟨areaIndex (0,3,4),true,(123489/500000)⟩, ⟨areaIndex (3,4,7),true,(27377/200000)⟩, ⟨areaIndex (2,5,7),true,(277073/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(230961/1000000)⟩, ⟨areaIndex (1,6,7),true,(135429/1000000)⟩, ⟨areaIndex (1,3,6),true,(95743/500000)⟩,
   ⟨areaIndex (0,6,8),true,(158213/1000000)⟩, ⟨areaIndex (0,4,6),true,(2687/15625)⟩, ⟨areaIndex (6,8,9),true,(371087/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 93,[87, 243, 21, 254, 216],⟨areaIndex (0,5,8),true,(90739/500000)⟩⟩, .regular ⟨.polynomial 94,[72, 16, 22, 276, 223],⟨areaIndex (0,2,9),true,(244199/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[73, 242, 280, 19, 68],⟨areaIndex (1,7,9),true,(125019/1000000)⟩⟩, .regular ⟨.polynomial 96,[68, 2, 32, 28, 62, 90, 230],⟨areaIndex (0,2,8),true,(77621/200000)⟩⟩,
   .regular ⟨.polynomial 80,[20, 3, 261, 0, 33, 288, 61],⟨areaIndex (0,3,8),true,(23881/100000)⟩⟩, .regular ⟨.polynomial 21,[70, 283, 268, 76, 277, 3, 237],⟨areaIndex (1,2,7),true,(78799/500000)⟩⟩,
   .regular ⟨.polynomial 97,[26, 284, 20, 77, 278, 28, 238],⟨areaIndex (1,5,7),true,(91851/200000)⟩⟩, .regular ⟨.polynomial 98,[23, 0, 264, 1, 267, 279, 164],⟨areaIndex (1,4,7),true,(118409/500000)⟩⟩,
   .regular ⟨.polynomial 31,[35, 262, 292, 28, 33, 265, 241],⟨areaIndex (1,4,8),true,(153281/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 0, 27, 265, 28, 258, 236],⟨areaIndex (4,8,9),true,(146711/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[38, 254, 282, 32, 36, 23, 233],⟨areaIndex (0,3,7),true,(27307/125000)⟩⟩, .regular ⟨.polynomial 85,[27, 255, 268, 269, 271, 262, 168],⟨areaIndex (4,7,9),true,(50129/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(50129/500000)⟩, ⟨areaIndex (0,3,7),true,(27307/125000)⟩, ⟨areaIndex (4,8,9),true,(146711/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(153281/1000000)⟩, ⟨areaIndex (1,4,7),true,(118409/500000)⟩, ⟨areaIndex (1,5,7),true,(91851/200000)⟩,
   ⟨areaIndex (1,2,7),true,(78799/500000)⟩, ⟨areaIndex (0,3,8),true,(23881/100000)⟩, ⟨areaIndex (0,2,8),true,(77621/200000)⟩,
   ⟨areaIndex (1,7,9),true,(125019/1000000)⟩, ⟨areaIndex (0,2,9),true,(244199/1000000)⟩, ⟨areaIndex (0,5,8),true,(90739/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 36,[306, 14, 20],⟨areaIndex (0,1,3),true,(449181/1000000)⟩⟩, .regular ⟨.polynomial 37,[307, 23, 14],⟨areaIndex (0,1,4),true,(390553/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[308, 295, 21],⟨areaIndex (0,1,7),true,(321429/1000000)⟩⟩, .regular ⟨.polynomial 39,[309, 24, 282],⟨areaIndex (0,1,8),true,(344213/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[310, 296, 16],⟨areaIndex (0,1,9),true,(391043/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 295, 268],⟨areaIndex (0,3,9),true,(50557/125000)⟩⟩,
   .regular ⟨.polynomial 43,[302, 17, 267],⟨areaIndex (0,4,5),true,(183739/500000)⟩⟩, .regular ⟨.polynomial 44,[58, 297, 7],⟨areaIndex (0,4,9),true,(494451/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[235, 300, 70],⟨areaIndex (0,8,9),false,(316319/500000)⟩⟩, .regular ⟨.polynomial 47,[15, 293, 284],⟨areaIndex (1,2,3),true,(171799/500000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 291, 271],⟨areaIndex (1,4,5),true,(502521/1000000)⟩⟩, .regular ⟨.polynomial 49,[66, 20, 263],⟨areaIndex (1,8,9),true,(120897/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(120897/250000)⟩, ⟨areaIndex (1,4,5),true,(502521/1000000)⟩, ⟨areaIndex (1,2,3),true,(171799/500000)⟩,
   ⟨areaIndex (0,8,9),false,(316319/500000)⟩, ⟨areaIndex (0,4,9),true,(494451/1000000)⟩, ⟨areaIndex (0,4,5),true,(183739/500000)⟩,
   ⟨areaIndex (0,3,9),true,(50557/125000)⟩, ⟨areaIndex (0,1,9),true,(391043/1000000)⟩, ⟨areaIndex (0,1,8),true,(344213/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(321429/1000000)⟩, ⟨areaIndex (0,1,4),true,(390553/1000000)⟩, ⟨areaIndex (0,1,3),true,(449181/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 50,[287, 283, 28],⟨areaIndex (2,3,4),true,(64577/200000)⟩⟩, .regular ⟨.polynomial 55,[3],⟨areaIndex (1,2,5),true,(171799/500000)⟩⟩,
   .regular ⟨.polynomial 56,[7],⟨areaIndex (0,2,5),true,(183739/500000)⟩⟩, .regular ⟨.polynomial 58,[2],⟨areaIndex (2,4,5),false,(135423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,4,5, true⟩,[266, 29, 38, 322, 259, 253],⟨areaIndex (4,5,6),false,(288981/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,3, false⟩,[266, 296, 38, 323, 16, 73],⟨areaIndex (1,3,6),true,(19493/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,4, false⟩,[267, 297, 39, 324, 16, 21],⟨areaIndex (1,4,6),true,(3189/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[268, 298, 40, 325, 16, 74],⟨areaIndex (1,6,7),true,(34421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,9, false⟩,[269, 299, 41, 326, 15, 8],⟨areaIndex (1,6,9),true,(205151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[270, 300, 42, 327, 39, 27, 65],⟨areaIndex (2,6,7),true,(33601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[271, 301, 43, 328, 23, 306, 65],⟨areaIndex (3,6,7),true,(70591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, false⟩,[272, 302, 44, 329, 14, 257],⟨areaIndex (6,8,9),false,(513523/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (6,8,9),false,(513523/1000000)⟩, ⟨areaIndex (3,6,7),true,(70591/500000)⟩, ⟨areaIndex (2,6,7),true,(33601/200000)⟩,
   ⟨areaIndex (1,6,9),true,(205151/1000000)⟩, ⟨areaIndex (1,6,7),true,(34421/250000)⟩, ⟨areaIndex (1,4,6),true,(3189/25000)⟩,
   ⟨areaIndex (1,3,6),true,(19493/100000)⟩, ⟨areaIndex (4,5,6),false,(288981/500000)⟩, ⟨areaIndex (2,4,5),false,(135423/200000)⟩,
   ⟨areaIndex (0,2,5),true,(183739/500000)⟩, ⟨areaIndex (1,2,5),true,(171799/500000)⟩, ⟨areaIndex (2,3,4),true,(64577/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 6,0,3, true⟩,[272, 3, 316, 330, 23, 18],⟨areaIndex (0,3,6),true,(6703/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,4, true⟩,[273, 4, 317, 331, 23, 17],⟨areaIndex (0,4,6),true,(173733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,8, true⟩,[274, 5, 318, 332, 22, 59],⟨areaIndex (0,6,8),true,(79773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,4,8, false⟩,[275, 6, 319, 333, 323, 30, 29],⟨areaIndex (4,6,8),true,(115377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,5,8, true⟩,[276, 7, 320, 334, 39, 309, 283],⟨areaIndex (5,6,8),true,(1021/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[272, 290, 40, 325, 28, 315, 61],⟨areaIndex (1,3,8),true,(77791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[273, 291, 41, 326, 27, 34, 35],⟨areaIndex (1,7,8),true,(281637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[22, 283, 321, 81, 26, 19],⟨areaIndex (1,7,9),true,(128573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[270, 295, 0, 316, 30, 47, 24],⟨areaIndex (0,4,7),true,(19919/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[271, 296, 1, 317, 29, 40, 66],⟨areaIndex (0,7,8),true,(300277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[267, 50, 305, 309, 20, 66, 23],⟨areaIndex (1,5,7),true,(114973/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[204, 61, 52, 310, 22, 304],⟨areaIndex (3,4,7),true,(34331/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(34331/250000)⟩, ⟨areaIndex (1,5,7),true,(114973/250000)⟩, ⟨areaIndex (0,7,8),true,(300277/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(19919/62500)⟩, ⟨areaIndex (1,7,9),true,(128573/1000000)⟩, ⟨areaIndex (1,7,8),true,(281637/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(77791/200000)⟩, ⟨areaIndex (5,6,8),true,(1021/6250)⟩, ⟨areaIndex (4,6,8),true,(115377/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(79773/500000)⟩, ⟨areaIndex (0,4,6),true,(173733/1000000)⟩, ⟨areaIndex (0,3,6),true,(6703/40000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[267, 36, 306, 307, 21, 29, 70],⟨areaIndex (0,5,7),true,(207587/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[20, 8, 9, 298, 308, 54, 15],⟨areaIndex (2,7,8),true,(28363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[21, 9, 10, 299, 2, 64, 15],⟨areaIndex (3,7,8),true,(18219/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,9, true⟩,[22, 10, 11, 300, 306, 64, 63],⟨areaIndex (3,8,9),true,(91459/500000)⟩⟩,
   .regular ⟨.polynomial 59,[2, 297],⟨areaIndex (2,3,5),true,(148333/200000)⟩⟩, .regular ⟨.polynomial 60,[347, 16, 23],⟨areaIndex (0,1,3),true,(91101/200000)⟩⟩,
   .regular ⟨.polynomial 61,[348, 16, 23],⟨areaIndex (0,1,4),true,(394293/1000000)⟩⟩, .regular ⟨.polynomial 62,[349, 336, 23],⟨areaIndex (0,1,7),true,(80921/250000)⟩⟩,
   .regular ⟨.polynomial 0,[350, 17, 323],⟨areaIndex (0,1,8),true,(172773/500000)⟩⟩, .regular ⟨.polynomial 1,[351, 337, 24],⟨areaIndex (0,1,9),true,(391151/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 336, 46],⟨areaIndex (0,4,9),true,(255981/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 337, 303],⟨areaIndex (0,5,9),true,(300587/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(300587/500000)⟩, ⟨areaIndex (0,4,9),true,(255981/500000)⟩, ⟨areaIndex (0,1,9),true,(391151/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(172773/500000)⟩, ⟨areaIndex (0,1,7),true,(80921/250000)⟩, ⟨areaIndex (0,1,4),true,(394293/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(91101/200000)⟩, ⟨areaIndex (2,3,5),true,(148333/200000)⟩, ⟨areaIndex (3,8,9),true,(91459/500000)⟩,
   ⟨areaIndex (3,7,8),true,(18219/100000)⟩, ⟨areaIndex (2,7,8),true,(28363/200000)⟩, ⟨areaIndex (0,5,7),true,(207587/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 5,[14, 338, 300],⟨areaIndex (0,8,9),true,(486277/1000000)⟩⟩, .regular ⟨.polynomial 65,[19, 330, 315],⟨areaIndex (1,3,5),true,(147639/200000)⟩⟩,
   .regular ⟨.polynomial 66,[334, 18, 313],⟨areaIndex (1,3,9),true,(314573/1000000)⟩⟩, .regular ⟨.polynomial 67,[16, 19, 307],⟨areaIndex (1,5,9),true,(136293/200000)⟩⟩,
   .regular ⟨.polynomial 90,[21, 20, 304],⟨areaIndex (1,8,9),true,(50321/100000)⟩⟩, .regular ⟨.polynomial 68,[328, 324, 17],⟨areaIndex (2,3,4),true,(80831/250000)⟩⟩,
   .regular ⟨.polynomial 91,[16, 324, 306],⟨areaIndex (2,8,9),true,(65563/200000)⟩⟩, .regular ⟨.polynomial 69,[321, 16, 312],⟨areaIndex (3,5,7),true,(36819/100000)⟩⟩,
   .regular ⟨.polynomial 70,[322, 16, 311],⟨areaIndex (3,5,9),true,(184459/500000)⟩⟩, .regular ⟨.polynomial 71,[34, 320, 311],⟨areaIndex (3,6,9),true,(163591/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 350, 364, 11, 306],⟨areaIndex (0,4,6),true,(35581/200000)⟩⟩, .regular ⟨.polynomial 74,[365, 10, 14, 351, 307],⟨areaIndex (0,6,8),true,(163293/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(163293/1000000)⟩, ⟨areaIndex (0,4,6),true,(35581/200000)⟩, ⟨areaIndex (3,6,9),true,(163591/500000)⟩,
   ⟨areaIndex (3,5,9),true,(184459/500000)⟩, ⟨areaIndex (3,5,7),true,(36819/100000)⟩, ⟨areaIndex (2,8,9),true,(65563/200000)⟩,
   ⟨areaIndex (2,3,4),true,(80831/250000)⟩, ⟨areaIndex (1,8,9),true,(50321/100000)⟩, ⟨areaIndex (1,5,9),true,(136293/200000)⟩,
   ⟨areaIndex (1,3,9),true,(314573/1000000)⟩, ⟨areaIndex (1,3,5),true,(147639/200000)⟩, ⟨areaIndex (0,8,9),true,(486277/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 8,[18, 339, 366, 30, 309],⟨areaIndex (1,3,6),true,(99037/500000)⟩⟩, .regular ⟨.polynomial 10,[367, 30, 17, 340, 310],⟨areaIndex (1,6,7),true,(70991/500000)⟩⟩,
   .regular ⟨.polynomial 99,[368, 9, 16, 341, 311],⟨areaIndex (1,6,9),true,(104889/500000)⟩⟩, .regular ⟨.polynomial 13,[22, 334, 338, 335, 296],⟨areaIndex (2,5,7),true,(277663/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[10, 8, 339, 333, 233],⟨areaIndex (3,4,7),true,(70393/500000)⟩⟩, .regular ⟨.polynomial 76,[366, 334, 58, 11, 49],⟨areaIndex (0,3,4),true,(158/625)⟩⟩,
   .regular ⟨.polynomial 16,[372, 8, 358, 5, 292],⟨areaIndex (0,3,6),true,(169763/1000000)⟩⟩, .regular ⟨.polynomial 77,[373, 39, 8, 346, 294],⟨areaIndex (1,4,6),true,(64789/500000)⟩⟩,
   .regular ⟨.polynomial 100,[12, 322, 45, 324, 203],⟨areaIndex (3,7,9),true,(18767/200000)⟩⟩, .regular ⟨.polynomial 93,[76, 324, 20, 335, 297],⟨areaIndex (0,5,8),true,(95177/500000)⟩⟩,
   .regular ⟨.polynomial 94,[24, 15, 21, 357, 304],⟨areaIndex (0,2,9),true,(126093/500000)⟩⟩, .regular ⟨.polynomial 95,[25, 323, 361, 18, 62],⟨areaIndex (1,7,9),true,(65737/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(65737/500000)⟩, ⟨areaIndex (0,2,9),true,(126093/500000)⟩, ⟨areaIndex (0,5,8),true,(95177/500000)⟩,
   ⟨areaIndex (3,7,9),true,(18767/200000)⟩, ⟨areaIndex (1,4,6),true,(64789/500000)⟩, ⟨areaIndex (0,3,6),true,(169763/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(158/625)⟩, ⟨areaIndex (3,4,7),true,(70393/500000)⟩, ⟨areaIndex (2,5,7),true,(277663/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(104889/500000)⟩, ⟨areaIndex (1,6,7),true,(70991/500000)⟩, ⟨areaIndex (1,3,6),true,(99037/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 96,[62, 2, 31, 27, 58, 79, 311],⟨areaIndex (0,2,8),true,(407747/1000000)⟩⟩, .regular ⟨.polynomial 80,[19, 3, 342, 0, 32, 369, 57],⟨areaIndex (0,3,8),true,(248763/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[64, 364, 349, 28, 358, 3, 318],⟨areaIndex (1,2,7),true,(161891/1000000)⟩⟩, .regular ⟨.polynomial 97,[25, 365, 19, 29, 359, 27, 319],⟨areaIndex (1,5,7),true,(473723/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[22, 0, 345, 1, 348, 360, 245],⟨areaIndex (1,4,7),true,(243199/1000000)⟩⟩, .regular ⟨.polynomial 101,[32, 347, 28, 2, 31, 39, 311],⟨areaIndex (0,2,7),true,(241837/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[35, 344, 374, 28, 33, 347, 323],⟨areaIndex (1,4,8),true,(156177/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 0, 27, 347, 28, 340, 318],⟨areaIndex (4,8,9),true,(151739/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[38, 336, 364, 32, 36, 23, 315],⟨areaIndex (0,3,7),true,(45659/200000)⟩⟩, .regular ⟨.polynomial 102,[4, 21, 48, 360, 37, 53, 331],⟨areaIndex (6,7,8),true,(24883/125000)⟩⟩,
   .regular ⟨.polynomial 85,[28, 338, 351, 352, 354, 13, 251],⟨areaIndex (4,7,9),true,(20187/200000)⟩⟩, .regular ⟨.polynomial 36,[389, 16, 22],⟨areaIndex (0,1,3),true,(460837/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(460837/1000000)⟩, ⟨areaIndex (4,7,9),true,(20187/200000)⟩, ⟨areaIndex (6,7,8),true,(24883/125000)⟩,
   ⟨areaIndex (0,3,7),true,(45659/200000)⟩, ⟨areaIndex (4,8,9),true,(151739/1000000)⟩, ⟨areaIndex (1,4,8),true,(156177/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(241837/1000000)⟩, ⟨areaIndex (1,4,7),true,(243199/1000000)⟩, ⟨areaIndex (1,5,7),true,(473723/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(161891/1000000)⟩, ⟨areaIndex (0,3,8),true,(248763/1000000)⟩, ⟨areaIndex (0,2,8),true,(407747/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 37,[390, 25, 16],⟨areaIndex (0,1,4),true,(400483/1000000)⟩⟩, .regular ⟨.polynomial 38,[391, 378, 23],⟨areaIndex (0,1,7),true,(163991/500000)⟩⟩,
   .regular ⟨.polynomial 39,[392, 26, 365],⟨areaIndex (0,1,8),true,(349293/1000000)⟩⟩, .regular ⟨.polynomial 40,[393, 379, 24],⟨areaIndex (0,1,9),true,(197889/500000)⟩⟩,
   .regular ⟨.polynomial 103,[14, 18, 354],⟨areaIndex (0,3,5),true,(532117/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 379, 20],⟨areaIndex (0,3,9),true,(41513/100000)⟩⟩,
   .regular ⟨.polynomial 43,[386, 20, 351],⟨areaIndex (0,4,5),true,(188177/500000)⟩⟩, .regular ⟨.polynomial 44,[58, 381, 8],⟨areaIndex (0,4,9),true,(512639/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[319, 384, 68],⟨areaIndex (0,8,9),false,(126203/200000)⟩⟩, .regular ⟨.polynomial 47,[18, 377, 368],⟨areaIndex (1,2,3),true,(347891/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[63, 22, 346],⟨areaIndex (1,8,9),true,(506111/1000000)⟩⟩, .regular ⟨.polynomial 50,[370, 366, 30],⟨areaIndex (2,3,4),true,(163393/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(163393/500000)⟩, ⟨areaIndex (1,8,9),true,(506111/1000000)⟩, ⟨areaIndex (1,2,3),true,(347891/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(126203/200000)⟩, ⟨areaIndex (0,4,9),true,(512639/1000000)⟩, ⟨areaIndex (0,4,5),true,(188177/500000)⟩,
   ⟨areaIndex (0,3,9),true,(41513/100000)⟩, ⟨areaIndex (0,3,5),true,(532117/1000000)⟩, ⟨areaIndex (0,1,9),true,(197889/500000)⟩,
   ⟨areaIndex (0,1,8),true,(349293/1000000)⟩, ⟨areaIndex (0,1,7),true,(163991/500000)⟩, ⟨areaIndex (0,1,4),true,(400483/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 89,[73, 27, 350],⟨areaIndex (3,6,9),true,(328017/1000000)⟩⟩, .regular ⟨.polynomial 55,[3],⟨areaIndex (1,2,5),true,(347891/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[7],⟨areaIndex (0,2,5),true,(188177/500000)⟩⟩, .regular ⟨.polynomial 58,[3],⟨areaIndex (2,4,5),false,(336607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,4,5, true⟩,[350, 32, 41, 406, 343, 337],⟨areaIndex (4,5,6),false,(144329/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,3, false⟩,[350, 380, 41, 407, 17, 71],⟨areaIndex (1,3,6),true,(49831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,4, false⟩,[351, 381, 42, 408, 17, 23],⟨areaIndex (1,4,6),true,(16321/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[352, 382, 43, 409, 17, 72],⟨areaIndex (1,6,7),true,(14299/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,9, false⟩,[353, 383, 44, 410, 16, 9],⟨areaIndex (1,6,9),true,(26443/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[354, 384, 45, 411, 27, 30, 67],⟨areaIndex (2,6,7),true,(21693/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, false⟩,[355, 385, 46, 412, 35, 393, 51],⟨areaIndex (2,6,9),true,(37083/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[356, 386, 47, 413, 26, 391, 68],⟨areaIndex (3,6,7),true,(72827/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(72827/500000)⟩, ⟨areaIndex (2,6,9),true,(37083/200000)⟩, ⟨areaIndex (2,6,7),true,(21693/125000)⟩,
   ⟨areaIndex (1,6,9),true,(26443/125000)⟩, ⟨areaIndex (1,6,7),true,(14299/100000)⟩, ⟨areaIndex (1,4,6),true,(16321/125000)⟩,
   ⟨areaIndex (1,3,6),true,(49831/250000)⟩, ⟨areaIndex (4,5,6),false,(144329/250000)⟩, ⟨areaIndex (2,4,5),false,(336607/500000)⟩,
   ⟨areaIndex (0,2,5),true,(188177/500000)⟩, ⟨areaIndex (1,2,5),true,(347891/1000000)⟩, ⟨areaIndex (3,6,9),true,(328017/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,8,9, false⟩,[357, 387, 48, 414, 15, 342],⟨areaIndex (6,8,9),false,(256571/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,3, true⟩,[357, 4, 401, 415, 25, 19],⟨areaIndex (0,3,6),true,(171959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,4, true⟩,[358, 5, 402, 416, 25, 18],⟨areaIndex (0,4,6),true,(179253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,8, true⟩,[359, 6, 403, 417, 24, 62],⟨areaIndex (0,6,8),true,(164029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,4,8, false⟩,[360, 7, 404, 418, 408, 33, 32],⟨areaIndex (4,6,8),true,(116933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,5,8, true⟩,[361, 8, 405, 419, 43, 394, 368],⟨areaIndex (5,6,8),true,(168517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[357, 375, 44, 410, 30, 400, 64],⟨areaIndex (1,3,8),true,(391689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[358, 376, 45, 411, 29, 38, 39],⟨areaIndex (1,7,8),true,(289223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[23, 368, 406, 82, 28, 21],⟨areaIndex (1,7,9),true,(132921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[355, 48, 0, 401, 32, 51, 25],⟨areaIndex (0,4,7),true,(327791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[356, 49, 1, 402, 31, 44, 69],⟨areaIndex (0,7,8),true,(77733/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[288, 63, 55, 394, 23, 388],⟨areaIndex (3,4,7),true,(8887/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(8887/62500)⟩, ⟨areaIndex (0,7,8),true,(77733/250000)⟩, ⟨areaIndex (0,4,7),true,(327791/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(132921/1000000)⟩, ⟨areaIndex (1,7,8),true,(289223/1000000)⟩, ⟨areaIndex (1,3,8),true,(391689/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(168517/1000000)⟩, ⟨areaIndex (4,6,8),true,(116933/1000000)⟩, ⟨areaIndex (0,6,8),true,(164029/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(179253/1000000)⟩, ⟨areaIndex (0,3,6),true,(171959/1000000)⟩, ⟨areaIndex (6,8,9),false,(256571/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[351, 37, 390, 391, 21, 29, 72],⟨areaIndex (0,5,7),true,(2121/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,4,8, false⟩,[278, 375, 52, 13, 389, 8, 41],⟨areaIndex (4,7,8),true,(117333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[21, 8, 9, 383, 393, 58, 16],⟨areaIndex (2,7,8),true,(143377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[22, 9, 10, 384, 3, 67, 15],⟨areaIndex (3,7,8),true,(47131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,9, true⟩,[23, 10, 11, 385, 391, 67, 27],⟨areaIndex (3,8,9),true,(37349/200000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,2,9, false⟩,[16, 377, 379, 43, 18, 70],⟨areaIndex (2,7,9),true,(18603/200000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 383],⟨areaIndex (2,3,5),true,(743227/1000000)⟩⟩, .regular ⟨.polynomial 60,[433, 17, 25],⟨areaIndex (0,1,3),true,(464283/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[434, 17, 25],⟨areaIndex (0,1,4),true,(402821/1000000)⟩⟩, .regular ⟨.polynomial 62,[435, 422, 25],⟨areaIndex (0,1,7),true,(32899/100000)⟩⟩,
   .regular ⟨.polynomial 0,[436, 18, 409],⟨areaIndex (0,1,8),true,(350029/1000000)⟩⟩, .regular ⟨.polynomial 1,[437, 423, 26],⟨areaIndex (0,1,9),true,(49693/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(49693/125000)⟩, ⟨areaIndex (0,1,8),true,(350029/1000000)⟩, ⟨areaIndex (0,1,7),true,(32899/100000)⟩,
   ⟨areaIndex (0,1,4),true,(402821/1000000)⟩, ⟨areaIndex (0,1,3),true,(464283/1000000)⟩, ⟨areaIndex (2,3,5),true,(743227/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(18603/200000)⟩, ⟨areaIndex (3,8,9),true,(37349/200000)⟩, ⟨areaIndex (3,7,8),true,(47131/250000)⟩,
   ⟨areaIndex (2,7,8),true,(143377/1000000)⟩, ⟨areaIndex (4,7,8),true,(117333/1000000)⟩, ⟨areaIndex (0,5,7),true,(2121/5000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 3,[14, 422, 49],⟨areaIndex (0,4,9),true,(260863/500000)⟩⟩, .regular ⟨.polynomial 4,[12, 423, 389],⟨areaIndex (0,5,9),true,(3051/5000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 424, 386],⟨areaIndex (0,8,9),true,(124233/250000)⟩⟩, .regular ⟨.polynomial 65,[20, 416, 401],⟨areaIndex (1,3,5),true,(740929/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[420, 19, 67],⟨areaIndex (1,3,9),true,(79939/250000)⟩⟩, .regular ⟨.polynomial 67,[61, 20, 393],⟨areaIndex (1,5,9),true,(174911/250000)⟩⟩,
   .regular ⟨.polynomial 90,[22, 21, 390],⟨areaIndex (1,8,9),true,(64393/125000)⟩⟩, .regular ⟨.polynomial 68,[414, 410, 19],⟨areaIndex (2,3,4),true,(5128/15625)⟩⟩,
   .regular ⟨.polynomial 91,[17, 14, 392],⟨areaIndex (2,8,9),true,(20587/62500)⟩⟩, .regular ⟨.polynomial 69,[407, 17, 398],⟨areaIndex (3,5,7),true,(93631/250000)⟩⟩,
   .regular ⟨.polynomial 70,[408, 17, 397],⟨areaIndex (3,5,9),true,(74549/200000)⟩⟩, .regular ⟨.polynomial 104,[15, 435, 449, 53, 391],⟨areaIndex (0,3,6),true,(34527/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(34527/200000)⟩, ⟨areaIndex (3,5,9),true,(74549/200000)⟩, ⟨areaIndex (3,5,7),true,(93631/250000)⟩,
   ⟨areaIndex (2,8,9),true,(20587/62500)⟩, ⟨areaIndex (2,3,4),true,(5128/15625)⟩, ⟨areaIndex (1,8,9),true,(64393/125000)⟩,
   ⟨areaIndex (1,5,9),true,(174911/250000)⟩, ⟨areaIndex (1,3,9),true,(79939/250000)⟩, ⟨areaIndex (1,3,5),true,(740929/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(124233/250000)⟩, ⟨areaIndex (0,5,9),true,(3051/5000)⟩, ⟨areaIndex (0,4,9),true,(260863/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 6,[15, 436, 450, 11, 392],⟨areaIndex (0,4,6),true,(22687/125000)⟩⟩, .regular ⟨.polynomial 74,[451, 10, 14, 437, 393],⟨areaIndex (0,6,8),true,(33253/200000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 425, 452, 31, 395],⟨areaIndex (1,3,6),true,(100387/500000)⟩⟩, .regular ⟨.polynomial 10,[453, 31, 17, 426, 396],⟨areaIndex (1,6,7),true,(72503/500000)⟩⟩,
   .regular ⟨.polynomial 99,[454, 9, 16, 427, 397],⟨areaIndex (1,6,9),true,(214077/1000000)⟩⟩, .regular ⟨.polynomial 13,[22, 420, 424, 421, 382],⟨areaIndex (2,5,7),true,(69499/250000)⟩⟩,
   .regular ⟨.polynomial 92,[10, 8, 425, 419, 319],⟨areaIndex (3,4,7),true,(72527/500000)⟩⟩, .regular ⟨.polynomial 76,[452, 420, 60, 11, 51],⟨areaIndex (0,3,4),true,(261249/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[458, 39, 7, 431, 379],⟨areaIndex (1,4,6),true,(32963/250000)⟩⟩, .regular ⟨.polynomial 100,[11, 407, 45, 409, 288],⟨areaIndex (3,7,9),true,(3833/40000)⟩⟩,
   .regular ⟨.polynomial 105,[23, 74, 450, 15, 61],⟨areaIndex (1,4,8),true,(160093/1000000)⟩⟩, .regular ⟨.polynomial 93,[81, 410, 20, 421, 383],⟨areaIndex (0,5,8),true,(48941/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(48941/250000)⟩, ⟨areaIndex (1,4,8),true,(160093/1000000)⟩, ⟨areaIndex (3,7,9),true,(3833/40000)⟩,
   ⟨areaIndex (1,4,6),true,(32963/250000)⟩, ⟨areaIndex (0,3,4),true,(261249/1000000)⟩, ⟨areaIndex (3,4,7),true,(72527/500000)⟩,
   ⟨areaIndex (2,5,7),true,(69499/250000)⟩, ⟨areaIndex (1,6,9),true,(214077/1000000)⟩, ⟨areaIndex (1,6,7),true,(72503/500000)⟩,
   ⟨areaIndex (1,3,6),true,(100387/500000)⟩, ⟨areaIndex (0,6,8),true,(33253/200000)⟩, ⟨areaIndex (0,4,6),true,(22687/125000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 94,[24, 15, 21, 443, 390],⟨areaIndex (0,2,9),true,(51517/200000)⟩⟩, .regular ⟨.polynomial 95,[25, 409, 447, 18, 64],⟨areaIndex (1,7,9),true,(134513/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[51, 410, 17, 412, 49],⟨areaIndex (2,7,9),true,(93301/1000000)⟩⟩, .regular ⟨.polynomial 96,[65, 3, 32, 28, 61, 85, 398],⟨areaIndex (0,2,8),true,(83783/200000)⟩⟩,
   .regular ⟨.polynomial 80,[20, 4, 429, 0, 33, 456, 60],⟨areaIndex (0,3,8),true,(255977/1000000)⟩⟩, .regular ⟨.polynomial 21,[67, 451, 436, 29, 445, 4, 405],⟨areaIndex (1,2,7),true,(164529/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[26, 452, 20, 30, 446, 28, 406],⟨areaIndex (1,5,7),true,(96849/200000)⟩⟩, .regular ⟨.polynomial 98,[23, 0, 432, 1, 435, 447, 332],⟨areaIndex (1,4,7),true,(12491/50000)⟩⟩,
   .regular ⟨.polynomial 101,[33, 5, 29, 2, 32, 41, 398],⟨areaIndex (0,2,7),true,(249231/1000000)⟩⟩, .regular ⟨.polynomial 107,[71, 426, 38, 10, 67, 433, 404],⟨areaIndex (2,4,8),true,(46379/250000)⟩⟩,
   .regular ⟨.polynomial 33,[23, 11, 28, 434, 29, 427, 405],⟨areaIndex (4,8,9),true,(156011/1000000)⟩⟩, .regular ⟨.polynomial 34,[39, 423, 451, 33, 37, 24, 402],⟨areaIndex (0,3,7),true,(46681/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(46681/200000)⟩, ⟨areaIndex (4,8,9),true,(156011/1000000)⟩, ⟨areaIndex (2,4,8),true,(46379/250000)⟩,
   ⟨areaIndex (0,2,7),true,(249231/1000000)⟩, ⟨areaIndex (1,4,7),true,(12491/50000)⟩, ⟨areaIndex (1,5,7),true,(96849/200000)⟩,
   ⟨areaIndex (1,2,7),true,(164529/1000000)⟩, ⟨areaIndex (0,3,8),true,(255977/1000000)⟩, ⟨areaIndex (0,2,8),true,(83783/200000)⟩,
   ⟨areaIndex (2,7,9),true,(93301/1000000)⟩, ⟨areaIndex (1,7,9),true,(134513/1000000)⟩, ⟨areaIndex (0,2,9),true,(51517/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 108,[79, 422, 25, 461, 34, 60, 412],⟨areaIndex (5,6,7),true,(38149/125000)⟩⟩, .regular ⟨.polynomial 109,[29, 0, 438, 63, 441, 61, 338],⟨areaIndex (4,6,7),true,(218639/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[6, 24, 52, 449, 40, 57, 420],⟨areaIndex (6,7,8),true,(206141/1000000)⟩⟩, .regular ⟨.polynomial 85,[31, 427, 440, 12, 443, 17, 340],⟨areaIndex (4,7,9),true,(1027/10000)⟩⟩,
   .regular ⟨.polynomial 36,[478, 28, 25],⟨areaIndex (0,1,3),true,(466409/1000000)⟩⟩, .regular ⟨.polynomial 37,[479, 28, 20],⟨areaIndex (0,1,4),true,(101587/250000)⟩⟩,
   .regular ⟨.polynomial 38,[480, 467, 26],⟨areaIndex (0,1,7),true,(165503/500000)⟩⟩, .regular ⟨.polynomial 39,[481, 29, 454],⟨areaIndex (0,1,8),true,(70453/200000)⟩⟩,
   .regular ⟨.polynomial 40,[482, 468, 27],⟨areaIndex (0,1,9),true,(400077/1000000)⟩⟩, .regular ⟨.polynomial 103,[16, 21, 443],⟨areaIndex (0,3,5),true,(544741/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 468, 24],⟨areaIndex (0,3,9),true,(42223/100000)⟩⟩, .regular ⟨.polynomial 43,[475, 23, 440],⟨areaIndex (0,4,5),true,(95441/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(95441/250000)⟩, ⟨areaIndex (0,3,9),true,(42223/100000)⟩, ⟨areaIndex (0,3,5),true,(544741/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(400077/1000000)⟩, ⟨areaIndex (0,1,8),true,(70453/200000)⟩, ⟨areaIndex (0,1,7),true,(165503/500000)⟩,
   ⟨areaIndex (0,1,4),true,(101587/250000)⟩, ⟨areaIndex (0,1,3),true,(466409/1000000)⟩, ⟨areaIndex (4,7,9),true,(1027/10000)⟩,
   ⟨areaIndex (6,7,8),true,(206141/1000000)⟩, ⟨areaIndex (4,6,7),true,(218639/1000000)⟩, ⟨areaIndex (5,6,7),true,(38149/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 44,[62, 470, 8],⟨areaIndex (0,4,9),true,(523491/1000000)⟩⟩, .regular ⟨.polynomial 86,[408, 473, 72],⟨areaIndex (0,8,9),false,(315317/500000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 466, 457],⟨areaIndex (1,2,3),true,(350529/1000000)⟩⟩, .regular ⟨.polynomial 49,[67, 25, 435],⟨areaIndex (1,8,9),true,(8074/15625)⟩⟩,
   .regular ⟨.polynomial 50,[459, 455, 33],⟨areaIndex (2,3,4),true,(165527/500000)⟩⟩, .regular ⟨.polynomial 110,[460, 35, 43],⟨areaIndex (2,3,5),true,(9319/12500)⟩⟩,
   .regular ⟨.polynomial 111,[63, 27, 438],⟨areaIndex (2,8,9),true,(164839/500000)⟩⟩, .regular ⟨.polynomial 89,[79, 33, 441],⟨areaIndex (3,6,9),true,(334479/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[18, 16, 442],⟨areaIndex (4,6,9),true,(414339/1000000)⟩⟩, .regular ⟨.polynomial 55,[6],⟨areaIndex (1,2,5),true,(350529/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[10],⟨areaIndex (0,2,5),true,(95441/250000)⟩⟩, .regular ⟨.polynomial 58,[6],⟨areaIndex (2,4,5),false,(334473/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(334473/500000)⟩, ⟨areaIndex (0,2,5),true,(95441/250000)⟩, ⟨areaIndex (1,2,5),true,(350529/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(414339/1000000)⟩, ⟨areaIndex (3,6,9),true,(334479/1000000)⟩, ⟨areaIndex (2,8,9),true,(164839/500000)⟩,
   ⟨areaIndex (2,3,5),true,(9319/12500)⟩, ⟨areaIndex (2,3,4),true,(165527/500000)⟩, ⟨areaIndex (1,8,9),true,(8074/15625)⟩,
   ⟨areaIndex (1,2,3),true,(350529/1000000)⟩, ⟨areaIndex (0,8,9),false,(315317/500000)⟩, ⟨areaIndex (0,4,9),true,(523491/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 6,4,5, true⟩,[442, 39, 47, 498, 435, 429],⟨areaIndex (4,5,6),false,(144237/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,3, false⟩,[442, 472, 47, 499, 20, 78],⟨areaIndex (1,3,6),true,(201273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,4, false⟩,[443, 473, 48, 500, 20, 39],⟨areaIndex (1,4,6),true,(66431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[444, 474, 49, 501, 20, 79],⟨areaIndex (1,6,7),true,(145479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,9, false⟩,[445, 475, 50, 502, 19, 12],⟨areaIndex (1,6,9),true,(43009/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[446, 476, 51, 503, 32, 35, 74],⟨areaIndex (2,6,7),true,(7083/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, false⟩,[447, 477, 52, 504, 41, 485, 11],⟨areaIndex (2,6,9),true,(187119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[448, 478, 53, 505, 31, 483, 75],⟨areaIndex (3,6,7),true,(74169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,4,7, true⟩,[449, 479, 54, 506, 82, 36, 78],⟨areaIndex (4,6,7),true,(111127/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, false⟩,[450, 480, 55, 507, 19, 435],⟨areaIndex (6,8,9),false,(513053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,3, true⟩,[450, 5, 494, 508, 29, 23],⟨areaIndex (0,3,6),true,(174447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,4, true⟩,[451, 6, 495, 509, 29, 22],⟨areaIndex (0,4,6),true,(91267/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(91267/500000)⟩, ⟨areaIndex (0,3,6),true,(174447/1000000)⟩, ⟨areaIndex (6,8,9),false,(513053/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(111127/500000)⟩, ⟨areaIndex (3,6,7),true,(74169/500000)⟩, ⟨areaIndex (2,6,9),true,(187119/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(7083/40000)⟩, ⟨areaIndex (1,6,9),true,(43009/200000)⟩, ⟨areaIndex (1,6,7),true,(145479/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(66431/500000)⟩, ⟨areaIndex (1,3,6),true,(201273/1000000)⟩, ⟨areaIndex (4,5,6),false,(144237/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 6,0,8, true⟩,[452, 7, 496, 510, 28, 69],⟨areaIndex (0,6,8),true,(10419/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,4,8, false⟩,[453, 8, 497, 511, 501, 50, 38],⟨areaIndex (4,6,8),true,(5927/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,5,8, true⟩,[454, 9, 498, 512, 50, 487, 461],⟨areaIndex (5,6,8),true,(42923/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[450, 468, 51, 503, 34, 493, 71],⟨areaIndex (1,3,8),true,(196451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[451, 469, 52, 504, 33, 44, 45],⟨areaIndex (1,7,8),true,(295889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, false⟩,[27, 461, 499, 90, 48, 453],⟨areaIndex (0,3,7),false,(361987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[28, 462, 500, 91, 33, 26],⟨areaIndex (1,7,9),true,(135203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[449, 57, 0, 495, 37, 59, 30],⟨areaIndex (0,4,7),true,(84193/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[450, 58, 1, 496, 36, 51, 77],⟨areaIndex (0,7,8),true,(31837/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[446, 62, 484, 488, 27, 485],⟨areaIndex (2,5,7),true,(69621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[383, 72, 0, 489, 29, 483],⟨areaIndex (3,4,7),true,(36559/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[446, 43, 56, 486, 24, 35, 81],⟨areaIndex (0,5,7),true,(21519/50000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(21519/50000)⟩, ⟨areaIndex (3,4,7),true,(36559/250000)⟩, ⟨areaIndex (2,5,7),true,(69621/250000)⟩,
   ⟨areaIndex (0,7,8),true,(31837/100000)⟩, ⟨areaIndex (0,4,7),true,(84193/250000)⟩, ⟨areaIndex (1,7,9),true,(135203/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(361987/1000000)⟩, ⟨areaIndex (1,7,8),true,(295889/1000000)⟩, ⟨areaIndex (1,3,8),true,(196451/500000)⟩,
   ⟨areaIndex (5,6,8),true,(42923/250000)⟩, ⟨areaIndex (4,6,8),true,(5927/50000)⟩, ⟨areaIndex (0,6,8),true,(10419/62500)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,4,8, false⟩,[373, 470, 62, 16, 484, 10, 49],⟨areaIndex (4,7,8),true,(11957/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[24, 10, 11, 478, 488, 3, 19],⟨areaIndex (2,7,8),true,(144661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[25, 11, 12, 479, 3, 76, 18],⟨areaIndex (3,7,8),true,(96739/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,9, true⟩,[26, 12, 13, 480, 486, 76, 31],⟨areaIndex (3,8,9),true,(189401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,2,9, false⟩,[18, 472, 474, 49, 21, 33],⟨areaIndex (2,7,9),true,(46839/500000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,4,9, true⟩,[19, 473, 475, 50, 32, 54],⟨areaIndex (4,7,9),true,(51693/500000)⟩⟩,
   .regular ⟨.polynomial 60,[528, 19, 28],⟨areaIndex (0,1,3),true,(5859/12500)⟩⟩, .regular ⟨.polynomial 61,[529, 19, 28],⟨areaIndex (0,1,4),true,(102099/250000)⟩⟩,
   .regular ⟨.polynomial 62,[530, 517, 28],⟨areaIndex (0,1,7),true,(331479/1000000)⟩⟩, .regular ⟨.polynomial 0,[531, 20, 504],⟨areaIndex (0,1,8),true,(5511/15625)⟩⟩,
   .regular ⟨.polynomial 1,[532, 518, 29],⟨areaIndex (0,1,9),true,(80209/200000)⟩⟩, .regular ⟨.polynomial 3,[15, 517, 5],⟨areaIndex (0,4,9),true,(266579/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(266579/500000)⟩, ⟨areaIndex (0,1,9),true,(80209/200000)⟩, ⟨areaIndex (0,1,8),true,(5511/15625)⟩,
   ⟨areaIndex (0,1,7),true,(331479/1000000)⟩, ⟨areaIndex (0,1,4),true,(102099/250000)⟩, ⟨areaIndex (0,1,3),true,(5859/12500)⟩,
   ⟨areaIndex (4,7,9),true,(51693/500000)⟩, ⟨areaIndex (2,7,9),true,(46839/500000)⟩, ⟨areaIndex (3,8,9),true,(189401/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(96739/500000)⟩, ⟨areaIndex (2,7,8),true,(144661/1000000)⟩, ⟨areaIndex (4,7,8),true,(11957/100000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 4,[12, 518, 484],⟨areaIndex (0,5,9),true,(30819/50000)⟩⟩, .regular ⟨.polynomial 5,[16, 519, 481],⟨areaIndex (0,8,9),true,(50437/100000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 511, 496],⟨areaIndex (1,3,5),true,(371071/500000)⟩⟩, .regular ⟨.polynomial 66,[515, 20, 77],⟨areaIndex (1,3,9),true,(81007/250000)⟩⟩,
   .regular ⟨.polynomial 67,[69, 21, 488],⟨areaIndex (1,5,9),true,(11132/15625)⟩⟩, .regular ⟨.polynomial 90,[24, 22, 485],⟨areaIndex (1,8,9),true,(131023/250000)⟩⟩,
   .regular ⟨.polynomial 68,[509, 505, 19],⟨areaIndex (2,3,4),true,(83059/250000)⟩⟩, .regular ⟨.polynomial 113,[510, 21, 93],⟨areaIndex (2,3,5),true,(93251/125000)⟩⟩,
   .regular ⟨.polynomial 114,[507, 15, 14],⟨areaIndex (2,4,9),true,(18129/62500)⟩⟩, .regular ⟨.polynomial 91,[19, 16, 489],⟨areaIndex (2,8,9),true,(331339/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[504, 19, 495],⟨areaIndex (3,5,7),true,(189739/500000)⟩⟩, .regular ⟨.polynomial 70,[505, 19, 494],⟨areaIndex (3,5,9),true,(375401/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(375401/1000000)⟩, ⟨areaIndex (3,5,7),true,(189739/500000)⟩, ⟨areaIndex (2,8,9),true,(331339/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(18129/62500)⟩, ⟨areaIndex (2,3,5),true,(93251/125000)⟩, ⟨areaIndex (2,3,4),true,(83059/250000)⟩,
   ⟨areaIndex (1,8,9),true,(131023/250000)⟩, ⟨areaIndex (1,5,9),true,(11132/15625)⟩, ⟨areaIndex (1,3,9),true,(81007/250000)⟩,
   ⟨areaIndex (1,3,5),true,(371071/500000)⟩, ⟨areaIndex (0,8,9),true,(50437/100000)⟩, ⟨areaIndex (0,5,9),true,(30819/50000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 115,[39, 18, 494],⟨areaIndex (4,6,9),true,(5233/12500)⟩⟩, .regular ⟨.polynomial 104,[18, 533, 547, 62, 489],⟨areaIndex (0,3,6),true,(1749/10000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 534, 548, 14, 490],⟨areaIndex (0,4,6),true,(92417/500000)⟩⟩, .regular ⟨.polynomial 74,[549, 13, 17, 535, 491],⟨areaIndex (0,6,8),true,(673/4000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 523, 550, 36, 493],⟨areaIndex (1,3,6),true,(202099/1000000)⟩⟩, .regular ⟨.polynomial 10,[551, 36, 20, 524, 494],⟨areaIndex (1,6,7),true,(147153/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[552, 12, 19, 525, 495],⟨areaIndex (1,6,9),true,(216997/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 518, 522, 519, 480],⟨areaIndex (2,5,7),true,(278587/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[65, 517, 17, 13, 417],⟨areaIndex (1,3,4),true,(307789/1000000)⟩⟩, .regular ⟨.polynomial 92,[14, 10, 524, 518, 418],⟨areaIndex (3,4,7),true,(148539/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[551, 519, 70, 15, 58],⟨areaIndex (0,3,4),true,(133939/500000)⟩⟩, .regular ⟨.polynomial 77,[557, 45, 8, 530, 478],⟨areaIndex (1,4,6),true,(134037/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(134037/1000000)⟩, ⟨areaIndex (0,3,4),true,(133939/500000)⟩, ⟨areaIndex (3,4,7),true,(148539/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(307789/1000000)⟩, ⟨areaIndex (2,5,7),true,(278587/1000000)⟩, ⟨areaIndex (1,6,9),true,(216997/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(147153/1000000)⟩, ⟨areaIndex (1,3,6),true,(202099/1000000)⟩, ⟨areaIndex (0,6,8),true,(673/4000)⟩,
   ⟨areaIndex (0,4,6),true,(92417/500000)⟩, ⟨areaIndex (0,3,6),true,(1749/10000)⟩, ⟨areaIndex (4,6,9),true,(5233/12500)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 100,[13, 506, 52, 508, 387],⟨areaIndex (3,7,9),true,(6077/62500)⟩⟩, .regular ⟨.polynomial 105,[27, 86, 549, 19, 71],⟨areaIndex (1,4,8),true,(82271/500000)⟩⟩,
   .regular ⟨.polynomial 93,[93, 509, 24, 520, 482],⟨areaIndex (0,5,8),true,(19961/100000)⟩⟩, .regular ⟨.polynomial 94,[28, 17, 25, 542, 489],⟨areaIndex (0,2,9),true,(261403/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[29, 508, 546, 22, 74],⟨areaIndex (1,7,9),true,(13643/100000)⟩⟩, .regular ⟨.polynomial 106,[58, 509, 19, 511, 55],⟨areaIndex (2,7,9),true,(93979/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[17, 510, 91, 512, 56],⟨areaIndex (4,7,9),true,(20833/200000)⟩⟩, .regular ⟨.polynomial 96,[76, 4, 23, 33, 69, 98, 498],⟨areaIndex (0,2,8),true,(427013/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[25, 5, 529, 0, 24, 556, 68],⟨areaIndex (0,3,8),true,(32777/125000)⟩⟩, .regular ⟨.polynomial 21,[78, 551, 536, 34, 545, 5, 505],⟨areaIndex (1,2,7),true,(166163/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[31, 552, 23, 35, 546, 33, 506],⟨areaIndex (1,5,7),true,(245637/500000)⟩⟩, .regular ⟨.polynomial 98,[28, 0, 532, 1, 535, 547, 432],⟨areaIndex (1,4,7),true,(254721/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(254721/1000000)⟩, ⟨areaIndex (1,5,7),true,(245637/500000)⟩, ⟨areaIndex (1,2,7),true,(166163/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(32777/125000)⟩, ⟨areaIndex (0,2,8),true,(427013/1000000)⟩, ⟨areaIndex (4,7,9),true,(20833/200000)⟩,
   ⟨areaIndex (2,7,9),true,(93979/1000000)⟩, ⟨areaIndex (1,7,9),true,(13643/100000)⟩, ⟨areaIndex (0,2,9),true,(261403/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(19961/100000)⟩, ⟨areaIndex (1,4,8),true,(82271/500000)⟩, ⟨areaIndex (3,7,9),true,(6077/62500)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 118,[530, 27, 519, 29, 24, 98, 72],⟨areaIndex (3,8,9),true,(190623/1000000)⟩⟩, .regular ⟨.polynomial 101,[39, 7, 35, 3, 38, 47, 499],⟨areaIndex (0,2,7),true,(127199/500000)⟩⟩,
   .regular ⟨.polynomial 107,[83, 527, 30, 12, 76, 534, 505],⟨areaIndex (2,4,8),true,(189813/1000000)⟩⟩, .regular ⟨.polynomial 33,[27, 13, 34, 535, 35, 528, 506],⟨areaIndex (4,8,9),true,(159731/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[45, 525, 552, 13, 43, 534, 58],⟨areaIndex (1,5,8),true,(128433/500000)⟩⟩, .regular ⟨.polynomial 34,[46, 525, 553, 40, 44, 29, 504],⟨areaIndex (0,3,7),true,(236337/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[92, 524, 30, 563, 41, 70, 514],⟨areaIndex (5,6,7),true,(78051/250000)⟩⟩, .regular ⟨.polynomial 109,[36, 0, 540, 73, 543, 71, 440],⟨areaIndex (4,6,7),true,(224597/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[8, 28, 60, 551, 47, 66, 522],⟨areaIndex (6,7,8),true,(211699/1000000)⟩⟩, .regular ⟨.polynomial 36,[579, 31, 28],⟨areaIndex (0,1,3),true,(469999/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[580, 31, 22],⟨areaIndex (0,1,4),true,(411871/1000000)⟩⟩, .regular ⟨.polynomial 38,[581, 568, 29],⟨areaIndex (0,1,7),true,(333153/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(333153/1000000)⟩, ⟨areaIndex (0,1,4),true,(411871/1000000)⟩, ⟨areaIndex (0,1,3),true,(469999/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(211699/1000000)⟩, ⟨areaIndex (4,6,7),true,(224597/1000000)⟩, ⟨areaIndex (5,6,7),true,(78051/250000)⟩,
   ⟨areaIndex (0,3,7),true,(236337/1000000)⟩, ⟨areaIndex (1,5,8),true,(128433/500000)⟩, ⟨areaIndex (4,8,9),true,(159731/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(189813/1000000)⟩, ⟨areaIndex (0,2,7),true,(127199/500000)⟩, ⟨areaIndex (3,8,9),true,(190623/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 39,[582, 32, 555],⟨areaIndex (0,1,8),true,(1417/4000)⟩⟩, .regular ⟨.polynomial 40,[583, 569, 30],⟨areaIndex (0,1,9),true,(402997/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[17, 23, 544],⟨areaIndex (0,3,5),true,(277413/500000)⟩⟩, .regular ⟨.polynomial 42,[9, 569, 26],⟨areaIndex (0,3,9),true,(426569/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[576, 25, 541],⟨areaIndex (0,4,5),true,(38561/100000)⟩⟩, .regular ⟨.polynomial 44,[69, 571, 22],⟨areaIndex (0,4,9),true,(533937/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[509, 574, 80],⟨areaIndex (0,8,9),false,(126109/200000)⟩⟩, .regular ⟨.polynomial 47,[21, 567, 558],⟨areaIndex (1,2,3),true,(352163/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[76, 15, 550],⟨areaIndex (1,3,5),true,(46423/62500)⟩⟩, .regular ⟨.polynomial 49,[76, 28, 537],⟨areaIndex (1,8,9),true,(525319/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[561, 557, 36],⟨areaIndex (2,3,4),true,(334539/1000000)⟩⟩, .regular ⟨.polynomial 110,[562, 39, 48],⟨areaIndex (2,3,5),true,(150213/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(150213/200000)⟩, ⟨areaIndex (2,3,4),true,(334539/1000000)⟩, ⟨areaIndex (1,8,9),true,(525319/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(46423/62500)⟩, ⟨areaIndex (1,2,3),true,(352163/1000000)⟩, ⟨areaIndex (0,8,9),false,(126109/200000)⟩,
   ⟨areaIndex (0,4,9),true,(533937/1000000)⟩, ⟨areaIndex (0,4,5),true,(38561/100000)⟩, ⟨areaIndex (0,3,9),true,(426569/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(277413/500000)⟩, ⟨areaIndex (0,1,9),true,(402997/1000000)⟩, ⟨areaIndex (0,1,8),true,(1417/4000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 111,[70, 30, 540],⟨areaIndex (2,8,9),true,(8291/25000)⟩⟩, .regular ⟨.polynomial 52,[555, 24, 544],⟨areaIndex (3,5,9),true,(376623/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[90, 37, 544],⟨areaIndex (3,6,9),true,(33857/100000)⟩⟩, .regular ⟨.polynomial 112,[19, 32, 545],⟨areaIndex (4,6,9),true,(210881/500000)⟩⟩,
   .regular ⟨.polynomial 55,[8],⟨areaIndex (1,2,5),true,(352163/1000000)⟩⟩, .regular ⟨.polynomial 56,[12],⟨areaIndex (0,2,5),true,(38561/100000)⟩⟩,
   .regular ⟨.polynomial 58,[7],⟨areaIndex (2,4,5),false,(665461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,4,5, true⟩,[545, 43, 52, 601, 538, 532],⟨areaIndex (4,5,6),false,(288297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,3, false⟩,[545, 575, 52, 602, 22, 88],⟨areaIndex (1,3,6),true,(202399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,4, false⟩,[546, 576, 53, 603, 22, 43],⟨areaIndex (1,4,6),true,(135201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[547, 577, 54, 604, 22, 89],⟨areaIndex (1,6,7),true,(73773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,9, false⟩,[548, 578, 55, 605, 21, 13],⟨areaIndex (1,6,9),true,(217743/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(217743/1000000)⟩, ⟨areaIndex (1,6,7),true,(73773/500000)⟩, ⟨areaIndex (1,4,6),true,(135201/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(202399/1000000)⟩, ⟨areaIndex (4,5,6),false,(288297/500000)⟩, ⟨areaIndex (2,4,5),false,(665461/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(38561/100000)⟩, ⟨areaIndex (1,2,5),true,(352163/1000000)⟩, ⟨areaIndex (4,6,9),true,(210881/500000)⟩,
   ⟨areaIndex (3,6,9),true,(33857/100000)⟩, ⟨areaIndex (3,5,9),true,(376623/1000000)⟩, ⟨areaIndex (2,8,9),true,(8291/25000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[549, 579, 56, 606, 34, 38, 82],⟨areaIndex (2,6,7),true,(44881/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, false⟩,[550, 580, 57, 607, 45, 588, 12],⟨areaIndex (2,6,9),true,(94237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[551, 581, 58, 608, 32, 586, 83],⟨areaIndex (3,6,7),true,(37547/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,4,7, true⟩,[552, 582, 59, 609, 91, 39, 86],⟨areaIndex (4,6,7),true,(227867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, false⟩,[553, 583, 60, 610, 21, 538],⟨areaIndex (6,8,9),false,(64129/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,3, true⟩,[553, 5, 597, 611, 31, 25],⟨areaIndex (0,3,6),true,(176003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,4, true⟩,[554, 6, 598, 612, 31, 24],⟨areaIndex (0,4,6),true,(185669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,8, true⟩,[555, 7, 599, 613, 30, 77],⟨areaIndex (0,6,8),true,(84277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,4,8, false⟩,[556, 8, 600, 614, 604, 54, 40],⟨areaIndex (4,6,8),true,(7509/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,5,8, true⟩,[557, 9, 601, 615, 54, 40, 564],⟨areaIndex (5,6,8),true,(21771/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[553, 571, 55, 606, 36, 61, 25],⟨areaIndex (1,3,8),true,(394959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[554, 572, 56, 607, 35, 47, 48],⟨areaIndex (1,7,8),true,(150349/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(150349/500000)⟩, ⟨areaIndex (1,3,8),true,(394959/1000000)⟩, ⟨areaIndex (5,6,8),true,(21771/125000)⟩,
   ⟨areaIndex (4,6,8),true,(7509/62500)⟩, ⟨areaIndex (0,6,8),true,(84277/500000)⟩, ⟨areaIndex (0,4,6),true,(185669/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(176003/1000000)⟩, ⟨areaIndex (6,8,9),false,(64129/125000)⟩, ⟨areaIndex (4,6,7),true,(227867/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(37547/250000)⟩, ⟨areaIndex (2,6,9),true,(94237/500000)⟩, ⟨areaIndex (2,6,7),true,(44881/250000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[29, 564, 602, 99, 34, 26],⟨areaIndex (1,7,9),true,(68459/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[551, 60, 0, 597, 38, 62, 31],⟨areaIndex (0,4,7),true,(86073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[552, 61, 1, 598, 37, 53, 84],⟨areaIndex (0,7,8),true,(324281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[548, 65, 586, 590, 27, 587],⟨areaIndex (2,5,7),true,(17479/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[485, 77, 0, 591, 29, 585],⟨areaIndex (3,4,7),true,(74751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[548, 58, 59, 588, 23, 36, 88],⟨areaIndex (0,5,7),true,(217361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,4,8, false⟩,[475, 572, 65, 15, 586, 9, 50],⟨areaIndex (4,7,8),true,(121523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[23, 9, 10, 580, 590, 3, 18],⟨areaIndex (2,7,8),true,(2917/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[24, 10, 11, 581, 3, 81, 17],⟨areaIndex (3,7,8),true,(49383/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,9, true⟩,[25, 11, 12, 582, 588, 31, 30],⟨areaIndex (3,8,9),true,(95853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,2,9, false⟩,[17, 574, 576, 49, 20, 33],⟨areaIndex (2,7,9),true,(94283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,4,9, true⟩,[18, 575, 577, 50, 31, 55],⟨areaIndex (4,7,9),true,(10541/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(10541/100000)⟩, ⟨areaIndex (2,7,9),true,(94283/1000000)⟩, ⟨areaIndex (3,8,9),true,(95853/500000)⟩,
   ⟨areaIndex (3,7,8),true,(49383/250000)⟩, ⟨areaIndex (2,7,8),true,(2917/20000)⟩, ⟨areaIndex (4,7,8),true,(121523/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(217361/500000)⟩, ⟨areaIndex (3,4,7),true,(74751/500000)⟩, ⟨areaIndex (2,5,7),true,(17479/62500)⟩,
   ⟨areaIndex (0,7,8),true,(324281/1000000)⟩, ⟨areaIndex (0,4,7),true,(86073/250000)⟩, ⟨areaIndex (1,7,9),true,(68459/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(6,9,8), 7,6,8, false⟩,[19, 576, 578, 51, 19],⟨areaIndex (6,7,8),false,(40879/125000)⟩⟩, .regular ⟨.polynomial 60,[631, 19, 28],⟨areaIndex (0,1,3),true,(235701/500000)⟩⟩,
   .regular ⟨.polynomial 61,[632, 19, 28],⟨areaIndex (0,1,4),true,(41387/100000)⟩⟩, .regular ⟨.polynomial 62,[633, 620, 28],⟨areaIndex (0,1,7),true,(166773/500000)⟩⟩,
   .regular ⟨.polynomial 0,[634, 20, 607],⟨areaIndex (0,1,8),true,(177277/500000)⟩⟩, .regular ⟨.polynomial 1,[635, 621, 29],⟨areaIndex (0,1,9),true,(403743/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[16, 620, 6],⟨areaIndex (0,4,9),true,(271351/500000)⟩⟩, .regular ⟨.polynomial 4,[13, 621, 587],⟨areaIndex (0,5,9),true,(310361/500000)⟩⟩,
   .regular ⟨.polynomial 5,[17, 622, 584],⟨areaIndex (0,8,9),true,(510281/1000000)⟩⟩, .regular ⟨.polynomial 65,[22, 64, 599],⟨areaIndex (1,3,5),true,(29793/40000)⟩⟩,
   .regular ⟨.polynomial 66,[618, 21, 81],⟨areaIndex (1,3,9),true,(6543/20000)⟩⟩, .regular ⟨.polynomial 67,[72, 22, 591],⟨areaIndex (1,5,9),true,(90149/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(90149/125000)⟩, ⟨areaIndex (1,3,9),true,(6543/20000)⟩, ⟨areaIndex (1,3,5),true,(29793/40000)⟩,
   ⟨areaIndex (0,8,9),true,(510281/1000000)⟩, ⟨areaIndex (0,5,9),true,(310361/500000)⟩, ⟨areaIndex (0,4,9),true,(271351/500000)⟩,
   ⟨areaIndex (0,1,9),true,(403743/1000000)⟩, ⟨areaIndex (0,1,8),true,(177277/500000)⟩, ⟨areaIndex (0,1,7),true,(166773/500000)⟩,
   ⟨areaIndex (0,1,4),true,(41387/100000)⟩, ⟨areaIndex (0,1,3),true,(235701/500000)⟩, ⟨areaIndex (6,7,8),false,(40879/125000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 90,[24, 23, 588],⟨areaIndex (1,8,9),true,(66327/125000)⟩⟩, .regular ⟨.polynomial 68,[612, 608, 20],⟨areaIndex (2,3,4),true,(167751/500000)⟩⟩,
   .regular ⟨.polynomial 113,[613, 22, 99],⟨areaIndex (2,3,5),true,(376071/500000)⟩⟩, .regular ⟨.polynomial 114,[610, 16, 15],⟨areaIndex (2,4,9),true,(292693/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[20, 17, 592],⟨areaIndex (2,8,9),true,(333133/1000000)⟩⟩, .regular ⟨.polynomial 69,[607, 20, 598],⟨areaIndex (3,5,7),true,(95883/250000)⟩⟩,
   .regular ⟨.polynomial 70,[608, 20, 597],⟨areaIndex (3,5,9),true,(188853/500000)⟩⟩, .regular ⟨.polynomial 115,[39, 19, 597],⟨areaIndex (4,6,9),true,(426277/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[18, 636, 650, 64, 592],⟨areaIndex (0,3,6),true,(88139/500000)⟩⟩, .regular ⟨.polynomial 6,[18, 637, 651, 14, 593],⟨areaIndex (0,4,6),true,(93891/500000)⟩⟩,
   .regular ⟨.polynomial 74,[652, 13, 17, 638, 594],⟨areaIndex (0,6,8),true,(84887/500000)⟩⟩, .regular ⟨.polynomial 8,[21, 626, 653, 36, 596],⟨areaIndex (1,3,6),true,(203211/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(203211/1000000)⟩, ⟨areaIndex (0,6,8),true,(84887/500000)⟩, ⟨areaIndex (0,4,6),true,(93891/500000)⟩,
   ⟨areaIndex (0,3,6),true,(88139/500000)⟩, ⟨areaIndex (4,6,9),true,(426277/1000000)⟩, ⟨areaIndex (3,5,9),true,(188853/500000)⟩,
   ⟨areaIndex (3,5,7),true,(95883/250000)⟩, ⟨areaIndex (2,8,9),true,(333133/1000000)⟩, ⟨areaIndex (2,4,9),true,(292693/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(376071/500000)⟩, ⟨areaIndex (2,3,4),true,(167751/500000)⟩, ⟨areaIndex (1,8,9),true,(66327/125000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 10,[654, 36, 20, 627, 597],⟨areaIndex (1,6,7),true,(74383/500000)⟩⟩, .regular ⟨.polynomial 99,[655, 12, 19, 628, 598],⟨areaIndex (1,6,9),true,(5479/25000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 621, 625, 622, 583],⟨areaIndex (2,5,7),true,(279893/1000000)⟩⟩, .regular ⟨.polynomial 116,[67, 620, 17, 13, 520],⟨areaIndex (1,3,4),true,(155811/500000)⟩⟩,
   .regular ⟨.polynomial 92,[14, 10, 627, 621, 521],⟨areaIndex (3,4,7),true,(30281/200000)⟩⟩, .regular ⟨.polynomial 76,[654, 622, 72, 15, 58],⟨areaIndex (0,3,4),true,(273093/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[660, 45, 8, 633, 581],⟨areaIndex (1,4,6),true,(8503/62500)⟩⟩, .regular ⟨.polynomial 121,[52, 607, 34, 609, 30],⟨areaIndex (3,7,9),true,(98883/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[27, 88, 652, 19, 73],⟨areaIndex (1,4,8),true,(168077/1000000)⟩⟩, .regular ⟨.polynomial 93,[96, 612, 24, 623, 585],⟨areaIndex (0,5,8),true,(507/2500)⟩⟩,
   .regular ⟨.polynomial 94,[28, 17, 25, 645, 592],⟨areaIndex (0,2,9),true,(52911/200000)⟩⟩, .regular ⟨.polynomial 95,[29, 611, 649, 22, 76],⟨areaIndex (1,7,9),true,(137809/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(137809/1000000)⟩, ⟨areaIndex (0,2,9),true,(52911/200000)⟩, ⟨areaIndex (0,5,8),true,(507/2500)⟩,
   ⟨areaIndex (1,4,8),true,(168077/1000000)⟩, ⟨areaIndex (3,7,9),true,(98883/1000000)⟩, ⟨areaIndex (1,4,6),true,(8503/62500)⟩,
   ⟨areaIndex (0,3,4),true,(273093/1000000)⟩, ⟨areaIndex (3,4,7),true,(30281/200000)⟩, ⟨areaIndex (1,3,4),true,(155811/500000)⟩,
   ⟨areaIndex (2,5,7),true,(279893/1000000)⟩, ⟨areaIndex (1,6,9),true,(5479/25000)⟩, ⟨areaIndex (1,6,7),true,(74383/500000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 106,[58, 612, 19, 614, 55],⟨areaIndex (2,7,9),true,(47277/500000)⟩⟩, .regular ⟨.polynomial 117,[17, 613, 93, 615, 56],⟨areaIndex (4,7,9),true,(26557/250000)⟩⟩,
   .regular ⟨.polynomial 96,[78, 4, 23, 33, 69, 101, 601],⟨areaIndex (0,2,8),true,(434709/1000000)⟩⟩, .regular ⟨.polynomial 80,[25, 5, 632, 0, 24, 659, 68],⟨areaIndex (0,3,8),true,(26811/100000)⟩⟩,
   .regular ⟨.polynomial 21,[80, 654, 639, 34, 648, 5, 608],⟨areaIndex (1,2,7),true,(16739/100000)⟩⟩, .regular ⟨.polynomial 97,[31, 655, 23, 35, 649, 33, 609],⟨areaIndex (1,5,7),true,(3107/6250)⟩⟩,
   .regular ⟨.polynomial 98,[28, 0, 635, 1, 638, 650, 535],⟨areaIndex (1,4,7),true,(129389/500000)⟩⟩, .regular ⟨.polynomial 118,[633, 27, 622, 29, 24, 100, 72],⟨areaIndex (3,8,9),true,(195527/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[39, 7, 35, 3, 38, 48, 602],⟨areaIndex (0,2,7),true,(258551/1000000)⟩⟩, .regular ⟨.polynomial 107,[85, 630, 30, 12, 76, 637, 608],⟨areaIndex (2,4,8),true,(7753/40000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 13, 34, 638, 35, 631, 609],⟨areaIndex (4,8,9),true,(162577/1000000)⟩⟩, .regular ⟨.polynomial 122,[45, 626, 36, 13, 41, 637, 615],⟨areaIndex (1,5,8),true,(10423/40000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(10423/40000)⟩, ⟨areaIndex (4,8,9),true,(162577/1000000)⟩, ⟨areaIndex (2,4,8),true,(7753/40000)⟩,
   ⟨areaIndex (0,2,7),true,(258551/1000000)⟩, ⟨areaIndex (3,8,9),true,(195527/1000000)⟩, ⟨areaIndex (1,4,7),true,(129389/500000)⟩,
   ⟨areaIndex (1,5,7),true,(3107/6250)⟩, ⟨areaIndex (1,2,7),true,(16739/100000)⟩, ⟨areaIndex (0,3,8),true,(26811/100000)⟩,
   ⟨areaIndex (0,2,8),true,(434709/1000000)⟩, ⟨areaIndex (4,7,9),true,(26557/250000)⟩, ⟨areaIndex (2,7,9),true,(47277/500000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 34,[46, 628, 656, 40, 44, 29, 607],⟨areaIndex (0,3,7),true,(119321/500000)⟩⟩, .regular ⟨.polynomial 108,[94, 627, 30, 666, 41, 70, 617],⟨areaIndex (5,6,7),true,(158699/500000)⟩⟩,
   .regular ⟨.polynomial 109,[36, 0, 643, 73, 646, 71, 543],⟨areaIndex (4,6,7),true,(114521/500000)⟩⟩, .regular ⟨.polynomial 102,[8, 28, 61, 654, 47, 66, 625],⟨areaIndex (6,7,8),true,(216469/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[682, 31, 28],⟨areaIndex (0,1,3),true,(472489/1000000)⟩⟩, .regular ⟨.polynomial 37,[683, 31, 22],⟨areaIndex (0,1,4),true,(41683/100000)⟩⟩,
   .regular ⟨.polynomial 38,[684, 671, 29],⟨areaIndex (0,1,7),true,(167383/500000)⟩⟩, .regular ⟨.polynomial 39,[685, 32, 658],⟨areaIndex (0,1,8),true,(177887/500000)⟩⟩,
   .regular ⟨.polynomial 40,[686, 672, 30],⟨areaIndex (0,1,9),true,(10129/25000)⟩⟩, .regular ⟨.polynomial 103,[17, 23, 647],⟨areaIndex (0,3,5),true,(56391/100000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 672, 26],⟨areaIndex (0,3,9),true,(17221/40000)⟩⟩, .regular ⟨.polynomial 43,[679, 25, 644],⟨areaIndex (0,4,5),true,(243/625)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(243/625)⟩, ⟨areaIndex (0,3,9),true,(17221/40000)⟩, ⟨areaIndex (0,3,5),true,(56391/100000)⟩,
   ⟨areaIndex (0,1,9),true,(10129/25000)⟩, ⟨areaIndex (0,1,8),true,(177887/500000)⟩, ⟨areaIndex (0,1,7),true,(167383/500000)⟩,
   ⟨areaIndex (0,1,4),true,(41683/100000)⟩, ⟨areaIndex (0,1,3),true,(472489/1000000)⟩, ⟨areaIndex (6,7,8),true,(216469/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(114521/500000)⟩, ⟨areaIndex (5,6,7),true,(158699/500000)⟩, ⟨areaIndex (0,3,7),true,(119321/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 44,[70, 674, 22],⟨areaIndex (0,4,9),true,(3397/6250)⟩⟩, .regular ⟨.polynomial 86,[612, 677, 80],⟨areaIndex (0,8,9),false,(157631/250000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 670, 661],⟨areaIndex (1,2,3),true,(35339/100000)⟩⟩, .regular ⟨.polynomial 120,[76, 15, 653],⟨areaIndex (1,3,5),true,(374267/500000)⟩⟩,
   .regular ⟨.polynomial 49,[76, 28, 640],⟨areaIndex (1,8,9),true,(531507/1000000)⟩⟩, .regular ⟨.polynomial 50,[664, 660, 36],⟨areaIndex (2,3,4),true,(67481/200000)⟩⟩,
   .regular ⟨.polynomial 110,[665, 39, 48],⟨areaIndex (2,3,5),true,(30257/40000)⟩⟩, .regular ⟨.polynomial 111,[71, 30, 643],⟨areaIndex (2,8,9),true,(83351/250000)⟩⟩,
   .regular ⟨.polynomial 52,[658, 24, 647],⟨areaIndex (3,5,9),true,(381527/1000000)⟩⟩, .regular ⟨.polynomial 112,[18, 31, 647],⟨areaIndex (4,6,9),true,(42827/100000)⟩⟩,
   .regular ⟨.polynomial 55,[7],⟨areaIndex (1,2,5),true,(35339/100000)⟩⟩, .regular ⟨.polynomial 56,[11],⟨areaIndex (0,2,5),true,(243/625)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(243/625)⟩, ⟨areaIndex (1,2,5),true,(35339/100000)⟩, ⟨areaIndex (4,6,9),true,(42827/100000)⟩,
   ⟨areaIndex (3,5,9),true,(381527/1000000)⟩, ⟨areaIndex (2,8,9),true,(83351/250000)⟩, ⟨areaIndex (2,3,5),true,(30257/40000)⟩,
   ⟨areaIndex (2,3,4),true,(67481/200000)⟩, ⟨areaIndex (1,8,9),true,(531507/1000000)⟩, ⟨areaIndex (1,3,5),true,(374267/500000)⟩,
   ⟨areaIndex (1,2,3),true,(35339/100000)⟩, ⟨areaIndex (0,8,9),false,(157631/250000)⟩, ⟨areaIndex (0,4,9),true,(3397/6250)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 58,[6],⟨areaIndex (2,4,5),false,(132519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,4,5, true⟩,[647, 42, 51, 703, 640, 634],⟨areaIndex (4,5,6),false,(576269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,3, false⟩,[647, 677, 51, 704, 21, 87],⟨areaIndex (1,3,6),true,(101733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,4, false⟩,[648, 678, 52, 705, 21, 42],⟨areaIndex (1,4,6),true,(68597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[649, 679, 53, 706, 21, 88],⟨areaIndex (1,6,7),true,(37263/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,9, false⟩,[650, 680, 54, 707, 20, 12],⟨areaIndex (1,6,9),true,(109851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[651, 681, 55, 708, 33, 37, 82],⟨areaIndex (2,6,7),true,(45377/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, false⟩,[652, 682, 56, 709, 44, 690, 11],⟨areaIndex (2,6,9),true,(47407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[653, 683, 57, 710, 31, 688, 83],⟨areaIndex (3,6,7),true,(474/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,4,7, true⟩,[654, 684, 58, 711, 91, 38, 86],⟨areaIndex (4,6,7),true,(116273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, false⟩,[655, 685, 59, 712, 20, 640],⟨areaIndex (6,8,9),false,(513027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,3, true⟩,[655, 5, 699, 713, 30, 24],⟨areaIndex (0,3,6),true,(44317/250000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(44317/250000)⟩, ⟨areaIndex (6,8,9),false,(513027/1000000)⟩, ⟨areaIndex (4,6,7),true,(116273/500000)⟩,
   ⟨areaIndex (3,6,7),true,(474/3125)⟩, ⟨areaIndex (2,6,9),true,(47407/250000)⟩, ⟨areaIndex (2,6,7),true,(45377/250000)⟩,
   ⟨areaIndex (1,6,9),true,(109851/500000)⟩, ⟨areaIndex (1,6,7),true,(37263/250000)⟩, ⟨areaIndex (1,4,6),true,(68597/500000)⟩,
   ⟨areaIndex (1,3,6),true,(101733/500000)⟩, ⟨areaIndex (4,5,6),false,(576269/1000000)⟩, ⟨areaIndex (2,4,5),false,(132519/200000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 6,0,4, true⟩,[656, 6, 700, 714, 30, 23],⟨areaIndex (0,4,6),true,(47131/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,8, true⟩,[657, 7, 701, 715, 29, 76],⟨areaIndex (0,6,8),true,(170013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,4,8, false⟩,[658, 8, 702, 716, 706, 53, 39],⟨areaIndex (4,6,8),true,(30349/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,5,8, true⟩,[659, 9, 703, 717, 53, 39, 666],⟨areaIndex (5,6,8),true,(11051/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[655, 673, 54, 708, 35, 60, 24],⟨areaIndex (1,3,8),true,(199439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[656, 674, 55, 709, 34, 46, 47],⟨areaIndex (1,7,8),true,(15233/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[28, 666, 704, 99, 33, 25],⟨areaIndex (1,7,9),true,(69077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[653, 59, 0, 699, 37, 61, 30],⟨areaIndex (0,4,7),true,(350727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[654, 60, 1, 700, 36, 52, 83],⟨areaIndex (0,7,8),true,(2637/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[650, 64, 688, 692, 26, 689],⟨areaIndex (2,5,7),true,(70201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[587, 76, 0, 693, 28, 687],⟨areaIndex (3,4,7),true,(15221/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[650, 57, 58, 690, 23, 35, 87],⟨areaIndex (0,5,7),true,(438157/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(438157/1000000)⟩, ⟨areaIndex (3,4,7),true,(15221/100000)⟩, ⟨areaIndex (2,5,7),true,(70201/250000)⟩,
   ⟨areaIndex (0,7,8),true,(2637/8000)⟩, ⟨areaIndex (0,4,7),true,(350727/1000000)⟩, ⟨areaIndex (1,7,9),true,(69077/500000)⟩,
   ⟨areaIndex (1,7,8),true,(15233/50000)⟩, ⟨areaIndex (1,3,8),true,(199439/500000)⟩, ⟨areaIndex (5,6,8),true,(11051/62500)⟩,
   ⟨areaIndex (4,6,8),true,(30349/250000)⟩, ⟨areaIndex (0,6,8),true,(170013/1000000)⟩, ⟨areaIndex (0,4,6),true,(47131/250000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,4,8, false⟩,[577, 674, 64, 15, 688, 9, 49],⟨areaIndex (4,7,8),true,(1231/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[23, 9, 10, 682, 692, 3, 18],⟨areaIndex (2,7,8),true,(73423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[24, 10, 11, 683, 3, 80, 17],⟨areaIndex (3,7,8),true,(50171/250000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,2,9, false⟩,[16, 675, 677, 47, 19, 31],⟨areaIndex (2,7,9),true,(94813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,4,9, true⟩,[17, 676, 678, 48, 30, 53],⟨areaIndex (4,7,9),true,(53553/500000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,6,8, false⟩,[18, 677, 679, 49, 18],⟨areaIndex (6,7,8),false,(327027/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[732, 18, 27],⟨areaIndex (0,1,3),true,(236867/500000)⟩⟩, .regular ⟨.polynomial 61,[733, 18, 27],⟨areaIndex (0,1,4),true,(209359/500000)⟩⟩,
   .regular ⟨.polynomial 62,[734, 721, 27],⟨areaIndex (0,1,7),true,(83763/250000)⟩⟩, .regular ⟨.polynomial 0,[735, 19, 708],⟨areaIndex (0,1,8),true,(356013/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[736, 722, 28],⟨areaIndex (0,1,9),true,(202851/500000)⟩⟩, .regular ⟨.polynomial 3,[15, 721, 6],⟨areaIndex (0,4,9),true,(550833/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(550833/1000000)⟩, ⟨areaIndex (0,1,9),true,(202851/500000)⟩, ⟨areaIndex (0,1,8),true,(356013/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(83763/250000)⟩, ⟨areaIndex (0,1,4),true,(209359/500000)⟩, ⟨areaIndex (0,1,3),true,(236867/500000)⟩,
   ⟨areaIndex (6,7,8),false,(327027/1000000)⟩, ⟨areaIndex (4,7,9),true,(53553/500000)⟩, ⟨areaIndex (2,7,9),true,(94813/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(50171/250000)⟩, ⟨areaIndex (2,7,8),true,(73423/500000)⟩, ⟨areaIndex (4,7,8),true,(1231/10000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 4,[12, 722, 688],⟨areaIndex (0,5,9),true,(624157/1000000)⟩⟩, .regular ⟨.polynomial 5,[16, 723, 685],⟨areaIndex (0,8,9),true,(33/64)⟩⟩,
   .regular ⟨.polynomial 65,[21, 62, 700],⟨areaIndex (1,3,5),true,(752453/1000000)⟩⟩, .regular ⟨.polynomial 66,[719, 20, 79],⟨areaIndex (1,3,9),true,(330037/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[70, 21, 692],⟨areaIndex (1,5,9),true,(364137/500000)⟩⟩, .regular ⟨.polynomial 90,[23, 22, 689],⟨areaIndex (1,8,9),true,(267907/500000)⟩⟩,
   .regular ⟨.polynomial 68,[713, 709, 19],⟨areaIndex (2,3,4),true,(33821/100000)⟩⟩, .regular ⟨.polynomial 113,[714, 21, 97],⟨areaIndex (2,3,5),true,(94667/125000)⟩⟩,
   .regular ⟨.polynomial 123,[715, 18, 17],⟨areaIndex (2,3,8),true,(44053/100000)⟩⟩, .regular ⟨.polynomial 114,[712, 17, 16],⟨areaIndex (2,4,9),true,(294919/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[20, 18, 694],⟨areaIndex (2,8,9),true,(334659/1000000)⟩⟩, .regular ⟨.polynomial 69,[709, 20, 700],⟨areaIndex (3,5,7),true,(96671/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(96671/250000)⟩, ⟨areaIndex (2,8,9),true,(334659/1000000)⟩, ⟨areaIndex (2,4,9),true,(294919/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(44053/100000)⟩, ⟨areaIndex (2,3,5),true,(94667/125000)⟩, ⟨areaIndex (2,3,4),true,(33821/100000)⟩,
   ⟨areaIndex (1,8,9),true,(267907/500000)⟩, ⟨areaIndex (1,5,9),true,(364137/500000)⟩, ⟨areaIndex (1,3,9),true,(330037/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(752453/1000000)⟩, ⟨areaIndex (0,8,9),true,(33/64)⟩, ⟨areaIndex (0,5,9),true,(624157/1000000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 115,[38, 19, 698],⟨areaIndex (4,6,9),true,(108163/250000)⟩⟩, .regular ⟨.polynomial 104,[18, 737, 751, 62, 693],⟨areaIndex (0,3,6),true,(177513/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 738, 752, 14, 694],⟨areaIndex (0,4,6),true,(19033/100000)⟩⟩, .regular ⟨.polynomial 74,[753, 13, 17, 739, 695],⟨areaIndex (0,6,8),true,(171109/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 727, 754, 35, 697],⟨areaIndex (1,3,6),true,(204677/1000000)⟩⟩, .regular ⟨.polynomial 10,[755, 35, 20, 728, 698],⟨areaIndex (1,6,7),true,(150049/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[756, 12, 19, 729, 699],⟨areaIndex (1,6,9),true,(220839/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 722, 726, 723, 684],⟨areaIndex (2,5,7),true,(140499/500000)⟩⟩,
   .regular ⟨.polynomial 116,[65, 721, 17, 13, 621],⟨areaIndex (1,3,4),true,(19801/62500)⟩⟩, .regular ⟨.polynomial 92,[14, 9, 728, 722, 622],⟨areaIndex (3,4,7),true,(6149/40000)⟩⟩,
   .regular ⟨.polynomial 76,[755, 723, 70, 15, 57],⟨areaIndex (0,3,4),true,(277479/1000000)⟩⟩, .regular ⟨.polynomial 121,[50, 707, 32, 709, 29],⟨areaIndex (3,7,9),true,(20041/200000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(20041/200000)⟩, ⟨areaIndex (0,3,4),true,(277479/1000000)⟩, ⟨areaIndex (3,4,7),true,(6149/40000)⟩,
   ⟨areaIndex (1,3,4),true,(19801/62500)⟩, ⟨areaIndex (2,5,7),true,(140499/500000)⟩, ⟨areaIndex (1,6,9),true,(220839/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(150049/1000000)⟩, ⟨areaIndex (1,3,6),true,(204677/1000000)⟩, ⟨areaIndex (0,6,8),true,(171109/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(19033/100000)⟩, ⟨areaIndex (0,3,6),true,(177513/1000000)⟩, ⟨areaIndex (4,6,9),true,(108163/250000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 105,[26, 85, 752, 18, 70],⟨areaIndex (1,4,8),true,(85413/500000)⟩⟩, .regular ⟨.polynomial 93,[93, 712, 23, 723, 685],⟨areaIndex (0,5,8),true,(823/4000)⟩⟩,
   .regular ⟨.polynomial 94,[27, 15, 24, 745, 692],⟨areaIndex (0,2,9),true,(267127/1000000)⟩⟩, .regular ⟨.polynomial 95,[28, 711, 749, 21, 73],⟨areaIndex (1,7,9),true,(13887/100000)⟩⟩,
   .regular ⟨.polynomial 106,[56, 712, 17, 714, 53],⟨areaIndex (2,7,9),true,(95041/1000000)⟩⟩, .regular ⟨.polynomial 117,[16, 713, 90, 715, 54],⟨areaIndex (4,7,9),true,(107901/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[75, 4, 22, 32, 67, 98, 701],⟨areaIndex (0,2,8),true,(441417/1000000)⟩⟩, .regular ⟨.polynomial 80,[24, 5, 732, 0, 23, 759, 66],⟨areaIndex (0,3,8),true,(10931/40000)⟩⟩,
   .regular ⟨.polynomial 21,[77, 754, 739, 33, 748, 5, 708],⟨areaIndex (1,2,7),true,(33667/200000)⟩⟩, .regular ⟨.polynomial 97,[30, 755, 21, 34, 749, 32, 709],⟨areaIndex (1,5,7),true,(100503/200000)⟩⟩,
   .regular ⟨.polynomial 124,[762, 15, 95, 772, 34, 745, 80],⟨areaIndex (1,4,6),true,(68899/500000)⟩⟩, .regular ⟨.polynomial 98,[28, 1, 736, 2, 739, 751, 636],⟨areaIndex (1,4,7),true,(262371/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(262371/1000000)⟩, ⟨areaIndex (1,4,6),true,(68899/500000)⟩, ⟨areaIndex (1,5,7),true,(100503/200000)⟩,
   ⟨areaIndex (1,2,7),true,(33667/200000)⟩, ⟨areaIndex (0,3,8),true,(10931/40000)⟩, ⟨areaIndex (0,2,8),true,(441417/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(107901/1000000)⟩, ⟨areaIndex (2,7,9),true,(95041/1000000)⟩, ⟨areaIndex (1,7,9),true,(13887/100000)⟩,
   ⟨areaIndex (0,2,9),true,(267127/1000000)⟩, ⟨areaIndex (0,5,8),true,(823/4000)⟩, ⟨areaIndex (1,4,8),true,(85413/500000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 118,[734, 26, 723, 29, 75, 98, 71],⟨areaIndex (3,8,9),true,(20047/100000)⟩⟩, .regular ⟨.polynomial 101,[39, 8, 35, 4, 38, 47, 703],⟨areaIndex (0,2,7),true,(52403/200000)⟩⟩,
   .regular ⟨.polynomial 107,[83, 731, 30, 13, 75, 738, 709],⟨areaIndex (2,4,8),true,(2463/12500)⟩⟩, .regular ⟨.polynomial 33,[78, 14, 34, 739, 35, 732, 710],⟨areaIndex (4,8,9),true,(165221/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[45, 727, 36, 14, 41, 738, 716],⟨areaIndex (1,5,8),true,(264029/1000000)⟩⟩, .regular ⟨.polynomial 34,[46, 729, 757, 40, 44, 80, 708],⟨areaIndex (0,3,7),true,(30143/125000)⟩⟩,
   .regular ⟨.polynomial 108,[92, 728, 81, 767, 41, 69, 718],⟨areaIndex (5,6,7),true,(80517/250000)⟩⟩, .regular ⟨.polynomial 109,[36, 0, 744, 72, 747, 70, 644],⟨areaIndex (4,6,7),true,(11643/50000)⟩⟩,
   .regular ⟨.polynomial 102,[8, 28, 60, 755, 47, 65, 726],⟨areaIndex (6,7,8),true,(220497/1000000)⟩⟩, .regular ⟨.polynomial 36,[783, 31, 28],⟨areaIndex (0,1,3),true,(47519/100000)⟩⟩,
   .regular ⟨.polynomial 37,[784, 31, 11],⟨areaIndex (0,1,4),true,(52641/125000)⟩⟩, .regular ⟨.polynomial 38,[785, 772, 29],⟨areaIndex (0,1,7),true,(336049/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(336049/1000000)⟩, ⟨areaIndex (0,1,4),true,(52641/125000)⟩, ⟨areaIndex (0,1,3),true,(47519/100000)⟩,
   ⟨areaIndex (6,7,8),true,(220497/1000000)⟩, ⟨areaIndex (4,6,7),true,(11643/50000)⟩, ⟨areaIndex (5,6,7),true,(80517/250000)⟩,
   ⟨areaIndex (0,3,7),true,(30143/125000)⟩, ⟨areaIndex (1,5,8),true,(264029/1000000)⟩, ⟨areaIndex (4,8,9),true,(165221/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(2463/12500)⟩, ⟨areaIndex (0,2,7),true,(52403/200000)⟩, ⟨areaIndex (3,8,9),true,(20047/100000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 39,[786, 32, 759],⟨areaIndex (0,1,8),true,(357109/1000000)⟩⟩, .regular ⟨.polynomial 40,[787, 773, 30],⟨areaIndex (0,1,9),true,(406839/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 8, 757],⟨areaIndex (0,2,3),true,(596159/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 773, 27],⟨areaIndex (0,3,9),true,(434349/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[780, 26, 745],⟨areaIndex (0,4,5),true,(1567/4000)⟩⟩, .regular ⟨.polynomial 44,[69, 775, 23],⟨areaIndex (0,4,9),true,(137907/250000)⟩⟩,
   .regular ⟨.polynomial 86,[713, 778, 79],⟨areaIndex (0,8,9),false,(630519/1000000)⟩⟩, .regular ⟨.polynomial 47,[22, 771, 762],⟨areaIndex (1,2,3),true,(70867/200000)⟩⟩,
   .regular ⟨.polynomial 120,[75, 15, 754],⟨areaIndex (1,3,5),true,(755907/1000000)⟩⟩, .regular ⟨.polynomial 49,[75, 29, 741],⟨areaIndex (1,8,9),true,(53653/100000)⟩⟩,
   .regular ⟨.polynomial 50,[765, 761, 36],⟨areaIndex (2,3,4),true,(13589/40000)⟩⟩, .regular ⟨.polynomial 110,[766, 39, 47],⟨areaIndex (2,3,5),true,(380341/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(380341/500000)⟩, ⟨areaIndex (2,3,4),true,(13589/40000)⟩, ⟨areaIndex (1,8,9),true,(53653/100000)⟩,
   ⟨areaIndex (1,3,5),true,(755907/1000000)⟩, ⟨areaIndex (1,2,3),true,(70867/200000)⟩, ⟨areaIndex (0,8,9),false,(630519/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(137907/250000)⟩, ⟨areaIndex (0,4,5),true,(1567/4000)⟩, ⟨areaIndex (0,3,9),true,(434349/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(596159/1000000)⟩, ⟨areaIndex (0,1,9),true,(406839/1000000)⟩, ⟨areaIndex (0,1,8),true,(357109/1000000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 111,[70, 31, 744],⟨areaIndex (2,8,9),true,(334887/1000000)⟩⟩, .regular ⟨.polynomial 52,[759, 24, 748],⟨areaIndex (3,5,9),true,(38647/100000)⟩⟩,
   .regular ⟨.polynomial 112,[18, 32, 748],⟨areaIndex (4,6,9),true,(433761/1000000)⟩⟩, .regular ⟨.polynomial 55,[7],⟨areaIndex (1,2,5),true,(70867/200000)⟩⟩,
   .regular ⟨.polynomial 56,[11],⟨areaIndex (0,2,5),true,(1567/4000)⟩⟩, .regular ⟨.polynomial 58,[6],⟨areaIndex (2,4,5),false,(26411/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,4,5, true⟩,[748, 31, 51, 804, 741, 735],⟨areaIndex (4,5,6),false,(115197/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,3, false⟩,[748, 778, 51, 805, 21, 86],⟨areaIndex (1,3,6),true,(205019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,4, false⟩,[749, 779, 52, 806, 21, 43],⟨areaIndex (1,4,6),true,(138847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[750, 780, 53, 807, 21, 87],⟨areaIndex (1,6,7),true,(75141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,9, false⟩,[751, 781, 54, 808, 20, 12],⟨areaIndex (1,6,9),true,(110637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[752, 782, 55, 809, 20, 15, 62],⟨areaIndex (2,3,6),true,(215637/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(215637/500000)⟩, ⟨areaIndex (1,6,9),true,(110637/500000)⟩, ⟨areaIndex (1,6,7),true,(75141/500000)⟩,
   ⟨areaIndex (1,4,6),true,(138847/1000000)⟩, ⟨areaIndex (1,3,6),true,(205019/1000000)⟩, ⟨areaIndex (4,5,6),false,(115197/200000)⟩,
   ⟨areaIndex (2,4,5),false,(26411/40000)⟩, ⟨areaIndex (0,2,5),true,(1567/4000)⟩, ⟨areaIndex (1,2,5),true,(70867/200000)⟩,
   ⟨areaIndex (4,6,9),true,(433761/1000000)⟩, ⟨areaIndex (3,5,9),true,(38647/100000)⟩, ⟨areaIndex (2,8,9),true,(334887/1000000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[753, 783, 56, 810, 34, 39, 82],⟨areaIndex (2,6,7),true,(183133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, false⟩,[754, 784, 57, 811, 46, 792, 12],⟨areaIndex (2,6,9),true,(190579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[755, 785, 58, 812, 32, 790, 83],⟨areaIndex (3,6,7),true,(76503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,4,7, true⟩,[756, 786, 59, 813, 91, 39, 86],⟨areaIndex (4,6,7),true,(47319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,8,9, false⟩,[757, 787, 60, 814, 21, 742],⟨areaIndex (6,8,9),false,(256513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,3, true⟩,[757, 6, 801, 815, 31, 25],⟨areaIndex (0,3,6),true,(178549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,4, true⟩,[758, 7, 802, 816, 31, 24],⟨areaIndex (0,4,6),true,(190959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,8, true⟩,[759, 8, 803, 817, 30, 77],⟨areaIndex (0,6,8),true,(42831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,4,8, false⟩,[760, 9, 804, 818, 808, 55, 40],⟨areaIndex (4,6,8),true,(24491/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,5,8, true⟩,[761, 10, 805, 819, 55, 40, 768],⟨areaIndex (5,6,8),true,(44809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[757, 775, 56, 810, 36, 61, 25],⟨areaIndex (1,3,8),true,(202013/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[758, 776, 57, 811, 35, 47, 49],⟨areaIndex (1,7,8),true,(154089/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(154089/500000)⟩, ⟨areaIndex (1,3,8),true,(202013/500000)⟩, ⟨areaIndex (5,6,8),true,(44809/250000)⟩,
   ⟨areaIndex (4,6,8),true,(24491/200000)⟩, ⟨areaIndex (0,6,8),true,(42831/250000)⟩, ⟨areaIndex (0,4,6),true,(190959/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(178549/1000000)⟩, ⟨areaIndex (6,8,9),false,(256513/500000)⟩, ⟨areaIndex (4,6,7),true,(47319/200000)⟩,
   ⟨areaIndex (3,6,7),true,(76503/500000)⟩, ⟨areaIndex (2,6,9),true,(190579/1000000)⟩, ⟨areaIndex (2,6,7),true,(183133/1000000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[29, 768, 806, 99, 34, 26],⟨areaIndex (1,7,9),true,(17393/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[755, 61, 0, 801, 38, 62, 31],⟨areaIndex (0,4,7),true,(356153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[756, 62, 1, 802, 37, 54, 84],⟨areaIndex (0,7,8),true,(66859/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[752, 65, 790, 794, 27, 791],⟨areaIndex (2,5,7),true,(28171/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[689, 76, 0, 795, 29, 789],⟨areaIndex (3,4,7),true,(154371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[752, 59, 60, 792, 24, 36, 88],⟨areaIndex (0,5,7),true,(441211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,4,8, false⟩,[679, 776, 66, 15, 790, 9, 50],⟨areaIndex (4,7,8),true,(124543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,3, false⟩,[24, 9, 10, 784, 32, 31, 19],⟨areaIndex (2,3,8),true,(222001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[25, 10, 11, 785, 795, 4, 19],⟨areaIndex (2,7,8),true,(147673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[26, 11, 12, 786, 4, 81, 18],⟨areaIndex (3,7,8),true,(20311/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,2,9, false⟩,[17, 778, 780, 49, 20, 33],⟨areaIndex (2,7,9),true,(19051/200000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,4,9, true⟩,[18, 779, 781, 50, 32, 55],⟨areaIndex (4,7,9),true,(108581/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(108581/1000000)⟩, ⟨areaIndex (2,7,9),true,(19051/200000)⟩, ⟨areaIndex (3,7,8),true,(20311/100000)⟩,
   ⟨areaIndex (2,7,8),true,(147673/1000000)⟩, ⟨areaIndex (2,3,8),true,(222001/500000)⟩, ⟨areaIndex (4,7,8),true,(124543/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(441211/1000000)⟩, ⟨areaIndex (3,4,7),true,(154371/1000000)⟩, ⟨areaIndex (2,5,7),true,(28171/100000)⟩,
   ⟨areaIndex (0,7,8),true,(66859/200000)⟩, ⟨areaIndex (0,4,7),true,(356153/1000000)⟩, ⟨areaIndex (1,7,9),true,(17393/125000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(6,9,8), 7,6,8, false⟩,[19, 780, 782, 51, 19],⟨areaIndex (6,7,8),false,(163513/500000)⟩⟩, .regular ⟨.polynomial 60,[835, 19, 29],⟨areaIndex (0,1,3),true,(59571/125000)⟩⟩,
   .regular ⟨.polynomial 61,[836, 19, 29],⟨areaIndex (0,1,4),true,(211403/500000)⟩⟩, .regular ⟨.polynomial 62,[837, 824, 29],⟨areaIndex (0,1,7),true,(168141/500000)⟩⟩,
   .regular ⟨.polynomial 0,[838, 20, 811],⟨areaIndex (0,1,8),true,(89331/250000)⟩⟩, .regular ⟨.polynomial 1,[839, 825, 30],⟨areaIndex (0,1,9),true,(203637/500000)⟩⟩,
   .regular ⟨.polynomial 3,[16, 824, 6],⟨areaIndex (0,4,9),true,(278867/500000)⟩⟩, .regular ⟨.polynomial 4,[13, 825, 791],⟨areaIndex (0,5,9),true,(627211/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[17, 826, 788],⟨areaIndex (0,8,9),true,(104059/200000)⟩⟩, .regular ⟨.polynomial 65,[22, 64, 803],⟨areaIndex (1,3,5),true,(152211/200000)⟩⟩,
   .regular ⟨.polynomial 66,[822, 21, 82],⟨areaIndex (1,3,9),true,(332349/1000000)⟩⟩, .regular ⟨.polynomial 67,[73, 22, 795],⟨areaIndex (1,5,9),true,(734659/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(734659/1000000)⟩, ⟨areaIndex (1,3,9),true,(332349/1000000)⟩, ⟨areaIndex (1,3,5),true,(152211/200000)⟩,
   ⟨areaIndex (0,8,9),true,(104059/200000)⟩, ⟨areaIndex (0,5,9),true,(627211/1000000)⟩, ⟨areaIndex (0,4,9),true,(278867/500000)⟩,
   ⟨areaIndex (0,1,9),true,(203637/500000)⟩, ⟨areaIndex (0,1,8),true,(89331/250000)⟩, ⟨areaIndex (0,1,7),true,(168141/500000)⟩,
   ⟨areaIndex (0,1,4),true,(211403/500000)⟩, ⟨areaIndex (0,1,3),true,(59571/125000)⟩, ⟨areaIndex (6,7,8),false,(163513/500000)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 90,[24, 23, 792],⟨areaIndex (1,8,9),true,(270161/500000)⟩⟩, .regular ⟨.polynomial 68,[816, 812, 20],⟨areaIndex (2,3,4),true,(340371/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[817, 22, 98],⟨areaIndex (2,3,5),true,(380697/500000)⟩⟩, .regular ⟨.polynomial 114,[814, 16, 15],⟨areaIndex (2,4,9),true,(74209/250000)⟩⟩,
   .regular ⟨.polynomial 91,[19, 17, 796],⟨areaIndex (2,8,9),true,(41991/125000)⟩⟩, .regular ⟨.polynomial 69,[811, 19, 802],⟨areaIndex (3,5,7),true,(38911/100000)⟩⟩,
   .regular ⟨.polynomial 115,[38, 18, 800],⟨areaIndex (4,6,9),true,(13693/31250)⟩⟩, .regular ⟨.polynomial 104,[17, 839, 853, 63, 795],⟨areaIndex (0,3,6),true,(8941/50000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 840, 854, 13, 796],⟨areaIndex (0,4,6),true,(192487/1000000)⟩⟩, .regular ⟨.polynomial 74,[855, 12, 16, 841, 797],⟨areaIndex (0,6,8),true,(172283/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 829, 856, 35, 799],⟨areaIndex (1,3,6),true,(206549/1000000)⟩⟩, .regular ⟨.polynomial 10,[857, 35, 19, 830, 800],⟨areaIndex (1,6,7),true,(75581/500000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(75581/500000)⟩, ⟨areaIndex (1,3,6),true,(206549/1000000)⟩, ⟨areaIndex (0,6,8),true,(172283/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(192487/1000000)⟩, ⟨areaIndex (0,3,6),true,(8941/50000)⟩, ⟨areaIndex (4,6,9),true,(13693/31250)⟩,
   ⟨areaIndex (3,5,7),true,(38911/100000)⟩, ⟨areaIndex (2,8,9),true,(41991/125000)⟩, ⟨areaIndex (2,4,9),true,(74209/250000)⟩,
   ⟨areaIndex (2,3,5),true,(380697/500000)⟩, ⟨areaIndex (2,3,4),true,(340371/1000000)⟩, ⟨areaIndex (1,8,9),true,(270161/500000)⟩] ++ state63

theorem steps64_checked : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 99,[858, 11, 18, 831, 801],⟨areaIndex (1,6,9),true,(44453/200000)⟩⟩, .regular ⟨.polynomial 75,[65, 825, 57, 11, 722],⟨areaIndex (1,2,4),true,(176461/500000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 825, 829, 826, 787],⟨areaIndex (2,5,7),true,(140931/500000)⟩⟩, .regular ⟨.polynomial 116,[67, 824, 17, 13, 724],⟨areaIndex (1,3,4),true,(160967/500000)⟩⟩,
   .regular ⟨.polynomial 92,[14, 10, 831, 825, 725],⟨areaIndex (3,4,7),true,(155557/1000000)⟩⟩, .regular ⟨.polynomial 76,[858, 826, 72, 15, 59],⟨areaIndex (0,3,4),true,(281247/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[51, 810, 32, 812, 29],⟨areaIndex (3,7,9),true,(12659/125000)⟩⟩, .regular ⟨.polynomial 105,[26, 87, 855, 18, 72],⟨areaIndex (1,4,8),true,(173329/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[96, 815, 23, 826, 788],⟨areaIndex (0,5,8),true,(52083/250000)⟩⟩, .regular ⟨.polynomial 94,[27, 16, 24, 848, 795],⟨areaIndex (0,2,9),true,(10771/40000)⟩⟩,
   .regular ⟨.polynomial 95,[28, 814, 852, 21, 75],⟨areaIndex (1,7,9),true,(17471/125000)⟩⟩, .regular ⟨.polynomial 106,[57, 815, 18, 817, 54],⟨areaIndex (2,7,9),true,(95443/1000000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(95443/1000000)⟩, ⟨areaIndex (1,7,9),true,(17471/125000)⟩, ⟨areaIndex (0,2,9),true,(10771/40000)⟩,
   ⟨areaIndex (0,5,8),true,(52083/250000)⟩, ⟨areaIndex (1,4,8),true,(173329/1000000)⟩, ⟨areaIndex (3,7,9),true,(12659/125000)⟩,
   ⟨areaIndex (0,3,4),true,(281247/1000000)⟩, ⟨areaIndex (3,4,7),true,(155557/1000000)⟩, ⟨areaIndex (1,3,4),true,(160967/500000)⟩,
   ⟨areaIndex (2,5,7),true,(140931/500000)⟩, ⟨areaIndex (1,2,4),true,(176461/500000)⟩, ⟨areaIndex (1,6,9),true,(44453/200000)⟩] ++ state64

theorem steps65_checked : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 117,[17, 816, 92, 818, 55],⟨areaIndex (4,7,9),true,(54691/500000)⟩⟩, .regular ⟨.polynomial 125,[77, 80, 22, 34, 69, 7, 804],⟨areaIndex (0,2,4),true,(565951/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[78, 5, 23, 33, 70, 102, 805],⟨areaIndex (0,2,8),true,(447109/1000000)⟩⟩, .regular ⟨.polynomial 80,[25, 6, 836, 0, 24, 863, 69],⟨areaIndex (0,3,8),true,(277613/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[80, 858, 843, 34, 852, 6, 812],⟨areaIndex (1,2,7),true,(1691/10000)⟩⟩, .regular ⟨.polynomial 97,[31, 859, 23, 35, 853, 33, 813],⟨areaIndex (1,5,7),true,(253621/500000)⟩⟩,
   .regular ⟨.polynomial 124,[866, 17, 98, 876, 35, 849, 83],⟨areaIndex (1,4,6),true,(139417/1000000)⟩⟩, .regular ⟨.polynomial 98,[29, 1, 840, 2, 843, 855, 740],⟨areaIndex (1,4,7),true,(265421/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[838, 28, 827, 30, 78, 101, 74],⟨areaIndex (3,8,9),true,(205081/1000000)⟩⟩, .regular ⟨.polynomial 101,[40, 9, 36, 4, 39, 48, 807],⟨areaIndex (0,2,7),true,(33119/125000)⟩⟩,
   .regular ⟨.polynomial 107,[86, 835, 31, 14, 78, 842, 813],⟨areaIndex (2,4,8),true,(99921/500000)⟩⟩, .regular ⟨.polynomial 33,[81, 15, 35, 843, 36, 836, 814],⟨areaIndex (4,8,9),true,(41967/250000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(41967/250000)⟩, ⟨areaIndex (2,4,8),true,(99921/500000)⟩, ⟨areaIndex (0,2,7),true,(33119/125000)⟩,
   ⟨areaIndex (3,8,9),true,(205081/1000000)⟩, ⟨areaIndex (1,4,7),true,(265421/1000000)⟩, ⟨areaIndex (1,4,6),true,(139417/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(253621/500000)⟩, ⟨areaIndex (1,2,7),true,(1691/10000)⟩, ⟨areaIndex (0,3,8),true,(277613/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(447109/1000000)⟩, ⟨areaIndex (0,2,4),true,(565951/1000000)⟩, ⟨areaIndex (4,7,9),true,(54691/500000)⟩] ++ state65

theorem steps66_checked : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.polynomial 122,[46, 831, 37, 15, 42, 842, 820],⟨areaIndex (1,5,8),true,(8347/31250)⟩⟩, .regular ⟨.polynomial 34,[47, 833, 861, 41, 45, 83, 812],⟨areaIndex (0,3,7),true,(243953/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[6, 28, 60, 857, 46, 65, 828],⟨areaIndex (6,7,8),true,(223937/1000000)⟩⟩, .regular ⟨.polynomial 36,[885, 31, 28],⟨areaIndex (0,1,3),true,(478369/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[886, 31, 9],⟨areaIndex (0,1,4),true,(53113/125000)⟩⟩, .regular ⟨.polynomial 38,[887, 874, 29],⟨areaIndex (0,1,7),true,(168581/500000)⟩⟩,
   .regular ⟨.polynomial 39,[888, 32, 861],⟨areaIndex (0,1,8),true,(358283/1000000)⟩⟩, .regular ⟨.polynomial 40,[889, 875, 30],⟨areaIndex (0,1,9),true,(81653/200000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 6, 859],⟨areaIndex (0,2,3),true,(120381/200000)⟩⟩, .regular ⟨.polynomial 42,[7, 875, 26],⟨areaIndex (0,3,9),true,(17529/40000)⟩⟩,
   .regular ⟨.polynomial 43,[882, 25, 847],⟨areaIndex (0,4,5),true,(98583/250000)⟩⟩, .regular ⟨.polynomial 44,[69, 877, 22],⟨areaIndex (0,4,9),true,(111707/200000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(111707/200000)⟩, ⟨areaIndex (0,4,5),true,(98583/250000)⟩, ⟨areaIndex (0,3,9),true,(17529/40000)⟩,
   ⟨areaIndex (0,2,3),true,(120381/200000)⟩, ⟨areaIndex (0,1,9),true,(81653/200000)⟩, ⟨areaIndex (0,1,8),true,(358283/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(168581/500000)⟩, ⟨areaIndex (0,1,4),true,(53113/125000)⟩, ⟨areaIndex (0,1,3),true,(478369/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(223937/1000000)⟩, ⟨areaIndex (0,3,7),true,(243953/1000000)⟩, ⟨areaIndex (1,5,8),true,(8347/31250)⟩] ++ state66

theorem steps67_checked : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.polynomial 86,[815, 880, 79],⟨areaIndex (0,8,9),false,(315259/500000)⟩⟩, .regular ⟨.polynomial 47,[20, 873, 864],⟨areaIndex (1,2,3),true,(3551/10000)⟩⟩,
   .regular ⟨.polynomial 120,[75, 13, 856],⟨areaIndex (1,3,5),true,(76413/100000)⟩⟩, .regular ⟨.polynomial 48,[31, 14, 852],⟨areaIndex (1,4,5),true,(533433/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[829, 32, 853],⟨areaIndex (1,5,8),false,(91513/200000)⟩⟩, .regular ⟨.polynomial 49,[77, 30, 845],⟨areaIndex (1,8,9),true,(270473/500000)⟩⟩,
   .regular ⟨.polynomial 50,[869, 865, 37],⟨areaIndex (2,3,4),true,(341557/1000000)⟩⟩, .regular ⟨.polynomial 110,[870, 40, 49],⟨areaIndex (2,3,5),true,(190993/250000)⟩⟩,
   .regular ⟨.polynomial 111,[71, 32, 848],⟨areaIndex (2,8,9),true,(84029/250000)⟩⟩, .regular ⟨.polynomial 52,[863, 24, 852],⟨areaIndex (3,5,9),true,(391081/1000000)⟩⟩,
   .regular ⟨.polynomial 126,[859, 22, 853],⟨areaIndex (4,5,9),true,(88467/250000)⟩⟩, .regular ⟨.polynomial 112,[91, 34, 853],⟨areaIndex (4,6,9),true,(438977/1000000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (4,6,9),true,(438977/1000000)⟩, ⟨areaIndex (4,5,9),true,(88467/250000)⟩, ⟨areaIndex (3,5,9),true,(391081/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(84029/250000)⟩, ⟨areaIndex (2,3,5),true,(190993/250000)⟩, ⟨areaIndex (2,3,4),true,(341557/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(270473/500000)⟩, ⟨areaIndex (1,5,8),false,(91513/200000)⟩, ⟨areaIndex (1,4,5),true,(533433/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(76413/100000)⟩, ⟨areaIndex (1,2,3),true,(3551/10000)⟩, ⟨areaIndex (0,8,9),false,(315259/500000)⟩] ++ state67

theorem steps68_checked : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step :=
  [.regular ⟨.polynomial 55,[10],⟨areaIndex (1,2,5),true,(3551/10000)⟩⟩, .regular ⟨.polynomial 56,[14],⟨areaIndex (0,2,5),true,(98583/250000)⟩⟩,
   .regular ⟨.polynomial 58,[7],⟨areaIndex (2,4,5),false,(658443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,4,5, true⟩,[853, 32, 54, 909, 846, 840],⟨areaIndex (4,5,6),false,(575723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,3, false⟩,[853, 883, 54, 910, 24, 89],⟨areaIndex (1,3,6),true,(51743/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,4, false⟩,[854, 884, 55, 911, 24, 45],⟨areaIndex (1,4,6),true,(140319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[855, 885, 56, 912, 24, 90],⟨areaIndex (1,6,7),true,(151369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,9, false⟩,[856, 886, 57, 913, 23, 13],⟨areaIndex (1,6,9),true,(55661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[857, 887, 58, 914, 23, 18, 84],⟨areaIndex (2,3,6),true,(216921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,4, false⟩,[858, 888, 59, 915, 43, 55, 34],⟨areaIndex (2,4,6),true,(352231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[859, 889, 60, 916, 36, 41, 85],⟨areaIndex (2,6,7),true,(46123/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,9, false⟩,[860, 890, 61, 917, 49, 898, 14],⟨areaIndex (2,6,9),true,(191371/1000000)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(191371/1000000)⟩, ⟨areaIndex (2,6,7),true,(46123/250000)⟩, ⟨areaIndex (2,4,6),true,(352231/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(216921/500000)⟩, ⟨areaIndex (1,6,9),true,(55661/250000)⟩, ⟨areaIndex (1,6,7),true,(151369/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(140319/1000000)⟩, ⟨areaIndex (1,3,6),true,(51743/250000)⟩, ⟨areaIndex (4,5,6),false,(575723/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(658443/1000000)⟩, ⟨areaIndex (0,2,5),true,(98583/250000)⟩, ⟨areaIndex (1,2,5),true,(3551/10000)⟩] ++ state68

theorem steps69_checked : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[861, 891, 62, 918, 34, 896, 86],⟨areaIndex (3,6,7),true,(77117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,4,7, true⟩,[862, 892, 63, 919, 95, 41, 90],⟨areaIndex (4,6,7),true,(120041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,3, true⟩,[862, 6, 906, 920, 34, 28],⟨areaIndex (0,3,6),true,(89967/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,4, true⟩,[863, 7, 907, 921, 34, 27],⟨areaIndex (0,4,6),true,(193057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,8, true⟩,[864, 8, 908, 922, 33, 79],⟨areaIndex (0,6,8),true,(172471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,4,5, false⟩,[865, 9, 909, 923, 30, 25, 18],⟨areaIndex (4,5,6),true,(204067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,4,8, false⟩,[866, 10, 910, 924, 914, 58, 42],⟨areaIndex (4,6,8),true,(61733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,5,8, true⟩,[867, 11, 911, 925, 58, 42, 874],⟨areaIndex (5,6,8),true,(9069/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[863, 881, 59, 916, 40, 64, 29],⟨areaIndex (1,3,8),true,(204657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[864, 882, 60, 917, 39, 49, 51],⟨areaIndex (1,7,8),true,(311191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[33, 874, 912, 103, 38, 28],⟨areaIndex (1,7,9),true,(70003/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[861, 64, 0, 907, 42, 65, 35],⟨areaIndex (0,4,7),true,(451/1250)⟩⟩]

def state70 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(451/1250)⟩, ⟨areaIndex (1,7,9),true,(70003/500000)⟩, ⟨areaIndex (1,7,8),true,(311191/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(204657/500000)⟩, ⟨areaIndex (5,6,8),true,(9069/50000)⟩, ⟨areaIndex (4,6,8),true,(61733/500000)⟩,
   ⟨areaIndex (4,5,6),true,(204067/500000)⟩, ⟨areaIndex (0,6,8),true,(172471/1000000)⟩, ⟨areaIndex (0,4,6),true,(193057/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(89967/500000)⟩, ⟨areaIndex (4,6,7),true,(120041/500000)⟩, ⟨areaIndex (3,6,7),true,(77117/500000)⟩] ++ state69

theorem steps70_checked : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[862, 65, 1, 908, 41, 56, 87],⟨areaIndex (0,7,8),true,(169119/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[858, 68, 896, 900, 29, 897],⟨areaIndex (2,5,7),true,(282411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[795, 80, 0, 901, 31, 895],⟨areaIndex (3,4,7),true,(78033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[858, 62, 63, 898, 25, 40, 91],⟨areaIndex (0,5,7),true,(443893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,2,3, false⟩,[24, 8, 9, 889, 33, 32, 19],⟨areaIndex (2,3,8),true,(111763/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,7, false⟩,[25, 9, 10, 890, 900, 3, 18],⟨areaIndex (2,7,8),true,(148399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[26, 10, 11, 891, 3, 84, 17],⟨areaIndex (3,7,8),true,(205181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,2,9, false⟩,[122, 883, 885, 52, 19, 34],⟨areaIndex (2,7,9),true,(95621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,4,9, true⟩,[123, 884, 886, 53, 32, 56],⟨areaIndex (4,7,9),true,(110007/1000000)⟩⟩, .regular ⟨.polynomial 60,[939, 18, 28],⟨areaIndex (0,1,3),true,(239953/500000)⟩⟩,
   .regular ⟨.polynomial 61,[940, 18, 28],⟨areaIndex (0,1,4),true,(53297/125000)⟩⟩, .regular ⟨.polynomial 62,[941, 928, 28],⟨areaIndex (0,1,7),true,(337369/1000000)⟩⟩]

def state71 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(337369/1000000)⟩, ⟨areaIndex (0,1,4),true,(53297/125000)⟩, ⟨areaIndex (0,1,3),true,(239953/500000)⟩,
   ⟨areaIndex (4,7,9),true,(110007/1000000)⟩, ⟨areaIndex (2,7,9),true,(95621/1000000)⟩, ⟨areaIndex (3,7,8),true,(205181/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(148399/1000000)⟩, ⟨areaIndex (2,3,8),true,(111763/250000)⟩, ⟨areaIndex (0,5,7),true,(443893/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(78033/500000)⟩, ⟨areaIndex (2,5,7),true,(282411/1000000)⟩, ⟨areaIndex (0,7,8),true,(169119/500000)⟩] ++ state70

theorem steps71_checked : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step :=
  [.regular ⟨.polynomial 0,[942, 19, 915],⟨areaIndex (0,1,8),true,(358471/1000000)⟩⟩, .regular ⟨.polynomial 1,[943, 929, 29],⟨areaIndex (0,1,9),true,(102161/250000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 928, 5],⟨areaIndex (0,4,9),true,(563807/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 929, 895],⟨areaIndex (0,5,9),true,(629893/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 930, 892],⟨areaIndex (0,8,9),true,(262119/500000)⟩⟩, .regular ⟨.polynomial 65,[20, 64, 907],⟨areaIndex (1,3,5),true,(384709/500000)⟩⟩,
   .regular ⟨.polynomial 66,[926, 19, 83],⟨areaIndex (1,3,9),true,(167139/500000)⟩⟩, .regular ⟨.polynomial 67,[73, 20, 899],⟨areaIndex (1,5,9),true,(92531/125000)⟩⟩,
   .regular ⟨.polynomial 90,[22, 21, 896],⟨areaIndex (1,8,9),true,(544197/1000000)⟩⟩, .regular ⟨.polynomial 68,[920, 916, 18],⟨areaIndex (2,3,4),true,(171033/500000)⟩⟩,
   .regular ⟨.polynomial 113,[921, 20, 100],⟨areaIndex (2,3,5),true,(764521/1000000)⟩⟩, .regular ⟨.polynomial 91,[17, 15, 899],⟨areaIndex (2,8,9),true,(16851/50000)⟩⟩]

def state72 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(16851/50000)⟩, ⟨areaIndex (2,3,5),true,(764521/1000000)⟩, ⟨areaIndex (2,3,4),true,(171033/500000)⟩,
   ⟨areaIndex (1,8,9),true,(544197/1000000)⟩, ⟨areaIndex (1,5,9),true,(92531/125000)⟩, ⟨areaIndex (1,3,9),true,(167139/500000)⟩,
   ⟨areaIndex (1,3,5),true,(384709/500000)⟩, ⟨areaIndex (0,8,9),true,(262119/500000)⟩, ⟨areaIndex (0,5,9),true,(629893/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(563807/1000000)⟩, ⟨areaIndex (0,1,9),true,(102161/250000)⟩, ⟨areaIndex (0,1,8),true,(358471/1000000)⟩] ++ state71

theorem steps72_checked : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step :=
  [.regular ⟨.polynomial 69,[914, 17, 905],⟨areaIndex (3,5,7),true,(391181/1000000)⟩⟩, .regular ⟨.polynomial 115,[35, 16, 903],⟨areaIndex (4,6,9),true,(443089/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[16, 942, 956, 64, 898],⟨areaIndex (0,3,6),true,(45059/250000)⟩⟩, .regular ⟨.polynomial 6,[16, 943, 957, 12, 899],⟨areaIndex (0,4,6),true,(9719/50000)⟩⟩,
   .regular ⟨.polynomial 74,[958, 11, 15, 944, 900],⟨areaIndex (0,6,8),true,(86641/500000)⟩⟩, .regular ⟨.polynomial 74,[901, 880, 16, 945, 12],⟨areaIndex (0,1,6),false,(63313/500000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 933, 960, 33, 903],⟨areaIndex (1,3,6),true,(208573/1000000)⟩⟩, .regular ⟨.polynomial 10,[961, 33, 19, 934, 904],⟨areaIndex (1,6,7),true,(38031/250000)⟩⟩,
   .regular ⟨.polynomial 99,[962, 11, 18, 935, 905],⟨areaIndex (1,6,9),true,(44699/200000)⟩⟩, .regular ⟨.polynomial 13,[10, 928, 932, 929, 890],⟨areaIndex (2,5,7),true,(282527/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[12, 9, 933, 927, 827],⟨areaIndex (3,4,7),true,(31413/200000)⟩⟩, .regular ⟨.polynomial 127,[13, 41, 49, 928, 56],⟨areaIndex (3,4,6),true,(130889/500000)⟩⟩]

def state73 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(130889/500000)⟩, ⟨areaIndex (3,4,7),true,(31413/200000)⟩, ⟨areaIndex (2,5,7),true,(282527/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(44699/200000)⟩, ⟨areaIndex (1,6,7),true,(38031/250000)⟩, ⟨areaIndex (1,3,6),true,(208573/1000000)⟩,
   ⟨areaIndex (0,1,6),false,(63313/500000)⟩, ⟨areaIndex (0,6,8),true,(86641/500000)⟩, ⟨areaIndex (0,4,6),true,(9719/50000)⟩,
   ⟨areaIndex (0,3,6),true,(45059/250000)⟩, ⟨areaIndex (4,6,9),true,(443089/1000000)⟩, ⟨areaIndex (3,5,7),true,(391181/1000000)⟩] ++ state72

theorem steps73_checked : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step :=
  [.regular ⟨.polynomial 121,[47, 912, 29, 914, 131],⟨areaIndex (3,7,9),true,(10221/100000)⟩⟩, .regular ⟨.polynomial 105,[24, 85, 957, 16, 72],⟨areaIndex (1,4,8),true,(87853/500000)⟩⟩,
   .regular ⟨.polynomial 93,[94, 917, 21, 928, 890],⟨areaIndex (0,5,8),true,(105253/500000)⟩⟩, .regular ⟨.polynomial 94,[25, 15, 22, 950, 897],⟨areaIndex (0,2,9),true,(135563/500000)⟩⟩,
   .regular ⟨.polynomial 95,[26, 916, 954, 19, 75],⟨areaIndex (1,7,9),true,(140541/1000000)⟩⟩, .regular ⟨.polynomial 106,[53, 917, 17, 919, 156],⟨areaIndex (2,7,9),true,(19157/200000)⟩⟩,
   .regular ⟨.polynomial 117,[16, 918, 90, 920, 157],⟨areaIndex (4,7,9),true,(3461/31250)⟩⟩, .regular ⟨.polynomial 96,[77, 4, 20, 30, 66, 99, 906],⟨areaIndex (0,2,8),true,(45183/100000)⟩⟩,
   .regular ⟨.polynomial 80,[22, 5, 937, 0, 21, 964, 65],⟨areaIndex (0,3,8),true,(281159/1000000)⟩⟩, .regular ⟨.polynomial 21,[79, 959, 944, 31, 953, 5, 913],⟨areaIndex (1,2,7),true,(84877/500000)⟩⟩,
   .regular ⟨.polynomial 97,[28, 960, 21, 32, 954, 30, 914],⟨areaIndex (1,5,7),true,(511487/1000000)⟩⟩, .regular ⟨.polynomial 124,[967, 14, 95, 977, 32, 950, 82],⟨areaIndex (1,4,6),true,(28177/200000)⟩⟩]

def state74 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(28177/200000)⟩, ⟨areaIndex (1,5,7),true,(511487/1000000)⟩, ⟨areaIndex (1,2,7),true,(84877/500000)⟩,
   ⟨areaIndex (0,3,8),true,(281159/1000000)⟩, ⟨areaIndex (0,2,8),true,(45183/100000)⟩, ⟨areaIndex (4,7,9),true,(3461/31250)⟩,
   ⟨areaIndex (2,7,9),true,(19157/200000)⟩, ⟨areaIndex (1,7,9),true,(140541/1000000)⟩, ⟨areaIndex (0,2,9),true,(135563/500000)⟩,
   ⟨areaIndex (0,5,8),true,(105253/500000)⟩, ⟨areaIndex (1,4,8),true,(87853/500000)⟩, ⟨areaIndex (3,7,9),true,(10221/100000)⟩] ++ state73

theorem steps74_checked : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step :=
  [.regular ⟨.polynomial 98,[26, 1, 941, 2, 944, 956, 841],⟨areaIndex (1,4,7),true,(268037/1000000)⟩⟩, .regular ⟨.polynomial 101,[36, 7, 32, 3, 35, 43, 907],⟨areaIndex (0,2,7),true,(267483/1000000)⟩⟩,
   .regular ⟨.polynomial 128,[25, 12, 3, 942, 958, 935, 913],⟨areaIndex (4,7,8),true,(12619/100000)⟩⟩, .regular ⟨.polynomial 33,[77, 13, 31, 943, 32, 936, 914],⟨areaIndex (4,8,9),true,(2129/12500)⟩⟩,
   .regular ⟨.polynomial 122,[42, 931, 33, 13, 38, 942, 920],⟨areaIndex (1,5,8),true,(269867/1000000)⟩⟩, .regular ⟨.polynomial 34,[43, 933, 961, 37, 41, 79, 912],⟨areaIndex (0,3,7),true,(61653/250000)⟩⟩,
   .regular ⟨.polynomial 36,[984, 27, 23],⟨areaIndex (0,1,3),true,(481809/1000000)⟩⟩, .regular ⟨.polynomial 37,[985, 27, 7],⟨areaIndex (0,1,4),true,(85653/200000)⟩⟩,
   .regular ⟨.polynomial 129,[43, 17, 87],⟨areaIndex (0,1,5),true,(27853/250000)⟩⟩, .regular ⟨.polynomial 38,[987, 974, 25],⟨areaIndex (0,1,7),true,(84531/250000)⟩⟩,
   .regular ⟨.polynomial 39,[988, 29, 961],⟨areaIndex (0,1,8),true,(179641/500000)⟩⟩, .regular ⟨.polynomial 40,[989, 975, 26],⟨areaIndex (0,1,9),true,(81899/200000)⟩⟩]

def state75 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(81899/200000)⟩, ⟨areaIndex (0,1,8),true,(179641/500000)⟩, ⟨areaIndex (0,1,7),true,(84531/250000)⟩,
   ⟨areaIndex (0,1,5),true,(27853/250000)⟩, ⟨areaIndex (0,1,4),true,(85653/200000)⟩, ⟨areaIndex (0,1,3),true,(481809/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(61653/250000)⟩, ⟨areaIndex (1,5,8),true,(269867/1000000)⟩, ⟨areaIndex (4,8,9),true,(2129/12500)⟩,
   ⟨areaIndex (4,7,8),true,(12619/100000)⟩, ⟨areaIndex (0,2,7),true,(267483/1000000)⟩, ⟨areaIndex (1,4,7),true,(268037/1000000)⟩] ++ state74

theorem steps75_checked : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step :=
  [.regular ⟨.polynomial 41,[10, 6, 959],⟨areaIndex (0,2,3),true,(121419/200000)⟩⟩, .regular ⟨.polynomial 42,[7, 975, 24],⟨areaIndex (0,3,9),true,(220911/500000)⟩⟩,
   .regular ⟨.polynomial 43,[982, 23, 947],⟨areaIndex (0,4,5),true,(198253/500000)⟩⟩, .regular ⟨.polynomial 44,[63, 977, 20],⟨areaIndex (0,4,9),true,(70569/125000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 972, 963],⟨areaIndex (1,2,3),true,(177877/500000)⟩⟩, .regular ⟨.polynomial 130,[973, 24, 28],⟨areaIndex (1,3,9),true,(335751/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[28, 13, 951],⟨areaIndex (1,4,5),true,(538573/1000000)⟩⟩, .regular ⟨.polynomial 49,[69, 26, 943],⟨areaIndex (1,8,9),true,(136183/250000)⟩⟩,
   .regular ⟨.polynomial 50,[967, 963, 33],⟨areaIndex (2,3,4),true,(68613/200000)⟩⟩, .regular ⟨.polynomial 110,[968, 35, 44],⟨areaIndex (2,3,5),true,(191677/250000)⟩⟩,
   .regular ⟨.polynomial 131,[965, 28, 27],⟨areaIndex (2,4,9),true,(299537/1000000)⟩⟩, .regular ⟨.polynomial 111,[65, 29, 947],⟨areaIndex (2,8,9),true,(10537/31250)⟩⟩]

def state76 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(10537/31250)⟩, ⟨areaIndex (2,4,9),true,(299537/1000000)⟩, ⟨areaIndex (2,3,5),true,(191677/250000)⟩,
   ⟨areaIndex (2,3,4),true,(68613/200000)⟩, ⟨areaIndex (1,8,9),true,(136183/250000)⟩, ⟨areaIndex (1,4,5),true,(538573/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(335751/1000000)⟩, ⟨areaIndex (1,2,3),true,(177877/500000)⟩, ⟨areaIndex (0,4,9),true,(70569/125000)⟩,
   ⟨areaIndex (0,4,5),true,(198253/500000)⟩, ⟨areaIndex (0,3,9),true,(220911/500000)⟩, ⟨areaIndex (0,2,3),true,(121419/200000)⟩] ++ state75

theorem steps76_checked : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step :=
  [.regular ⟨.polynomial 89,[83, 35, 950],⟨areaIndex (3,6,9),true,(87361/250000)⟩⟩, .regular ⟨.polynomial 132,[958, 22, 954],⟨areaIndex (4,5,7),true,(31219/100000)⟩⟩,
   .regular ⟨.polynomial 126,[959, 22, 953],⟨areaIndex (4,5,9),true,(2227/6250)⟩⟩, .regular ⟨.polynomial 55,[10],⟨areaIndex (1,2,5),true,(177877/500000)⟩⟩,
   .regular ⟨.polynomial 56,[13],⟨areaIndex (0,2,5),true,(198253/500000)⟩⟩, .regular ⟨.polynomial 58,[8],⟨areaIndex (2,4,5),false,(131387/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,4,5, true⟩,[952, 30, 50, 1008, 945, 939],⟨areaIndex (4,5,6),false,(287743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,9, false⟩,[952, 982, 50, 1009, 19, 11],⟨areaIndex (1,6,9),true,(11191/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[953, 983, 51, 1010, 19, 15, 75],⟨areaIndex (2,3,6),true,(218061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[954, 984, 52, 1011, 27, 989, 74],⟨areaIndex (3,6,7),true,(155343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,5, true⟩,[954, 2, 998, 1012, 25, 66],⟨areaIndex (0,5,6),true,(36381/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,4,5, false⟩,[955, 3, 999, 1013, 20, 16, 8],⟨areaIndex (4,5,6),true,(411083/1000000)⟩⟩]

def state77 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(411083/1000000)⟩, ⟨areaIndex (0,5,6),true,(36381/250000)⟩, ⟨areaIndex (3,6,7),true,(155343/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(218061/500000)⟩, ⟨areaIndex (1,6,9),true,(11191/50000)⟩, ⟨areaIndex (4,5,6),false,(287743/500000)⟩,
   ⟨areaIndex (2,4,5),false,(131387/200000)⟩, ⟨areaIndex (0,2,5),true,(198253/500000)⟩, ⟨areaIndex (1,2,5),true,(177877/500000)⟩,
   ⟨areaIndex (4,5,9),true,(2227/6250)⟩, ⟨areaIndex (4,5,7),true,(31219/100000)⟩, ⟨areaIndex (3,6,9),true,(87361/250000)⟩] ++ state76

theorem steps77_checked : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 6,4,8, false⟩,[956, 4, 1000, 1014, 1004, 46, 32],⟨areaIndex (4,6,8),true,(62207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,5,8, true⟩,[957, 5, 1001, 1015, 46, 32, 964],⟨areaIndex (5,6,8),true,(36647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[953, 971, 47, 1006, 28, 37, 39],⟨areaIndex (1,7,8),true,(313803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,9, false⟩,[122, 963, 1001, 86, 27, 19],⟨areaIndex (1,7,9),true,(70373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[950, 51, 0, 996, 29, 43, 71],⟨areaIndex (0,7,8),true,(341493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[856, 970, 82, 979, 24, 13, 43],⟨areaIndex (1,2,8),true,(140211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,4,8, false⟩,[871, 968, 53, 8, 982, 5, 38],⟨areaIndex (4,7,8),true,(127291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,2,3, false⟩,[12, 5, 6, 976, 22, 21, 10],⟨areaIndex (2,3,8),true,(44969/100000)⟩⟩]

def state78 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(44969/100000)⟩, ⟨areaIndex (4,7,8),true,(127291/1000000)⟩, ⟨areaIndex (1,2,8),true,(140211/500000)⟩,
   ⟨areaIndex (0,7,8),true,(341493/1000000)⟩, ⟨areaIndex (1,7,9),true,(70373/500000)⟩, ⟨areaIndex (1,7,8),true,(313803/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(36647/200000)⟩, ⟨areaIndex (4,6,8),true,(62207/500000)⟩] ++ state77

theorem steps78_checked : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(481809/1000000)⟩, ⟨areaIndex (0,1,4),true,(85653/200000)⟩, ⟨areaIndex (0,1,6),false,(63313/500000)⟩,
   ⟨areaIndex (0,1,7),true,(84531/250000)⟩, ⟨areaIndex (0,1,8),true,(179641/500000)⟩, ⟨areaIndex (0,1,9),true,(81899/200000)⟩,
   ⟨areaIndex (0,2,3),true,(121419/200000)⟩, ⟨areaIndex (0,2,5),true,(198253/500000)⟩, ⟨areaIndex (0,3,8),true,(281159/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(220911/500000)⟩, ⟨areaIndex (0,4,5),true,(198253/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(70569/125000)⟩, ⟨areaIndex (0,5,6),true,(36381/250000)⟩, ⟨areaIndex (0,5,9),true,(629893/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(341493/1000000)⟩, ⟨areaIndex (1,2,3),true,(177877/500000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(140211/500000)⟩, ⟨areaIndex (1,3,9),true,(335751/1000000)⟩, ⟨areaIndex (1,7,8),true,(313803/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(68613/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),true,(44969/100000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(131387/200000)⟩, ⟨areaIndex (2,4,9),true,(299537/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(10537/31250)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(130889/500000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(87361/250000)⟩, ⟨areaIndex (3,7,9),true,(10221/100000)⟩,
   ⟨areaIndex (4,5,6),true,(411083/1000000)⟩, ⟨areaIndex (4,5,7),true,(31219/100000)⟩, ⟨areaIndex (4,7,8),true,(127291/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(2129/12500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hb62 := replayFast_sound hs hx hr hb61 steps61_checked
  have hb63 := replayFast_sound hs hx hr hb62 steps62_checked
  have hb64 := replayFast_sound hs hx hr hb63 steps63_checked
  have hb65 := replayFast_sound hs hx hr hb64 steps64_checked
  have hb66 := replayFast_sound hs hx hr hb65 steps65_checked
  have hb67 := replayFast_sound hs hx hr hb66 steps66_checked
  have hb68 := replayFast_sound hs hx hr hb67 steps67_checked
  have hb69 := replayFast_sound hs hx hr hb68 steps68_checked
  have hb70 := replayFast_sound hs hx hr hb69 steps69_checked
  have hb71 := replayFast_sound hs hx hr hb70 steps70_checked
  have hb72 := replayFast_sound hs hx hr hb71 steps71_checked
  have hb73 := replayFast_sound hs hx hr hb72 steps72_checked
  have hb74 := replayFast_sound hs hx hr hb73 steps73_checked
  have hb75 := replayFast_sound hs hx hr hb74 steps74_checked
  have hb76 := replayFast_sound hs hx hr hb75 steps75_checked
  have hb77 := replayFast_sound hs hx hr hb76 steps76_checked
  have hb78 := replayFast_sound hs hx hr hb77 steps77_checked
  have hb79 := replayFast_sound hs hx hr hb78 steps78_checked
  have hsub : exported.all (state78.contains) = true := by decide +kernel
  intro e he
  exact hb79 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmhhStage0
