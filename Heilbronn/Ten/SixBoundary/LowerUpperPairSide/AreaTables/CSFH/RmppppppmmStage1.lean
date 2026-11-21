module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((423181/1000000),(314749/500000)), ((161229/1000000),(127343/250000)), ((174771/250000),(837209/1000000)), ((723043/1000000),(450453/500000)), ((174771/250000),(834377/1000000)), ((87033/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((110691/200000),(349153/500000)), ((73123/250000),(460217/1000000)), ((142157/500000),(229977/500000)), ((91399/125000),(878827/1000000)), ((91107/100000),(1)), ((41203/125000),(49167/100000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(29004721471/50000000000)⟩, ⟨areaIndex (3,4,8),false,(7874583427/40000000000)⟩, ⟨areaIndex (2,8,9),false,(58547883929/125000000000)⟩,
   ⟨areaIndex (2,5,9),false,(16115865757/25000000000)⟩, ⟨areaIndex (2,4,9),false,(75229/250000)⟩, ⟨areaIndex (2,4,8),false,(8606629129/15625000000)⟩,
   ⟨areaIndex (2,4,5),false,(5217151409/6250000000)⟩, ⟨areaIndex (2,3,9),false,(21488486789/125000000000)⟩, ⟨areaIndex (2,3,4),false,(75229/250000)⟩,
   ⟨areaIndex (1,4,5),false,(834377/1000000)⟩, ⟨areaIndex (1,3,8),false,(324069426981/500000000000)⟩, ⟨areaIndex (1,3,5),false,(492011586737/500000000000)⟩,
   ⟨areaIndex (1,3,4),false,(89975741447/200000000000)⟩, ⟨areaIndex (0,4,5),false,(481284506763/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(33321540653/62500000000)⟩,
   ⟨areaIndex (0,2,4),false,(52250659463/62500000000)⟩, ⟨areaIndex (0,2,3),false,(53545201267/62500000000)⟩, ⟨areaIndex (0,1,9),false,(151819032347/250000000000)⟩,
   ⟨areaIndex (0,1,3),false,(11996025559/15625000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(8884134243/25000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(179234973171/500000000000)⟩,
   ⟨areaIndex (3,8,9),true,(62476031579/500000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(102884299483/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(170123811773/500000000000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(174771/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(391803063837/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(747019998017/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(10302416111/62500000000)⟩, ⟨areaIndex (1,5,9),true,(129377764117/250000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(12586806843/20000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(198826531559/250000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(342835641/1562500000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(108476651673/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(9002837949/62500000000)⟩, ⟨areaIndex (0,2,9),true,(307220751257/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(62516935667/250000000000)⟩,
   ⟨areaIndex (0,2,4),true,(174771/250000)⟩, ⟨areaIndex (0,2,3),true,(79101215801/125000000000)⟩, ⟨areaIndex (0,1,8),true,(169976588353/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(77767803351/200000000000)⟩, ⟨areaIndex (0,1,3),true,(235763725199/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (29004721471/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (7874583427/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (58547883929/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (16115865757/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (75229/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (8606629129/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (5217151409/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (21488486789/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (75229/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (834377/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (324069426981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492011586737/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (89975741447/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (481284506763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (33321540653/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (52250659463/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (53545201267/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (151819032347/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (11996025559/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (8884134243/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (179234973171/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (62476031579/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (102884299483/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (170123811773/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (174771/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (391803063837/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (747019998017/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (10302416111/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (129377764117/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (12586806843/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (198826531559/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (342835641/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (108476651673/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (9002837949/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (307220751257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (62516935667/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (174771/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (79101215801/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (169976588353/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (77767803351/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (235763725199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,4,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 4 3 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 8 1 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 1 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 9 2 4 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 0 5 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 2 5 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 2 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((83797/125000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((83797/125000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,5,7) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,0,1,4,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 8 2 3 5 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 7 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 8 0 1 7 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 7 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 8 2 3 5 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 8 1 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 9 0 2 3 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 7 9 0 2 4 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,4,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,3,5,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,3,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (2,5,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,7,8,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (4,5,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms65 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation66 : Relation := .fan (0,2,9) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨2,0,7,8,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 0 4 2 3 5 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 2 7 3 5 8 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 7 9 0 2 4 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,2,4,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,5,7,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (2,3,5,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def terms81 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation82 : Relation := .fan (1,3,8) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (2,3,5) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (4,5,9) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 0 4 2 3 5 8

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 1 3 4 5 7 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 5 0 4 7 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def terms92 : SignedPoly := [((12278167387/12500000000),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause92 : Clause := [(terms92.index facts).getD []]

theorem clause92_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause92).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms92 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms92,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hbox hs,
   clause64_holds S hs,
   clause65_holds S hs,
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   clause81_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   clause92_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[43, 41, 28],⟨areaIndex (1,3,4),true,(72221/250000)⟩⟩, .regular ⟨.polynomial 1,[26, 25, 20],⟨areaIndex (3,5,9),true,(38869/125000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 53, 57, 54, 17],⟨areaIndex (0,8,9),true,(81983/500000)⟩⟩, .regular ⟨.polynomial 3,[65, 44, 64, 46, 15],⟨areaIndex (0,1,7),true,(177857/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 45, 47, 46, 16],⟨areaIndex (1,5,7),true,(147253/500000)⟩⟩, .regular ⟨.polynomial 5,[62, 41, 60, 44, 21],⟨areaIndex (2,4,9),true,(67499/500000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 37, 62, 40, 11],⟨areaIndex (0,2,7),true,(40063/250000)⟩⟩, .regular ⟨.polynomial 7,[54, 43, 52, 46, 11],⟨areaIndex (1,2,3),true,(137171/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 34, 62, 44, 16],⟨areaIndex (0,3,9),true,(60023/250000)⟩⟩, .regular ⟨.polynomial 9,[1, 35, 8, 45, 17],⟨areaIndex (1,3,9),true,(5267/40000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 37, 62, 49, 15],⟨areaIndex (0,3,4),true,(72931/500000)⟩⟩, .regular ⟨.polynomial 11,[71, 34, 64, 6, 20],⟨areaIndex (0,5,7),true,(2163/15625)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(2163/15625)⟩, ⟨areaIndex (0,3,4),true,(72931/500000)⟩, ⟨areaIndex (1,3,9),true,(5267/40000)⟩,
   ⟨areaIndex (0,3,9),true,(60023/250000)⟩, ⟨areaIndex (1,2,3),true,(137171/1000000)⟩, ⟨areaIndex (0,2,7),true,(40063/250000)⟩,
   ⟨areaIndex (2,4,9),true,(67499/500000)⟩, ⟨areaIndex (1,5,7),true,(147253/500000)⟩, ⟨areaIndex (0,1,7),true,(177857/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(81983/500000)⟩, ⟨areaIndex (3,5,9),true,(38869/125000)⟩, ⟨areaIndex (1,3,4),true,(72221/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 31, 52, 37, 12],⟨areaIndex (1,5,8),true,(210469/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 32, 45, 38, 13],⟨areaIndex (2,5,8),true,(174309/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 65, 33, 3, 12, 66, 27],⟨areaIndex (3,8,9),true,(43029/250000)⟩⟩, .regular ⟨.polynomial 15,[53, 63, 13, 8, 51, 3, 18],⟨areaIndex (0,3,7),true,(102521/500000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 66, 45, 75, 60, 68, 25],⟨areaIndex (0,3,8),true,(139789/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 65, 58, 8, 60, 68, 34],⟨areaIndex (3,4,7),true,(73729/500000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 15, 49, 69, 51, 66, 32],⟨areaIndex (4,7,8),true,(76479/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 9, 67, 63, 68, 62, 37],⟨areaIndex (5,7,9),true,(146659/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[40, 12, 51, 64, 6, 63, 30],⟨areaIndex (2,5,7),true,(15881/100000)⟩⟩, .regular ⟨.polynomial 21,[47, 67, 15, 64, 57, 62, 29],⟨areaIndex (1,7,9),true,(49603/500000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 6, 65],⟨areaIndex (0,1,3),true,(475899/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 71, 1],⟨areaIndex (0,1,9),true,(370063/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(370063/1000000)⟩, ⟨areaIndex (0,1,3),true,(475899/1000000)⟩, ⟨areaIndex (1,7,9),true,(49603/500000)⟩,
   ⟨areaIndex (2,5,7),true,(15881/100000)⟩, ⟨areaIndex (5,7,9),true,(146659/1000000)⟩, ⟨areaIndex (4,7,8),true,(76479/500000)⟩,
   ⟨areaIndex (3,4,7),true,(73729/500000)⟩, ⟨areaIndex (0,3,8),true,(139789/1000000)⟩, ⟨areaIndex (0,3,7),true,(102521/500000)⟩,
   ⟨areaIndex (3,8,9),true,(43029/250000)⟩, ⟨areaIndex (2,5,8),true,(174309/1000000)⟩, ⟨areaIndex (1,5,8),true,(210469/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[17, 72, 54],⟨areaIndex (0,2,9),true,(86563/250000)⟩⟩, .regular ⟨.polynomial 25,[8, 75, 50],⟨areaIndex (0,3,5),true,(325789/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[69, 67, 8],⟨areaIndex (1,3,4),true,(166729/500000)⟩⟩, .regular ⟨.polynomial 27,[61, 58, 8],⟨areaIndex (2,4,8),true,(169479/500000)⟩⟩,
   .regular ⟨.polynomial 28,[53, 13, 47],⟨areaIndex (3,5,9),true,(89529/250000)⟩⟩, .regular ⟨.polynomial 29,[55],⟨areaIndex (4,5,9),false,(18043/31250)⟩⟩,
   .regular ⟨.polynomial 30,[59],⟨areaIndex (3,5,9),false,(18043/31250)⟩⟩, .support 31 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [78, 43] ⟨areaIndex (1,2,3),true,(31261/200000)⟩,
   .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [4, 34] ⟨areaIndex (4,8,9),true,(36753/200000)⟩, .regular ⟨.polynomial 33,[86],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 34,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[53, 78, 19, 31, 10, 80, 71],⟨areaIndex (2,7,9),true,(123677/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(123677/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),true,(36753/200000)⟩, ⟨areaIndex (1,2,3),true,(31261/200000)⟩, ⟨areaIndex (3,5,9),false,(18043/31250)⟩,
   ⟨areaIndex (4,5,9),false,(18043/31250)⟩, ⟨areaIndex (3,5,9),true,(89529/250000)⟩, ⟨areaIndex (2,4,8),true,(169479/500000)⟩,
   ⟨areaIndex (1,3,4),true,(166729/500000)⟩, ⟨areaIndex (0,3,5),true,(325789/1000000)⟩, ⟨areaIndex (0,2,9),true,(86563/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[53, 14, 84, 32, 86, 23, 55],⟨areaIndex (5,7,8),true,(110989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[51, 1, 85, 30, 11, 75, 8],⟨areaIndex (3,5,7),true,(408983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[52, 2, 86, 31, 91, 73, 59],⟨areaIndex (4,5,7),true,(375231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[53, 3, 87, 32, 91, 11, 6],⟨areaIndex (4,7,8),true,(81593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[53, 62, 90, 92, 24, 22, 2],⟨areaIndex (3,7,8),true,(1307/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[53, 23, 82, 84, 52, 70],⟨areaIndex (3,5,7),false,(557959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[53, 4, 37, 85, 10, 80],⟨areaIndex (2,3,7),true,(33891/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 68, 29, 80, 8],⟨areaIndex (2,3,8),false,(639691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[0, 3, 75, 1, 10, 18, 94],⟨areaIndex (0,5,7),true,(2932/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[51, 6, 24, 79, 81, 71, 16],⟨areaIndex (3,7,9),true,(15317/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[52, 68, 32, 18, 82, 72, 17],⟨areaIndex (3,8,9),true,(200653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[52, 7, 78, 81, 55, 48],⟨areaIndex (3,4,7),false,(232543/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(232543/1000000)⟩, ⟨areaIndex (3,8,9),true,(200653/1000000)⟩, ⟨areaIndex (3,7,9),true,(15317/125000)⟩,
   ⟨areaIndex (0,5,7),true,(2932/15625)⟩, ⟨areaIndex (2,3,8),false,(639691/1000000)⟩, ⟨areaIndex (2,3,7),true,(33891/250000)⟩,
   ⟨areaIndex (3,5,7),false,(557959/1000000)⟩, ⟨areaIndex (3,7,8),true,(1307/6250)⟩, ⟨areaIndex (4,7,8),true,(81593/500000)⟩,
   ⟨areaIndex (4,5,7),true,(375231/1000000)⟩, ⟨areaIndex (3,5,7),true,(408983/1000000)⟩, ⟨areaIndex (5,7,8),true,(110989/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[6, 11, 7, 73, 22, 3],⟨areaIndex (0,5,8),true,(48041/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[18, 68, 2, 74, 26, 109, 25],⟨areaIndex (0,1,8),true,(99651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[19, 69, 3, 75, 61, 40],⟨areaIndex (1,3,8),false,(322907/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[20, 70, 4, 76, 16, 87],⟨areaIndex (2,3,8),false,(599833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[21, 71, 5, 77, 91, 58, 46],⟨areaIndex (2,4,8),false,(517539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[22, 72, 6, 78, 60, 56],⟨areaIndex (2,8,9),false,(232329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 73, 21, 76, 111, 20, 29],⟨areaIndex (0,2,8),true,(44687/125000)⟩⟩, .regular ⟨.polynomial 35,[86, 18],⟨areaIndex (2,4,5),true,(710839/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[39, 7, 81],⟨areaIndex (0,3,5),true,(328871/1000000)⟩⟩, .regular ⟨.polynomial 37,[109, 8, 79],⟨areaIndex (0,4,5),true,(141041/500000)⟩⟩,
   .regular ⟨.polynomial 38,[101, 53, 20],⟨areaIndex (1,3,5),true,(796489/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 90, 18],⟨areaIndex (2,3,8),true,(109421/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(109421/250000)⟩, ⟨areaIndex (1,3,5),true,(796489/1000000)⟩, ⟨areaIndex (0,4,5),true,(141041/500000)⟩,
   ⟨areaIndex (0,3,5),true,(328871/1000000)⟩, ⟨areaIndex (2,4,5),true,(710839/1000000)⟩, ⟨areaIndex (0,2,8),true,(44687/125000)⟩,
   ⟨areaIndex (2,8,9),false,(232329/500000)⟩, ⟨areaIndex (2,4,8),false,(517539/1000000)⟩, ⟨areaIndex (2,3,8),false,(599833/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(322907/500000)⟩, ⟨areaIndex (0,1,8),true,(99651/500000)⟩, ⟨areaIndex (0,5,8),true,(48041/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[94, 91, 20],⟨areaIndex (2,4,8),true,(174593/500000)⟩⟩, .regular ⟨.polynomial 41,[40, 25, 41],⟨areaIndex (2,5,9),true,(214573/500000)⟩⟩,
   .regular ⟨.polynomial 42,[87, 21, 25],⟨areaIndex (3,5,7),true,(413109/1000000)⟩⟩, .regular ⟨.polynomial 1,[88, 16, 82],⟨areaIndex (3,5,9),true,(386653/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[127, 3, 9, 111, 79],⟨areaIndex (1,2,8),true,(3163/20000)⟩⟩, .regular ⟨.polynomial 6,[122, 96, 10, 99, 12],⟨areaIndex (0,2,7),true,(189863/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[124, 2, 9, 102, 31],⟨areaIndex (0,3,9),true,(303487/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 93, 40, 103, 75],⟨areaIndex (1,3,9),true,(37841/250000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 5, 111, 106, 79],⟨areaIndex (2,3,7),true,(6811/50000)⟩⟩, .regular ⟨.polynomial 13,[107, 88, 7, 94, 38],⟨areaIndex (2,5,8),true,(189449/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[113, 31, 111, 7, 22],⟨areaIndex (1,5,7),true,(315277/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 98, 123, 11, 18],⟨areaIndex (0,3,8),true,(142891/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(142891/1000000)⟩, ⟨areaIndex (1,5,7),true,(315277/1000000)⟩, ⟨areaIndex (2,5,8),true,(189449/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(6811/50000)⟩, ⟨areaIndex (1,3,9),true,(37841/250000)⟩, ⟨areaIndex (0,3,9),true,(303487/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(189863/1000000)⟩, ⟨areaIndex (1,2,8),true,(3163/20000)⟩, ⟨areaIndex (3,5,9),true,(386653/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(413109/1000000)⟩, ⟨areaIndex (2,5,9),true,(214573/500000)⟩, ⟨areaIndex (2,4,8),true,(174593/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[17, 97, 0, 2, 20],⟨areaIndex (0,5,8),true,(100557/1000000)⟩⟩, .regular ⟨.polynomial 15,[111, 121, 9, 7, 109, 28, 76],⟨areaIndex (0,3,7),true,(124361/500000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 1, 103, 24, 15, 126, 83],⟨areaIndex (0,3,8),true,(75589/500000)⟩⟩, .regular ⟨.polynomial 49,[11, 20, 13, 0, 111, 2, 40],⟨areaIndex (0,8,9),true,(732/3125)⟩⟩,
   .regular ⟨.polynomial 17,[49, 124, 117, 9, 119, 127, 93],⟨areaIndex (3,4,7),true,(163993/1000000)⟩⟩, .regular ⟨.polynomial 17,[50, 125, 118, 10, 120, 128, 29],⟨areaIndex (0,1,9),true,(428261/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[112, 2, 109, 129, 17, 126, 92],⟨areaIndex (4,7,8),true,(8873/50000)⟩⟩, .regular ⟨.polynomial 20,[42, 47, 110, 20, 9, 122, 28],⟨areaIndex (2,5,7),true,(168841/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 126, 18, 123, 116, 9, 45],⟨areaIndex (1,7,9),true,(4639/40000)⟩⟩, .regular ⟨.polynomial 51,[0, 26, 129, 16, 3, 112, 27],⟨areaIndex (0,1,7),true,(51649/250000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 116, 20, 5, 118, 43, 47],⟨areaIndex (4,7,9),true,(155713/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 22, 21, 110, 119, 105, 48],⟨areaIndex (4,8,9),true,(50599/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(50599/250000)⟩, ⟨areaIndex (4,7,9),true,(155713/1000000)⟩, ⟨areaIndex (0,1,7),true,(51649/250000)⟩,
   ⟨areaIndex (1,7,9),true,(4639/40000)⟩, ⟨areaIndex (2,5,7),true,(168841/1000000)⟩, ⟨areaIndex (4,7,8),true,(8873/50000)⟩,
   ⟨areaIndex (0,1,9),true,(428261/1000000)⟩, ⟨areaIndex (3,4,7),true,(163993/1000000)⟩, ⟨areaIndex (0,8,9),true,(732/3125)⟩,
   ⟨areaIndex (0,3,8),true,(75589/500000)⟩, ⟨areaIndex (0,3,7),true,(124361/500000)⟩, ⟨areaIndex (0,5,8),true,(100557/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[57, 47, 125, 109, 127, 106, 36],⟨areaIndex (1,5,8),true,(11677/50000)⟩⟩, .regular ⟨.polynomial 55,[25, 133, 10, 49, 30, 39, 101],⟨areaIndex (7,8,9),true,(30117/250000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 134, 28, 50, 52, 3, 101],⟨areaIndex (5,7,9),true,(172771/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 13, 130],⟨areaIndex (0,1,3),true,(274159/500000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 136, 52],⟨areaIndex (0,2,9),true,(20327/50000)⟩⟩, .regular ⟨.polynomial 25,[14, 16, 114],⟨areaIndex (0,3,5),true,(68947/200000)⟩⟩,
   .regular ⟨.polynomial 57,[142, 17, 112],⟨areaIndex (0,4,5),true,(286557/1000000)⟩⟩, .regular ⟨.polynomial 26,[134, 132, 14],⟨areaIndex (1,3,4),true,(349993/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[135, 21, 29],⟨areaIndex (1,3,5),true,(410693/500000)⟩⟩, .regular ⟨.polynomial 59,[24, 124, 52],⟨areaIndex (2,3,8),true,(21917/50000)⟩⟩,
   .regular ⟨.polynomial 27,[128, 125, 15],⟨areaIndex (2,4,8),true,(18173/50000)⟩⟩, .regular ⟨.polynomial 60,[15, 59, 8],⟨areaIndex (2,5,9),true,(465289/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(465289/1000000)⟩, ⟨areaIndex (2,4,8),true,(18173/50000)⟩, ⟨areaIndex (2,3,8),true,(21917/50000)⟩,
   ⟨areaIndex (1,3,5),true,(410693/500000)⟩, ⟨areaIndex (1,3,4),true,(349993/1000000)⟩, ⟨areaIndex (0,4,5),true,(286557/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(68947/200000)⟩, ⟨areaIndex (0,2,9),true,(20327/50000)⟩, ⟨areaIndex (0,1,3),true,(274159/500000)⟩,
   ⟨areaIndex (5,7,9),true,(172771/1000000)⟩, ⟨areaIndex (7,8,9),true,(30117/250000)⟩, ⟨areaIndex (1,5,8),true,(11677/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[127, 60, 10],⟨areaIndex (2,8,9),true,(67429/200000)⟩⟩, .regular ⟨.polynomial 62,[119, 13, 116],⟨areaIndex (4,5,9),true,(97099/250000)⟩⟩,
   .regular ⟨.polynomial 63,[0],⟨areaIndex (2,5,9),false,(152901/250000)⟩⟩, .regular ⟨.polynomial 63,[3],⟨areaIndex (4,5,9),false,(534711/1000000)⟩⟩,
   .support 64 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [3, 47] ⟨areaIndex (2,4,9),true,(83291/500000)⟩, .regular ⟨.polynomial 33,[10],⟨areaIndex (0,2,5),true,(286557/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[46],⟨areaIndex (2,3,4),false,(289161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[121, 146, 29, 21, 14, 148, 139],⟨areaIndex (2,7,9),true,(6549/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[121, 23, 152, 22, 14, 11, 40],⟨areaIndex (3,5,7),true,(431991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[122, 24, 153, 23, 32, 20, 124],⟨areaIndex (5,7,8),true,(23193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[120, 2, 154, 40, 4, 7],⟨areaIndex (2,5,7),false,(284263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[121, 3, 155, 41, 16, 51, 9],⟨areaIndex (4,5,7),true,(198417/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(198417/500000)⟩, ⟨areaIndex (2,5,7),false,(284263/1000000)⟩, ⟨areaIndex (5,7,8),true,(23193/200000)⟩,
   ⟨areaIndex (3,5,7),true,(431991/1000000)⟩, ⟨areaIndex (2,7,9),true,(6549/50000)⟩, ⟨areaIndex (2,3,4),false,(289161/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(286557/1000000)⟩, ⟨areaIndex (2,4,9),true,(83291/500000)⟩, ⟨areaIndex (4,5,9),false,(534711/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(152901/250000)⟩, ⟨areaIndex (4,5,9),true,(97099/250000)⟩, ⟨areaIndex (2,8,9),true,(67429/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[122, 4, 156, 42, 160, 13, 24],⟨areaIndex (4,7,8),true,(2799/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[122, 131, 36, 161, 35, 32, 4],⟨areaIndex (3,7,8),true,(232151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[121, 5, 39, 153, 121],⟨areaIndex (1,5,7),false,(459033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[122, 6, 40, 154, 79, 149],⟨areaIndex (2,3,7),true,(139219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[77, 137, 42, 18, 10, 22],⟨areaIndex (0,5,8),true,(25347/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[61, 3, 144, 1, 11, 23, 0],⟨areaIndex (0,5,7),true,(105391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[120, 136, 44, 19, 150, 140, 50],⟨areaIndex (3,8,9),true,(11043/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[62, 6, 146, 149, 12, 116],⟨areaIndex (3,4,7),false,(44123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[74, 10, 6, 141, 26, 2],⟨areaIndex (0,5,8),true,(106781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[86, 136, 2, 142, 29, 177, 39],⟨areaIndex (0,1,8),true,(220341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[87, 137, 3, 143, 129, 50],⟨areaIndex (1,3,8),false,(642643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[88, 138, 4, 144, 158, 125, 18],⟨areaIndex (2,4,8),false,(512451/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(512451/1000000)⟩, ⟨areaIndex (1,3,8),false,(642643/1000000)⟩, ⟨areaIndex (0,1,8),true,(220341/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(106781/1000000)⟩, ⟨areaIndex (3,4,7),false,(44123/200000)⟩, ⟨areaIndex (3,8,9),true,(11043/50000)⟩,
   ⟨areaIndex (0,5,7),true,(105391/500000)⟩, ⟨areaIndex (0,5,8),true,(25347/250000)⟩, ⟨areaIndex (2,3,7),true,(139219/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(459033/1000000)⟩, ⟨areaIndex (3,7,8),true,(232151/1000000)⟩, ⟨areaIndex (4,7,8),true,(2799/15625)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[89, 139, 5, 145, 127, 21],⟨areaIndex (2,8,9),false,(110567/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[21, 140, 37, 143, 178, 19, 32],⟨areaIndex (0,2,8),true,(189587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[22, 141, 38, 144, 66, 26],⟨areaIndex (2,5,8),true,(102279/500000)⟩⟩, .regular ⟨.polynomial 35,[154, 17],⟨areaIndex (2,4,5),true,(143163/200000)⟩⟩,
   .regular ⟨.polynomial 66,[58, 172, 20],⟨areaIndex (0,2,9),true,(413843/1000000)⟩⟩, .regular ⟨.polynomial 36,[50, 8, 150],⟨areaIndex (0,3,5),true,(350959/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[178, 9, 148],⟨areaIndex (0,4,5),true,(292781/1000000)⟩⟩, .regular ⟨.polynomial 38,[170, 56, 22],⟨areaIndex (1,3,5),true,(210067/250000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 159, 18],⟨areaIndex (2,3,8),true,(46437/100000)⟩⟩, .regular ⟨.polynomial 40,[163, 160, 20],⟨areaIndex (2,4,8),true,(22821/62500)⟩⟩,
   .regular ⟨.polynomial 41,[50, 26, 43],⟨areaIndex (2,5,9),true,(29537/62500)⟩⟩, .regular ⟨.polynomial 42,[156, 21, 25],⟨areaIndex (3,5,7),true,(110279/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(110279/250000)⟩, ⟨areaIndex (2,5,9),true,(29537/62500)⟩, ⟨areaIndex (2,4,8),true,(22821/62500)⟩,
   ⟨areaIndex (2,3,8),true,(46437/100000)⟩, ⟨areaIndex (1,3,5),true,(210067/250000)⟩, ⟨areaIndex (0,4,5),true,(292781/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(350959/1000000)⟩, ⟨areaIndex (0,2,9),true,(413843/1000000)⟩, ⟨areaIndex (2,4,5),true,(143163/200000)⟩,
   ⟨areaIndex (2,5,8),true,(102279/500000)⟩, ⟨areaIndex (0,2,8),true,(189587/500000)⟩, ⟨areaIndex (2,8,9),false,(110567/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 1,[157, 17, 151],⟨areaIndex (3,5,9),true,(20343/50000)⟩⟩, .regular ⟨.polynomial 43,[196, 3, 11, 180, 148],⟨areaIndex (1,2,8),true,(167159/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 30, 9, 165, 13],⟨areaIndex (0,2,7),true,(199317/1000000)⟩⟩, .regular ⟨.polynomial 68,[47, 164, 9, 43, 146],⟨areaIndex (0,3,4),true,(176649/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[104, 162, 44, 172, 33],⟨areaIndex (1,3,9),true,(32567/200000)⟩⟩, .regular ⟨.polynomial 45,[105, 5, 180, 175, 148],⟨areaIndex (2,3,7),true,(35167/250000)⟩⟩,
   .regular ⟨.polynomial 69,[36, 5, 12, 7, 103],⟨areaIndex (0,5,9),true,(31141/100000)⟩⟩, .regular ⟨.polynomial 70,[15, 164, 16, 168, 104],⟨areaIndex (4,5,8),true,(94371/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[16, 159, 9, 0, 40],⟨areaIndex (2,5,8),true,(103953/500000)⟩⟩, .regular ⟨.polynomial 72,[184, 175, 182, 3, 25],⟨areaIndex (1,2,7),true,(49251/500000)⟩⟩,
   .regular ⟨.polynomial 46,[185, 34, 183, 10, 26],⟨areaIndex (1,5,7),true,(88309/250000)⟩⟩, .regular ⟨.polynomial 46,[186, 35, 184, 11, 32],⟨areaIndex (3,4,7),true,(21221/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(21221/125000)⟩, ⟨areaIndex (1,5,7),true,(88309/250000)⟩, ⟨areaIndex (1,2,7),true,(49251/500000)⟩,
   ⟨areaIndex (2,5,8),true,(103953/500000)⟩, ⟨areaIndex (4,5,8),true,(94371/1000000)⟩, ⟨areaIndex (0,5,9),true,(31141/100000)⟩,
   ⟨areaIndex (2,3,7),true,(35167/250000)⟩, ⟨areaIndex (1,3,9),true,(32567/200000)⟩, ⟨areaIndex (0,3,4),true,(176649/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(199317/1000000)⟩, ⟨areaIndex (1,2,8),true,(167159/1000000)⟩, ⟨areaIndex (3,5,9),true,(20343/50000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[33, 28, 185, 12, 36],⟨areaIndex (1,3,7),false,(151817/1000000)⟩⟩, .regular ⟨.polynomial 73,[188, 36, 186, 35, 29],⟨areaIndex (1,7,8),true,(173377/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 173, 198, 17, 26],⟨areaIndex (0,3,8),true,(153087/1000000)⟩⟩, .regular ⟨.polynomial 48,[25, 172, 0, 6, 95],⟨areaIndex (0,5,8),true,(111849/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[23, 15, 9, 184, 49],⟨areaIndex (0,3,9),true,(64531/200000)⟩⟩, .regular ⟨.polynomial 75,[16, 206, 18, 13, 185, 22, 114],⟨areaIndex (0,4,9),true,(54457/125000)⟩⟩,
   .regular ⟨.polynomial 15,[188, 198, 17, 15, 186, 36, 51],⟨areaIndex (0,3,7),true,(55647/200000)⟩⟩, .regular ⟨.polynomial 16,[59, 3, 180, 33, 23, 203, 160],⟨areaIndex (0,3,8),true,(41283/250000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 30, 21, 0, 188, 4, 117],⟨areaIndex (0,8,9),true,(267599/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 201, 194, 4, 196, 3, 37],⟨areaIndex (0,1,9),true,(116801/250000)⟩⟩,
   .regular ⟨.polynomial 18,[188, 1, 185, 4, 24, 202, 168],⟨areaIndex (4,7,8),true,(93183/500000)⟩⟩, .regular ⟨.polynomial 19,[41, 18, 203, 27, 16, 198, 173],⟨areaIndex (5,7,9),true,(184213/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(184213/1000000)⟩, ⟨areaIndex (4,7,8),true,(93183/500000)⟩, ⟨areaIndex (0,1,9),true,(116801/250000)⟩,
   ⟨areaIndex (0,8,9),true,(267599/1000000)⟩, ⟨areaIndex (0,3,8),true,(41283/250000)⟩, ⟨areaIndex (0,3,7),true,(55647/200000)⟩,
   ⟨areaIndex (0,4,9),true,(54457/125000)⟩, ⟨areaIndex (0,3,9),true,(64531/200000)⟩, ⟨areaIndex (0,5,8),true,(111849/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(153087/1000000)⟩, ⟨areaIndex (1,7,8),true,(173377/1000000)⟩, ⟨areaIndex (1,3,7),false,(151817/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[50, 124, 187, 28, 15, 199, 37],⟨areaIndex (2,5,7),true,(179891/1000000)⟩⟩, .regular ⟨.polynomial 50,[24, 15, 26, 200, 193, 14, 122],⟨areaIndex (1,7,9),true,(64431/500000)⟩⟩,
   .regular ⟨.polynomial 76,[183, 54, 177, 20, 25, 189, 51],⟨areaIndex (3,8,9),true,(221981/1000000)⟩⟩, .regular ⟨.polynomial 51,[1, 37, 207, 25, 5, 190, 38],⟨areaIndex (0,1,7),true,(7621/31250)⟩⟩,
   .regular ⟨.polynomial 52,[27, 194, 29, 16, 196, 52, 125],⟨areaIndex (4,7,9),true,(10679/62500)⟩⟩, .regular ⟨.polynomial 53,[28, 31, 30, 188, 197, 21, 126],⟨areaIndex (4,8,9),true,(8877/40000)⟩⟩,
   .regular ⟨.polynomial 54,[70, 56, 203, 187, 205, 22, 46],⟨areaIndex (1,5,8),true,(262957/1000000)⟩⟩, .regular ⟨.polynomial 77,[33, 211, 215, 59, 41, 2, 178],⟨areaIndex (7,8,9),true,(33171/250000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 13, 207],⟨areaIndex (0,1,3),true,(615107/1000000)⟩⟩, .regular ⟨.polynomial 24,[30, 213, 61],⟨areaIndex (0,2,9),true,(423297/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 18, 191],⟨areaIndex (0,3,5),true,(369981/1000000)⟩⟩, .regular ⟨.polynomial 57,[219, 19, 27],⟨areaIndex (0,4,5),true,(14961/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(14961/50000)⟩, ⟨areaIndex (0,3,5),true,(369981/1000000)⟩, ⟨areaIndex (0,2,9),true,(423297/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(615107/1000000)⟩, ⟨areaIndex (7,8,9),true,(33171/250000)⟩, ⟨areaIndex (1,5,8),true,(262957/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(8877/40000)⟩, ⟨areaIndex (4,7,9),true,(10679/62500)⟩, ⟨areaIndex (0,1,7),true,(7621/31250)⟩,
   ⟨areaIndex (3,8,9),true,(221981/1000000)⟩, ⟨areaIndex (1,7,9),true,(64431/500000)⟩, ⟨areaIndex (2,5,7),true,(179891/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 78,[26, 209, 202],⟨areaIndex (1,2,4),true,(142251/500000)⟩⟩, .regular ⟨.polynomial 26,[212, 210, 25],⟨areaIndex (1,3,4),true,(44471/125000)⟩⟩,
   .regular ⟨.polynomial 58,[213, 27, 38],⟨areaIndex (1,3,5),true,(110919/125000)⟩⟩, .regular ⟨.polynomial 58,[182, 214, 28],⟨areaIndex (3,5,7),false,(134447/250000)⟩⟩,
   .regular ⟨.polynomial 79,[29, 14, 16],⟨areaIndex (1,5,9),true,(666311/1000000)⟩⟩, .regular ⟨.polynomial 80,[44, 32, 198],⟨areaIndex (2,3,5),true,(191319/250000)⟩⟩,
   .regular ⟨.polynomial 59,[36, 205, 64],⟨areaIndex (2,3,8),true,(465819/1000000)⟩⟩, .regular ⟨.polynomial 27,[209, 206, 20],⟨areaIndex (2,4,8),true,(186183/500000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 72, 20],⟨areaIndex (2,5,9),true,(123771/250000)⟩⟩, .regular ⟨.polynomial 28,[202, 18, 196],⟨areaIndex (3,5,9),true,(407981/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[38, 16, 197],⟨areaIndex (4,5,9),true,(25581/62500)⟩⟩, .regular ⟨.polynomial 81,[55],⟨areaIndex (2,4,9),false,(56837/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(56837/200000)⟩, ⟨areaIndex (4,5,9),true,(25581/62500)⟩, ⟨areaIndex (3,5,9),true,(407981/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(123771/250000)⟩, ⟨areaIndex (2,4,8),true,(186183/500000)⟩, ⟨areaIndex (2,3,8),true,(465819/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(191319/250000)⟩, ⟨areaIndex (1,5,9),true,(666311/1000000)⟩, ⟨areaIndex (3,5,7),false,(134447/250000)⟩,
   ⟨areaIndex (1,3,5),true,(110919/125000)⟩, ⟨areaIndex (1,3,4),true,(44471/125000)⟩, ⟨areaIndex (1,2,4),true,(142251/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 81,[79],⟨areaIndex (2,4,5),false,(416709/500000)⟩⟩, .regular ⟨.polynomial 63,[2],⟨areaIndex (2,5,9),false,(36919/62500)⟩⟩,
   .regular ⟨.polynomial 63,[5],⟨areaIndex (4,5,9),false,(126229/250000)⟩⟩, .support 31 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [14, 195] ⟨areaIndex (1,2,3),true,(39847/250000)⟩,
   .regular ⟨.polynomial 33,[16],⟨areaIndex (0,2,5),true,(14961/50000)⟩⟩, .regular ⟨.polynomial 34,[11],⟨areaIndex (3,4,5),false,(58681/250000)⟩⟩,
   .regular ⟨.polynomial 65,[62],⟨areaIndex (2,3,4),false,(56837/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[205, 230, 36, 27, 21, 232, 223],⟨areaIndex (2,7,9),true,(13301/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[205, 30, 236, 28, 21, 17, 10],⟨areaIndex (3,5,7),true,(58059/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[206, 31, 237, 29, 41, 26, 208],⟨areaIndex (5,7,8),true,(123027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[204, 2, 238, 55, 5, 8],⟨areaIndex (2,5,7),false,(66411/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[205, 3, 239, 56, 23, 67, 12],⟨areaIndex (4,5,7),true,(413041/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(413041/1000000)⟩, ⟨areaIndex (2,5,7),false,(66411/250000)⟩, ⟨areaIndex (5,7,8),true,(123027/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(58059/125000)⟩, ⟨areaIndex (2,7,9),true,(13301/100000)⟩, ⟨areaIndex (2,3,4),false,(56837/200000)⟩,
   ⟨areaIndex (3,4,5),false,(58681/250000)⟩, ⟨areaIndex (0,2,5),true,(14961/50000)⟩, ⟨areaIndex (1,2,3),true,(39847/250000)⟩,
   ⟨areaIndex (4,5,9),false,(126229/250000)⟩, ⟨areaIndex (2,5,9),false,(36919/62500)⟩, ⟨areaIndex (2,4,5),false,(416709/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[206, 4, 240, 57, 244, 16, 30],⟨areaIndex (4,7,8),true,(18993/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[206, 53, 45, 245, 42, 49, 4],⟨areaIndex (3,7,8),true,(123991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[205, 5, 51, 237, 205],⟨areaIndex (1,5,7),false,(53319/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[206, 6, 52, 238, 11, 21],⟨areaIndex (2,3,7),true,(147559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[207, 7, 53, 239, 26, 225],⟨areaIndex (3,4,7),true,(44179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[162, 222, 56, 22, 12, 30],⟨areaIndex (0,5,8),true,(115489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[163, 223, 57, 23, 205, 16],⟨areaIndex (2,8,9),false,(217069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[164, 224, 58, 24, 75, 228],⟨areaIndex (4,5,8),true,(47357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[148, 6, 231, 4, 15, 33, 2],⟨areaIndex (0,5,7),true,(28863/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[149, 7, 232, 5, 149],⟨areaIndex (2,3,7),false,(258851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[21, 2, 61, 26, 15, 16],⟨areaIndex (3,4,8),false,(191193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[22, 3, 62, 27, 239, 229, 25],⟨areaIndex (3,8,9),true,(233731/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(233731/1000000)⟩, ⟨areaIndex (3,4,8),false,(191193/1000000)⟩, ⟨areaIndex (2,3,7),false,(258851/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(28863/125000)⟩, ⟨areaIndex (4,5,8),true,(47357/500000)⟩, ⟨areaIndex (2,8,9),false,(217069/500000)⟩,
   ⟨areaIndex (0,5,8),true,(115489/1000000)⟩, ⟨areaIndex (3,4,7),true,(44179/250000)⟩, ⟨areaIndex (2,3,7),true,(147559/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(53319/125000)⟩, ⟨areaIndex (3,7,8),true,(123991/500000)⟩, ⟨areaIndex (4,7,8),true,(18993/100000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[84, 11, 235, 238, 17, 1],⟨areaIndex (3,4,7),false,(43147/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,2, false⟩,[6, 41, 17, 236, 83, 39],⟨areaIndex (0,2,7),true,(206847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[34, 16, 12, 231, 41, 266, 46],⟨areaIndex (0,1,8),true,(23853/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[35, 17, 13, 232, 40, 6],⟨areaIndex (0,5,8),true,(124569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[36, 18, 14, 233, 219, 63],⟨areaIndex (1,3,8),false,(123/200)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[37, 19, 15, 234, 39, 218, 250],⟨areaIndex (1,4,8),false,(200871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[38, 20, 16, 235, 175, 8],⟨areaIndex (2,3,8),false,(293713/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[28, 230, 49, 11, 268, 26, 45],⟨areaIndex (0,2,8),true,(79229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[29, 231, 50, 12, 88, 35],⟨areaIndex (2,5,8),true,(112357/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[30, 232, 51, 13, 33, 31],⟨areaIndex (2,8,9),false,(423441/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[245, 24],⟨areaIndex (2,4,5),true,(722877/1000000)⟩⟩, .regular ⟨.polynomial 66,[9, 263, 27],⟨areaIndex (0,2,9),true,(432857/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(432857/1000000)⟩, ⟨areaIndex (2,4,5),true,(722877/1000000)⟩, ⟨areaIndex (2,8,9),false,(423441/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(112357/500000)⟩, ⟨areaIndex (0,2,8),true,(79229/200000)⟩, ⟨areaIndex (2,3,8),false,(293713/500000)⟩,
   ⟨areaIndex (1,4,8),false,(200871/500000)⟩, ⟨areaIndex (1,3,8),false,(123/200)⟩, ⟨areaIndex (0,5,8),true,(124569/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(23853/100000)⟩, ⟨areaIndex (0,2,7),true,(206847/1000000)⟩, ⟨areaIndex (3,4,7),false,(43147/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[64, 8, 241],⟨areaIndex (0,3,5),true,(382701/1000000)⟩⟩, .regular ⟨.polynomial 0,[260, 258, 20],⟨areaIndex (1,3,4),true,(90679/250000)⟩⟩,
   .regular ⟨.polynomial 38,[261, 75, 29],⟨areaIndex (1,3,5),true,(227677/250000)⟩⟩, .regular ⟨.polynomial 82,[262, 73, 25],⟨areaIndex (1,3,8),true,(514359/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[24, 63, 31],⟨areaIndex (2,3,5),true,(395961/500000)⟩⟩, .regular ⟨.polynomial 40,[255, 252, 28],⟨areaIndex (2,4,8),true,(37593/100000)⟩⟩,
   .regular ⟨.polynomial 41,[65, 34, 66],⟨areaIndex (2,5,9),true,(248557/500000)⟩⟩, .regular ⟨.polynomial 1,[248, 19, 242],⟨areaIndex (3,5,9),true,(419731/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[24, 62, 243],⟨areaIndex (4,5,9),true,(409639/1000000)⟩⟩, .regular ⟨.polynomial 43,[288, 3, 13, 56, 240],⟨areaIndex (1,2,8),true,(176631/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 38, 10, 257, 12],⟨areaIndex (0,2,7),true,(219503/1000000)⟩⟩, .regular ⟨.polynomial 85,[6, 258, 31, 14, 16],⟨areaIndex (2,5,7),true,(90911/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(90911/500000)⟩, ⟨areaIndex (0,2,7),true,(219503/1000000)⟩, ⟨areaIndex (1,2,8),true,(176631/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(409639/1000000)⟩, ⟨areaIndex (3,5,9),true,(419731/1000000)⟩, ⟨areaIndex (2,5,9),true,(248557/500000)⟩,
   ⟨areaIndex (2,4,8),true,(37593/100000)⟩, ⟨areaIndex (2,3,5),true,(395961/500000)⟩, ⟨areaIndex (1,3,8),true,(514359/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(227677/250000)⟩, ⟨areaIndex (1,3,4),true,(90679/250000)⟩, ⟨areaIndex (0,3,5),true,(382701/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 68,[63, 257, 11, 10, 239],⟨areaIndex (0,3,4),true,(199199/1000000)⟩⟩, .regular ⟨.polynomial 45,[45, 40, 272, 8, 240],⟨areaIndex (2,3,7),true,(150077/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[45, 6, 13, 7, 195],⟨areaIndex (0,5,9),true,(174111/500000)⟩⟩, .regular ⟨.polynomial 70,[16, 256, 18, 260, 196],⟨areaIndex (4,5,8),true,(48581/500000)⟩⟩,
   .regular ⟨.polynomial 71,[17, 251, 9, 0, 49],⟨areaIndex (2,5,8),true,(114403/500000)⟩⟩, .regular ⟨.polynomial 72,[276, 267, 274, 3, 28],⟨areaIndex (1,2,7),true,(52393/500000)⟩⟩,
   .regular ⟨.polynomial 86,[0, 45, 277, 6, 39],⟨areaIndex (2,3,7),true,(153743/1000000)⟩⟩, .regular ⟨.polynomial 46,[278, 43, 276, 46, 30],⟨areaIndex (1,5,7),true,(189141/500000)⟩⟩,
   .regular ⟨.polynomial 87,[29, 263, 288, 16, 26],⟨areaIndex (0,3,8),true,(174287/1000000)⟩⟩, .regular ⟨.polynomial 48,[25, 262, 0, 4, 26],⟨areaIndex (0,5,8),true,(65301/500000)⟩⟩,
   .regular ⟨.polynomial 74,[22, 14, 7, 274, 56],⟨areaIndex (0,3,9),true,(181197/500000)⟩⟩, .regular ⟨.polynomial 88,[284, 15, 66, 275, 57],⟨areaIndex (1,3,9),true,(34197/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(34197/200000)⟩, ⟨areaIndex (0,3,9),true,(181197/500000)⟩, ⟨areaIndex (0,5,8),true,(65301/500000)⟩,
   ⟨areaIndex (0,3,8),true,(174287/1000000)⟩, ⟨areaIndex (1,5,7),true,(189141/500000)⟩, ⟨areaIndex (2,3,7),true,(153743/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(52393/500000)⟩, ⟨areaIndex (2,5,8),true,(114403/500000)⟩, ⟨areaIndex (4,5,8),true,(48581/500000)⟩,
   ⟨areaIndex (0,5,9),true,(174111/500000)⟩, ⟨areaIndex (2,3,7),true,(150077/1000000)⟩, ⟨areaIndex (0,3,4),true,(199199/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 89,[19, 292, 265, 297, 7, 11, 29],⟨areaIndex (0,4,5),true,(156821/500000)⟩⟩, .regular ⟨.polynomial 75,[17, 298, 18, 12, 277, 0, 206],⟨areaIndex (0,4,9),true,(464851/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 290, 18, 15, 278, 41, 60],⟨areaIndex (0,3,7),true,(317003/1000000)⟩⟩, .regular ⟨.polynomial 16,[25, 5, 272, 36, 24, 295, 252],⟨areaIndex (0,3,8),true,(184869/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 292, 285, 5, 287, 2, 39],⟨areaIndex (0,1,9),true,(512973/1000000)⟩⟩, .regular ⟨.polynomial 19,[44, 5, 293, 26, 14, 288, 263],⟨areaIndex (5,7,9),true,(203923/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 62, 277, 27, 13, 289, 37],⟨areaIndex (2,5,7),true,(204201/1000000)⟩⟩, .regular ⟨.polynomial 90,[55, 7, 1, 29, 22, 290, 258],⟨areaIndex (4,7,9),true,(46413/250000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 14, 25, 291, 284, 12, 213],⟨areaIndex (1,7,9),true,(138251/1000000)⟩⟩, .regular ⟨.polynomial 91,[1, 64, 297, 34, 7, 2, 67],⟨areaIndex (0,4,7),true,(73709/200000)⟩⟩,
   .regular ⟨.polynomial 76,[275, 62, 269, 15, 26, 281, 59],⟨areaIndex (3,8,9),true,(123667/500000)⟩⟩, .regular ⟨.polynomial 51,[2, 39, 299, 25, 6, 282, 37],⟨areaIndex (0,1,7),true,(70199/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(70199/250000)⟩, ⟨areaIndex (3,8,9),true,(123667/500000)⟩, ⟨areaIndex (0,4,7),true,(73709/200000)⟩,
   ⟨areaIndex (1,7,9),true,(138251/1000000)⟩, ⟨areaIndex (4,7,9),true,(46413/250000)⟩, ⟨areaIndex (2,5,7),true,(204201/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(203923/1000000)⟩, ⟨areaIndex (0,1,9),true,(512973/1000000)⟩, ⟨areaIndex (0,3,8),true,(184869/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(317003/1000000)⟩, ⟨areaIndex (0,4,9),true,(464851/1000000)⟩, ⟨areaIndex (0,4,5),true,(156821/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 53,[28, 30, 29, 279, 288, 20, 217],⟨areaIndex (4,8,9),true,(234903/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 10, 296],⟨areaIndex (0,1,3),true,(690799/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[27, 302, 66],⟨areaIndex (0,2,9),true,(445513/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 17, 280],⟨areaIndex (0,3,5),true,(408471/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[308, 18, 24],⟨areaIndex (0,4,5),true,(80191/250000)⟩⟩, .regular ⟨.polynomial 58,[300, 21, 68],⟨areaIndex (1,3,5),true,(467877/500000)⟩⟩,
   .regular ⟨.polynomial 28,[283, 7, 277],⟨areaIndex (3,5,9),true,(216667/500000)⟩⟩, .regular ⟨.polynomial 62,[27, 6, 278],⟨areaIndex (4,5,9),true,(85013/200000)⟩⟩,
   .regular ⟨.polynomial 92,[6],⟨areaIndex (0,3,4),false,(58291/200000)⟩⟩, .regular ⟨.polynomial 65,[46],⟨areaIndex (2,3,4),false,(277123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[280, 305, 19, 10, 7, 307, 298],⟨areaIndex (2,7,9),true,(135701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[280, 14, 311, 11, 7, 5, 4],⟨areaIndex (3,5,7),true,(125179/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(125179/250000)⟩, ⟨areaIndex (2,7,9),true,(135701/1000000)⟩, ⟨areaIndex (2,3,4),false,(277123/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(58291/200000)⟩, ⟨areaIndex (4,5,9),true,(85013/200000)⟩, ⟨areaIndex (3,5,9),true,(216667/500000)⟩,
   ⟨areaIndex (1,3,5),true,(467877/500000)⟩, ⟨areaIndex (0,4,5),true,(80191/250000)⟩, ⟨areaIndex (0,3,5),true,(408471/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(445513/1000000)⟩, ⟨areaIndex (0,1,3),true,(690799/1000000)⟩, ⟨areaIndex (4,8,9),true,(234903/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,4, true⟩,[279, 298, 14, 37, 3, 2],⟨areaIndex (3,4,7),false,(208613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[279, 2, 313, 38, 8, 50, 5],⟨areaIndex (4,5,7),true,(433849/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(433849/1000000)⟩, ⟨areaIndex (3,4,7),false,(208613/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def zeroTest : BaryTest := ⟨(1,3,5), 7,4,7, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (1,3,5),false,(492011586737/500000000000)⟩, ⟨areaIndex (3,5,7),true,(125179/250000)⟩, ⟨areaIndex (1,5,7),true,(189141/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(208613/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(433849/1000000)⟩]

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
  have hsub : zeroInputs.all (state22.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-2745697310034219/492011586737000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppppppmmStage1
