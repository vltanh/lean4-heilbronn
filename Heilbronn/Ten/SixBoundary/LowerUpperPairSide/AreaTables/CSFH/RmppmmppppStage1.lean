module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((132681/1000000),(23307/50000)), ((53613/500000),(201211/500000)), ((254417/500000),(807899/1000000)), ((631393/1000000),(907/1000)), ((192837/500000),(616757/1000000)), ((71049/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((543261/1000000),(402569/500000)), ((70799/500000),(236097/500000)), ((172857/1000000),(6286/15625)), ((526551/1000000),(212303/250000)), ((428901/500000),(1)), ((429741/1000000),(176337/250000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(106258880529/125000000000)⟩, ⟨areaIndex (2,4,9),false,(3612729123/6250000000)⟩, ⟨areaIndex (2,4,5),false,(33604726021/50000000000)⟩,
   ⟨areaIndex (2,3,5),false,(476339219/500000000)⟩, ⟨areaIndex (2,3,4),false,(15071803/25000000)⟩, ⟨areaIndex (1,5,9),false,(121050705581/125000000000)⟩,
   ⟨areaIndex (1,4,5),false,(616757/1000000)⟩, ⟨areaIndex (1,3,5),false,(495013991/500000000)⟩, ⟨areaIndex (1,2,9),false,(123554574801/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(700673/1000000)⟩, ⟨areaIndex (1,2,3),false,(635510411/1000000000)⟩, ⟨areaIndex (0,5,9),false,(867319/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(534925064483/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(867319/1000000)⟩, ⟨areaIndex (0,2,9),false,(82424487999/125000000000)⟩,
   ⟨areaIndex (0,1,4),false,(5023321169/10000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(132839399591/1000000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(192837/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(1906628247/6250000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(339329813533/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(80635231/200000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(9700405227/31250000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(130891783959/500000000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(13097825449/50000000000)⟩,
   ⟨areaIndex (0,2,4),true,(564280247/1250000000)⟩, ⟨areaIndex (0,2,3),true,(24152663863/62500000000)⟩, ⟨areaIndex (0,1,9),true,(72833291361/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(9010672443/62500000000)⟩,
   ⟨areaIndex (0,1,3),true,(11634743307/62500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (106258880529/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (3612729123/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (33604726021/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (476339219/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (15071803/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (121050705581/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (616757/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495013991/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (123554574801/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (700673/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (635510411/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (867319/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (534925064483/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (867319/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (82424487999/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (5023321169/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (132839399591/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (192837/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (1906628247/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (339329813533/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (80635231/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (9700405227/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (130891783959/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (13097825449/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (564280247/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (24152663863/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (72833291361/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (9010672443/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (11634743307/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,5,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 4 5 7 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 8 1 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 4 2 3 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 0 4 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 1 3 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 4 1 2 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 8 0 1 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 9 0 1 2 3

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,5,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (4,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (5,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,5,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (4,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (5,7,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 3 4 5 7 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 3 4 5 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 0 3 4 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 8 0 2 3 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 8 2 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 8 2 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 9 0 1 2 4

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 9 2 3 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,4,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,4,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,4,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,4,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,5,7,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms65 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation66 : Relation := .fan (0,3,5) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,4,5) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,4,5) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 4 2 3 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 5 9 0 2 4 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (2,3,5) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (2,3,5,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (1,2,3) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 2 4 5 7 8 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (3,5,7) 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 0 8 2 4 5 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .fan (2,4,9) 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 4 8 0 3 5 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 2 5 1 3 4 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 2 5 1 4 8 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (1,2,7,9)

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (1,5,8,9)

def clause91 : Clause := [(relation91.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hbox hs,
   clause65_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 33, 27],⟨areaIndex (2,3,4),true,(318839/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 37, 34],⟨areaIndex (3,4,7),false,(416873/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 38, 33],⟨areaIndex (3,5,7),false,(766679/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 34, 32],⟨areaIndex (5,7,9),false,(83009/125000)⟩⟩,
   .regular ⟨.polynomial 3,[62, 53, 59, 55, 19],⟨areaIndex (0,2,5),true,(33807/250000)⟩⟩, .regular ⟨.polynomial 4,[63, 37, 56, 48, 19],⟨areaIndex (1,2,4),true,(230353/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[64, 36, 1, 49, 20],⟨areaIndex (1,2,5),true,(155097/1000000)⟩⟩, .regular ⟨.polynomial 6,[59, 40, 58, 43, 11],⟨areaIndex (0,2,7),true,(517/4000)⟩⟩,
   .regular ⟨.polynomial 7,[42, 37, 41, 38, 9],⟨areaIndex (2,5,7),true,(43427/250000)⟩⟩, .regular ⟨.polynomial 8,[61, 34, 59, 44, 13],⟨areaIndex (0,3,9),true,(100023/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[52, 32, 50, 35, 8],⟨areaIndex (1,3,9),true,(110691/1000000)⟩⟩, .regular ⟨.polynomial 10,[48, 36, 46, 39, 15],⟨areaIndex (3,5,9),true,(121403/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(121403/1000000)⟩, ⟨areaIndex (1,3,9),true,(110691/1000000)⟩, ⟨areaIndex (0,3,9),true,(100023/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(43427/250000)⟩, ⟨areaIndex (0,2,7),true,(517/4000)⟩, ⟨areaIndex (1,2,5),true,(155097/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(230353/1000000)⟩, ⟨areaIndex (0,2,5),true,(33807/250000)⟩, ⟨areaIndex (5,7,9),false,(83009/125000)⟩,
   ⟨areaIndex (3,5,7),false,(766679/1000000)⟩, ⟨areaIndex (3,4,7),false,(416873/1000000)⟩, ⟨areaIndex (2,3,4),true,(318839/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[63, 32, 59, 46, 24],⟨areaIndex (2,4,8),true,(72767/500000)⟩⟩, .regular ⟨.polynomial 12,[61, 33, 60, 34, 25],⟨areaIndex (4,7,8),true,(47009/500000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 38, 55, 5, 17],⟨areaIndex (1,5,7),true,(33833/200000)⟩⟩, .regular ⟨.polynomial 14,[8, 3, 56, 45, 18],⟨areaIndex (1,5,9),true,(514149/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[57, 34, 1, 39, 13],⟨areaIndex (1,5,8),true,(102843/1000000)⟩⟩, .regular ⟨.polynomial 16,[51, 5, 47, 45, 20],⟨areaIndex (4,5,9),true,(23379/200000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 34, 48, 36, 14],⟨areaIndex (2,5,8),true,(60759/500000)⟩⟩, .regular ⟨.polynomial 18,[54, 1, 49, 44, 20],⟨areaIndex (3,5,9),true,(4077/31250)⟩⟩,
   .regular ⟨.polynomial 19,[38, 66, 36, 68, 37, 67, 32],⟨areaIndex (7,8,9),true,(29597/200000)⟩⟩, .regular ⟨.polynomial 20,[63, 66, 49, 75, 62, 68, 27],⟨areaIndex (0,3,8),true,(177151/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 16, 52, 64, 57, 61, 25],⟨areaIndex (1,4,9),true,(88757/250000)⟩⟩, .regular ⟨.polynomial 22,[70, 53, 42, 18, 69, 4, 25],⟨areaIndex (0,8,9),true,(170867/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(170867/1000000)⟩, ⟨areaIndex (1,4,9),true,(88757/250000)⟩, ⟨areaIndex (0,3,8),true,(177151/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(29597/200000)⟩, ⟨areaIndex (3,5,9),true,(4077/31250)⟩, ⟨areaIndex (2,5,8),true,(60759/500000)⟩,
   ⟨areaIndex (4,5,9),true,(23379/200000)⟩, ⟨areaIndex (1,5,8),true,(102843/1000000)⟩, ⟨areaIndex (1,5,9),true,(514149/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(33833/200000)⟩, ⟨areaIndex (4,7,8),true,(47009/500000)⟩, ⟨areaIndex (2,4,8),true,(72767/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[46, 17, 62, 61, 13, 15, 24],⟨areaIndex (1,3,7),true,(14439/125000)⟩⟩, .regular ⟨.polynomial 24,[69, 50, 54, 67, 63, 24, 33],⟨areaIndex (3,4,7),true,(76683/500000)⟩⟩,
   .regular ⟨.polynomial 25,[83, 46, 67, 73, 81, 52, 39],⟨areaIndex (1,4,8),true,(102703/1000000)⟩⟩, .regular ⟨.polynomial 26,[85, 49, 79, 65, 84, 56, 37],⟨areaIndex (0,7,9),true,(97403/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 0, 57],⟨areaIndex (0,2,9),true,(319653/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 74, 52],⟨areaIndex (0,3,5),true,(363151/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[75, 6, 46],⟨areaIndex (0,5,9),true,(356867/1000000)⟩⟩, .regular ⟨.polynomial 30,[75, 6, 67],⟨areaIndex (1,2,3),true,(37689/125000)⟩⟩,
   .regular ⟨.polynomial 31,[68, 65, 6],⟨areaIndex (2,3,4),true,(169683/500000)⟩⟩, .regular ⟨.polynomial 32,[24, 33, 62],⟨areaIndex (5,7,9),false,(145841/250000)⟩⟩,
   .regular ⟨.polynomial 33,[54, 20, 52],⟨areaIndex (4,5,7),true,(140009/500000)⟩⟩, .regular ⟨.polynomial 34,[53, 51, 14],⟨areaIndex (5,7,9),true,(66797/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(66797/200000)⟩, ⟨areaIndex (4,5,7),true,(140009/500000)⟩, ⟨areaIndex (5,7,9),false,(145841/250000)⟩,
   ⟨areaIndex (2,3,4),true,(169683/500000)⟩, ⟨areaIndex (1,2,3),true,(37689/125000)⟩, ⟨areaIndex (0,5,9),true,(356867/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(363151/1000000)⟩, ⟨areaIndex (0,2,9),true,(319653/1000000)⟩, ⟨areaIndex (0,7,9),true,(97403/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(102703/1000000)⟩, ⟨areaIndex (3,4,7),true,(76683/500000)⟩, ⟨areaIndex (1,3,7),true,(14439/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 35 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [1, 2] ⟨areaIndex (4,5,9),true,(60169/500000)⟩, .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(37689/125000)⟩⟩,
   .regular ⟨.polynomial 37,[87],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 38,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 39,[7],⟨areaIndex (2,4,5),false,(330317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[53, 61, 86, 88, 98, 83, 82],⟨areaIndex (1,3,8),true,(30951/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[54, 62, 87, 89, 95, 19, 26],⟨areaIndex (1,8,9),true,(15383/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[55, 63, 88, 90, 95, 10, 80],⟨areaIndex (2,3,8),true,(81841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[56, 64, 89, 91, 36, 77, 35],⟨areaIndex (2,7,8),true,(113333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[57, 65, 90, 92, 35, 70, 25],⟨areaIndex (3,8,9),true,(50367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[57, 62, 22, 91, 96, 74, 71],⟨areaIndex (3,4,8),true,(27779/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[57, 83, 22, 91, 20, 34, 0],⟨areaIndex (4,7,8),true,(111719/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(111719/1000000)⟩, ⟨areaIndex (3,4,8),true,(27779/250000)⟩, ⟨areaIndex (3,8,9),true,(50367/500000)⟩,
   ⟨areaIndex (2,7,8),true,(113333/1000000)⟩, ⟨areaIndex (2,3,8),true,(81841/200000)⟩, ⟨areaIndex (1,8,9),true,(15383/62500)⟩,
   ⟨areaIndex (1,3,8),true,(30951/100000)⟩, ⟨areaIndex (2,4,5),false,(330317/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(37689/125000)⟩, ⟨areaIndex (4,5,9),true,(60169/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[56, 77, 86, 92, 105, 100, 38],⟨areaIndex (0,3,7),true,(10633/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[57, 78, 87, 93, 91, 16, 74],⟨areaIndex (3,4,7),true,(197727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[58, 79, 88, 94, 8, 6, 4],⟨areaIndex (3,7,8),true,(198067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[58, 74, 34, 9, 89, 73, 15],⟨areaIndex (7,8,9),true,(84169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[57, 68, 9, 35, 94, 80, 77],⟨areaIndex (3,4,8),true,(122787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[57, 3, 86, 89, 14, 23, 102],⟨areaIndex (0,5,7),true,(291981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[58, 4, 87, 90, 16, 95, 93],⟨areaIndex (1,5,7),true,(180119/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[59, 5, 88, 91, 15, 83],⟨areaIndex (3,5,7),false,(76603/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[60, 6, 89, 92, 56, 36, 19],⟨areaIndex (5,7,9),false,(137279/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[0, 5, 73, 75, 3, 26],⟨areaIndex (0,5,8),true,(10989/100000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 76],⟨areaIndex (2,3,5),true,(713183/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 77],⟨areaIndex (2,5,9),true,(713183/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(713183/1000000)⟩, ⟨areaIndex (2,3,5),true,(713183/1000000)⟩, ⟨areaIndex (0,5,8),true,(10989/100000)⟩,
   ⟨areaIndex (5,7,9),false,(137279/250000)⟩, ⟨areaIndex (3,5,7),false,(76603/125000)⟩, ⟨areaIndex (1,5,7),true,(180119/500000)⟩,
   ⟨areaIndex (0,5,7),true,(291981/1000000)⟩, ⟨areaIndex (3,4,8),true,(122787/1000000)⟩, ⟨areaIndex (7,8,9),true,(84169/500000)⟩,
   ⟨areaIndex (3,7,8),true,(198067/1000000)⟩, ⟨areaIndex (3,4,7),true,(197727/1000000)⟩, ⟨areaIndex (0,3,7),true,(10633/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[52, 11, 96],⟨areaIndex (0,2,3),true,(196189/500000)⟩⟩, .regular ⟨.polynomial 43,[3, 37, 77],⟨areaIndex (0,5,9),true,(373757/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[98, 95, 12],⟨areaIndex (2,3,4),true,(383727/1000000)⟩⟩, .regular ⟨.polynomial 44,[83, 15, 81],⟨areaIndex (4,5,7),true,(297719/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[82, 80, 12],⟨areaIndex (5,7,9),true,(177169/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 98, 116, 101, 69],⟨areaIndex (0,2,7),true,(65083/500000)⟩⟩,
   .regular ⟨.polynomial 7,[100, 95, 99, 6, 67],⟨areaIndex (2,5,7),true,(88397/500000)⟩⟩, .regular ⟨.polynomial 46,[108, 89, 42, 47, 11],⟨areaIndex (1,3,9),true,(63791/500000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 84, 6, 86, 11],⟨areaIndex (0,5,8),true,(112751/1000000)⟩⟩, .regular ⟨.polynomial 14,[31, 49, 110, 9, 29],⟨areaIndex (1,5,9),true,(288503/500000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 86, 0, 88, 13],⟨areaIndex (1,5,8),true,(79367/500000)⟩⟩, .regular ⟨.polynomial 16,[105, 51, 11, 99, 31],⟨areaIndex (4,5,9),true,(64301/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(64301/500000)⟩, ⟨areaIndex (1,5,8),true,(79367/500000)⟩, ⟨areaIndex (1,5,9),true,(288503/500000)⟩,
   ⟨areaIndex (0,5,8),true,(112751/1000000)⟩, ⟨areaIndex (1,3,9),true,(63791/500000)⟩, ⟨areaIndex (2,5,7),true,(88397/500000)⟩,
   ⟨areaIndex (0,2,7),true,(65083/500000)⟩, ⟨areaIndex (5,7,9),true,(177169/500000)⟩, ⟨areaIndex (4,5,7),true,(297719/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(383727/1000000)⟩, ⟨areaIndex (0,5,9),true,(373757/1000000)⟩, ⟨areaIndex (0,2,3),true,(196189/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[5, 88, 12, 90, 15],⟨areaIndex (2,5,8),true,(150729/1000000)⟩⟩, .regular ⟨.polynomial 49,[44, 98, 119, 108, 74],⟨areaIndex (0,3,9),true,(10137/100000)⟩⟩,
   .regular ⟨.polynomial 18,[109, 2, 14, 99, 75],⟨areaIndex (3,5,9),true,(67717/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 110, 10, 12, 3, 111, 35],⟨areaIndex (4,7,9),true,(193623/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[96, 111, 92, 13, 4, 32, 36],⟨areaIndex (4,8,9),true,(53451/500000)⟩⟩, .regular ⟨.polynomial 52,[127, 4, 24, 38, 124, 18, 36],⟨areaIndex (0,3,8),true,(10601/50000)⟩⟩,
   .regular ⟨.polynomial 22,[125, 18, 1, 39, 124, 5, 37],⟨areaIndex (0,8,9),true,(216367/1000000)⟩⟩, .regular ⟨.polynomial 23,[101, 41, 117, 20, 11, 12, 79],⟨areaIndex (1,3,7),true,(17193/125000)⟩⟩,
   .regular ⟨.polynomial 25,[137, 100, 121, 127, 135, 27, 93],⟨areaIndex (1,4,8),true,(105897/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 101, 22, 128, 42, 28, 94],⟨areaIndex (2,4,8),true,(39511/250000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 0, 22, 29, 117, 102, 42],⟨areaIndex (4,8,9),true,(129683/1000000)⟩⟩, .regular ⟨.polynomial 55,[20, 99, 108, 10, 118, 103, 84],⟨areaIndex (3,5,8),true,(100951/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(100951/1000000)⟩, ⟨areaIndex (4,8,9),true,(129683/1000000)⟩, ⟨areaIndex (2,4,8),true,(39511/250000)⟩,
   ⟨areaIndex (1,4,8),true,(105897/1000000)⟩, ⟨areaIndex (1,3,7),true,(17193/125000)⟩, ⟨areaIndex (0,8,9),true,(216367/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(10601/50000)⟩, ⟨areaIndex (4,8,9),true,(53451/500000)⟩, ⟨areaIndex (4,7,9),true,(193623/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(67717/500000)⟩, ⟨areaIndex (0,3,9),true,(10137/100000)⟩, ⟨areaIndex (2,5,8),true,(150729/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[142, 8, 135, 122, 140, 113, 93],⟨areaIndex (0,7,9),true,(6547/62500)⟩⟩, .regular ⟨.polynomial 57,[22, 20, 113, 114, 119, 107, 45],⟨areaIndex (4,7,9),true,(198991/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 37, 122],⟨areaIndex (0,2,3),true,(196647/500000)⟩⟩, .regular ⟨.polynomial 27,[21, 2, 116],⟨areaIndex (0,2,9),true,(163959/500000)⟩⟩,
   .regular ⟨.polynomial 59,[135, 19, 108],⟨areaIndex (0,4,5),true,(298751/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 10, 105],⟨areaIndex (0,5,9),true,(211059/500000)⟩⟩,
   .regular ⟨.polynomial 30,[134, 10, 126],⟨areaIndex (1,2,3),true,(40443/125000)⟩⟩, .regular ⟨.polynomial 60,[10, 20, 111],⟨areaIndex (1,4,5),true,(357631/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 19, 112],⟨areaIndex (2,4,5),true,(401773/1000000)⟩⟩, .regular ⟨.polynomial 62,[126, 122, 7],⟨areaIndex (2,4,9),true,(384991/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[10, 43, 112],⟨areaIndex (3,5,7),true,(196009/500000)⟩⟩, .regular ⟨.polynomial 64,[1],⟨areaIndex (2,4,5),false,(615009/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(615009/1000000)⟩, ⟨areaIndex (3,5,7),true,(196009/500000)⟩, ⟨areaIndex (2,4,9),true,(384991/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(401773/1000000)⟩, ⟨areaIndex (1,4,5),true,(357631/1000000)⟩, ⟨areaIndex (1,2,3),true,(40443/125000)⟩,
   ⟨areaIndex (0,5,9),true,(211059/500000)⟩, ⟨areaIndex (0,4,5),true,(298751/1000000)⟩, ⟨areaIndex (0,2,9),true,(163959/500000)⟩,
   ⟨areaIndex (0,2,3),true,(196647/500000)⟩, ⟨areaIndex (4,7,9),true,(198991/1000000)⟩, ⟨areaIndex (0,7,9),true,(6547/62500)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 65,[36],⟨areaIndex (4,5,9),false,(286817/1000000)⟩⟩, .support 35 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [33, 40] ⟨areaIndex (4,5,9),true,(17239/125000)⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (1,2,5),true,(40443/125000)⟩⟩, .regular ⟨.polynomial 37,[10],⟨areaIndex (0,2,5),true,(298751/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7],⟨areaIndex (2,3,4),false,(598227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[113, 121, 32, 148, 158, 143, 142],⟨areaIndex (1,3,8),true,(79381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[114, 122, 33, 149, 36, 135, 35],⟨areaIndex (2,7,8),true,(114029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[115, 123, 34, 150, 15, 9, 43],⟨areaIndex (2,8,9),true,(25433/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[116, 124, 35, 151, 55, 54, 9],⟨areaIndex (3,7,8),true,(107261/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[113, 134, 143, 149, 162, 18, 31],⟨areaIndex (0,3,7),true,(172257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[114, 135, 144, 150, 148, 43, 131],⟨areaIndex (3,4,7),true,(8243/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[115, 136, 145, 151, 26, 25, 24],⟨areaIndex (4,7,8),true,(24037/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24037/200000)⟩, ⟨areaIndex (3,4,7),true,(8243/40000)⟩, ⟨areaIndex (0,3,7),true,(172257/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(107261/500000)⟩, ⟨areaIndex (2,8,9),true,(25433/62500)⟩, ⟨areaIndex (2,7,8),true,(114029/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(79381/250000)⟩, ⟨areaIndex (2,3,4),false,(598227/1000000)⟩, ⟨areaIndex (0,2,5),true,(298751/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(40443/125000)⟩, ⟨areaIndex (4,5,9),true,(17239/125000)⟩, ⟨areaIndex (4,5,9),false,(286817/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[115, 24, 37, 6, 146, 130, 43],⟨areaIndex (7,8,9),true,(11051/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 2, 142, 145, 22, 160],⟨areaIndex (0,2,7),true,(131319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 3, 143, 146, 11, 151, 18],⟨areaIndex (1,5,7),true,(384049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 4, 144, 147, 71, 139],⟨areaIndex (3,5,7),false,(610539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 5, 145, 148, 112, 37, 14],⟨areaIndex (5,7,9),false,(271637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[114, 27, 142, 146, 13, 24, 23],⟨areaIndex (0,5,7),true,(318599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[115, 28, 143, 147, 21, 54],⟨areaIndex (2,5,7),true,(22423/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[116, 29, 144, 148, 19, 18],⟨areaIndex (4,5,7),false,(231629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[116, 51, 145, 1, 53, 144, 141],⟨areaIndex (3,4,7),true,(26773/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[117, 133, 13, 44, 54, 145, 142],⟨areaIndex (3,4,8),true,(62403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[118, 134, 14, 45, 59, 43],⟨areaIndex (3,5,8),true,(51019/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 137, 14, 0, 160, 8],⟨areaIndex (1,5,8),true,(167561/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(167561/1000000)⟩, ⟨areaIndex (3,5,8),true,(51019/500000)⟩, ⟨areaIndex (3,4,8),true,(62403/500000)⟩,
   ⟨areaIndex (3,4,7),true,(26773/125000)⟩, ⟨areaIndex (4,5,7),false,(231629/500000)⟩, ⟨areaIndex (2,5,7),true,(22423/125000)⟩,
   ⟨areaIndex (0,5,7),true,(318599/1000000)⟩, ⟨areaIndex (5,7,9),false,(271637/500000)⟩, ⟨areaIndex (3,5,7),false,(610539/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(384049/1000000)⟩, ⟨areaIndex (0,2,7),true,(131319/1000000)⟩, ⟨areaIndex (7,8,9),true,(11051/62500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 138, 12, 140, 171, 20, 10],⟨areaIndex (0,2,8),true,(119509/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[8, 12, 137, 139, 7, 31],⟨areaIndex (0,5,8),true,(126799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[9, 13, 138, 140, 26, 155, 28],⟨areaIndex (2,4,8),false,(2581/8000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[10, 14, 139, 141, 8, 63],⟨areaIndex (2,5,8),true,(152793/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 142],⟨areaIndex (2,3,5),true,(713879/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 143],⟨areaIndex (2,5,9),true,(713879/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 20, 162],⟨areaIndex (0,2,3),true,(12393/31250)⟩⟩, .regular ⟨.polynomial 66,[49, 5, 8],⟨areaIndex (0,3,5),true,(440857/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[175, 6, 148],⟨areaIndex (0,4,5),true,(312799/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 50, 145],⟨areaIndex (0,5,9),true,(218083/500000)⟩⟩,
   .regular ⟨.polynomial 0,[166, 163, 13],⟨areaIndex (2,3,4),true,(50023/125000)⟩⟩, .regular ⟨.polynomial 68,[49, 7, 151],⟨areaIndex (2,4,5),true,(403837/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(403837/1000000)⟩, ⟨areaIndex (2,3,4),true,(50023/125000)⟩, ⟨areaIndex (0,5,9),true,(218083/500000)⟩,
   ⟨areaIndex (0,4,5),true,(312799/1000000)⟩, ⟨areaIndex (0,3,5),true,(440857/1000000)⟩, ⟨areaIndex (0,2,3),true,(12393/31250)⟩,
   ⟨areaIndex (2,5,9),true,(713879/1000000)⟩, ⟨areaIndex (2,3,5),true,(713879/1000000)⟩, ⟨areaIndex (2,5,8),true,(152793/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(2581/8000)⟩, ⟨areaIndex (0,5,8),true,(126799/1000000)⟩, ⟨areaIndex (0,2,8),true,(119509/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 44,[152, 24, 150],⟨areaIndex (4,5,7),true,(61237/200000)⟩⟩, .regular ⟨.polynomial 45,[151, 149, 24],⟨areaIndex (5,7,9),true,(5669/15625)⟩⟩,
   .regular ⟨.polynomial 6,[7, 167, 185, 170, 33],⟨areaIndex (0,2,7),true,(131829/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 164, 168, 9, 136],⟨areaIndex (2,5,7),true,(44957/250000)⟩⟩,
   .regular ⟨.polynomial 69,[8, 158, 30, 61, 24],⟨areaIndex (0,3,9),true,(26341/250000)⟩⟩, .regular ⟨.polynomial 46,[178, 159, 57, 62, 25],⟨areaIndex (1,3,9),true,(133887/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[189, 20, 185, 7, 15],⟨areaIndex (0,3,4),true,(72497/250000)⟩⟩, .regular ⟨.polynomial 47,[25, 155, 9, 157, 26],⟨areaIndex (0,5,8),true,(129203/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 156, 14, 158, 27],⟨areaIndex (2,5,8),true,(38247/250000)⟩⟩, .regular ⟨.polynomial 71,[61, 5, 30, 177, 29],⟨areaIndex (1,2,7),true,(24753/250000)⟩⟩,
   .regular ⟨.polynomial 18,[177, 44, 16, 167, 143],⟨areaIndex (3,5,9),true,(34261/250000)⟩⟩, .regular ⟨.polynomial 72,[0, 194, 17, 4, 178, 14, 103],⟨areaIndex (0,4,9),true,(82131/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(82131/250000)⟩, ⟨areaIndex (3,5,9),true,(34261/250000)⟩, ⟨areaIndex (1,2,7),true,(24753/250000)⟩,
   ⟨areaIndex (2,5,8),true,(38247/250000)⟩, ⟨areaIndex (0,5,8),true,(129203/1000000)⟩, ⟨areaIndex (0,3,4),true,(72497/250000)⟩,
   ⟨areaIndex (1,3,9),true,(133887/1000000)⟩, ⟨areaIndex (0,3,9),true,(26341/250000)⟩, ⟨areaIndex (2,5,7),true,(44957/250000)⟩,
   ⟨areaIndex (0,2,7),true,(131829/1000000)⟩, ⟨areaIndex (5,7,9),true,(5669/15625)⟩, ⟨areaIndex (4,5,7),true,(61237/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[11, 179, 10, 13, 46, 180, 104],⟨areaIndex (4,7,9),true,(12851/62500)⟩⟩, .regular ⟨.polynomial 52,[6, 4, 27, 45, 192, 20, 49],⟨areaIndex (0,3,8),true,(120357/500000)⟩⟩,
   .regular ⟨.polynomial 22,[193, 20, 63, 46, 2, 5, 50],⟨areaIndex (0,8,9),true,(252669/1000000)⟩⟩, .regular ⟨.polynomial 23,[169, 48, 185, 22, 9, 11, 147],⟨areaIndex (1,3,7),true,(141819/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[205, 168, 189, 195, 203, 30, 161],⟨areaIndex (1,4,8),true,(53057/500000)⟩⟩, .regular ⟨.polynomial 53,[22, 169, 24, 196, 49, 31, 162],⟨areaIndex (2,4,8),true,(8103/50000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 0, 24, 32, 185, 170, 110],⟨areaIndex (4,8,9),true,(66127/500000)⟩⟩, .regular ⟨.polynomial 55,[20, 167, 176, 10, 186, 171, 152],⟨areaIndex (3,5,8),true,(51981/500000)⟩⟩,
   .regular ⟨.polynomial 73,[203, 168, 199, 26, 31, 54, 163],⟨areaIndex (2,4,8),true,(81479/500000)⟩⟩, .regular ⟨.polynomial 56,[211, 8, 204, 191, 209, 182, 162],⟨areaIndex (0,7,9),true,(13293/125000)⟩⟩,
   .regular ⟨.polynomial 57,[23, 20, 182, 183, 22, 176, 114],⟨areaIndex (4,7,9),true,(13189/62500)⟩⟩, .regular ⟨.polynomial 58,[20, 49, 191],⟨areaIndex (0,2,3),true,(198543/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(198543/500000)⟩, ⟨areaIndex (4,7,9),true,(13189/62500)⟩, ⟨areaIndex (0,7,9),true,(13293/125000)⟩,
   ⟨areaIndex (2,4,8),true,(81479/500000)⟩, ⟨areaIndex (3,5,8),true,(51981/500000)⟩, ⟨areaIndex (4,8,9),true,(66127/500000)⟩,
   ⟨areaIndex (2,4,8),true,(8103/50000)⟩, ⟨areaIndex (1,4,8),true,(53057/500000)⟩, ⟨areaIndex (1,3,7),true,(141819/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(252669/1000000)⟩, ⟨areaIndex (0,3,8),true,(120357/500000)⟩, ⟨areaIndex (4,7,9),true,(12851/62500)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[21, 2, 185],⟨areaIndex (0,2,9),true,(331173/1000000)⟩⟩, .regular ⟨.polynomial 59,[204, 17, 177],⟨areaIndex (0,4,5),true,(315203/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 11, 174],⟨areaIndex (0,5,9),true,(59359/125000)⟩⟩, .regular ⟨.polynomial 30,[17, 11, 195],⟨areaIndex (1,2,3),true,(333831/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 40, 180],⟨areaIndex (1,4,5),true,(14667/40000)⟩⟩, .regular ⟨.polynomial 61,[8, 20, 181],⟨areaIndex (2,4,5),true,(204473/500000)⟩⟩,
   .regular ⟨.polynomial 62,[195, 191, 7],⟨areaIndex (2,4,9),true,(12407/31250)⟩⟩, .regular ⟨.polynomial 63,[11, 58, 181],⟨areaIndex (3,5,7),true,(102871/250000)⟩⟩,
   .regular ⟨.polynomial 65,[38],⟨areaIndex (4,5,9),false,(286121/1000000)⟩⟩, .support 35 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [32, 52] ⟨areaIndex (4,5,9),true,(71791/500000)⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (1,2,5),true,(333831/1000000)⟩⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (0,2,5),true,(315203/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(315203/1000000)⟩, ⟨areaIndex (1,2,5),true,(333831/1000000)⟩, ⟨areaIndex (4,5,9),true,(71791/500000)⟩,
   ⟨areaIndex (4,5,9),false,(286121/1000000)⟩, ⟨areaIndex (3,5,7),true,(102871/250000)⟩, ⟨areaIndex (2,4,9),true,(12407/31250)⟩,
   ⟨areaIndex (2,4,5),true,(204473/500000)⟩, ⟨areaIndex (1,4,5),true,(14667/40000)⟩, ⟨areaIndex (1,2,3),true,(333831/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(59359/125000)⟩, ⟨areaIndex (0,4,5),true,(315203/1000000)⟩, ⟨areaIndex (0,2,9),true,(331173/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[37],⟨areaIndex (2,4,5),false,(74977/125000)⟩⟩, .regular ⟨.polynomial 39,[7],⟨areaIndex (2,3,4),false,(295527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[182, 190, 30, 217, 227, 212, 211],⟨areaIndex (1,3,8),true,(162099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[183, 191, 31, 218, 36, 204, 35],⟨areaIndex (2,7,8),true,(57423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[184, 192, 32, 219, 15, 9, 46],⟨areaIndex (2,8,9),true,(206807/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[185, 193, 33, 220, 67, 56, 9],⟨areaIndex (3,7,8),true,(111987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[182, 203, 212, 32, 231, 18, 37],⟨areaIndex (0,3,7),true,(87731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[183, 204, 213, 33, 26, 22, 24],⟨areaIndex (4,7,8),true,(122047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[183, 24, 56, 5, 214, 198, 42],⟨areaIndex (7,8,9),true,(90677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 60, 210, 213, 21, 228],⟨areaIndex (0,2,7),true,(133509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 61, 211, 214, 11, 219, 17],⟨areaIndex (1,5,7),true,(49157/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 62, 212, 215, 139, 207],⟨areaIndex (3,5,7),false,(303471/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(303471/500000)⟩, ⟨areaIndex (1,5,7),true,(49157/125000)⟩, ⟨areaIndex (0,2,7),true,(133509/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(90677/500000)⟩, ⟨areaIndex (4,7,8),true,(122047/1000000)⟩, ⟨areaIndex (0,3,7),true,(87731/500000)⟩,
   ⟨areaIndex (3,7,8),true,(111987/500000)⟩, ⟨areaIndex (2,8,9),true,(206807/500000)⟩, ⟨areaIndex (2,7,8),true,(57423/500000)⟩,
   ⟨areaIndex (1,3,8),true,(162099/500000)⟩, ⟨areaIndex (2,3,4),false,(295527/500000)⟩, ⟨areaIndex (2,4,5),false,(74977/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 63, 213, 216, 180, 37, 14],⟨areaIndex (5,7,9),false,(269203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[182, 26, 210, 214, 13, 23, 22],⟨areaIndex (0,5,7),true,(85223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[183, 27, 211, 215, 20, 56],⟨areaIndex (2,5,7),true,(3613/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[184, 28, 212, 216, 14, 18],⟨areaIndex (4,5,7),false,(226421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[184, 50, 213, 1, 53, 212, 209],⟨areaIndex (3,4,7),true,(56027/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[185, 201, 12, 44, 54, 213, 210],⟨areaIndex (3,4,8),true,(63303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 204, 12, 34, 227, 7],⟨areaIndex (1,5,8),true,(171349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 205, 11, 207, 238, 19, 9],⟨areaIndex (0,2,8),true,(30971/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[7, 11, 204, 206, 6, 29],⟨areaIndex (0,5,8),true,(35227/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 12, 205, 207, 20, 222, 26],⟨areaIndex (2,4,8),false,(307959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 13, 206, 208, 7, 64],⟨areaIndex (2,5,8),true,(154513/1000000)⟩⟩, .regular ⟨.polynomial 40,[19, 209],⟨areaIndex (2,3,5),true,(89337/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(89337/125000)⟩, ⟨areaIndex (2,5,8),true,(154513/1000000)⟩, ⟨areaIndex (2,4,8),false,(307959/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(35227/250000)⟩, ⟨areaIndex (0,2,8),true,(30971/125000)⟩, ⟨areaIndex (1,5,8),true,(171349/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(63303/500000)⟩, ⟨areaIndex (3,4,7),true,(56027/250000)⟩, ⟨areaIndex (4,5,7),false,(226421/500000)⟩,
   ⟨areaIndex (2,5,7),true,(3613/20000)⟩, ⟨areaIndex (0,5,7),true,(85223/250000)⟩, ⟨areaIndex (5,7,9),false,(269203/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[20, 210],⟨areaIndex (2,5,9),true,(89337/125000)⟩⟩, .regular ⟨.polynomial 42,[15, 18, 229],⟨areaIndex (0,2,3),true,(401971/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[48, 5, 42],⟨areaIndex (0,3,5),true,(30349/62500)⟩⟩, .regular ⟨.polynomial 67,[242, 6, 215],⟨areaIndex (0,4,5),true,(81727/250000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 49, 212],⟨areaIndex (0,5,9),true,(486577/1000000)⟩⟩, .regular ⟨.polynomial 0,[233, 230, 12],⟨areaIndex (2,3,4),true,(102527/250000)⟩⟩,
   .regular ⟨.polynomial 68,[45, 7, 218],⟨areaIndex (2,4,5),true,(410471/1000000)⟩⟩, .regular ⟨.polynomial 44,[219, 23, 217],⟨areaIndex (4,5,7),true,(308047/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[218, 216, 23],⟨areaIndex (5,7,9),true,(183677/500000)⟩⟩, .regular ⟨.polynomial 6,[7, 234, 252, 237, 31],⟨areaIndex (0,2,7),true,(67139/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 231, 235, 9, 203],⟨areaIndex (2,5,7),true,(181027/1000000)⟩⟩, .regular ⟨.polynomial 69,[8, 225, 28, 60, 23],⟨areaIndex (0,3,9),true,(57011/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(57011/500000)⟩, ⟨areaIndex (2,5,7),true,(181027/1000000)⟩, ⟨areaIndex (0,2,7),true,(67139/500000)⟩,
   ⟨areaIndex (5,7,9),true,(183677/500000)⟩, ⟨areaIndex (4,5,7),true,(308047/1000000)⟩, ⟨areaIndex (2,4,5),true,(410471/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(102527/250000)⟩, ⟨areaIndex (0,5,9),true,(486577/1000000)⟩, ⟨areaIndex (0,4,5),true,(81727/250000)⟩,
   ⟨areaIndex (0,3,5),true,(30349/62500)⟩, ⟨areaIndex (0,2,3),true,(401971/1000000)⟩, ⟨areaIndex (2,5,9),true,(89337/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[245, 226, 56, 61, 24],⟨areaIndex (1,3,9),true,(13601/100000)⟩⟩, .regular ⟨.polynomial 70,[256, 19, 252, 7, 15],⟨areaIndex (0,3,4),true,(154717/500000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 222, 9, 224, 25],⟨areaIndex (0,5,8),true,(14293/100000)⟩⟩, .regular ⟨.polynomial 17,[4, 223, 14, 225, 26],⟨areaIndex (2,5,8),true,(967/6250)⟩⟩,
   .regular ⟨.polynomial 71,[60, 5, 29, 244, 28],⟨areaIndex (1,2,7),true,(25639/250000)⟩⟩, .regular ⟨.polynomial 18,[244, 43, 16, 234, 210],⟨areaIndex (3,5,9),true,(138087/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 261, 17, 4, 245, 14, 170],⟨areaIndex (0,4,9),true,(173037/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 246, 10, 13, 45, 247, 171],⟨areaIndex (4,7,9),true,(21241/100000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 4, 26, 44, 259, 20, 43],⟨areaIndex (0,3,8),true,(6429/25000)⟩⟩, .regular ⟨.polynomial 22,[260, 20, 62, 45, 2, 5, 44],⟨areaIndex (0,8,9),true,(269579/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[236, 47, 252, 22, 9, 11, 214],⟨areaIndex (1,3,7),true,(5747/40000)⟩⟩, .regular ⟨.polynomial 25,[272, 235, 256, 262, 270, 29, 228],⟨areaIndex (1,4,8),true,(106307/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(106307/1000000)⟩, ⟨areaIndex (1,3,7),true,(5747/40000)⟩, ⟨areaIndex (0,8,9),true,(269579/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(6429/25000)⟩, ⟨areaIndex (4,7,9),true,(21241/100000)⟩, ⟨areaIndex (0,4,9),true,(173037/500000)⟩,
   ⟨areaIndex (3,5,9),true,(138087/1000000)⟩, ⟨areaIndex (1,2,7),true,(25639/250000)⟩, ⟨areaIndex (2,5,8),true,(967/6250)⟩,
   ⟨areaIndex (0,5,8),true,(14293/100000)⟩, ⟨areaIndex (0,3,4),true,(154717/500000)⟩, ⟨areaIndex (1,3,9),true,(13601/100000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[22, 236, 24, 263, 48, 30, 229],⟨areaIndex (2,4,8),true,(41437/250000)⟩⟩, .regular ⟨.polynomial 54,[7, 0, 24, 31, 252, 237, 177],⟨areaIndex (4,8,9),true,(134533/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 234, 243, 10, 253, 238, 219],⟨areaIndex (3,5,8),true,(105837/1000000)⟩⟩, .regular ⟨.polynomial 73,[270, 235, 266, 26, 31, 53, 230],⟨areaIndex (2,4,8),true,(20757/125000)⟩⟩,
   .regular ⟨.polynomial 56,[278, 8, 271, 258, 276, 249, 229],⟨areaIndex (0,7,9),true,(53623/500000)⟩⟩, .regular ⟨.polynomial 57,[23, 20, 249, 250, 22, 243, 181],⟨areaIndex (4,7,9),true,(108863/500000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 47, 258],⟨areaIndex (0,2,3),true,(20137/50000)⟩⟩, .regular ⟨.polynomial 27,[21, 2, 252],⟨areaIndex (0,2,9),true,(83631/250000)⟩⟩,
   .regular ⟨.polynomial 59,[271, 17, 244],⟨areaIndex (0,4,5),true,(32893/100000)⟩⟩, .regular ⟨.polynomial 29,[18, 11, 241],⟨areaIndex (0,5,9),true,(505509/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 11, 262],⟨areaIndex (1,2,3),true,(339231/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 40, 247],⟨areaIndex (1,4,5),true,(11583/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(11583/31250)⟩, ⟨areaIndex (1,2,3),true,(339231/1000000)⟩, ⟨areaIndex (0,5,9),true,(505509/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(32893/100000)⟩, ⟨areaIndex (0,2,9),true,(83631/250000)⟩, ⟨areaIndex (0,2,3),true,(20137/50000)⟩,
   ⟨areaIndex (4,7,9),true,(108863/500000)⟩, ⟨areaIndex (0,7,9),true,(53623/500000)⟩, ⟨areaIndex (2,4,8),true,(20757/125000)⟩,
   ⟨areaIndex (3,5,8),true,(105837/1000000)⟩, ⟨areaIndex (4,8,9),true,(134533/1000000)⟩, ⟨areaIndex (2,4,8),true,(41437/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 61,[8, 20, 248],⟨areaIndex (2,4,5),true,(25861/62500)⟩⟩, .regular ⟨.polynomial 62,[262, 258, 7],⟨areaIndex (2,4,9),true,(201863/500000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 56, 248],⟨areaIndex (3,5,7),true,(422811/1000000)⟩⟩, .support 35 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [31, 50] ⟨areaIndex (4,5,9),true,(145921/1000000)⟩,
   .regular ⟨.polynomial 36,[5],⟨areaIndex (1,2,5),true,(339231/1000000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (0,2,5),true,(32893/100000)⟩⟩,
   .regular ⟨.polynomial 39,[36],⟨areaIndex (2,4,5),false,(147473/250000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (2,3,4),false,(36639/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[248, 256, 29, 283, 293, 278, 277],⟨areaIndex (1,3,8),true,(329767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[249, 257, 30, 284, 14, 39, 45],⟨areaIndex (2,3,8),true,(7171/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[250, 258, 31, 285, 36, 271, 35],⟨areaIndex (2,7,8),true,(2887/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[251, 259, 32, 286, 15, 9, 46],⟨areaIndex (2,8,9),true,(419109/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(419109/1000000)⟩, ⟨areaIndex (2,7,8),true,(2887/25000)⟩, ⟨areaIndex (2,3,8),true,(7171/15625)⟩,
   ⟨areaIndex (1,3,8),true,(329767/1000000)⟩, ⟨areaIndex (2,3,4),false,(36639/62500)⟩, ⟨areaIndex (2,4,5),false,(147473/250000)⟩,
   ⟨areaIndex (0,2,5),true,(32893/100000)⟩, ⟨areaIndex (1,2,5),true,(339231/1000000)⟩, ⟨areaIndex (4,5,9),true,(145921/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(422811/1000000)⟩, ⟨areaIndex (2,4,9),true,(201863/500000)⟩, ⟨areaIndex (2,4,5),true,(25861/62500)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[252, 260, 33, 287, 65, 55, 9],⟨areaIndex (3,7,8),true,(231463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[249, 270, 279, 32, 298, 18, 37],⟨areaIndex (0,3,7),true,(7277/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[250, 271, 280, 33, 26, 22, 24],⟨areaIndex (4,7,8),true,(123407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[250, 24, 56, 6, 281, 265, 42],⟨areaIndex (7,8,9),true,(2881/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 59, 277, 280, 21, 295],⟨areaIndex (0,2,7),true,(67753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 60, 278, 281, 12, 286, 17],⟨areaIndex (1,5,7),true,(24879/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 61, 279, 282, 206, 274],⟨areaIndex (3,5,7),false,(604469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 62, 280, 283, 247, 37, 15],⟨areaIndex (5,7,9),false,(535301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[249, 26, 277, 281, 14, 23, 22],⟨areaIndex (0,5,7),true,(357339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[250, 27, 278, 282, 20, 56],⟨areaIndex (2,5,7),true,(181559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[250, 49, 279, 0, 52, 278, 275],⟨areaIndex (3,4,7),true,(57509/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[251, 267, 11, 43, 53, 279, 276],⟨areaIndex (3,4,8),true,(31923/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(31923/250000)⟩, ⟨areaIndex (3,4,7),true,(57509/250000)⟩, ⟨areaIndex (2,5,7),true,(181559/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(357339/1000000)⟩, ⟨areaIndex (5,7,9),false,(535301/1000000)⟩, ⟨areaIndex (3,5,7),false,(604469/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(24879/62500)⟩, ⟨areaIndex (0,2,7),true,(67753/500000)⟩, ⟨areaIndex (7,8,9),true,(2881/15625)⟩,
   ⟨areaIndex (4,7,8),true,(123407/1000000)⟩, ⟨areaIndex (0,3,7),true,(7277/40000)⟩, ⟨areaIndex (3,7,8),true,(231463/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 270, 11, 33, 293, 6],⟨areaIndex (1,5,8),true,(174111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[5, 9, 269, 271, 4, 27],⟨areaIndex (0,5,8),true,(74953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[6, 10, 270, 272, 19, 287, 24],⟨areaIndex (2,4,8),false,(149313/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 11, 271, 273, 5, 62],⟨areaIndex (2,5,8),true,(155709/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 274],⟨areaIndex (2,5,9),true,(71533/100000)⟩⟩, .regular ⟨.polynomial 42,[12, 15, 293],⟨areaIndex (0,2,3),true,(410431/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[45, 4, 39],⟨areaIndex (0,3,5),true,(512903/1000000)⟩⟩, .regular ⟨.polynomial 67,[306, 5, 279],⟨areaIndex (0,4,5),true,(167953/500000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 46, 276],⟨areaIndex (0,5,9),true,(102497/200000)⟩⟩, .regular ⟨.polynomial 0,[297, 294, 10],⟨areaIndex (2,3,4),true,(104009/250000)⟩⟩,
   .regular ⟨.polynomial 74,[24, 6, 43],⟨areaIndex (2,3,5),true,(72049/100000)⟩⟩, .regular ⟨.polynomial 68,[43, 7, 283],⟨areaIndex (2,4,5),true,(82953/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(82953/200000)⟩, ⟨areaIndex (2,3,5),true,(72049/100000)⟩, ⟨areaIndex (2,3,4),true,(104009/250000)⟩,
   ⟨areaIndex (0,5,9),true,(102497/200000)⟩, ⟨areaIndex (0,4,5),true,(167953/500000)⟩, ⟨areaIndex (0,3,5),true,(512903/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(410431/1000000)⟩, ⟨areaIndex (2,5,9),true,(71533/100000)⟩, ⟨areaIndex (2,5,8),true,(155709/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(149313/500000)⟩, ⟨areaIndex (0,5,8),true,(74953/500000)⟩, ⟨areaIndex (1,5,8),true,(174111/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[284, 21, 282],⟨areaIndex (4,5,7),true,(309407/1000000)⟩⟩, .regular ⟨.polynomial 45,[283, 281, 21],⟨areaIndex (5,7,9),true,(23149/62500)⟩⟩,
   .regular ⟨.polynomial 6,[8, 299, 317, 302, 30],⟨areaIndex (0,2,7),true,(68363/500000)⟩⟩, .regular ⟨.polynomial 75,[40, 3, 34, 5, 227],⟨areaIndex (1,2,4),true,(310731/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 297, 301, 11, 269],⟨areaIndex (2,5,7),true,(9091/50000)⟩⟩, .regular ⟨.polynomial 69,[10, 291, 27, 59, 22],⟨areaIndex (0,3,9),true,(120471/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[311, 292, 55, 60, 23],⟨areaIndex (1,3,9),true,(34309/250000)⟩⟩, .regular ⟨.polynomial 70,[322, 19, 318, 9, 16],⟨areaIndex (0,3,4),true,(10081/31250)⟩⟩,
   .regular ⟨.polynomial 47,[23, 288, 11, 290, 24],⟨areaIndex (0,5,8),true,(75559/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 289, 16, 291, 25],⟨areaIndex (2,5,8),true,(31173/200000)⟩⟩,
   .regular ⟨.polynomial 71,[59, 5, 28, 310, 27],⟨areaIndex (1,2,7),true,(5223/50000)⟩⟩, .regular ⟨.polynomial 18,[310, 43, 18, 300, 276],⟨areaIndex (3,5,9),true,(69283/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(69283/500000)⟩, ⟨areaIndex (1,2,7),true,(5223/50000)⟩, ⟨areaIndex (2,5,8),true,(31173/200000)⟩,
   ⟨areaIndex (0,5,8),true,(75559/500000)⟩, ⟨areaIndex (0,3,4),true,(10081/31250)⟩, ⟨areaIndex (1,3,9),true,(34309/250000)⟩,
   ⟨areaIndex (0,3,9),true,(120471/1000000)⟩, ⟨areaIndex (2,5,7),true,(9091/50000)⟩, ⟨areaIndex (1,2,4),true,(310731/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(68363/500000)⟩, ⟨areaIndex (5,7,9),true,(23149/62500)⟩, ⟨areaIndex (4,5,7),true,(309407/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 72,[0, 327, 19, 4, 311, 16, 236],⟨areaIndex (0,4,9),true,(357829/1000000)⟩⟩, .regular ⟨.polynomial 52,[5, 3, 25, 43, 324, 14, 42],⟨areaIndex (0,3,8),true,(270029/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[325, 21, 60, 44, 1, 4, 43],⟨areaIndex (0,8,9),true,(14117/50000)⟩⟩, .regular ⟨.polynomial 23,[301, 46, 317, 16, 8, 10, 279],⟨areaIndex (1,3,7),true,(145289/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[337, 300, 321, 327, 335, 28, 293],⟨areaIndex (1,4,8),true,(106423/1000000)⟩⟩, .regular ⟨.polynomial 53,[23, 301, 18, 328, 47, 29, 294],⟨areaIndex (2,4,8),true,(42423/250000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 0, 25, 30, 317, 302, 242],⟨areaIndex (4,8,9),true,(17021/125000)⟩⟩, .regular ⟨.polynomial 55,[21, 299, 308, 9, 318, 303, 284],⟨areaIndex (3,5,8),true,(4279/40000)⟩⟩,
   .regular ⟨.polynomial 56,[342, 62, 335, 322, 340, 313, 293],⟨areaIndex (0,7,9),true,(107951/1000000)⟩⟩, .regular ⟨.polynomial 57,[23, 19, 313, 314, 21, 307, 245],⟨areaIndex (4,7,9),true,(221957/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 44, 322],⟨areaIndex (0,2,3),true,(411651/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 2, 316],⟨areaIndex (0,2,9),true,(337677/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(337677/1000000)⟩, ⟨areaIndex (0,2,3),true,(411651/1000000)⟩, ⟨areaIndex (4,7,9),true,(221957/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(107951/1000000)⟩, ⟨areaIndex (3,5,8),true,(4279/40000)⟩, ⟨areaIndex (4,8,9),true,(17021/125000)⟩,
   ⟨areaIndex (2,4,8),true,(42423/250000)⟩, ⟨areaIndex (1,4,8),true,(106423/1000000)⟩, ⟨areaIndex (1,3,7),true,(145289/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(14117/50000)⟩, ⟨areaIndex (0,3,8),true,(270029/1000000)⟩, ⟨areaIndex (0,4,9),true,(357829/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[10, 15, 4],⟨areaIndex (0,3,5),true,(264061/500000)⟩⟩, .regular ⟨.polynomial 59,[336, 16, 309],⟨areaIndex (0,4,5),true,(168559/500000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 11, 306],⟨areaIndex (0,5,9),true,(263229/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 11, 327],⟨areaIndex (1,2,3),true,(342749/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 39, 312],⟨areaIndex (1,4,5),true,(186767/500000)⟩⟩, .regular ⟨.polynomial 76,[55, 19, 9],⟨areaIndex (2,3,5),true,(90223/125000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 20, 314],⟨areaIndex (2,4,5),true,(418557/1000000)⟩⟩, .regular ⟨.polynomial 62,[328, 324, 9],⟨areaIndex (2,4,9),true,(407957/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 55, 314],⟨areaIndex (3,5,7),true,(215719/500000)⟩⟩, .support 35 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [32, 49] ⟨areaIndex (4,5,9),true,(9219/62500)⟩,
   .regular ⟨.polynomial 36,[6],⟨areaIndex (1,2,5),true,(342749/1000000)⟩⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (0,2,5),true,(168559/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(168559/500000)⟩, ⟨areaIndex (1,2,5),true,(342749/1000000)⟩, ⟨areaIndex (4,5,9),true,(9219/62500)⟩,
   ⟨areaIndex (3,5,7),true,(215719/500000)⟩, ⟨areaIndex (2,4,9),true,(407957/1000000)⟩, ⟨areaIndex (2,4,5),true,(418557/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(90223/125000)⟩, ⟨areaIndex (1,4,5),true,(186767/500000)⟩, ⟨areaIndex (1,2,3),true,(342749/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(263229/500000)⟩, ⟨areaIndex (0,4,5),true,(168559/500000)⟩, ⟨areaIndex (0,3,5),true,(264061/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 39,[38],⟨areaIndex (2,4,5),false,(145991/250000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (2,3,4),false,(581443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[314, 322, 29, 349, 359, 344, 343],⟨areaIndex (1,3,8),true,(333089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[315, 323, 30, 350, 16, 41, 9],⟨areaIndex (2,3,8),true,(58351/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[316, 324, 31, 351, 37, 337, 35],⟨areaIndex (2,7,8),true,(116043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[317, 325, 32, 352, 17, 9, 48],⟨areaIndex (2,8,9),true,(105797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[318, 326, 33, 353, 64, 55, 9],⟨areaIndex (3,7,8),true,(47779/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[315, 336, 345, 32, 364, 20, 37],⟨areaIndex (0,3,7),true,(23453/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[316, 337, 346, 33, 27, 26, 25],⟨areaIndex (4,7,8),true,(24923/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[316, 25, 56, 6, 347, 331, 43],⟨areaIndex (7,8,9),true,(46581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 59, 343, 346, 23, 361],⟨areaIndex (0,2,7),true,(69023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 60, 344, 347, 11, 22, 21],⟨areaIndex (0,5,7),true,(91917/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(91917/250000)⟩, ⟨areaIndex (0,2,7),true,(69023/500000)⟩, ⟨areaIndex (7,8,9),true,(46581/250000)⟩,
   ⟨areaIndex (4,7,8),true,(24923/200000)⟩, ⟨areaIndex (0,3,7),true,(23453/125000)⟩, ⟨areaIndex (3,7,8),true,(47779/200000)⟩,
   ⟨areaIndex (2,8,9),true,(105797/250000)⟩, ⟨areaIndex (2,7,8),true,(116043/1000000)⟩, ⟨areaIndex (2,3,8),true,(58351/125000)⟩,
   ⟨areaIndex (1,3,8),true,(333089/1000000)⟩, ⟨areaIndex (2,3,4),false,(581443/1000000)⟩, ⟨areaIndex (2,4,5),false,(145991/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[10, 61, 345, 348, 20, 44],⟨areaIndex (1,2,7),true,(52261/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 62, 346, 349, 14, 354, 20],⟨areaIndex (1,5,7),true,(2007/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 63, 347, 350, 274, 342],⟨areaIndex (3,5,7),false,(300991/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 64, 348, 351, 315, 39, 17],⟨areaIndex (5,7,9),false,(532383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[317, 30, 345, 349, 21, 59],⟨areaIndex (2,5,7),true,(18243/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[317, 51, 346, 0, 55, 345, 342],⟨areaIndex (3,4,7),true,(233749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[318, 334, 12, 44, 56, 346, 343],⟨areaIndex (3,4,8),true,(6417/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 337, 12, 35, 360, 5],⟨areaIndex (1,5,8),true,(11011/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[4, 10, 336, 338, 8, 29],⟨areaIndex (0,5,8),true,(156191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[5, 11, 337, 339, 20, 354, 25],⟨areaIndex (2,4,8),false,(292433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 12, 338, 340, 5, 65],⟨areaIndex (2,5,8),true,(78413/500000)⟩⟩, .regular ⟨.polynomial 41,[18, 341],⟨areaIndex (2,5,9),true,(715893/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(715893/1000000)⟩, ⟨areaIndex (2,5,8),true,(78413/500000)⟩, ⟨areaIndex (2,4,8),false,(292433/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(156191/1000000)⟩, ⟨areaIndex (1,5,8),true,(11011/62500)⟩, ⟨areaIndex (3,4,8),true,(6417/50000)⟩,
   ⟨areaIndex (3,4,7),true,(233749/1000000)⟩, ⟨areaIndex (2,5,7),true,(18243/100000)⟩, ⟨areaIndex (5,7,9),false,(532383/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(300991/500000)⟩, ⟨areaIndex (1,5,7),true,(2007/5000)⟩, ⟨areaIndex (1,2,7),true,(52261/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 42,[13, 16, 360],⟨areaIndex (0,2,3),true,(41867/100000)⟩⟩, .regular ⟨.polynomial 66,[47, 4, 41],⟨areaIndex (0,3,5),true,(106639/200000)⟩⟩,
   .regular ⟨.polynomial 67,[373, 5, 346],⟨areaIndex (0,4,5),true,(342191/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 48, 343],⟨areaIndex (0,5,9),true,(531531/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 48, 364],⟨areaIndex (1,2,3),true,(342811/1000000)⟩⟩, .regular ⟨.polynomial 0,[365, 362, 11],⟨areaIndex (2,3,4),true,(419749/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[26, 7, 46],⟨areaIndex (2,3,5),true,(730609/1000000)⟩⟩, .regular ⟨.polynomial 68,[49, 8, 351],⟨areaIndex (2,4,5),true,(209759/500000)⟩⟩,
   .regular ⟨.polynomial 44,[352, 23, 350],⟨areaIndex (4,5,7),true,(62123/200000)⟩⟩, .regular ⟨.polynomial 45,[351, 349, 23],⟨areaIndex (5,7,9),true,(93081/250000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 367, 385, 370, 32],⟨areaIndex (0,2,7),true,(4349/31250)⟩⟩, .regular ⟨.polynomial 75,[6, 3, 36, 5, 295],⟨areaIndex (1,2,4),true,(317181/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(317181/1000000)⟩, ⟨areaIndex (0,2,7),true,(4349/31250)⟩, ⟨areaIndex (5,7,9),true,(93081/250000)⟩,
   ⟨areaIndex (4,5,7),true,(62123/200000)⟩, ⟨areaIndex (2,4,5),true,(209759/500000)⟩, ⟨areaIndex (2,3,5),true,(730609/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(419749/1000000)⟩, ⟨areaIndex (1,2,3),true,(342811/1000000)⟩, ⟨areaIndex (0,5,9),true,(531531/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(342191/1000000)⟩, ⟨areaIndex (0,3,5),true,(106639/200000)⟩, ⟨areaIndex (0,2,3),true,(41867/100000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 78,[5, 369, 372, 4, 34],⟨areaIndex (2,5,7),true,(183959/1000000)⟩⟩, .regular ⟨.polynomial 69,[11, 359, 29, 61, 22],⟨areaIndex (0,3,9),true,(3139/25000)⟩⟩,
   .regular ⟨.polynomial 46,[379, 360, 58, 62, 23],⟨areaIndex (1,3,9),true,(8643/62500)⟩⟩, .regular ⟨.polynomial 70,[390, 20, 386, 9, 17],⟨areaIndex (0,3,4),true,(66321/200000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 356, 12, 358, 24],⟨areaIndex (0,5,8),true,(157077/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 357, 17, 359, 25],⟨areaIndex (2,5,8),true,(157191/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[62, 5, 28, 378, 27],⟨areaIndex (1,2,7),true,(10641/100000)⟩⟩, .regular ⟨.polynomial 18,[378, 45, 19, 368, 344],⟨areaIndex (3,5,9),true,(138911/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 395, 20, 4, 379, 17, 304],⟨areaIndex (0,4,9),true,(365959/1000000)⟩⟩, .regular ⟨.polynomial 79,[363, 49, 361, 378, 11, 63, 44],⟨areaIndex (7,8,9),true,(46993/250000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 4, 27, 46, 393, 15, 45],⟨areaIndex (0,3,8),true,(55941/200000)⟩⟩, .regular ⟨.polynomial 22,[394, 23, 64, 47, 2, 5, 46],⟨areaIndex (0,8,9),true,(291127/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(291127/1000000)⟩, ⟨areaIndex (0,3,8),true,(55941/200000)⟩, ⟨areaIndex (7,8,9),true,(46993/250000)⟩,
   ⟨areaIndex (0,4,9),true,(365959/1000000)⟩, ⟨areaIndex (3,5,9),true,(138911/1000000)⟩, ⟨areaIndex (1,2,7),true,(10641/100000)⟩,
   ⟨areaIndex (2,5,8),true,(157191/1000000)⟩, ⟨areaIndex (0,5,8),true,(157077/1000000)⟩, ⟨areaIndex (0,3,4),true,(66321/200000)⟩,
   ⟨areaIndex (1,3,9),true,(8643/62500)⟩, ⟨areaIndex (0,3,9),true,(3139/25000)⟩, ⟨areaIndex (2,5,7),true,(183959/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 23,[370, 49, 386, 17, 9, 11, 348],⟨areaIndex (1,3,7),true,(73677/500000)⟩⟩, .regular ⟨.polynomial 25,[406, 369, 390, 396, 404, 30, 362],⟨areaIndex (1,4,8),true,(106493/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 370, 19, 397, 50, 31, 363],⟨areaIndex (2,4,8),true,(86559/500000)⟩⟩, .regular ⟨.polynomial 54,[7, 0, 27, 32, 386, 371, 311],⟨areaIndex (4,8,9),true,(34337/250000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 368, 377, 10, 387, 372, 353],⟨areaIndex (3,5,8),true,(53893/500000)⟩⟩, .regular ⟨.polynomial 56,[411, 67, 404, 391, 409, 382, 362],⟨areaIndex (0,7,9),true,(108513/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 20, 382, 383, 22, 376, 314],⟨areaIndex (4,7,9),true,(112429/500000)⟩⟩, .regular ⟨.polynomial 58,[20, 47, 391],⟨areaIndex (0,2,3),true,(26237/62500)⟩⟩,
   .regular ⟨.polynomial 27,[21, 2, 385],⟨areaIndex (0,2,9),true,(340681/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 16, 4],⟨areaIndex (0,3,5),true,(68071/125000)⟩⟩,
   .regular ⟨.polynomial 59,[405, 17, 378],⟨areaIndex (0,4,5),true,(343077/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 11, 375],⟨areaIndex (0,5,9),true,(135301/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(135301/250000)⟩, ⟨areaIndex (0,4,5),true,(343077/1000000)⟩, ⟨areaIndex (0,3,5),true,(68071/125000)⟩,
   ⟨areaIndex (0,2,9),true,(340681/1000000)⟩, ⟨areaIndex (0,2,3),true,(26237/62500)⟩, ⟨areaIndex (4,7,9),true,(112429/500000)⟩,
   ⟨areaIndex (0,7,9),true,(108513/1000000)⟩, ⟨areaIndex (3,5,8),true,(53893/500000)⟩, ⟨areaIndex (4,8,9),true,(34337/250000)⟩,
   ⟨areaIndex (2,4,8),true,(86559/500000)⟩, ⟨areaIndex (1,4,8),true,(106493/1000000)⟩, ⟨areaIndex (1,3,7),true,(73677/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 30,[17, 11, 396],⟨areaIndex (1,2,3),true,(86691/250000)⟩⟩, .regular ⟨.polynomial 60,[11, 41, 381],⟨areaIndex (1,4,5),true,(375669/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[58, 20, 9],⟨areaIndex (2,3,5),true,(146357/200000)⟩⟩, .regular ⟨.polynomial 61,[12, 21, 383],⟨areaIndex (2,4,5),true,(423309/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[397, 393, 9],⟨areaIndex (2,4,9),true,(205429/500000)⟩⟩, .regular ⟨.polynomial 63,[12, 58, 383],⟨areaIndex (3,5,7),true,(439681/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[384, 382, 20],⟨areaIndex (5,7,9),true,(93493/250000)⟩⟩, .regular ⟨.polynomial 64,[3],⟨areaIndex (2,4,9),false,(576691/1000000)⟩⟩,
   .support 35 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [35, 52] ⟨areaIndex (4,5,9),true,(74483/500000)⟩, .regular ⟨.polynomial 36,[8],⟨areaIndex (1,2,5),true,(86691/250000)⟩⟩,
   .regular ⟨.polynomial 37,[11],⟨areaIndex (0,2,5),true,(343077/1000000)⟩⟩, .regular ⟨.polynomial 39,[41],⟨areaIndex (2,4,5),false,(580251/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(580251/1000000)⟩, ⟨areaIndex (0,2,5),true,(343077/1000000)⟩, ⟨areaIndex (1,2,5),true,(86691/250000)⟩,
   ⟨areaIndex (4,5,9),true,(74483/500000)⟩, ⟨areaIndex (2,4,9),false,(576691/1000000)⟩, ⟨areaIndex (5,7,9),true,(93493/250000)⟩,
   ⟨areaIndex (3,5,7),true,(439681/1000000)⟩, ⟨areaIndex (2,4,9),true,(205429/500000)⟩, ⟨areaIndex (2,4,5),true,(423309/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(146357/200000)⟩, ⟨areaIndex (1,4,5),true,(375669/1000000)⟩, ⟨areaIndex (1,2,3),true,(86691/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[8],⟨areaIndex (2,3,4),false,(576691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[385, 393, 32, 420, 17, 43, 10],⟨areaIndex (2,3,8),true,(94801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[386, 394, 33, 421, 39, 407, 37],⟨areaIndex (2,7,8),true,(2921/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[387, 395, 34, 422, 18, 10, 51],⟨areaIndex (2,8,9),true,(10663/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[388, 396, 35, 423, 68, 58, 10],⟨areaIndex (3,7,8),true,(244989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[389, 397, 36, 424, 23, 22, 10],⟨areaIndex (7,8,9),true,(47207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[386, 407, 416, 35, 435, 22, 40],⟨areaIndex (0,3,7),true,(19233/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[387, 408, 417, 36, 29, 28, 27],⟨areaIndex (4,7,8),true,(125673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 62, 413, 416, 24, 431],⟨areaIndex (0,2,7),true,(8781/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 63, 414, 417, 10, 23, 22],⟨areaIndex (0,5,7),true,(37557/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 64, 415, 418, 21, 46],⟨areaIndex (1,2,7),true,(107071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 65, 416, 419, 13, 424, 21],⟨areaIndex (1,5,7),true,(101237/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(101237/250000)⟩, ⟨areaIndex (1,2,7),true,(107071/1000000)⟩, ⟨areaIndex (0,5,7),true,(37557/100000)⟩,
   ⟨areaIndex (0,2,7),true,(8781/62500)⟩, ⟨areaIndex (4,7,8),true,(125673/1000000)⟩, ⟨areaIndex (0,3,7),true,(19233/100000)⟩,
   ⟨areaIndex (7,8,9),true,(47207/250000)⟩, ⟨areaIndex (3,7,8),true,(244989/1000000)⟩, ⟨areaIndex (2,8,9),true,(10663/25000)⟩,
   ⟨areaIndex (2,7,8),true,(2921/25000)⟩, ⟨areaIndex (2,3,8),true,(94801/200000)⟩, ⟨areaIndex (2,3,4),false,(576691/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 66, 417, 420, 21, 20],⟨areaIndex (2,5,7),true,(46569/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 67, 418, 421, 345, 413],⟨areaIndex (3,5,7),false,(149867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[13, 68, 419, 422, 386, 42, 17],⟨areaIndex (5,7,9),false,(264737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[387, 20, 416, 2, 57, 415, 412],⟨areaIndex (3,4,7),true,(118373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[388, 404, 12, 46, 58, 416, 413],⟨areaIndex (3,4,8),true,(128747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 407, 12, 36, 430, 5],⟨areaIndex (1,5,8),true,(11131/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[3, 12, 406, 408, 8, 30],⟨areaIndex (0,5,8),true,(161027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[4, 13, 407, 409, 19, 424, 26],⟨areaIndex (2,4,8),false,(287913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 14, 408, 410, 7, 68],⟨areaIndex (2,5,8),true,(79231/500000)⟩⟩, .regular ⟨.polynomial 41,[18, 411],⟨areaIndex (2,5,9),true,(71669/100000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 15, 430],⟨areaIndex (0,2,3),true,(212913/500000)⟩⟩, .regular ⟨.polynomial 66,[48, 4, 42],⟨areaIndex (0,3,5),true,(274259/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(274259/500000)⟩, ⟨areaIndex (0,2,3),true,(212913/500000)⟩, ⟨areaIndex (2,5,9),true,(71669/100000)⟩,
   ⟨areaIndex (2,5,8),true,(79231/500000)⟩, ⟨areaIndex (2,4,8),false,(287913/1000000)⟩, ⟨areaIndex (0,5,8),true,(161027/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(11131/62500)⟩, ⟨areaIndex (3,4,8),true,(128747/1000000)⟩, ⟨areaIndex (3,4,7),true,(118373/500000)⟩,
   ⟨areaIndex (5,7,9),false,(264737/500000)⟩, ⟨areaIndex (3,5,7),false,(149867/250000)⟩, ⟨areaIndex (2,5,7),true,(46569/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 67,[443, 5, 416],⟨areaIndex (0,4,5),true,(347027/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 49, 413],⟨areaIndex (0,5,9),true,(272577/500000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 49, 434],⟨areaIndex (1,2,3),true,(13897/40000)⟩⟩, .regular ⟨.polynomial 0,[435, 432, 11],⟨areaIndex (2,3,4),true,(211373/500000)⟩⟩,
   .regular ⟨.polynomial 74,[26, 7, 47],⟨areaIndex (2,3,5),true,(740253/1000000)⟩⟩, .regular ⟨.polynomial 68,[50, 8, 421],⟨areaIndex (2,4,5),true,(21229/50000)⟩⟩,
   .regular ⟨.polynomial 44,[422, 22, 420],⟨areaIndex (4,5,7),true,(311673/1000000)⟩⟩, .regular ⟨.polynomial 45,[421, 419, 25],⟨areaIndex (5,7,9),true,(93707/250000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 437, 455, 440, 31],⟨areaIndex (0,2,7),true,(141469/1000000)⟩⟩, .regular ⟨.polynomial 75,[6, 3, 35, 5, 365],⟨areaIndex (1,2,4),true,(162129/500000)⟩⟩,
   .regular ⟨.polynomial 78,[5, 439, 442, 4, 33],⟨areaIndex (2,5,7),true,(93923/500000)⟩⟩, .regular ⟨.polynomial 69,[11, 429, 28, 63, 21],⟨areaIndex (0,3,9),true,(129663/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(129663/1000000)⟩, ⟨areaIndex (2,5,7),true,(93923/500000)⟩, ⟨areaIndex (1,2,4),true,(162129/500000)⟩,
   ⟨areaIndex (0,2,7),true,(141469/1000000)⟩, ⟨areaIndex (5,7,9),true,(93707/250000)⟩, ⟨areaIndex (4,5,7),true,(311673/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(21229/50000)⟩, ⟨areaIndex (2,3,5),true,(740253/1000000)⟩, ⟨areaIndex (2,3,4),true,(211373/500000)⟩,
   ⟨areaIndex (1,2,3),true,(13897/40000)⟩, ⟨areaIndex (0,5,9),true,(272577/500000)⟩, ⟨areaIndex (0,4,5),true,(347027/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 46,[449, 430, 59, 64, 22],⟨areaIndex (1,3,9),true,(139431/1000000)⟩⟩, .regular ⟨.polynomial 70,[460, 20, 456, 9, 17],⟨areaIndex (0,3,4),true,(338417/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 426, 12, 428, 23],⟨areaIndex (0,5,8),true,(161721/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 427, 17, 429, 24],⟨areaIndex (2,5,8),true,(79439/500000)⟩⟩,
   .regular ⟨.polynomial 71,[63, 5, 28, 448, 26],⟨areaIndex (1,2,7),true,(27249/250000)⟩⟩, .regular ⟨.polynomial 18,[448, 44, 19, 438, 45],⟨areaIndex (3,5,9),true,(139599/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 465, 20, 4, 449, 17, 374],⟨areaIndex (0,4,9),true,(372471/1000000)⟩⟩, .regular ⟨.polynomial 79,[433, 50, 431, 448, 11, 64, 43],⟨areaIndex (7,8,9),true,(96293/500000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 4, 27, 45, 463, 15, 44],⟨areaIndex (0,3,8),true,(71857/250000)⟩⟩, .regular ⟨.polynomial 22,[464, 23, 65, 46, 2, 5, 45],⟨areaIndex (0,8,9),true,(298061/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[440, 48, 456, 17, 9, 11, 418],⟨areaIndex (1,3,7),true,(149733/1000000)⟩⟩, .regular ⟨.polynomial 25,[476, 439, 460, 466, 474, 30, 432],⟨areaIndex (1,4,8),true,(13317/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(13317/125000)⟩, ⟨areaIndex (1,3,7),true,(149733/1000000)⟩, ⟨areaIndex (0,8,9),true,(298061/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(71857/250000)⟩, ⟨areaIndex (7,8,9),true,(96293/500000)⟩, ⟨areaIndex (0,4,9),true,(372471/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(139599/1000000)⟩, ⟨areaIndex (1,2,7),true,(27249/250000)⟩, ⟨areaIndex (2,5,8),true,(79439/500000)⟩,
   ⟨areaIndex (0,5,8),true,(161721/1000000)⟩, ⟨areaIndex (0,3,4),true,(338417/1000000)⟩, ⟨areaIndex (1,3,9),true,(139431/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 53,[25, 440, 19, 467, 49, 31, 433],⟨areaIndex (2,4,8),true,(87981/500000)⟩⟩, .regular ⟨.polynomial 55,[21, 437, 446, 9, 456, 441, 53],⟨areaIndex (3,5,8),true,(108793/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[480, 67, 473, 460, 478, 451, 431],⟨areaIndex (0,7,9),true,(54449/500000)⟩⟩, .regular ⟨.polynomial 57,[23, 19, 451, 452, 21, 445, 383],⟨areaIndex (4,7,9),true,(9111/40000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 45, 460],⟨areaIndex (0,2,3),true,(426799/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 2, 454],⟨areaIndex (0,2,9),true,(343367/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 15, 4],⟨areaIndex (0,3,5),true,(278971/500000)⟩⟩, .regular ⟨.polynomial 59,[474, 16, 447],⟨areaIndex (0,4,5),true,(347721/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 10, 444],⟨areaIndex (0,5,9),true,(276391/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 10, 465],⟨areaIndex (1,2,3),true,(351729/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 40, 450],⟨areaIndex (1,4,5),true,(11801/31250)⟩⟩, .regular ⟨.polynomial 76,[57, 19, 9],⟨areaIndex (2,3,5),true,(185419/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(185419/250000)⟩, ⟨areaIndex (1,4,5),true,(11801/31250)⟩, ⟨areaIndex (1,2,3),true,(351729/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(276391/500000)⟩, ⟨areaIndex (0,4,5),true,(347721/1000000)⟩, ⟨areaIndex (0,3,5),true,(278971/500000)⟩,
   ⟨areaIndex (0,2,9),true,(343367/1000000)⟩, ⟨areaIndex (0,2,3),true,(426799/1000000)⟩, ⟨areaIndex (4,7,9),true,(9111/40000)⟩,
   ⟨areaIndex (0,7,9),true,(54449/500000)⟩, ⟨areaIndex (3,5,8),true,(108793/1000000)⟩, ⟨areaIndex (2,4,8),true,(87981/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 61,[11, 20, 452],⟨areaIndex (2,4,5),true,(1337/3125)⟩⟩, .regular ⟨.polynomial 62,[466, 462, 9],⟨areaIndex (2,4,9),true,(16551/40000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 57, 452],⟨areaIndex (3,5,7),true,(223391/500000)⟩⟩, .regular ⟨.polynomial 34,[453, 451, 19],⟨areaIndex (5,7,9),true,(189293/500000)⟩⟩,
   .regular ⟨.polynomial 64,[3],⟨areaIndex (2,4,9),false,(1788/3125)⟩⟩, .support 35 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [34, 50] ⟨areaIndex (4,5,9),true,(3759/25000)⟩,
   .regular ⟨.polynomial 36,[8],⟨areaIndex (1,2,5),true,(351729/1000000)⟩⟩, .regular ⟨.polynomial 37,[11],⟨areaIndex (0,2,5),true,(347721/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[40],⟨areaIndex (2,4,5),false,(288627/500000)⟩⟩, .regular ⟨.polynomial 39,[8],⟨areaIndex (2,3,4),false,(1788/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[454, 462, 31, 489, 17, 42, 10],⟨areaIndex (2,3,8),true,(239449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[455, 463, 32, 490, 38, 476, 36],⟨areaIndex (2,7,8),true,(29479/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(29479/250000)⟩, ⟨areaIndex (2,3,8),true,(239449/500000)⟩, ⟨areaIndex (2,3,4),false,(1788/3125)⟩,
   ⟨areaIndex (2,4,5),false,(288627/500000)⟩, ⟨areaIndex (0,2,5),true,(347721/1000000)⟩, ⟨areaIndex (1,2,5),true,(351729/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(3759/25000)⟩, ⟨areaIndex (2,4,9),false,(1788/3125)⟩, ⟨areaIndex (5,7,9),true,(189293/500000)⟩,
   ⟨areaIndex (3,5,7),true,(223391/500000)⟩, ⟨areaIndex (2,4,9),true,(16551/40000)⟩, ⟨areaIndex (2,4,5),true,(1337/3125)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[456, 464, 33, 491, 18, 10, 50],⟨areaIndex (2,8,9),true,(429557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[457, 465, 34, 492, 66, 57, 10],⟨areaIndex (3,7,8),true,(62499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[456, 482, 27, 33, 26, 25, 57],⟨areaIndex (4,7,8),true,(63351/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[455, 476, 485, 34, 504, 22, 39],⟨areaIndex (0,3,7),true,(196207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 60, 481, 484, 23, 499],⟨areaIndex (0,2,7),true,(35687/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[7, 61, 482, 485, 9, 22, 21],⟨areaIndex (0,5,7),true,(38189/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 62, 483, 486, 20, 44],⟨areaIndex (1,2,7),true,(27469/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 63, 484, 487, 12, 492, 20],⟨areaIndex (1,5,7),true,(409079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 64, 485, 488, 20, 19],⟨areaIndex (2,5,7),true,(38019/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 65, 486, 489, 413, 481],⟨areaIndex (3,5,7),false,(597033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[12, 66, 487, 490, 454, 40, 16],⟨areaIndex (5,7,9),false,(526597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[455, 19, 484, 2, 55, 483, 480],⟨areaIndex (3,4,7),true,(47971/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(47971/200000)⟩, ⟨areaIndex (5,7,9),false,(526597/1000000)⟩, ⟨areaIndex (3,5,7),false,(597033/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(38019/200000)⟩, ⟨areaIndex (1,5,7),true,(409079/1000000)⟩, ⟨areaIndex (1,2,7),true,(27469/250000)⟩,
   ⟨areaIndex (0,5,7),true,(38189/100000)⟩, ⟨areaIndex (0,2,7),true,(35687/250000)⟩, ⟨areaIndex (0,3,7),true,(196207/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(63351/500000)⟩, ⟨areaIndex (3,7,8),true,(62499/250000)⟩, ⟨areaIndex (2,8,9),true,(429557/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[456, 472, 11, 44, 56, 484, 481],⟨areaIndex (3,4,8),true,(5163/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 475, 11, 35, 32, 17, 8],⟨areaIndex (0,2,8),true,(272823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 476, 12, 36, 499, 6],⟨areaIndex (1,5,8),true,(90129/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[4, 43, 475, 477, 9, 30],⟨areaIndex (0,5,8),true,(41267/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[5, 44, 476, 478, 19, 493, 26],⟨areaIndex (2,4,8),false,(283863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 45, 477, 479, 8, 67],⟨areaIndex (2,5,8),true,(160143/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 480],⟨areaIndex (2,5,9),true,(358883/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 15, 499],⟨areaIndex (0,2,3),true,(86391/200000)⟩⟩,
   .regular ⟨.polynomial 66,[47, 4, 42],⟨areaIndex (0,3,5),true,(561289/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 47, 481],⟨areaIndex (0,5,9),true,(556129/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 47, 502],⟨areaIndex (1,2,3),true,(352609/1000000)⟩⟩, .regular ⟨.polynomial 0,[503, 500, 11],⟨areaIndex (2,3,4),true,(85171/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(85171/200000)⟩, ⟨areaIndex (1,2,3),true,(352609/1000000)⟩, ⟨areaIndex (0,5,9),true,(556129/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(561289/1000000)⟩, ⟨areaIndex (0,2,3),true,(86391/200000)⟩, ⟨areaIndex (2,5,9),true,(358883/500000)⟩,
   ⟨areaIndex (2,5,8),true,(160143/1000000)⟩, ⟨areaIndex (2,4,8),false,(283863/1000000)⟩, ⟨areaIndex (0,5,8),true,(41267/250000)⟩,
   ⟨areaIndex (1,5,8),true,(90129/500000)⟩, ⟨areaIndex (0,2,8),true,(272823/1000000)⟩, ⟨areaIndex (3,4,8),true,(5163/40000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 74,[25, 6, 46],⟨areaIndex (2,3,5),true,(373917/500000)⟩⟩, .regular ⟨.polynomial 68,[48, 7, 489],⟨areaIndex (2,4,5),true,(85821/200000)⟩⟩,
   .regular ⟨.polynomial 80,[48, 24, 488],⟨areaIndex (3,5,7),true,(451789/1000000)⟩⟩, .regular ⟨.polynomial 44,[491, 24, 489],⟨areaIndex (4,5,7),true,(156351/500000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 505, 523, 508, 30],⟨areaIndex (0,2,7),true,(71793/500000)⟩⟩, .regular ⟨.polynomial 75,[6, 3, 34, 5, 433],⟨areaIndex (1,2,4),true,(82991/250000)⟩⟩,
   .regular ⟨.polynomial 78,[5, 507, 510, 4, 32],⟨areaIndex (2,5,7),true,(191301/1000000)⟩⟩, .regular ⟨.polynomial 81,[511, 12, 510, 0, 435],⟨areaIndex (2,7,9),true,(93211/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 498, 28, 62, 22],⟨areaIndex (0,3,9),true,(133309/1000000)⟩⟩, .regular ⟨.polynomial 70,[528, 20, 524, 9, 16],⟨areaIndex (0,3,4),true,(172393/500000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 494, 12, 496, 23],⟨areaIndex (0,5,8),true,(165659/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 495, 16, 497, 24],⟨areaIndex (2,5,8),true,(80273/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(80273/500000)⟩, ⟨areaIndex (0,5,8),true,(165659/1000000)⟩, ⟨areaIndex (0,3,4),true,(172393/500000)⟩,
   ⟨areaIndex (0,3,9),true,(133309/1000000)⟩, ⟨areaIndex (2,7,9),true,(93211/1000000)⟩, ⟨areaIndex (2,5,7),true,(191301/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(82991/250000)⟩, ⟨areaIndex (0,2,7),true,(71793/500000)⟩, ⟨areaIndex (4,5,7),true,(156351/500000)⟩,
   ⟨areaIndex (3,5,7),true,(451789/1000000)⟩, ⟨areaIndex (2,4,5),true,(85821/200000)⟩, ⟨areaIndex (2,3,5),true,(373917/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 71,[61, 5, 28, 516, 26],⟨areaIndex (1,2,7),true,(111699/1000000)⟩⟩, .regular ⟨.polynomial 82,[29, 503, 519, 10, 26],⟨areaIndex (1,3,7),true,(76017/500000)⟩⟩,
   .regular ⟨.polynomial 83,[535, 46, 16, 520, 487],⟨areaIndex (0,7,9),true,(110353/1000000)⟩⟩, .regular ⟨.polynomial 18,[518, 45, 20, 508, 46],⟨areaIndex (3,5,9),true,(70553/500000)⟩⟩,
   .regular ⟨.polynomial 84,[46, 26, 21, 531, 50, 5, 43],⟨areaIndex (0,8,9),true,(61089/200000)⟩⟩, .regular ⟨.polynomial 79,[503, 51, 501, 518, 49, 64, 44],⟨areaIndex (7,8,9),true,(24631/125000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 6, 29, 46, 533, 17, 45],⟨areaIndex (0,3,8),true,(73531/250000)⟩⟩, .regular ⟨.polynomial 25,[544, 507, 528, 534, 542, 30, 500],⟨areaIndex (1,4,8),true,(106571/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 508, 19, 535, 48, 31, 501],⟨areaIndex (2,4,8),true,(178253/1000000)⟩⟩, .regular ⟨.polynomial 55,[21, 505, 514, 9, 524, 509, 52],⟨areaIndex (3,5,8),true,(110431/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 54, 518, 14, 20, 512, 450],⟨areaIndex (4,7,9),true,(231309/1000000)⟩⟩, .regular ⟨.polynomial 58,[18, 43, 527],⟨areaIndex (0,2,3),true,(432793/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(432793/1000000)⟩, ⟨areaIndex (4,7,9),true,(231309/1000000)⟩, ⟨areaIndex (3,5,8),true,(110431/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(178253/1000000)⟩, ⟨areaIndex (1,4,8),true,(106571/1000000)⟩, ⟨areaIndex (0,3,8),true,(73531/250000)⟩,
   ⟨areaIndex (7,8,9),true,(24631/125000)⟩, ⟨areaIndex (0,8,9),true,(61089/200000)⟩, ⟨areaIndex (3,5,9),true,(70553/500000)⟩,
   ⟨areaIndex (0,7,9),true,(110353/1000000)⟩, ⟨areaIndex (1,3,7),true,(76017/500000)⟩, ⟨areaIndex (1,2,7),true,(111699/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 27,[19, 9, 16],⟨areaIndex (0,2,9),true,(6943/20000)⟩⟩, .regular ⟨.polynomial 28,[6, 14, 3],⟨areaIndex (0,3,5),true,(285107/500000)⟩⟩,
   .regular ⟨.polynomial 59,[541, 15, 514],⟨areaIndex (0,4,5),true,(351659/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 10, 511],⟨areaIndex (0,5,9),true,(70513/125000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 14, 532],⟨areaIndex (1,2,3),true,(356733/1000000)⟩⟩, .regular ⟨.polynomial 60,[9, 38, 517],⟨areaIndex (1,4,5),true,(379829/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[55, 18, 8],⟨areaIndex (2,3,5),true,(5999/8000)⟩⟩, .regular ⟨.polynomial 61,[10, 19, 519],⟨areaIndex (2,4,5),true,(431799/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[533, 24, 9],⟨areaIndex (2,4,9),true,(5219/12500)⟩⟩, .regular ⟨.polynomial 63,[11, 55, 519],⟨areaIndex (3,5,7),true,(453427/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[520, 518, 16],⟨areaIndex (5,7,9),true,(47881/125000)⟩⟩, .regular ⟨.polynomial 64,[3],⟨areaIndex (2,4,9),false,(568201/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(568201/1000000)⟩, ⟨areaIndex (5,7,9),true,(47881/125000)⟩, ⟨areaIndex (3,5,7),true,(453427/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(5219/12500)⟩, ⟨areaIndex (2,4,5),true,(431799/1000000)⟩, ⟨areaIndex (2,3,5),true,(5999/8000)⟩,
   ⟨areaIndex (1,4,5),true,(379829/1000000)⟩, ⟨areaIndex (1,2,3),true,(356733/1000000)⟩, ⟨areaIndex (0,5,9),true,(70513/125000)⟩,
   ⟨areaIndex (0,4,5),true,(351659/1000000)⟩, ⟨areaIndex (0,3,5),true,(285107/500000)⟩, ⟨areaIndex (0,2,9),true,(6943/20000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 65,[66],⟨areaIndex (2,5,9),false,(21241/25000)⟩⟩, .support 35 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [33, 50] ⟨areaIndex (4,5,9),true,(18967/125000)⟩,
   .regular ⟨.polynomial 36,[9],⟨areaIndex (1,2,5),true,(356733/1000000)⟩⟩, .regular ⟨.polynomial 37,[12],⟨areaIndex (0,2,5),true,(351659/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[40],⟨areaIndex (2,4,5),false,(114829/200000)⟩⟩, .regular ⟨.polynomial 39,[9],⟨areaIndex (2,3,4),false,(568201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[522, 530, 31, 557, 18, 42, 11],⟨areaIndex (2,3,8),true,(241697/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[523, 531, 32, 558, 38, 544, 36],⟨areaIndex (2,7,8),true,(29721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[524, 532, 33, 559, 19, 11, 49],⟨areaIndex (2,8,9),true,(13543/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[525, 533, 34, 560, 65, 57, 11],⟨areaIndex (3,7,8),true,(254443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[522, 38, 552, 33, 571, 22, 37],⟨areaIndex (0,3,7),true,(199631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 59, 548, 551, 23, 566],⟨areaIndex (0,2,7),true,(144723/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(144723/1000000)⟩, ⟨areaIndex (0,3,7),true,(199631/1000000)⟩, ⟨areaIndex (3,7,8),true,(254443/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(13543/31250)⟩, ⟨areaIndex (2,7,8),true,(29721/250000)⟩, ⟨areaIndex (2,3,8),true,(241697/500000)⟩,
   ⟨areaIndex (2,3,4),false,(568201/1000000)⟩, ⟨areaIndex (2,4,5),false,(114829/200000)⟩, ⟨areaIndex (0,2,5),true,(351659/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(356733/1000000)⟩, ⟨areaIndex (4,5,9),true,(18967/125000)⟩, ⟨areaIndex (2,5,9),false,(21241/25000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 60, 549, 552, 8, 22, 21],⟨areaIndex (0,5,7),true,(38743/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 61, 550, 553, 20, 43],⟨areaIndex (1,2,7),true,(56361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 62, 551, 554, 11, 559, 20],⟨areaIndex (1,5,7),true,(103301/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 63, 552, 555, 20, 19],⟨areaIndex (2,5,7),true,(193409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 64, 553, 556, 480, 548],⟨areaIndex (3,5,7),false,(594873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 65, 554, 557, 16, 37, 15],⟨areaIndex (5,7,9),false,(523581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[482, 20, 2, 558, 557, 59],⟨areaIndex (2,7,9),true,(23357/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[18, 20, 0, 3, 55, 551, 548],⟨areaIndex (3,4,7),true,(121531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[19, 540, 11, 44, 56, 552, 549],⟨areaIndex (3,4,8),true,(129433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 543, 11, 35, 33, 17, 9],⟨areaIndex (0,2,8),true,(27827/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 544, 12, 36, 567, 7],⟨areaIndex (1,5,8),true,(36561/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[5, 41, 543, 545, 10, 31],⟨areaIndex (0,5,8),true,(84507/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(84507/500000)⟩, ⟨areaIndex (1,5,8),true,(36561/200000)⟩, ⟨areaIndex (0,2,8),true,(27827/100000)⟩,
   ⟨areaIndex (3,4,8),true,(129433/1000000)⟩, ⟨areaIndex (3,4,7),true,(121531/500000)⟩, ⟨areaIndex (2,7,9),true,(23357/250000)⟩,
   ⟨areaIndex (5,7,9),false,(523581/1000000)⟩, ⟨areaIndex (3,5,7),false,(594873/1000000)⟩, ⟨areaIndex (2,5,7),true,(193409/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(103301/250000)⟩, ⟨areaIndex (1,2,7),true,(56361/500000)⟩, ⟨areaIndex (0,5,7),true,(38743/100000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[6, 42, 544, 546, 19, 561, 27],⟨areaIndex (2,4,8),false,(279503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 43, 545, 547, 9, 66],⟨areaIndex (2,5,8),true,(32369/200000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 548],⟨areaIndex (2,5,9),true,(359367/500000)⟩⟩, .regular ⟨.polynomial 42,[15, 16, 567],⟨areaIndex (0,2,3),true,(218677/500000)⟩⟩,
   .regular ⟨.polynomial 66,[45, 4, 42],⟨areaIndex (0,3,5),true,(573569/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 48, 549],⟨areaIndex (0,5,9),true,(567459/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[16, 52, 570],⟨areaIndex (1,2,3),true,(89439/250000)⟩⟩, .regular ⟨.polynomial 0,[571, 568, 11],⟨areaIndex (2,3,4),true,(214531/500000)⟩⟩,
   .regular ⟨.polynomial 74,[25, 6, 46],⟨areaIndex (2,3,5),true,(75567/100000)⟩⟩, .regular ⟨.polynomial 68,[48, 7, 557],⟨areaIndex (2,4,5),true,(216549/500000)⟩⟩,
   .regular ⟨.polynomial 85,[571, 15, 47],⟨areaIndex (2,4,9),true,(417737/1000000)⟩⟩, .regular ⟨.polynomial 80,[49, 25, 557],⟨areaIndex (3,5,7),true,(228937/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(228937/500000)⟩, ⟨areaIndex (2,4,9),true,(417737/1000000)⟩, ⟨areaIndex (2,4,5),true,(216549/500000)⟩,
   ⟨areaIndex (2,3,5),true,(75567/100000)⟩, ⟨areaIndex (2,3,4),true,(214531/500000)⟩, ⟨areaIndex (1,2,3),true,(89439/250000)⟩,
   ⟨areaIndex (0,5,9),true,(567459/1000000)⟩, ⟨areaIndex (0,3,5),true,(573569/1000000)⟩, ⟨areaIndex (0,2,3),true,(218677/500000)⟩,
   ⟨areaIndex (2,5,9),true,(359367/500000)⟩, ⟨areaIndex (2,5,8),true,(32369/200000)⟩, ⟨areaIndex (2,4,8),false,(279503/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 6,[8, 573, 591, 576, 30],⟨areaIndex (0,2,7),true,(14547/100000)⟩⟩, .regular ⟨.polynomial 75,[6, 3, 34, 5, 501],⟨areaIndex (1,2,4),true,(67917/200000)⟩⟩,
   .regular ⟨.polynomial 78,[5, 575, 578, 4, 32],⟨areaIndex (2,5,7),true,(19457/100000)⟩⟩, .regular ⟨.polynomial 81,[579, 12, 578, 0, 503],⟨areaIndex (2,7,9),true,(46823/500000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 566, 29, 60, 23],⟨areaIndex (0,3,9),true,(68511/500000)⟩⟩, .regular ⟨.polynomial 70,[596, 20, 592, 9, 16],⟨areaIndex (0,3,4),true,(35181/100000)⟩⟩,
   .regular ⟨.polynomial 47,[29, 562, 12, 564, 24],⟨areaIndex (0,5,8),true,(16961/100000)⟩⟩, .regular ⟨.polynomial 17,[4, 563, 16, 565, 25],⟨areaIndex (2,5,8),true,(162223/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[66, 5, 29, 584, 27],⟨areaIndex (1,2,7),true,(4573/40000)⟩⟩, .regular ⟨.polynomial 82,[30, 571, 587, 9, 27],⟨areaIndex (1,3,7),true,(154723/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[603, 47, 16, 588, 555],⟨areaIndex (0,7,9),true,(112113/1000000)⟩⟩, .regular ⟨.polynomial 18,[586, 45, 20, 576, 47],⟨areaIndex (3,5,9),true,(142473/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(142473/1000000)⟩, ⟨areaIndex (0,7,9),true,(112113/1000000)⟩, ⟨areaIndex (1,3,7),true,(154723/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4573/40000)⟩, ⟨areaIndex (2,5,8),true,(162223/1000000)⟩, ⟨areaIndex (0,5,8),true,(16961/100000)⟩,
   ⟨areaIndex (0,3,4),true,(35181/100000)⟩, ⟨areaIndex (0,3,9),true,(68511/500000)⟩, ⟨areaIndex (2,7,9),true,(46823/500000)⟩,
   ⟨areaIndex (2,5,7),true,(19457/100000)⟩, ⟨areaIndex (1,2,4),true,(67917/200000)⟩, ⟨areaIndex (0,2,7),true,(14547/100000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 84,[46, 26, 21, 599, 13, 5, 43],⟨areaIndex (0,8,9),true,(313367/1000000)⟩⟩, .regular ⟨.polynomial 79,[571, 14, 569, 586, 50, 64, 44],⟨areaIndex (7,8,9),true,(50413/250000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 6, 29, 46, 601, 17, 45],⟨areaIndex (0,3,8),true,(150541/500000)⟩⟩, .regular ⟨.polynomial 25,[612, 575, 596, 602, 610, 30, 568],⟨areaIndex (1,4,8),true,(10661/100000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 576, 19, 603, 48, 31, 569],⟨areaIndex (2,4,8),true,(180403/1000000)⟩⟩, .regular ⟨.polynomial 86,[17, 604, 40, 32, 42, 577, 570],⟨areaIndex (4,7,8),true,(128319/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 1, 27, 33, 593, 578, 518],⟨areaIndex (4,8,9),true,(3511/25000)⟩⟩, .regular ⟨.polynomial 55,[23, 575, 584, 11, 594, 579, 55],⟨areaIndex (3,5,8),true,(111999/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 57, 588, 16, 22, 582, 520],⟨areaIndex (4,7,9),true,(235213/1000000)⟩⟩, .regular ⟨.polynomial 58,[20, 46, 597],⟨areaIndex (0,2,3),true,(438101/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 11, 18],⟨areaIndex (0,2,9),true,(351229/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 16, 3],⟨areaIndex (0,3,5),true,(582691/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(582691/1000000)⟩, ⟨areaIndex (0,2,9),true,(351229/1000000)⟩, ⟨areaIndex (0,2,3),true,(438101/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(235213/1000000)⟩, ⟨areaIndex (3,5,8),true,(111999/1000000)⟩, ⟨areaIndex (4,8,9),true,(3511/25000)⟩,
   ⟨areaIndex (4,7,8),true,(128319/1000000)⟩, ⟨areaIndex (2,4,8),true,(180403/1000000)⟩, ⟨areaIndex (1,4,8),true,(10661/100000)⟩,
   ⟨areaIndex (0,3,8),true,(150541/500000)⟩, ⟨areaIndex (7,8,9),true,(50413/250000)⟩, ⟨areaIndex (0,8,9),true,(313367/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 59,[611, 17, 584],⟨areaIndex (0,4,5),true,(35561/100000)⟩⟩, .regular ⟨.polynomial 29,[18, 12, 581],⟨areaIndex (0,5,9),true,(575977/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 16, 602],⟨areaIndex (1,2,3),true,(5657/15625)⟩⟩, .regular ⟨.polynomial 60,[11, 40, 587],⟨areaIndex (1,4,5),true,(76483/200000)⟩⟩,
   .regular ⟨.polynomial 76,[57, 20, 8],⟨areaIndex (2,3,5),true,(47351/62500)⟩⟩, .regular ⟨.polynomial 61,[12, 21, 589],⟨areaIndex (2,4,5),true,(217813/500000)⟩⟩,
   .regular ⟨.polynomial 62,[603, 26, 9],⟨areaIndex (2,4,9),true,(421859/1000000)⟩⟩, .regular ⟨.polynomial 63,[11, 57, 589],⟨areaIndex (3,5,7),true,(229721/500000)⟩⟩,
   .regular ⟨.polynomial 33,[592, 14, 590],⟨areaIndex (4,5,7),true,(314319/1000000)⟩⟩, .regular ⟨.polynomial 34,[591, 589, 19],⟨areaIndex (5,7,9),true,(96913/250000)⟩⟩,
   .regular ⟨.polynomial 64,[4],⟨areaIndex (2,4,9),false,(282187/500000)⟩⟩, .regular ⟨.polynomial 65,[69],⟨areaIndex (2,5,9),false,(106033/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(106033/125000)⟩, ⟨areaIndex (2,4,9),false,(282187/500000)⟩, ⟨areaIndex (5,7,9),true,(96913/250000)⟩,
   ⟨areaIndex (4,5,7),true,(314319/1000000)⟩, ⟨areaIndex (3,5,7),true,(229721/500000)⟩, ⟨areaIndex (2,4,9),true,(421859/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(217813/500000)⟩, ⟨areaIndex (2,3,5),true,(47351/62500)⟩, ⟨areaIndex (1,4,5),true,(76483/200000)⟩,
   ⟨areaIndex (1,2,3),true,(5657/15625)⟩, ⟨areaIndex (0,5,9),true,(575977/1000000)⟩, ⟨areaIndex (0,4,5),true,(35561/100000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.support 35 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [3, 54] ⟨areaIndex (4,5,9),true,(153447/1000000)⟩, .regular ⟨.polynomial 36,[10],⟨areaIndex (1,2,5),true,(5657/15625)⟩⟩,
   .regular ⟨.polynomial 37,[13],⟨areaIndex (0,2,5),true,(35561/100000)⟩⟩, .regular ⟨.polynomial 39,[43],⟨areaIndex (2,4,5),false,(285469/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10],⟨areaIndex (2,3,4),false,(282187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[593, 601, 34, 628, 19, 45, 12],⟨areaIndex (2,3,8),true,(243877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[594, 602, 35, 629, 41, 615, 39],⟨areaIndex (2,7,8),true,(5989/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[595, 603, 36, 630, 20, 12, 52],⟨areaIndex (2,8,9),true,(109379/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[596, 604, 37, 631, 69, 60, 12],⟨areaIndex (3,7,8),true,(258571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[593, 41, 623, 36, 642, 23, 40],⟨areaIndex (0,3,7),true,(202987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 62, 619, 622, 24, 637],⟨areaIndex (0,2,7),true,(146579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 63, 620, 623, 8, 23, 22],⟨areaIndex (0,5,7),true,(393029/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(393029/1000000)⟩, ⟨areaIndex (0,2,7),true,(146579/1000000)⟩, ⟨areaIndex (0,3,7),true,(202987/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(258571/1000000)⟩, ⟨areaIndex (2,8,9),true,(109379/250000)⟩, ⟨areaIndex (2,7,8),true,(5989/50000)⟩,
   ⟨areaIndex (2,3,8),true,(243877/500000)⟩, ⟨areaIndex (2,3,4),false,(282187/500000)⟩, ⟨areaIndex (2,4,5),false,(285469/500000)⟩,
   ⟨areaIndex (0,2,5),true,(35561/100000)⟩, ⟨areaIndex (1,2,5),true,(5657/15625)⟩, ⟨areaIndex (4,5,9),true,(153447/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[7, 64, 621, 624, 21, 46],⟨areaIndex (1,2,7),true,(57809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 65, 622, 625, 11, 630, 21],⟨areaIndex (1,5,7),true,(52197/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 66, 623, 626, 21, 20],⟨areaIndex (2,5,7),true,(196627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 67, 624, 627, 551, 619],⟨areaIndex (3,5,7),false,(592757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[11, 68, 625, 628, 16, 40, 15],⟨areaIndex (5,7,9),false,(25997/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[553, 21, 2, 629, 628, 62],⟨areaIndex (2,7,9),true,(93857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[18, 20, 0, 3, 58, 622, 619],⟨areaIndex (3,4,7),true,(123289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[19, 611, 11, 47, 59, 623, 620],⟨areaIndex (3,4,8),true,(32461/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 614, 11, 36, 34, 17, 9],⟨areaIndex (0,2,8),true,(567/2000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 615, 12, 37, 638, 7],⟨areaIndex (1,5,8),true,(5793/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[5, 44, 614, 616, 10, 32],⟨areaIndex (0,5,8),true,(86661/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[6, 45, 615, 617, 19, 632, 28],⟨areaIndex (2,4,8),false,(68651/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(68651/250000)⟩, ⟨areaIndex (0,5,8),true,(86661/500000)⟩, ⟨areaIndex (1,5,8),true,(5793/31250)⟩,
   ⟨areaIndex (0,2,8),true,(567/2000)⟩, ⟨areaIndex (3,4,8),true,(32461/250000)⟩, ⟨areaIndex (3,4,7),true,(123289/500000)⟩,
   ⟨areaIndex (2,7,9),true,(93857/1000000)⟩, ⟨areaIndex (5,7,9),false,(25997/50000)⟩, ⟨areaIndex (3,5,7),false,(592757/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(196627/1000000)⟩, ⟨areaIndex (1,5,7),true,(52197/125000)⟩, ⟨areaIndex (1,2,7),true,(57809/500000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 46, 616, 618, 9, 69],⟨areaIndex (2,5,8),true,(163727/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 619],⟨areaIndex (2,5,9),true,(71963/100000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 16, 638],⟨areaIndex (0,2,3),true,(221283/500000)⟩⟩, .regular ⟨.polynomial 43,[4, 50, 619],⟨areaIndex (0,5,9),true,(579689/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 54, 640],⟨areaIndex (1,2,3),true,(363341/1000000)⟩⟩, .regular ⟨.polynomial 0,[641, 638, 10],⟨areaIndex (2,3,4),true,(216289/500000)⟩⟩,
   .regular ⟨.polynomial 74,[24, 5, 46],⟨areaIndex (2,3,5),true,(19087/25000)⟩⟩, .regular ⟨.polynomial 68,[50, 6, 627],⟨areaIndex (2,4,5),true,(43713/100000)⟩⟩,
   .regular ⟨.polynomial 85,[641, 14, 47],⟨areaIndex (2,4,9),true,(42207/100000)⟩⟩, .regular ⟨.polynomial 80,[49, 24, 627],⟨areaIndex (3,5,7),true,(46357/100000)⟩⟩,
   .regular ⟨.polynomial 75,[5, 2, 32, 4, 570],⟨areaIndex (1,2,4),true,(69557/200000)⟩⟩, .regular ⟨.polynomial 87,[6, 644, 0, 647, 30],⟨areaIndex (1,2,7),true,(58591/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(58591/500000)⟩, ⟨areaIndex (1,2,4),true,(69557/200000)⟩, ⟨areaIndex (3,5,7),true,(46357/100000)⟩,
   ⟨areaIndex (2,4,9),true,(42207/100000)⟩, ⟨areaIndex (2,4,5),true,(43713/100000)⟩, ⟨areaIndex (2,3,5),true,(19087/25000)⟩,
   ⟨areaIndex (2,3,4),true,(216289/500000)⟩, ⟨areaIndex (1,2,3),true,(363341/1000000)⟩, ⟨areaIndex (0,5,9),true,(579689/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(221283/500000)⟩, ⟨areaIndex (2,5,9),true,(71963/100000)⟩, ⟨areaIndex (2,5,8),true,(163727/1000000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 78,[5, 645, 648, 4, 31],⟨areaIndex (2,5,7),true,(197841/1000000)⟩⟩, .regular ⟨.polynomial 81,[649, 11, 648, 0, 573],⟨areaIndex (2,7,9),true,(94073/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[655, 636, 64, 62, 22],⟨areaIndex (1,3,9),true,(71833/500000)⟩⟩, .regular ⟨.polynomial 70,[666, 19, 662, 9, 15],⟨areaIndex (0,3,4),true,(22497/62500)⟩⟩,
   .regular ⟨.polynomial 47,[28, 632, 12, 634, 23],⟨areaIndex (0,5,8),true,(86993/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 633, 15, 635, 24],⟨areaIndex (2,5,8),true,(32821/200000)⟩⟩,
   .regular ⟨.polynomial 82,[28, 640, 656, 8, 25],⟨areaIndex (1,3,7),true,(157607/1000000)⟩⟩, .regular ⟨.polynomial 18,[654, 42, 17, 644, 44],⟨areaIndex (3,5,9),true,(143869/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[43, 23, 18, 667, 11, 3, 40],⟨areaIndex (0,8,9),true,(64407/200000)⟩⟩, .regular ⟨.polynomial 79,[639, 12, 637, 654, 47, 64, 41],⟨areaIndex (7,8,9),true,(51597/250000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 4, 26, 43, 669, 15, 42],⟨areaIndex (0,3,8),true,(308697/1000000)⟩⟩, .regular ⟨.polynomial 88,[665, 21, 648, 45, 8, 15, 583],⟨areaIndex (1,4,9),true,(341/800)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(341/800)⟩, ⟨areaIndex (0,3,8),true,(308697/1000000)⟩, ⟨areaIndex (7,8,9),true,(51597/250000)⟩,
   ⟨areaIndex (0,8,9),true,(64407/200000)⟩, ⟨areaIndex (3,5,9),true,(143869/1000000)⟩, ⟨areaIndex (1,3,7),true,(157607/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(32821/200000)⟩, ⟨areaIndex (0,5,8),true,(86993/500000)⟩, ⟨areaIndex (0,3,4),true,(22497/62500)⟩,
   ⟨areaIndex (1,3,9),true,(71833/500000)⟩, ⟨areaIndex (2,7,9),true,(94073/1000000)⟩, ⟨areaIndex (2,5,7),true,(197841/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 89,[68, 22, 65, 46, 0, 6, 44],⟨areaIndex (1,8,9),true,(345949/1000000)⟩⟩, .regular ⟨.polynomial 25,[682, 645, 666, 672, 680, 29, 638],⟨areaIndex (1,4,8),true,(53327/500000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 646, 19, 673, 47, 30, 639],⟨areaIndex (2,4,8),true,(91279/500000)⟩⟩, .regular ⟨.polynomial 86,[17, 674, 39, 31, 41, 647, 640],⟨areaIndex (4,7,8),true,(16289/125000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 644, 653, 10, 663, 648, 53],⟨areaIndex (3,5,8),true,(7103/62500)⟩⟩, .regular ⟨.polynomial 57,[23, 55, 657, 15, 21, 651, 589],⟨areaIndex (4,7,9),true,(239351/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 13, 1],⟨areaIndex (0,3,5),true,(596331/1000000)⟩⟩, .regular ⟨.polynomial 59,[678, 14, 651],⟨areaIndex (0,4,5),true,(179993/500000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 11, 648],⟨areaIndex (0,5,9),true,(589021/1000000)⟩⟩, .regular ⟨.polynomial 30,[21, 14, 669],⟨areaIndex (1,2,3),true,(367789/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[22, 672, 20],⟨areaIndex (1,2,9),true,(60851/200000)⟩⟩, .regular ⟨.polynomial 60,[9, 37, 655],⟨areaIndex (1,4,5),true,(38503/100000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(38503/100000)⟩, ⟨areaIndex (1,2,9),true,(60851/200000)⟩, ⟨areaIndex (1,2,3),true,(367789/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(589021/1000000)⟩, ⟨areaIndex (0,4,5),true,(179993/500000)⟩, ⟨areaIndex (0,3,5),true,(596331/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(239351/1000000)⟩, ⟨areaIndex (3,5,8),true,(7103/62500)⟩, ⟨areaIndex (4,7,8),true,(16289/125000)⟩,
   ⟨areaIndex (2,4,8),true,(91279/500000)⟩, ⟨areaIndex (1,4,8),true,(53327/500000)⟩, ⟨areaIndex (1,8,9),true,(345949/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 91,[38, 11, 652],⟨areaIndex (1,5,9),true,(24973/40000)⟩⟩, .regular ⟨.polynomial 76,[55, 19, 8],⟨areaIndex (2,3,5),true,(765507/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 20, 658],⟨areaIndex (2,4,5),true,(439663/1000000)⟩⟩, .regular ⟨.polynomial 62,[672, 25, 9],⟨areaIndex (2,4,9),true,(53303/125000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 55, 658],⟨areaIndex (3,5,7),true,(465219/1000000)⟩⟩, .regular ⟨.polynomial 33,[661, 13, 659],⟨areaIndex (4,5,7),true,(39539/125000)⟩⟩,
   .regular ⟨.polynomial 34,[660, 658, 20],⟨areaIndex (5,7,9),true,(98097/250000)⟩⟩, .regular ⟨.polynomial 65,[66],⟨areaIndex (2,5,9),false,(846553/1000000)⟩⟩,
   .support 35 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [2, 51] ⟨areaIndex (4,5,9),true,(77773/500000)⟩, .regular ⟨.polynomial 36,[11],⟨areaIndex (1,2,5),true,(367789/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14],⟨areaIndex (0,2,5),true,(179993/500000)⟩⟩, .regular ⟨.polynomial 39,[41],⟨areaIndex (2,4,5),false,(283711/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(283711/500000)⟩, ⟨areaIndex (0,2,5),true,(179993/500000)⟩, ⟨areaIndex (1,2,5),true,(367789/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(77773/500000)⟩, ⟨areaIndex (2,5,9),false,(846553/1000000)⟩, ⟨areaIndex (5,7,9),true,(98097/250000)⟩,
   ⟨areaIndex (4,5,7),true,(39539/125000)⟩, ⟨areaIndex (3,5,7),true,(465219/1000000)⟩, ⟨areaIndex (2,4,9),true,(53303/125000)⟩,
   ⟨areaIndex (2,4,5),true,(439663/1000000)⟩, ⟨areaIndex (2,3,5),true,(765507/1000000)⟩, ⟨areaIndex (1,5,9),true,(24973/40000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 39,[9],⟨areaIndex (2,3,4),false,(560337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[0, 54, 682, 685, 2, 18, 17],⟨areaIndex (0,5,7),true,(99803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 55, 683, 686, 4, 691, 14],⟨areaIndex (1,5,7),true,(211123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 56, 684, 687, 13, 12],⟨areaIndex (2,5,7),true,(200023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[3, 57, 685, 688, 8, 32, 7],⟨areaIndex (5,7,9),false,(128963/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[613, 12, 1, 689, 19, 7],⟨areaIndex (1,2,7),true,(5941/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[614, 13, 2, 690, 689, 52],⟨areaIndex (2,7,9),true,(94297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[2, 33, 671, 673, 5, 22],⟨areaIndex (0,5,8),true,(89081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[3, 34, 672, 674, 5, 19],⟨areaIndex (1,5,8),true,(4717/25000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(4717/25000)⟩, ⟨areaIndex (0,5,8),true,(89081/500000)⟩, ⟨areaIndex (2,7,9),true,(94297/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(5941/50000)⟩, ⟨areaIndex (5,7,9),false,(128963/250000)⟩, ⟨areaIndex (2,5,7),true,(200023/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(211123/500000)⟩, ⟨areaIndex (0,5,7),true,(99803/250000)⟩, ⟨areaIndex (2,3,4),false,(560337/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(596331/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(308697/1000000)⟩, ⟨areaIndex (0,4,5),true,(179993/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(89081/500000)⟩, ⟨areaIndex (0,5,9),true,(589021/1000000)⟩, ⟨areaIndex (1,2,7),true,(5941/50000)⟩,
   ⟨areaIndex (1,2,9),true,(60851/200000)⟩, ⟨areaIndex (1,5,8),true,(4717/25000)⟩, ⟨areaIndex (2,3,4),true,(216289/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(283711/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(53303/125000)⟩, ⟨areaIndex (2,5,9),true,(71963/100000)⟩, ⟨areaIndex (2,7,9),true,(94297/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(98097/250000)⟩]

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
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppppStage1
