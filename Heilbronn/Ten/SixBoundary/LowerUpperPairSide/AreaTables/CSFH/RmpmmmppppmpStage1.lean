module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((52693/200000),(655069/1000000)), ((63133/500000),(14289/40000)), ((433873/1000000),(331541/500000)), ((665657/1000000),(907/1000)), ((104501/250000),(621843/1000000)), ((423447/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((65001/125000),(74233/100000)), ((22451/100000),(86247/200000)), ((129207/500000),(473819/1000000)), ((258949/500000),(79121/100000)), ((56081/62500),(1)), ((63041/200000),(551919/1000000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(67810536919/125000000000)⟩, ⟨areaIndex (4,5,7),false,(125170077673/250000000000)⟩, ⟨areaIndex (3,5,7),false,(90891157/125000000)⟩,
   ⟨areaIndex (2,5,9),false,(805589752287/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(574885402611/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(314078469167/500000000000)⟩,
   ⟨areaIndex (2,3,9),false,(67006225593/200000000000)⟩, ⟨areaIndex (2,3,5),false,(959649811/1000000000)⟩, ⟨areaIndex (2,3,4),false,(580520183/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(471711302227/500000000000)⟩, ⟨areaIndex (1,4,9),false,(78177672371/100000000000)⟩, ⟨areaIndex (1,4,5),false,(621843/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(51707141253/100000000000)⟩, ⟨areaIndex (1,3,5),false,(494128631/500000000)⟩, ⟨areaIndex (1,3,4),false,(339768279067/500000000000)⟩,
   ⟨areaIndex (1,2,3),false,(30430757/62500000)⟩, ⟨areaIndex (0,2,9),false,(12206300001/20000000000)⟩, ⟨areaIndex (0,2,4),false,(130443393373/200000000000)⟩,
   ⟨areaIndex (0,2,3),false,(411059955671/500000000000)⟩, ⟨areaIndex (0,1,9),false,(6420446621/10000000000)⟩, ⟨areaIndex (0,1,4),false,(265284024321/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(29802602059/40000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(46824912581/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(21849810133/125000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(104501/250000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(363359503783/500000000000)⟩, ⟨areaIndex (2,3,4),true,(364369029023/1000000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(197011649029/500000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(93334290443/250000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(31286064507/40000000000)⟩, ⟨areaIndex (1,3,4),true,(201383237/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(44077789897/125000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(423477710039/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(27372828101/62500000000)⟩,
   ⟨areaIndex (0,1,8),true,(12526160211/125000000000)⟩, ⟨areaIndex (0,1,7),true,(24617641569/200000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) true false
      [((1),[8, 13]), ((-1),[5, 8]), ((-1),[9, 12]), ((1),[5, 12])] (67810536919/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (125170077673/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (90891157/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (805589752287/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (574885402611/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (314078469167/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (67006225593/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959649811/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (580520183/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (471711302227/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (78177672371/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (621843/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (51707141253/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494128631/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (339768279067/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (30430757/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (12206300001/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (130443393373/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (411059955671/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (6420446621/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (265284024321/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (29802602059/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (46824912581/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (21849810133/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (104501/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (363359503783/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (364369029023/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (197011649029/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (93334290443/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (31286064507/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (201383237/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (44077789897/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (423477710039/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (27372828101/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (12526160211/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (24617641569/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 1 2 5 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 5 1 3 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 8 1 3 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 4 3 5 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 4 5 7 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 4 0 1 7 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 4 1 5 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 5 1 3 4 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 7 0 1 4 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 8 1 3 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 8 1 4 7 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 1 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,1,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,1,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,5,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,3,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,7,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (3,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (5,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-1),[(1,3,9),(0,1,9)]), ((1156/625),[(1,3,9)]), ((-1156/625),[(0,3,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,3,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,3,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,5,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,3,4) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (4,5,7) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 5 0 3 8 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 4 8 1 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 8 1 3 5 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 7 8 1 2 3 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 7 9 2 3 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,4,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,4,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,7,8,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (4,5,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((249839117987/250000000000),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms70 : SignedPoly := [((-1),[(1,2,5),(1,5,8)]), ((-1023/1000),[(1,2,5)]), ((1023/1000),[(1,2,8)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 7) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation71 : Relation := .fan (0,4,9) 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (0,5,9) 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (1,4,9) 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .fan (1,8,9) 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (3,5,7) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 0 8 1 3 4 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 1 7 0 3 4 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 2 7 0 1 3 4

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,2,4,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 2 7 1 3 4 5

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 7 8 1 2 5 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (2,4,7,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def terms91 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause91 : Clause := [(terms91.index facts).getD []]

theorem clause91_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause91).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms91 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms91,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation92 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨5,0,1,7,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 0 8 1 2 3 4

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (1,4,8,9)

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (2,4,5,8)

def clause96 : Clause := [(relation96.index facts true).getD []]

def terms97 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms97 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation98 : Relation := .fan (2,4,5) 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .fan (5,7,9) 8

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (1,2,3,7)

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .fan (2,3,5) 8

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 7 8 1 2 4 5

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .affine (2,3,5,8)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .fan (1,5,9) 8

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 1 8 2 3 4 5

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 2 4 5 7 8 9

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (1,3,5,7)

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .fan (1,3,5) 8

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 5 8 3 4 7 9

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .affine (1,3,5,8)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .affine (1,3,5,9)

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .affine (1,3,7,8)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (1,3,8,9)

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .affine (1,4,5,7)

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .affine (2,3,7,8)

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .affine (2,5,7,9)

def clause121 : Clause := [(relation121.index facts true).getD []]

def terms122 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause122 : Clause := [(terms122.index facts).getD []]

theorem clause122_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause122).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms122 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms122,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation123 : Relation := .fan (2,3,8) 7

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .fan (2,5,9) 7

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .fan (2,8,9) 7

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause130 : Clause := [(relation130.index facts false).getD []]

def relation131 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause132 : Clause := [(relation132.index facts false).getD []]

def relation133 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause136 : Clause := [(relation136.index facts false).getD []]

def relation137 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause139 : Clause := [(relation139.index facts false).getD []]

def relation140 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause140 : Clause := [(relation140.index facts true).getD []]

def relation141 : Relation := .six 1 2 4 5 7 8

def clause141 : Clause := [(relation141.index facts true).getD []]

def relation142 : Relation := .six 1 3 5 7 8 9

def clause142 : Clause := [(relation142.index facts true).getD []]

def relation143 : Relation := .six 1 5 2 3 4 7

def clause143 : Clause := [(relation143.index facts false).getD []]

def relation144 : Relation := .six 1 5 2 4 7 9

def clause144 : Clause := [(relation144.index facts false).getD []]

def relation145 : Relation := .six 1 7 2 3 4 5

def clause145 : Clause := [(relation145.index facts false).getD []]

def relation146 : Relation := .six 1 9 2 3 4 5

def clause146 : Clause := [(relation146.index facts false).getD []]

def relation147 : Relation := .six 2 4 3 5 7 8

def clause147 : Clause := [(relation147.index facts false).getD []]

def relation148 : Relation := .six 2 5 1 3 4 8

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .six 2 5 1 3 7 8

def clause149 : Clause := [(relation149.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hbox hs,
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   clause91_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   clause97_holds S hs,
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   clause122_holds S hs,
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[63, 57, 44],⟨areaIndex (0,1,4),true,(286209/1000000)⟩⟩, .regular ⟨.polynomial 0,[21, 58, 45],⟨areaIndex (0,1,8),false,(344569/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[66, 55, 43],⟨areaIndex (0,1,9),true,(9659/31250)⟩⟩, .regular ⟨.polynomial 2,[14, 47, 29],⟨areaIndex (1,5,8),false,(435843/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 40, 37],⟨areaIndex (4,7,9),false,(194443/500000)⟩⟩, .regular ⟨.polynomial 4,[71, 53, 70, 57, 26],⟨areaIndex (1,2,5),true,(66227/500000)⟩⟩,
   .regular ⟨.polynomial 5,[55, 47, 53, 49, 18],⟨areaIndex (1,4,7),true,(143309/1000000)⟩⟩, .regular ⟨.polynomial 6,[55, 48, 54, 49, 19],⟨areaIndex (1,5,7),true,(265499/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[74, 48, 69, 60, 26],⟨areaIndex (1,2,4),true,(46233/250000)⟩⟩, .regular ⟨.polynomial 8,[71, 45, 70, 47, 17],⟨areaIndex (0,2,7),true,(34501/250000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 46, 48, 47, 18],⟨areaIndex (2,5,7),true,(36677/200000)⟩⟩, .regular ⟨.polynomial 10,[59, 49, 58, 50, 26],⟨areaIndex (3,5,7),true,(57641/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(57641/200000)⟩, ⟨areaIndex (2,5,7),true,(36677/200000)⟩, ⟨areaIndex (0,2,7),true,(34501/250000)⟩,
   ⟨areaIndex (1,2,4),true,(46233/250000)⟩, ⟨areaIndex (1,5,7),true,(265499/1000000)⟩, ⟨areaIndex (1,4,7),true,(143309/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(66227/500000)⟩, ⟨areaIndex (4,7,9),false,(194443/500000)⟩, ⟨areaIndex (1,5,8),false,(435843/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(9659/31250)⟩, ⟨areaIndex (0,1,8),false,(344569/1000000)⟩, ⟨areaIndex (0,1,4),true,(286209/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[60, 41, 58, 43, 26],⟨areaIndex (3,5,9),true,(145227/1000000)⟩⟩, .regular ⟨.polynomial 12,[73, 57, 70, 62, 33],⟨areaIndex (3,4,8),true,(59751/500000)⟩⟩,
   .regular ⟨.polynomial 13,[79, 49, 68, 8, 23],⟨areaIndex (0,2,5),true,(107583/1000000)⟩⟩, .regular ⟨.polynomial 14,[63, 39, 7, 43, 17],⟨areaIndex (1,5,8),true,(66997/500000)⟩⟩,
   .regular ⟨.polynomial 15,[64, 38, 0, 3, 25],⟨areaIndex (3,5,8),true,(1527/15625)⟩⟩, .regular ⟨.polynomial 16,[56, 41, 6, 0, 19],⟨areaIndex (2,5,8),true,(58797/500000)⟩⟩,
   .regular ⟨.polynomial 17,[57, 40, 0, 5, 21],⟨areaIndex (3,5,8),true,(52547/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 41, 54, 43, 19],⟨areaIndex (2,5,8),true,(150413/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 49, 76, 66, 30],⟨areaIndex (0,3,9),true,(40653/250000)⟩⟩, .regular ⟨.polynomial 20,[71, 44, 62, 56, 30],⟨areaIndex (2,7,9),true,(19183/200000)⟩⟩,
   .regular ⟨.polynomial 21,[68, 47, 64, 51, 32],⟨areaIndex (3,5,9),true,(149401/1000000)⟩⟩, .regular ⟨.polynomial 22,[69, 46, 64, 0, 32],⟨areaIndex (3,7,9),true,(24309/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(24309/250000)⟩, ⟨areaIndex (3,5,9),true,(149401/1000000)⟩, ⟨areaIndex (2,7,9),true,(19183/200000)⟩,
   ⟨areaIndex (0,3,9),true,(40653/250000)⟩, ⟨areaIndex (2,5,8),true,(150413/1000000)⟩, ⟨areaIndex (3,5,8),true,(52547/500000)⟩,
   ⟨areaIndex (2,5,8),true,(58797/500000)⟩, ⟨areaIndex (3,5,8),true,(1527/15625)⟩, ⟨areaIndex (1,5,8),true,(66997/500000)⟩,
   ⟨areaIndex (0,2,5),true,(107583/1000000)⟩, ⟨areaIndex (3,4,8),true,(59751/500000)⟩, ⟨areaIndex (3,5,9),true,(145227/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[4, 21, 46, 90, 56, 89, 27],⟨areaIndex (0,1,8),true,(20131/200000)⟩⟩, .regular ⟨.polynomial 24,[72, 79, 1, 90, 66, 84, 37],⟨areaIndex (0,5,7),true,(2357/20000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 1, 68, 84, 72, 81, 39],⟨areaIndex (0,8,9),true,(5339/50000)⟩⟩, .regular ⟨.polynomial 26,[15, 71, 51, 76, 8, 20, 38],⟨areaIndex (3,7,8),true,(63779/500000)⟩⟩,
   .regular ⟨.polynomial 27,[52, 71, 50, 21, 51, 72, 39],⟨areaIndex (7,8,9),true,(61043/500000)⟩⟩, .regular ⟨.polynomial 28,[70, 90, 82, 20, 26, 65, 33],⟨areaIndex (0,1,7),true,(18553/125000)⟩⟩,
   .regular ⟨.polynomial 29,[53, 21, 71, 67, 72, 66, 34],⟨areaIndex (1,5,7),true,(6741/25000)⟩⟩, .regular ⟨.polynomial 30,[80, 66, 60, 25, 77, 68, 38],⟨areaIndex (1,4,9),true,(85127/200000)⟩⟩,
   .regular ⟨.polynomial 31,[84, 59, 80, 68, 26, 62, 39],⟨areaIndex (1,4,7),true,(90519/500000)⟩⟩, .regular ⟨.polynomial 32,[32, 57, 77, 7, 90, 2, 34],⟨areaIndex (0,1,8),true,(125137/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[81, 56, 75, 15, 80, 58, 30],⟨areaIndex (3,7,9),true,(50901/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 57, 76, 61, 3, 59, 30],⟨areaIndex (1,5,8),true,(167323/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(167323/1000000)⟩, ⟨areaIndex (3,7,9),true,(50901/500000)⟩, ⟨areaIndex (0,1,8),true,(125137/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(90519/500000)⟩, ⟨areaIndex (1,4,9),true,(85127/200000)⟩, ⟨areaIndex (1,5,7),true,(6741/25000)⟩,
   ⟨areaIndex (0,1,7),true,(18553/125000)⟩, ⟨areaIndex (7,8,9),true,(61043/500000)⟩, ⟨areaIndex (3,7,8),true,(63779/500000)⟩,
   ⟨areaIndex (0,8,9),true,(5339/50000)⟩, ⟨areaIndex (0,5,7),true,(2357/20000)⟩, ⟨areaIndex (0,1,8),true,(20131/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[85, 59, 67, 77, 81, 1, 49],⟨areaIndex (4,7,9),true,(40229/250000)⟩⟩, .regular ⟨.polynomial 36,[3, 94, 81],⟨areaIndex (0,1,4),true,(311137/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 91, 79],⟨areaIndex (0,1,9),true,(41803/125000)⟩⟩, .regular ⟨.polynomial 38,[97, 96, 25],⟨areaIndex (0,3,4),true,(152751/500000)⟩⟩,
   .regular ⟨.polynomial 39,[98, 95, 21],⟨areaIndex (0,3,5),true,(145547/500000)⟩⟩, .regular ⟨.polynomial 40,[96, 14, 63],⟨areaIndex (0,5,9),true,(14639/50000)⟩⟩,
   .regular ⟨.polynomial 41,[89, 83, 7],⟨areaIndex (1,3,9),true,(143901/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 84, 6],⟨areaIndex (1,4,9),true,(217477/500000)⟩⟩,
   .regular ⟨.polynomial 43,[78, 22, 15],⟨areaIndex (2,8,9),true,(311001/1000000)⟩⟩, .regular ⟨.polynomial 44,[26, 17, 69],⟨areaIndex (3,5,7),true,(81413/250000)⟩⟩,
   .regular ⟨.polynomial 45,[70, 68, 17],⟨areaIndex (5,7,9),true,(154043/500000)⟩⟩, .regular ⟨.polynomial 46,[82],⟨areaIndex (4,5,9),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (5,7,9),true,(154043/500000)⟩, ⟨areaIndex (3,5,7),true,(81413/250000)⟩,
   ⟨areaIndex (2,8,9),true,(311001/1000000)⟩, ⟨areaIndex (1,4,9),true,(217477/500000)⟩, ⟨areaIndex (1,3,9),true,(143901/500000)⟩,
   ⟨areaIndex (0,5,9),true,(14639/50000)⟩, ⟨areaIndex (0,3,5),true,(145547/500000)⟩, ⟨areaIndex (0,3,4),true,(152751/500000)⟩,
   ⟨areaIndex (0,1,9),true,(41803/125000)⟩, ⟨areaIndex (0,1,4),true,(311137/1000000)⟩, ⟨areaIndex (4,7,9),true,(40229/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[100],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 48,[80],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[70, 94, 107, 16, 116, 67],⟨areaIndex (0,2,8),false,(40727/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[71, 95, 108, 17, 116, 62],⟨areaIndex (1,5,8),false,(48443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[72, 96, 109, 18, 12, 101],⟨areaIndex (3,4,8),true,(31037/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[73, 97, 110, 19, 32, 10, 82],⟨areaIndex (3,8,9),true,(139347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[74, 98, 111, 20, 110, 10],⟨areaIndex (4,8,9),true,(138049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[67, 20, 96, 102, 120, 14, 13],⟨areaIndex (0,5,7),true,(164561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[68, 21, 97, 103, 100, 3, 1],⟨areaIndex (4,7,8),true,(6669/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[68, 83, 21, 101, 108, 93, 46],⟨areaIndex (2,7,8),true,(106517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[69, 84, 22, 102, 105, 88, 12],⟨areaIndex (3,7,8),true,(37451/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[68, 12, 100, 28, 109, 94],⟨areaIndex (2,7,9),true,(49391/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(49391/500000)⟩, ⟨areaIndex (3,7,8),true,(37451/250000)⟩, ⟨areaIndex (2,7,8),true,(106517/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6669/62500)⟩, ⟨areaIndex (0,5,7),true,(164561/1000000)⟩, ⟨areaIndex (4,8,9),true,(138049/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(139347/1000000)⟩, ⟨areaIndex (3,4,8),true,(31037/250000)⟩, ⟨areaIndex (1,5,8),false,(48443/125000)⟩,
   ⟨areaIndex (0,2,8),false,(40727/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[69, 13, 101, 29, 109, 91, 89],⟨areaIndex (3,4,7),true,(194157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[70, 14, 102, 30, 18, 38],⟨areaIndex (3,7,9),true,(13589/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[70, 1, 98, 100, 13, 110, 107],⟨areaIndex (1,5,7),true,(187359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[71, 2, 99, 101, 13, 94],⟨areaIndex (3,5,7),false,(601497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[72, 3, 100, 102, 68, 93],⟨areaIndex (4,7,9),false,(375793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[73, 4, 101, 103, 68, 42, 90],⟨areaIndex (5,7,9),false,(246769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[70, 29, 6, 102, 132, 28, 27],⟨areaIndex (0,1,7),true,(169537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[71, 30, 7, 103, 104, 102],⟨areaIndex (2,5,7),true,(92047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[72, 31, 8, 104, 73, 20],⟨areaIndex (4,5,7),false,(234053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[72, 22, 9, 1, 109, 100, 98],⟨areaIndex (3,4,7),true,(196781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[73, 92, 25, 50, 110, 101, 99],⟨areaIndex (3,4,8),true,(124327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 95, 14, 97, 132, 56, 61],⟨areaIndex (0,2,8),true,(88193/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(88193/500000)⟩, ⟨areaIndex (3,4,8),true,(124327/1000000)⟩, ⟨areaIndex (3,4,7),true,(196781/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(234053/500000)⟩, ⟨areaIndex (2,5,7),true,(92047/500000)⟩, ⟨areaIndex (0,1,7),true,(169537/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(246769/500000)⟩, ⟨areaIndex (4,7,9),false,(375793/1000000)⟩, ⟨areaIndex (3,5,7),false,(601497/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(187359/500000)⟩, ⟨areaIndex (3,7,9),true,(13589/125000)⟩, ⟨areaIndex (3,4,7),true,(194157/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,0,1, false⟩,[6, 43, 94, 96, 137, 5, 33],⟨areaIndex (0,1,8),true,(30583/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[7, 44, 95, 97, 10, 115],⟨areaIndex (1,5,8),true,(25173/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[8, 45, 96, 98, 6, 109],⟨areaIndex (2,5,8),true,(165463/1000000)⟩⟩, .support 49 ⟨areaIndex (1,3,9), areaIndex (0,1,9), areaIndex (0,3,9), (1156/625)⟩ [32, 94] ⟨areaIndex (0,3,9),true,(93949/500000)⟩,
   .regular ⟨.polynomial 50,[18, 100],⟨areaIndex (2,5,9),true,(706367/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 134, 121],⟨areaIndex (0,1,4),true,(67783/200000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 131, 119],⟨areaIndex (0,1,9),true,(355537/1000000)⟩⟩, .regular ⟨.polynomial 51,[137, 136, 8],⟨areaIndex (0,3,4),true,(310327/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[127, 121, 18],⟨areaIndex (1,3,9),true,(36839/125000)⟩⟩, .regular ⟨.polynomial 2,[125, 7, 107],⟨areaIndex (1,4,5),true,(48423/125000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 123, 35],⟨areaIndex (1,5,9),true,(193951/250000)⟩⟩, .regular ⟨.polynomial 53,[92, 20, 124],⟨areaIndex (5,7,9),false,(95141/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(95141/200000)⟩, ⟨areaIndex (1,5,9),true,(193951/250000)⟩, ⟨areaIndex (1,4,5),true,(48423/125000)⟩,
   ⟨areaIndex (1,3,9),true,(36839/125000)⟩, ⟨areaIndex (0,3,4),true,(310327/1000000)⟩, ⟨areaIndex (0,1,9),true,(355537/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(67783/200000)⟩, ⟨areaIndex (2,5,9),true,(706367/1000000)⟩, ⟨areaIndex (0,3,9),true,(93949/500000)⟩,
   ⟨areaIndex (2,5,8),true,(165463/1000000)⟩, ⟨areaIndex (1,5,8),true,(25173/125000)⟩, ⟨areaIndex (0,1,8),true,(30583/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[122, 120, 14],⟨areaIndex (2,3,4),true,(382781/1000000)⟩⟩, .regular ⟨.polynomial 55,[111, 28, 109],⟨areaIndex (4,5,7),true,(9147/31250)⟩⟩,
   .regular ⟨.polynomial 56,[135, 23, 133, 4, 99],⟨areaIndex (1,4,7),true,(189171/1000000)⟩⟩, .regular ⟨.polynomial 57,[124, 27, 123, 10, 91],⟨areaIndex (2,5,7),true,(37219/200000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 132, 145, 137, 108],⟨areaIndex (3,4,8),true,(124993/1000000)⟩⟩, .regular ⟨.polynomial 13,[154, 12, 47, 40, 98],⟨areaIndex (0,2,5),true,(19527/125000)⟩⟩,
   .regular ⟨.polynomial 58,[27, 112, 7, 114, 6],⟨areaIndex (1,5,8),true,(112463/500000)⟩⟩, .regular ⟨.polynomial 17,[130, 113, 16, 68, 94],⟨areaIndex (3,5,8),true,(5729/50000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 114, 15, 116, 8],⟨areaIndex (2,5,8),true,(6979/40000)⟩⟩, .regular ⟨.polynomial 59,[7, 115, 118, 117, 9],⟨areaIndex (4,5,8),true,(1173/12500)⟩⟩,
   .regular ⟨.polynomial 20,[144, 47, 135, 17, 103],⟨areaIndex (2,7,9),true,(100001/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 120, 12, 124, 105],⟨areaIndex (3,5,9),true,(162897/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(162897/1000000)⟩, ⟨areaIndex (2,7,9),true,(100001/1000000)⟩, ⟨areaIndex (4,5,8),true,(1173/12500)⟩,
   ⟨areaIndex (2,5,8),true,(6979/40000)⟩, ⟨areaIndex (3,5,8),true,(5729/50000)⟩, ⟨areaIndex (1,5,8),true,(112463/500000)⟩,
   ⟨areaIndex (0,2,5),true,(19527/125000)⟩, ⟨areaIndex (3,4,8),true,(124993/1000000)⟩, ⟨areaIndex (2,5,7),true,(37219/200000)⟩,
   ⟨areaIndex (1,4,7),true,(189171/1000000)⟩, ⟨areaIndex (4,5,7),true,(9147/31250)⟩, ⟨areaIndex (2,3,4),true,(382781/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[120, 52, 118, 9, 49, 140, 107],⟨areaIndex (7,8,9),true,(139417/1000000)⟩⟩, .regular ⟨.polynomial 60,[155, 20, 43, 7, 21, 4, 47],⟨areaIndex (0,8,9),true,(132573/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[150, 12, 146, 134, 49, 28, 48],⟨areaIndex (1,4,7),true,(230767/1000000)⟩⟩, .regular ⟨.polynomial 61,[151, 5, 138, 143, 50, 10, 112],⟨areaIndex (2,4,8),true,(130167/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[4, 144, 17, 11, 19, 6, 113],⟨areaIndex (4,8,9),true,(35359/250000)⟩⟩, .regular ⟨.polynomial 32,[23, 125, 145, 45, 158, 38, 32],⟨areaIndex (0,1,8),true,(174473/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[149, 124, 143, 10, 21, 126, 50],⟨areaIndex (3,7,9),true,(15067/125000)⟩⟩, .regular ⟨.polynomial 63,[155, 127, 151, 45, 54, 44, 53],⟨areaIndex (1,7,8),true,(166543/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 57, 135, 9, 141, 1, 54],⟨areaIndex (4,7,9),true,(7833/40000)⟩⟩, .regular ⟨.polynomial 36,[3, 162, 149],⟨areaIndex (0,1,4),true,(360473/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[164, 163, 17],⟨areaIndex (0,3,4),true,(310993/1000000)⟩⟩, .regular ⟨.polynomial 39,[165, 162, 15],⟨areaIndex (0,3,5),true,(15029/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(15029/50000)⟩, ⟨areaIndex (0,3,4),true,(310993/1000000)⟩, ⟨areaIndex (0,1,4),true,(360473/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(7833/40000)⟩, ⟨areaIndex (1,7,8),true,(166543/1000000)⟩, ⟨areaIndex (3,7,9),true,(15067/125000)⟩,
   ⟨areaIndex (0,1,8),true,(174473/1000000)⟩, ⟨areaIndex (4,8,9),true,(35359/250000)⟩, ⟨areaIndex (2,4,8),true,(130167/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(230767/1000000)⟩, ⟨areaIndex (0,8,9),true,(132573/1000000)⟩, ⟨areaIndex (7,8,9),true,(139417/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 65,[165, 10, 7],⟨areaIndex (0,4,9),true,(367009/1000000)⟩⟩, .regular ⟨.polynomial 40,[164, 11, 131],⟨areaIndex (0,5,9),true,(318573/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[157, 151, 7],⟨areaIndex (1,3,9),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 66,[155, 20, 17],⟨areaIndex (1,4,5),true,(205883/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 153, 7],⟨areaIndex (1,4,9),true,(64949/125000)⟩⟩, .regular ⟨.polynomial 67,[9, 154, 16],⟨areaIndex (1,8,9),true,(4987/12500)⟩⟩,
   .regular ⟨.polynomial 43,[56, 19, 17],⟨areaIndex (2,8,9),true,(69187/200000)⟩⟩, .regular ⟨.polynomial 44,[23, 56, 139],⟨areaIndex (3,5,7),true,(44673/125000)⟩⟩,
   .regular ⟨.polynomial 68,[22, 59, 140],⟨areaIndex (4,5,7),true,(36693/125000)⟩⟩, .regular ⟨.polynomial 45,[141, 139, 20],⟨areaIndex (5,7,9),true,(325417/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[12],⟨areaIndex (1,3,4),false,(159721/250000)⟩⟩, .regular ⟨.polynomial 46,[42],⟨areaIndex (4,5,9),false,(293633/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(293633/1000000)⟩, ⟨areaIndex (1,3,4),false,(159721/250000)⟩, ⟨areaIndex (5,7,9),true,(325417/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(36693/125000)⟩, ⟨areaIndex (3,5,7),true,(44673/125000)⟩, ⟨areaIndex (2,8,9),true,(69187/200000)⟩,
   ⟨areaIndex (1,8,9),true,(4987/12500)⟩, ⟨areaIndex (1,4,9),true,(64949/125000)⟩, ⟨areaIndex (1,4,5),true,(205883/500000)⟩,
   ⟨areaIndex (1,3,9),true,(38317/125000)⟩, ⟨areaIndex (0,5,9),true,(318573/1000000)⟩, ⟨areaIndex (0,4,9),true,(367009/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 70 ⟨areaIndex (1,2,5), areaIndex (1,5,8), areaIndex (1,2,8), (1023/1000)⟩ [71, 68] ⟨areaIndex (1,2,8),true,(86653/500000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[141, 165, 178, 19, 14, 170],⟨areaIndex (3,4,8),true,(12511/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[142, 166, 179, 20, 46, 11, 151],⟨areaIndex (3,8,9),true,(147063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[143, 167, 180, 21, 14, 10],⟨areaIndex (4,8,9),true,(77703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[141, 24, 181, 52, 140, 128],⟨areaIndex (2,8,9),false,(513709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[137, 22, 166, 172, 190, 17, 15],⟨areaIndex (0,5,7),true,(85453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[138, 23, 167, 173, 170, 4, 2],⟨areaIndex (4,7,8),true,(109999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[138, 33, 36, 171, 179, 42, 166],⟨areaIndex (2,3,8),true,(383497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[139, 34, 37, 172, 179, 164, 40],⟨areaIndex (2,7,8),true,(53461/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[140, 35, 38, 173, 176, 59, 13],⟨areaIndex (3,7,8),true,(85039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[139, 12, 171, 67, 18, 140],⟨areaIndex (1,4,7),false,(394461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[140, 13, 172, 68, 140],⟨areaIndex (1,5,7),false,(262503/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(262503/500000)⟩, ⟨areaIndex (1,4,7),false,(394461/1000000)⟩, ⟨areaIndex (3,7,8),true,(85039/500000)⟩,
   ⟨areaIndex (2,7,8),true,(53461/500000)⟩, ⟨areaIndex (2,3,8),true,(383497/1000000)⟩, ⟨areaIndex (4,7,8),true,(109999/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(85453/500000)⟩, ⟨areaIndex (2,8,9),false,(513709/1000000)⟩, ⟨areaIndex (4,8,9),true,(77703/500000)⟩,
   ⟨areaIndex (3,8,9),true,(147063/1000000)⟩, ⟨areaIndex (3,4,8),true,(12511/100000)⟩, ⟨areaIndex (1,2,8),true,(86653/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[141, 14, 173, 69, 182, 55],⟨areaIndex (2,7,9),true,(10171/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[142, 15, 174, 70, 22, 37],⟨areaIndex (3,7,9),true,(1903/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,5, true⟩,[143, 16, 175, 71, 145, 14],⟨areaIndex (4,5,7),false,(215091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[144, 17, 176, 72, 22, 160],⟨areaIndex (4,7,9),true,(197687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[140, 0, 3, 172, 202, 30, 57],⟨areaIndex (0,1,7),true,(22849/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[141, 1, 4, 173, 88, 25, 54],⟨areaIndex (1,5,7),true,(382857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[142, 2, 5, 174, 17, 182, 24],⟨areaIndex (1,7,8),true,(17011/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[143, 3, 6, 175, 176, 62],⟨areaIndex (2,5,7),true,(2941/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[143, 22, 7, 0, 55, 171, 169],⟨areaIndex (3,4,7),true,(26257/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[144, 163, 26, 48, 56, 172, 170],⟨areaIndex (3,4,8),true,(126453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[145, 164, 27, 49, 181, 46],⟨areaIndex (3,5,8),true,(4767/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[8, 167, 16, 49, 204, 53, 133],⟨areaIndex (0,2,8),true,(25547/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(25547/125000)⟩, ⟨areaIndex (3,5,8),true,(4767/40000)⟩, ⟨areaIndex (3,4,8),true,(126453/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26257/125000)⟩, ⟨areaIndex (2,5,7),true,(2941/15625)⟩, ⟨areaIndex (1,7,8),true,(17011/100000)⟩,
   ⟨areaIndex (1,5,7),true,(382857/1000000)⟩, ⟨areaIndex (0,1,7),true,(22849/125000)⟩, ⟨areaIndex (4,7,9),true,(197687/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(215091/500000)⟩, ⟨areaIndex (3,7,9),true,(1903/15625)⟩, ⟨areaIndex (2,7,9),true,(10171/100000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[9, 168, 17, 50, 24, 79],⟨areaIndex (4,8,9),false,(273543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[61, 48, 167, 169, 19, 35],⟨areaIndex (0,5,8),true,(23923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,5, false⟩,[62, 49, 168, 170, 29, 171],⟨areaIndex (4,5,8),true,(23501/250000)⟩⟩, .regular ⟨.polynomial 50,[18, 171],⟨areaIndex (2,5,9),true,(176693/250000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 201, 189],⟨areaIndex (0,1,9),true,(46099/125000)⟩⟩, .regular ⟨.polynomial 51,[207, 206, 7],⟨areaIndex (0,3,4),true,(312453/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[207, 52, 26],⟨areaIndex (0,4,9),true,(380979/1000000)⟩⟩, .regular ⟨.polynomial 72,[5, 53, 173],⟨areaIndex (0,5,9),true,(64253/200000)⟩⟩,
   .regular ⟨.polynomial 52,[199, 193, 18],⟨areaIndex (1,3,9),true,(19237/62500)⟩⟩, .regular ⟨.polynomial 73,[54, 194, 17],⟨areaIndex (1,4,9),true,(260727/500000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 195, 36],⟨areaIndex (1,5,9),true,(400637/500000)⟩⟩, .regular ⟨.polynomial 53,[164, 17, 196],⟨areaIndex (5,7,9),false,(233783/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(233783/500000)⟩, ⟨areaIndex (1,5,9),true,(400637/500000)⟩, ⟨areaIndex (1,4,9),true,(260727/500000)⟩,
   ⟨areaIndex (1,3,9),true,(19237/62500)⟩, ⟨areaIndex (0,5,9),true,(64253/200000)⟩, ⟨areaIndex (0,4,9),true,(380979/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(312453/1000000)⟩, ⟨areaIndex (0,1,9),true,(46099/125000)⟩, ⟨areaIndex (2,5,9),true,(176693/250000)⟩,
   ⟨areaIndex (4,5,8),true,(23501/250000)⟩, ⟨areaIndex (0,5,8),true,(23923/250000)⟩, ⟨areaIndex (4,8,9),false,(273543/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 74,[17, 197, 59],⟨areaIndex (1,8,9),true,(402527/1000000)⟩⟩, .regular ⟨.polynomial 54,[195, 193, 16],⟨areaIndex (2,3,4),true,(49507/125000)⟩⟩,
   .regular ⟨.polynomial 75,[15, 28, 182],⟨areaIndex (3,5,7),true,(382253/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 32, 183],⟨areaIndex (4,5,7),true,(297003/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[225, 7, 11, 208, 169],⟨areaIndex (0,1,3),true,(336091/1000000)⟩⟩, .regular ⟨.polynomial 57,[198, 28, 197, 13, 165],⟨areaIndex (2,5,7),true,(188289/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[219, 8, 11, 206, 182],⟨areaIndex (4,8,9),true,(158181/1000000)⟩⟩, .regular ⟨.polynomial 13,[228, 15, 11, 114, 172],⟨areaIndex (0,2,5),true,(164679/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[38, 186, 12, 188, 8],⟨areaIndex (0,5,8),true,(97893/1000000)⟩⟩, .regular ⟨.polynomial 58,[27, 187, 10, 189, 9],⟨areaIndex (1,5,8),true,(117763/500000)⟩⟩,
   .regular ⟨.polynomial 79,[116, 46, 18, 197, 203],⟨areaIndex (3,5,9),false,(479889/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 189, 19, 191, 11],⟨areaIndex (2,5,8),true,(178029/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(178029/1000000)⟩, ⟨areaIndex (3,5,9),false,(479889/1000000)⟩, ⟨areaIndex (1,5,8),true,(117763/500000)⟩,
   ⟨areaIndex (0,5,8),true,(97893/1000000)⟩, ⟨areaIndex (0,2,5),true,(164679/1000000)⟩, ⟨areaIndex (4,8,9),true,(158181/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(188289/1000000)⟩, ⟨areaIndex (0,1,3),true,(336091/1000000)⟩, ⟨areaIndex (4,5,7),true,(297003/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(382253/1000000)⟩, ⟨areaIndex (2,3,4),true,(49507/125000)⟩, ⟨areaIndex (1,8,9),true,(402527/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 59,[8, 190, 193, 192, 12],⟨areaIndex (4,5,8),true,(12041/125000)⟩⟩, .regular ⟨.polynomial 80,[216, 51, 210, 10, 37],⟨areaIndex (3,7,9),true,(125357/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[227, 13, 72, 214, 25],⟨areaIndex (0,1,8),true,(45481/250000)⟩⟩, .regular ⟨.polynomial 82,[43, 193, 3, 48, 46],⟨areaIndex (3,5,8),true,(15049/125000)⟩⟩,
   .regular ⟨.polynomial 20,[222, 54, 213, 24, 181],⟨areaIndex (2,7,9),true,(407/4000)⟩⟩, .regular ⟨.polynomial 21,[20, 198, 18, 202, 183],⟨areaIndex (3,5,9),true,(8453/50000)⟩⟩,
   .regular ⟨.polynomial 83,[203, 3, 20, 232, 21, 231, 55],⟨areaIndex (0,8,9),true,(18399/125000)⟩⟩, .regular ⟨.polynomial 27,[199, 21, 197, 76, 57, 219, 186],⟨areaIndex (7,8,9),true,(80583/500000)⟩⟩,
   .regular ⟨.polynomial 84,[26, 217, 205, 39, 25, 223, 45],⟨areaIndex (0,3,9),true,(103291/500000)⟩⟩, .regular ⟨.polynomial 85,[16, 213, 27, 228, 71, 215, 58],⟨areaIndex (0,2,7),true,(73439/500000)⟩⟩,
   .regular ⟨.polynomial 31,[230, 18, 226, 214, 129, 37, 128],⟨areaIndex (1,4,7),true,(236173/1000000)⟩⟩, .regular ⟨.polynomial 61,[231, 10, 218, 223, 130, 37, 192],⟨areaIndex (2,4,8),true,(65641/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(65641/500000)⟩, ⟨areaIndex (1,4,7),true,(236173/1000000)⟩, ⟨areaIndex (0,2,7),true,(73439/500000)⟩,
   ⟨areaIndex (0,3,9),true,(103291/500000)⟩, ⟨areaIndex (7,8,9),true,(80583/500000)⟩, ⟨areaIndex (0,8,9),true,(18399/125000)⟩,
   ⟨areaIndex (3,5,9),true,(8453/50000)⟩, ⟨areaIndex (2,7,9),true,(407/4000)⟩, ⟨areaIndex (3,5,8),true,(15049/125000)⟩,
   ⟨areaIndex (0,1,8),true,(45481/250000)⟩, ⟨areaIndex (3,7,9),true,(125357/1000000)⟩, ⟨areaIndex (4,5,8),true,(12041/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[74, 204, 224, 54, 237, 42, 45],⟨areaIndex (0,1,8),true,(98823/500000)⟩⟩, .regular ⟨.polynomial 63,[233, 205, 229, 52, 132, 51, 131],⟨areaIndex (1,7,8),true,(21641/125000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 64, 213, 9, 219, 12, 132],⟨areaIndex (4,7,9),true,(3286/15625)⟩⟩, .regular ⟨.polynomial 36,[2, 240, 227],⟨areaIndex (0,1,4),true,(191823/500000)⟩⟩,
   .regular ⟨.polynomial 86,[40, 241, 4],⟨areaIndex (0,2,4),true,(214329/500000)⟩⟩, .regular ⟨.polynomial 39,[243, 20, 13],⟨areaIndex (0,3,5),true,(62257/200000)⟩⟩,
   .regular ⟨.polynomial 65,[243, 11, 23],⟨areaIndex (0,4,9),true,(398373/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 12, 209],⟨areaIndex (0,5,9),true,(67617/200000)⟩⟩,
   .regular ⟨.polynomial 41,[235, 229, 18],⟨areaIndex (1,3,9),true,(311357/1000000)⟩⟩, .regular ⟨.polynomial 66,[233, 23, 20],⟨areaIndex (1,4,5),true,(212427/500000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 231, 7],⟨areaIndex (1,4,9),true,(539477/1000000)⟩⟩, .regular ⟨.polynomial 67,[9, 232, 15],⟨areaIndex (1,8,9),true,(213647/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(213647/500000)⟩, ⟨areaIndex (1,4,9),true,(539477/1000000)⟩, ⟨areaIndex (1,4,5),true,(212427/500000)⟩,
   ⟨areaIndex (1,3,9),true,(311357/1000000)⟩, ⟨areaIndex (0,5,9),true,(67617/200000)⟩, ⟨areaIndex (0,4,9),true,(398373/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(62257/200000)⟩, ⟨areaIndex (0,2,4),true,(214329/500000)⟩, ⟨areaIndex (0,1,4),true,(191823/500000)⟩,
   ⟨areaIndex (4,7,9),true,(3286/15625)⟩, ⟨areaIndex (1,7,8),true,(21641/125000)⟩, ⟨areaIndex (0,1,8),true,(98823/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[63, 19, 16],⟨areaIndex (2,8,9),true,(184919/500000)⟩⟩, .regular ⟨.polynomial 44,[21, 63, 217],⟨areaIndex (3,5,7),true,(38347/100000)⟩⟩,
   .regular ⟨.polynomial 68,[25, 67, 218],⟨areaIndex (4,5,7),true,(299327/1000000)⟩⟩, .regular ⟨.polynomial 45,[219, 217, 19],⟨areaIndex (5,7,9),true,(173583/500000)⟩⟩,
   .regular ⟨.polynomial 69,[12],⟨areaIndex (1,3,4),false,(615711/1000000)⟩⟩, .regular ⟨.polynomial 46,[49],⟨areaIndex (4,5,9),false,(73307/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[218, 242, 255, 17, 21, 9, 227],⟨areaIndex (3,8,9),true,(151183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[219, 243, 256, 18, 12, 8],⟨areaIndex (4,8,9),true,(164389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[217, 20, 257, 56, 216, 204],⟨areaIndex (2,8,9),false,(128047/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[213, 31, 242, 248, 266, 15, 13],⟨areaIndex (0,5,7),true,(176341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[214, 32, 243, 249, 246, 60, 2],⟨areaIndex (4,7,8),true,(6991/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[214, 34, 37, 247, 255, 45, 242],⟨areaIndex (2,3,8),true,(195147/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(195147/500000)⟩, ⟨areaIndex (4,7,8),true,(6991/62500)⟩, ⟨areaIndex (0,5,7),true,(176341/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(128047/250000)⟩, ⟨areaIndex (4,8,9),true,(164389/1000000)⟩, ⟨areaIndex (3,8,9),true,(151183/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(73307/250000)⟩, ⟨areaIndex (1,3,4),false,(615711/1000000)⟩, ⟨areaIndex (5,7,9),true,(173583/500000)⟩,
   ⟨areaIndex (4,5,7),true,(299327/1000000)⟩, ⟨areaIndex (3,5,7),true,(38347/100000)⟩, ⟨areaIndex (2,8,9),true,(184919/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[215, 35, 38, 248, 255, 240, 42],⟨areaIndex (2,7,8),true,(429/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[216, 36, 39, 249, 252, 64, 11],⟨areaIndex (3,7,8),true,(22597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[215, 10, 247, 68, 16, 216],⟨areaIndex (1,4,7),false,(93787/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[216, 11, 248, 69, 216],⟨areaIndex (1,5,7),false,(503257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[217, 12, 249, 70, 258, 60],⟨areaIndex (2,7,9),true,(51947/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[218, 13, 250, 71, 20, 35],⟨areaIndex (3,7,9),true,(3281/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,5, true⟩,[219, 14, 251, 72, 221, 12],⟨areaIndex (4,5,7),false,(213593/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[220, 15, 252, 73, 20, 236],⟨areaIndex (4,7,9),true,(216983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[162, 40, 44, 8, 264, 163],⟨areaIndex (1,2,8),true,(8741/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[217, 1, 4, 249, 279, 29, 64],⟨areaIndex (0,1,7),true,(190141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[218, 2, 5, 250, 165, 24, 59],⟨areaIndex (1,5,7),true,(389847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[219, 3, 6, 251, 2, 259, 23],⟨areaIndex (1,7,8),true,(177961/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(177961/1000000)⟩, ⟨areaIndex (1,5,7),true,(389847/1000000)⟩, ⟨areaIndex (0,1,7),true,(190141/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(8741/50000)⟩, ⟨areaIndex (4,7,9),true,(216983/1000000)⟩, ⟨areaIndex (4,5,7),false,(213593/500000)⟩,
   ⟨areaIndex (3,7,9),true,(3281/25000)⟩, ⟨areaIndex (2,7,9),true,(51947/500000)⟩, ⟨areaIndex (1,5,7),false,(503257/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(93787/250000)⟩, ⟨areaIndex (3,7,8),true,(22597/125000)⟩, ⟨areaIndex (2,7,8),true,(429/4000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[220, 4, 7, 252, 253, 68],⟨areaIndex (2,5,7),true,(189877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[220, 21, 8, 0, 59, 248, 246],⟨areaIndex (3,4,7),true,(559/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[221, 240, 25, 50, 60, 249, 247],⟨areaIndex (3,4,8),true,(25597/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[222, 241, 26, 51, 258, 45],⟨areaIndex (3,5,8),true,(24251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[223, 242, 27, 52, 226, 53],⟨areaIndex (3,8,9),false,(71423/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,9, false⟩,[20, 45, 12, 16, 227, 0],⟨areaIndex (3,7,9),false,(68847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[11, 246, 19, 53, 37, 58, 44],⟨areaIndex (0,2,8),true,(212883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[12, 247, 20, 54, 25, 158],⟨areaIndex (4,8,9),false,(272363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[68, 48, 246, 248, 22, 36],⟨areaIndex (0,5,8),true,(1279/12500)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[69, 49, 247, 249, 10, 70],⟨areaIndex (1,5,8),true,(59229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,9, false⟩,[70, 50, 248, 250, 59, 4],⟨areaIndex (3,8,9),false,(343763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,4,5, false⟩,[71, 51, 249, 251, 32, 252],⟨areaIndex (4,5,8),true,(96791/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(96791/1000000)⟩, ⟨areaIndex (3,8,9),false,(343763/1000000)⟩, ⟨areaIndex (1,5,8),true,(59229/250000)⟩,
   ⟨areaIndex (0,5,8),true,(1279/12500)⟩, ⟨areaIndex (4,8,9),false,(272363/1000000)⟩, ⟨areaIndex (0,2,8),true,(212883/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(68847/250000)⟩, ⟨areaIndex (3,8,9),false,(71423/200000)⟩, ⟨areaIndex (3,5,8),true,(24251/200000)⟩,
   ⟨areaIndex (3,4,8),true,(25597/200000)⟩, ⟨areaIndex (3,4,7),true,(559/2500)⟩, ⟨areaIndex (2,5,7),true,(189877/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[23, 252],⟨areaIndex (2,5,9),true,(7071/10000)⟩⟩, .regular ⟨.polynomial 1,[15, 282, 270],⟨areaIndex (0,1,9),true,(376141/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[288, 287, 11],⟨areaIndex (0,3,4),true,(62797/200000)⟩⟩, .regular ⟨.polynomial 71,[288, 56, 31],⟨areaIndex (0,4,9),true,(404581/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[7, 57, 254],⟨areaIndex (0,5,9),true,(21407/62500)⟩⟩, .regular ⟨.polynomial 52,[280, 274, 23],⟨areaIndex (1,3,9),true,(7931/25000)⟩⟩,
   .regular ⟨.polynomial 2,[278, 8, 6],⟨areaIndex (1,4,5),true,(426707/1000000)⟩⟩, .regular ⟨.polynomial 73,[56, 276, 23],⟨areaIndex (1,4,9),true,(136539/250000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 277, 40],⟨areaIndex (1,5,9),true,(830013/1000000)⟩⟩, .regular ⟨.polynomial 53,[246, 22, 278],⟨areaIndex (5,7,9),false,(14393/31250)⟩⟩,
   .regular ⟨.polynomial 74,[22, 279, 62],⟨areaIndex (1,8,9),true,(432127/1000000)⟩⟩, .regular ⟨.polynomial 54,[277, 275, 21],⟨areaIndex (2,3,4),true,(256/625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(256/625)⟩, ⟨areaIndex (1,8,9),true,(432127/1000000)⟩, ⟨areaIndex (5,7,9),false,(14393/31250)⟩,
   ⟨areaIndex (1,5,9),true,(830013/1000000)⟩, ⟨areaIndex (1,4,9),true,(136539/250000)⟩, ⟨areaIndex (1,4,5),true,(426707/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(7931/25000)⟩, ⟨areaIndex (0,5,9),true,(21407/62500)⟩, ⟨areaIndex (0,4,9),true,(404581/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(62797/200000)⟩, ⟨areaIndex (0,1,9),true,(376141/1000000)⟩, ⟨areaIndex (2,5,9),true,(7071/10000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 75,[20, 34, 264],⟨areaIndex (3,5,7),true,(395031/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 38, 265],⟨areaIndex (4,5,7),true,(301647/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[279, 33, 278, 13, 246],⟨areaIndex (2,5,7),true,(18993/100000)⟩⟩, .regular ⟨.polynomial 77,[300, 7, 11, 287, 263],⟨areaIndex (4,8,9),true,(20831/125000)⟩⟩,
   .regular ⟨.polynomial 78,[42, 266, 11, 268, 6],⟨areaIndex (0,5,8),true,(104767/1000000)⟩⟩, .regular ⟨.polynomial 58,[30, 267, 8, 269, 7],⟨areaIndex (1,5,8),true,(49263/200000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 268, 17, 270, 8],⟨areaIndex (2,5,8),true,(181129/1000000)⟩⟩, .regular ⟨.polynomial 87,[183, 49, 278, 51, 5],⟨areaIndex (3,5,9),false,(119419/250000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 270, 273, 272, 10],⟨areaIndex (4,5,8),true,(12341/125000)⟩⟩, .regular ⟨.polynomial 80,[296, 53, 290, 8, 41],⟨areaIndex (3,7,9),true,(27431/200000)⟩⟩,
   .regular ⟨.polynomial 81,[307, 11, 75, 294, 26],⟨areaIndex (0,1,8),true,(197811/1000000)⟩⟩, .regular ⟨.polynomial 82,[47, 273, 4, 52, 50],⟨areaIndex (3,5,8),true,(124331/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(124331/1000000)⟩, ⟨areaIndex (0,1,8),true,(197811/1000000)⟩, ⟨areaIndex (3,7,9),true,(27431/200000)⟩,
   ⟨areaIndex (4,5,8),true,(12341/125000)⟩, ⟨areaIndex (3,5,9),false,(119419/250000)⟩, ⟨areaIndex (2,5,8),true,(181129/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(49263/200000)⟩, ⟨areaIndex (0,5,8),true,(104767/1000000)⟩, ⟨areaIndex (4,8,9),true,(20831/125000)⟩,
   ⟨areaIndex (2,5,7),true,(18993/100000)⟩, ⟨areaIndex (4,5,7),true,(301647/1000000)⟩, ⟨areaIndex (3,5,7),true,(395031/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[302, 56, 293, 23, 261],⟨areaIndex (2,7,9),true,(51963/500000)⟩⟩, .regular ⟨.polynomial 21,[19, 278, 16, 282, 263],⟨areaIndex (3,5,9),true,(174743/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[283, 3, 18, 312, 20, 311, 57],⟨areaIndex (0,8,9),true,(160289/1000000)⟩⟩, .regular ⟨.polynomial 27,[279, 19, 277, 76, 59, 299, 266],⟨areaIndex (7,8,9),true,(84461/500000)⟩⟩,
   .regular ⟨.polynomial 84,[25, 297, 285, 42, 24, 303, 49],⟨areaIndex (0,3,9),true,(22527/100000)⟩⟩, .regular ⟨.polynomial 88,[288, 308, 22, 295, 305, 293, 60],⟨areaIndex (2,5,7),true,(196639/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[310, 16, 306, 294, 209, 40, 208],⟨areaIndex (1,4,7),true,(30221/125000)⟩⟩, .regular ⟨.polynomial 61,[311, 10, 298, 303, 210, 40, 272],⟨areaIndex (2,4,8),true,(16549/125000)⟩⟩,
   .regular ⟨.polynomial 32,[76, 284, 304, 58, 317, 45, 49],⟨areaIndex (0,1,8),true,(103391/500000)⟩⟩, .regular ⟨.polynomial 89,[212, 5, 24, 56, 311, 285, 264],⟨areaIndex (1,7,8),true,(8987/50000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 66, 293, 9, 299, 12, 212],⟨areaIndex (4,7,9),true,(46129/200000)⟩⟩, .regular ⟨.polynomial 36,[2, 320, 307],⟨areaIndex (0,1,4),true,(196391/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(196391/500000)⟩, ⟨areaIndex (4,7,9),true,(46129/200000)⟩, ⟨areaIndex (1,7,8),true,(8987/50000)⟩,
   ⟨areaIndex (0,1,8),true,(103391/500000)⟩, ⟨areaIndex (2,4,8),true,(16549/125000)⟩, ⟨areaIndex (1,4,7),true,(30221/125000)⟩,
   ⟨areaIndex (2,5,7),true,(196639/1000000)⟩, ⟨areaIndex (0,3,9),true,(22527/100000)⟩, ⟨areaIndex (7,8,9),true,(84461/500000)⟩,
   ⟨areaIndex (0,8,9),true,(160289/1000000)⟩, ⟨areaIndex (3,5,9),true,(174743/1000000)⟩, ⟨areaIndex (2,7,9),true,(51963/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 65,[321, 9, 20],⟨areaIndex (0,4,9),true,(419937/1000000)⟩⟩, .regular ⟨.polynomial 40,[20, 10, 287],⟨areaIndex (0,5,9),true,(44757/125000)⟩⟩,
   .regular ⟨.polynomial 41,[313, 307, 16],⟨areaIndex (1,3,9),true,(64631/200000)⟩⟩, .regular ⟨.polynomial 66,[311, 21, 18],⟨areaIndex (1,4,5),true,(438043/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 309, 5],⟨areaIndex (1,4,9),true,(565413/1000000)⟩⟩, .regular ⟨.polynomial 67,[7, 310, 13],⟨areaIndex (1,8,9),true,(220831/500000)⟩⟩,
   .regular ⟨.polynomial 90,[306, 17, 7],⟨areaIndex (2,4,9),true,(427571/1000000)⟩⟩, .regular ⟨.polynomial 43,[66, 18, 15],⟨areaIndex (2,8,9),true,(190049/500000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 66, 296],⟨areaIndex (3,5,7),true,(398107/1000000)⟩⟩, .regular ⟨.polynomial 68,[24, 70, 297],⟨areaIndex (4,5,7),true,(9487/31250)⟩⟩,
   .regular ⟨.polynomial 45,[298, 296, 18],⟨areaIndex (5,7,9),true,(177461/500000)⟩⟩, .regular ⟨.polynomial 69,[11],⟨areaIndex (1,3,4),false,(24263/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(24263/40000)⟩, ⟨areaIndex (5,7,9),true,(177461/500000)⟩, ⟨areaIndex (4,5,7),true,(9487/31250)⟩,
   ⟨areaIndex (3,5,7),true,(398107/1000000)⟩, ⟨areaIndex (2,8,9),true,(190049/500000)⟩, ⟨areaIndex (2,4,9),true,(427571/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(220831/500000)⟩, ⟨areaIndex (1,4,9),true,(565413/1000000)⟩, ⟨areaIndex (1,4,5),true,(438043/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(64631/200000)⟩, ⟨areaIndex (0,5,9),true,(44757/125000)⟩, ⟨areaIndex (0,4,9),true,(419937/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 91,[5],⟨areaIndex (2,4,5),false,(572429/1000000)⟩⟩, .regular ⟨.polynomial 46,[48],⟨areaIndex (4,5,9),false,(2929/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[298, 322, 335, 17, 21, 11, 307],⟨areaIndex (3,8,9),true,(156527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[299, 323, 336, 18, 14, 10],⟨areaIndex (4,8,9),true,(34543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[297, 20, 337, 57, 296, 284],⟨areaIndex (2,8,9),false,(255863/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[293, 31, 322, 328, 325, 62, 1],⟨areaIndex (4,7,8),true,(113629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[293, 33, 36, 326, 334, 42, 321],⟨areaIndex (2,3,8),true,(39769/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[294, 34, 37, 327, 334, 319, 25],⟨areaIndex (2,7,8),true,(108499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[295, 35, 38, 328, 331, 66, 11],⟨areaIndex (3,7,8),true,(190361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, true⟩,[294, 10, 326, 70, 350, 19],⟨areaIndex (0,5,7),true,(36589/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[295, 11, 327, 71, 18, 296],⟨areaIndex (1,4,7),false,(367421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[296, 12, 328, 72, 296],⟨areaIndex (1,5,7),false,(495501/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(495501/1000000)⟩, ⟨areaIndex (1,4,7),false,(367421/1000000)⟩, ⟨areaIndex (0,5,7),true,(36589/200000)⟩,
   ⟨areaIndex (3,7,8),true,(190361/1000000)⟩, ⟨areaIndex (2,7,8),true,(108499/1000000)⟩, ⟨areaIndex (2,3,8),true,(39769/100000)⟩,
   ⟨areaIndex (4,7,8),true,(113629/1000000)⟩, ⟨areaIndex (2,8,9),false,(255863/500000)⟩, ⟨areaIndex (4,8,9),true,(34543/200000)⟩,
   ⟨areaIndex (3,8,9),true,(156527/1000000)⟩, ⟨areaIndex (4,5,9),false,(2929/10000)⟩, ⟨areaIndex (2,4,5),false,(572429/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,1,9, true⟩,[297, 13, 329, 73, 297],⟨areaIndex (1,7,9),false,(99327/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[298, 14, 330, 74, 339, 60],⟨areaIndex (2,7,9),true,(104691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[299, 15, 331, 75, 23, 36],⟨areaIndex (3,7,9),true,(69399/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[300, 16, 332, 76, 22, 316],⟨areaIndex (4,7,9),true,(9247/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[242, 40, 45, 9, 344, 243],⟨areaIndex (1,2,8),true,(178049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[297, 1, 3, 329, 359, 29, 63],⟨areaIndex (0,1,7),true,(48349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[298, 2, 4, 330, 245, 26, 57],⟨areaIndex (1,5,7),true,(397101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[299, 3, 5, 331, 2, 339, 25],⟨areaIndex (1,7,8),true,(183603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[300, 4, 6, 332, 19, 18],⟨areaIndex (4,5,7),false,(211483/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[300, 22, 7, 39, 57, 328, 326],⟨areaIndex (3,4,7),true,(46497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[301, 320, 26, 51, 58, 329, 327],⟨areaIndex (3,4,8),true,(129549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,9, false⟩,[18, 43, 9, 15, 305, 72],⟨areaIndex (3,7,9),false,(53599/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(53599/200000)⟩, ⟨areaIndex (3,4,8),true,(129549/1000000)⟩, ⟨areaIndex (3,4,7),true,(46497/200000)⟩,
   ⟨areaIndex (4,5,7),false,(211483/500000)⟩, ⟨areaIndex (1,7,8),true,(183603/1000000)⟩, ⟨areaIndex (1,5,7),true,(397101/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(48349/250000)⟩, ⟨areaIndex (1,2,8),true,(178049/1000000)⟩, ⟨areaIndex (4,7,9),true,(9247/40000)⟩,
   ⟨areaIndex (3,7,9),true,(69399/500000)⟩, ⟨areaIndex (2,7,9),true,(104691/1000000)⟩, ⟨areaIndex (1,7,9),false,(99327/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[62, 44, 322, 324, 14, 34],⟨areaIndex (0,5,8),true,(109239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[63, 45, 323, 325, 6, 64],⟨areaIndex (1,5,8),true,(12389/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,9, true⟩,[64, 46, 324, 326, 311, 13],⟨areaIndex (1,8,9),false,(301271/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,9, false⟩,[65, 47, 325, 327, 55, 3],⟨areaIndex (3,8,9),false,(67777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,5, false⟩,[66, 48, 326, 328, 30, 329],⟨areaIndex (4,5,8),true,(99119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,4,9, false⟩,[67, 49, 327, 329, 27, 240],⟨areaIndex (4,8,9),false,(269511/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 330],⟨areaIndex (2,5,9),true,(708349/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 360, 348],⟨areaIndex (0,1,9),true,(94849/250000)⟩⟩,
   .regular ⟨.polynomial 51,[366, 365, 9],⟨areaIndex (0,3,4),true,(315549/1000000)⟩⟩, .regular ⟨.polynomial 71,[366, 54, 29],⟨areaIndex (0,4,9),true,(106501/250000)⟩⟩,
   .regular ⟨.polynomial 72,[9, 55, 332],⟨areaIndex (0,5,9),true,(11329/31250)⟩⟩, .regular ⟨.polynomial 52,[358, 352, 20],⟨areaIndex (1,3,9),true,(162399/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(162399/500000)⟩, ⟨areaIndex (0,5,9),true,(11329/31250)⟩, ⟨areaIndex (0,4,9),true,(106501/250000)⟩,
   ⟨areaIndex (0,3,4),true,(315549/1000000)⟩, ⟨areaIndex (0,1,9),true,(94849/250000)⟩, ⟨areaIndex (2,5,9),true,(708349/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(269511/1000000)⟩, ⟨areaIndex (4,5,8),true,(99119/1000000)⟩, ⟨areaIndex (3,8,9),false,(67777/200000)⟩,
   ⟨areaIndex (1,8,9),false,(301271/500000)⟩, ⟨areaIndex (1,5,8),true,(12389/50000)⟩, ⟨areaIndex (0,5,8),true,(109239/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 2,[356, 10, 7],⟨areaIndex (1,4,5),true,(439899/1000000)⟩⟩, .regular ⟨.polynomial 73,[54, 354, 21],⟨areaIndex (1,4,9),true,(565943/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[19, 355, 39],⟨areaIndex (1,5,9),true,(845023/1000000)⟩⟩, .regular ⟨.polynomial 53,[324, 20, 356],⟨areaIndex (5,7,9),false,(226661/500000)⟩⟩,
   .regular ⟨.polynomial 74,[20, 357, 60],⟨areaIndex (1,8,9),true,(17821/40000)⟩⟩, .regular ⟨.polynomial 54,[355, 353, 19],⟨areaIndex (2,3,4),true,(83697/200000)⟩⟩,
   .regular ⟨.polynomial 75,[66, 33, 342],⟨areaIndex (3,5,7),true,(101923/250000)⟩⟩, .regular ⟨.polynomial 55,[14, 37, 343],⟨areaIndex (4,5,7),true,(76437/250000)⟩⟩,
   .regular ⟨.polynomial 92,[372, 357, 271, 2, 270],⟨areaIndex (1,2,4),true,(25731/100000)⟩⟩, .regular ⟨.polynomial 77,[378, 7, 11, 365, 341],⟨areaIndex (4,8,9),true,(10867/62500)⟩⟩,
   .regular ⟨.polynomial 93,[387, 47, 11, 27, 331],⟨areaIndex (0,5,7),true,(9379/50000)⟩⟩, .regular ⟨.polynomial 78,[0, 345, 12, 347, 7],⟨areaIndex (0,5,8),true,(22571/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(22571/200000)⟩, ⟨areaIndex (0,5,7),true,(9379/50000)⟩, ⟨areaIndex (4,8,9),true,(10867/62500)⟩,
   ⟨areaIndex (1,2,4),true,(25731/100000)⟩, ⟨areaIndex (4,5,7),true,(76437/250000)⟩, ⟨areaIndex (3,5,7),true,(101923/250000)⟩,
   ⟨areaIndex (2,3,4),true,(83697/200000)⟩, ⟨areaIndex (1,8,9),true,(17821/40000)⟩, ⟨areaIndex (5,7,9),false,(226661/500000)⟩,
   ⟨areaIndex (1,5,9),true,(845023/1000000)⟩, ⟨areaIndex (1,4,9),true,(565943/1000000)⟩, ⟨areaIndex (1,4,5),true,(439899/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 58,[29, 346, 9, 348, 8],⟨areaIndex (1,5,8),true,(31853/125000)⟩⟩, .regular ⟨.polynomial 18,[67, 347, 18, 349, 9],⟨areaIndex (2,5,8),true,(9283/50000)⟩⟩,
   .regular ⟨.polynomial 87,[262, 48, 357, 51, 6],⟨areaIndex (3,5,9),false,(58533/125000)⟩⟩, .regular ⟨.polynomial 59,[7, 349, 352, 351, 11],⟨areaIndex (4,5,8),true,(101149/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[375, 53, 369, 9, 40],⟨areaIndex (3,7,9),true,(71567/500000)⟩⟩, .regular ⟨.polynomial 81,[386, 12, 74, 373, 23],⟨areaIndex (0,1,8),true,(209047/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[47, 352, 4, 51, 49],⟨areaIndex (3,5,8),true,(25813/200000)⟩⟩, .regular ⟨.polynomial 20,[381, 56, 372, 24, 340],⟨areaIndex (2,7,9),true,(52407/500000)⟩⟩,
   .regular ⟨.polynomial 94,[384, 389, 14, 2, 11, 390, 56],⟨areaIndex (0,2,8),true,(226451/1000000)⟩⟩, .regular ⟨.polynomial 83,[362, 3, 19, 391, 21, 390, 57],⟨areaIndex (0,8,9),true,(168619/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[358, 20, 356, 75, 59, 378, 345],⟨areaIndex (7,8,9),true,(86939/500000)⟩⟩, .regular ⟨.polynomial 84,[26, 376, 364, 41, 25, 382, 48],⟨areaIndex (0,3,9),true,(4733/20000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(4733/20000)⟩, ⟨areaIndex (7,8,9),true,(86939/500000)⟩, ⟨areaIndex (0,8,9),true,(168619/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(226451/1000000)⟩, ⟨areaIndex (2,7,9),true,(52407/500000)⟩, ⟨areaIndex (3,5,8),true,(25813/200000)⟩,
   ⟨areaIndex (0,1,8),true,(209047/1000000)⟩, ⟨areaIndex (3,7,9),true,(71567/500000)⟩, ⟨areaIndex (4,5,8),true,(101149/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(58533/125000)⟩, ⟨areaIndex (2,5,8),true,(9283/50000)⟩, ⟨areaIndex (1,5,8),true,(31853/125000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 88,[367, 387, 23, 374, 384, 372, 60],⟨areaIndex (2,5,7),true,(201623/1000000)⟩⟩, .regular ⟨.polynomial 31,[389, 17, 385, 373, 288, 39, 287],⟨areaIndex (1,4,7),true,(245763/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[390, 10, 377, 382, 289, 39, 351],⟨areaIndex (2,4,8),true,(133517/1000000)⟩⟩, .regular ⟨.polynomial 32,[75, 363, 383, 16, 396, 44, 42],⟨areaIndex (0,1,8),true,(5373/25000)⟩⟩,
   .regular ⟨.polynomial 89,[291, 5, 25, 56, 390, 364, 343],⟨areaIndex (1,7,8),true,(36953/200000)⟩⟩, .regular ⟨.polynomial 64,[23, 66, 372, 9, 378, 12, 291],⟨areaIndex (4,7,9),true,(240471/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 399, 386],⟨areaIndex (0,1,4),true,(10023/25000)⟩⟩, .regular ⟨.polynomial 65,[400, 9, 21],⟨areaIndex (0,4,9),true,(435491/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 10, 366],⟨areaIndex (0,5,9),true,(187237/500000)⟩⟩, .regular ⟨.polynomial 41,[392, 386, 16],⟨areaIndex (1,3,9),true,(164567/500000)⟩⟩,
   .regular ⟨.polynomial 66,[390, 21, 18],⟨areaIndex (1,4,5),true,(448973/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 388, 5],⟨areaIndex (1,4,9),true,(289617/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(289617/500000)⟩, ⟨areaIndex (1,4,5),true,(448973/1000000)⟩, ⟨areaIndex (1,3,9),true,(164567/500000)⟩,
   ⟨areaIndex (0,5,9),true,(187237/500000)⟩, ⟨areaIndex (0,4,9),true,(435491/1000000)⟩, ⟨areaIndex (0,1,4),true,(10023/25000)⟩,
   ⟨areaIndex (4,7,9),true,(240471/1000000)⟩, ⟨areaIndex (1,7,8),true,(36953/200000)⟩, ⟨areaIndex (0,1,8),true,(5373/25000)⟩,
   ⟨areaIndex (2,4,8),true,(133517/1000000)⟩, ⟨areaIndex (1,4,7),true,(245763/1000000)⟩, ⟨areaIndex (2,5,7),true,(201623/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 95,[392, 45, 42],⟨areaIndex (1,4,9),false,(779053/1000000)⟩⟩, .regular ⟨.polynomial 67,[8, 390, 14],⟨areaIndex (1,8,9),true,(451643/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[11, 24, 22],⟨areaIndex (2,4,5),true,(210163/500000)⟩⟩, .regular ⟨.polynomial 90,[387, 19, 9],⟨areaIndex (2,4,9),true,(87657/200000)⟩⟩,
   .regular ⟨.polynomial 43,[68, 20, 17],⟨areaIndex (2,8,9),true,(387191/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 68, 377],⟨areaIndex (3,5,7),true,(206213/500000)⟩⟩,
   .regular ⟨.polynomial 68,[26, 72, 378],⟨areaIndex (4,5,7),true,(153889/500000)⟩⟩, .regular ⟨.polynomial 45,[379, 377, 20],⟨areaIndex (5,7,9),true,(179939/500000)⟩⟩,
   .regular ⟨.polynomial 69,[13],⟨areaIndex (1,3,4),false,(598437/1000000)⟩⟩, .regular ⟨.polynomial 91,[5],⟨areaIndex (2,4,5),false,(112343/200000)⟩⟩,
   .regular ⟨.polynomial 46,[51],⟨areaIndex (4,5,9),false,(291651/1000000)⟩⟩, .regular ⟨.polynomial 97,[8],⟨areaIndex (2,3,4),false,(289837/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(289837/500000)⟩, ⟨areaIndex (4,5,9),false,(291651/1000000)⟩, ⟨areaIndex (2,4,5),false,(112343/200000)⟩,
   ⟨areaIndex (1,3,4),false,(598437/1000000)⟩, ⟨areaIndex (5,7,9),true,(179939/500000)⟩, ⟨areaIndex (4,5,7),true,(153889/500000)⟩,
   ⟨areaIndex (3,5,7),true,(206213/500000)⟩, ⟨areaIndex (2,8,9),true,(387191/1000000)⟩, ⟨areaIndex (2,4,9),true,(87657/200000)⟩,
   ⟨areaIndex (2,4,5),true,(210163/500000)⟩, ⟨areaIndex (1,8,9),true,(451643/1000000)⟩, ⟨areaIndex (1,4,9),false,(779053/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[380, 404, 417, 20, 24, 14, 389],⟨areaIndex (3,8,9),true,(159569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[381, 405, 418, 21, 17, 13],⟨areaIndex (4,8,9),true,(22233/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[379, 23, 419, 29, 378, 366],⟨areaIndex (2,8,9),false,(510989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[375, 34, 404, 410, 407, 64, 1],⟨areaIndex (4,7,8),true,(114837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[375, 36, 39, 408, 416, 46, 403],⟨areaIndex (2,3,8),true,(201559/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[376, 37, 40, 409, 416, 401, 28],⟨areaIndex (2,7,8),true,(21849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[377, 38, 41, 410, 413, 68, 12],⟨areaIndex (3,7,8),true,(197931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, true⟩,[376, 11, 408, 72, 432, 22],⟨areaIndex (0,5,7),true,(193097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[377, 12, 409, 73, 21, 19],⟨areaIndex (1,4,7),false,(360821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[378, 13, 410, 74, 378],⟨areaIndex (1,5,7),false,(98109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,9, true⟩,[379, 14, 411, 75, 379],⟨areaIndex (1,7,9),false,(46611/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[380, 15, 412, 76, 421, 64],⟨areaIndex (2,7,9),true,(52651/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(52651/500000)⟩, ⟨areaIndex (1,7,9),false,(46611/250000)⟩, ⟨areaIndex (1,5,7),false,(98109/200000)⟩,
   ⟨areaIndex (1,4,7),false,(360821/1000000)⟩, ⟨areaIndex (0,5,7),true,(193097/1000000)⟩, ⟨areaIndex (3,7,8),true,(197931/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(21849/200000)⟩, ⟨areaIndex (2,3,8),true,(201559/500000)⟩, ⟨areaIndex (4,7,8),true,(114837/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(510989/1000000)⟩, ⟨areaIndex (4,8,9),true,(22233/125000)⟩, ⟨areaIndex (3,8,9),true,(159569/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 74, 408, 410, 322, 403],⟨areaIndex (3,5,7),false,(601051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[13, 75, 409, 411, 377, 402],⟨areaIndex (4,7,9),false,(187751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[324, 43, 48, 9, 426, 325],⟨areaIndex (1,2,8),true,(22639/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[379, 33, 3, 411, 441, 32, 67],⟨areaIndex (0,1,7),true,(48933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[380, 34, 4, 412, 327, 29, 61],⟨areaIndex (1,5,7),true,(4017/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[381, 35, 5, 413, 2, 421, 27],⟨areaIndex (1,7,8),true,(93937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[382, 36, 6, 414, 20, 19],⟨areaIndex (4,5,7),false,(415137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[382, 23, 7, 42, 61, 410, 408],⟨areaIndex (3,4,7),true,(119201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[383, 402, 27, 54, 62, 411, 409],⟨areaIndex (3,4,8),true,(5223/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,9, false⟩,[18, 46, 9, 15, 387, 77],⟨areaIndex (3,7,9),false,(265123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[66, 47, 404, 406, 14, 37],⟨areaIndex (0,5,8),true,(58219/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[67, 48, 405, 407, 6, 68],⟨areaIndex (1,5,8),true,(255767/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(255767/1000000)⟩, ⟨areaIndex (0,5,8),true,(58219/500000)⟩, ⟨areaIndex (3,7,9),false,(265123/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(5223/40000)⟩, ⟨areaIndex (3,4,7),true,(119201/500000)⟩, ⟨areaIndex (4,5,7),false,(415137/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93937/500000)⟩, ⟨areaIndex (1,5,7),true,(4017/10000)⟩, ⟨areaIndex (0,1,7),true,(48933/250000)⟩,
   ⟨areaIndex (1,2,8),true,(22639/125000)⟩, ⟨areaIndex (4,7,9),false,(187751/500000)⟩, ⟨areaIndex (3,5,7),false,(601051/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,1,9, true⟩,[68, 49, 406, 408, 393, 13],⟨areaIndex (1,8,9),false,(297291/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[69, 50, 407, 409, 48, 78],⟨areaIndex (2,5,8),true,(93341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,9, false⟩,[70, 51, 408, 410, 59, 4],⟨areaIndex (3,8,9),false,(82631/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,4,5, false⟩,[71, 52, 409, 411, 32, 412],⟨areaIndex (4,5,8),true,(50783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,9, false⟩,[72, 53, 410, 412, 29, 14],⟨areaIndex (4,8,9),false,(53261/200000)⟩⟩, .regular ⟨.polynomial 50,[23, 413],⟨areaIndex (2,5,9),true,(141819/200000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 443, 431],⟨areaIndex (0,1,9),true,(95433/250000)⟩⟩, .regular ⟨.polynomial 51,[449, 448, 10],⟨areaIndex (0,3,4),true,(12663/40000)⟩⟩,
   .regular ⟨.polynomial 71,[449, 58, 30],⟨areaIndex (0,4,9),true,(439483/1000000)⟩⟩, .regular ⟨.polynomial 72,[10, 59, 415],⟨areaIndex (0,5,9),true,(378057/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[438, 10, 6],⟨areaIndex (1,4,5),true,(450333/1000000)⟩⟩, .regular ⟨.polynomial 53,[18, 436, 39],⟨areaIndex (1,5,9),true,(427289/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(427289/500000)⟩, ⟨areaIndex (1,4,5),true,(450333/1000000)⟩, ⟨areaIndex (0,5,9),true,(378057/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(439483/1000000)⟩, ⟨areaIndex (0,3,4),true,(12663/40000)⟩, ⟨areaIndex (0,1,9),true,(95433/250000)⟩,
   ⟨areaIndex (2,5,9),true,(141819/200000)⟩, ⟨areaIndex (4,8,9),false,(53261/200000)⟩, ⟨areaIndex (4,5,8),true,(50783/500000)⟩,
   ⟨areaIndex (3,8,9),false,(82631/250000)⟩, ⟨areaIndex (2,5,8),true,(93341/500000)⟩, ⟨areaIndex (1,8,9),false,(297291/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 53,[405, 19, 437],⟨areaIndex (5,7,9),false,(448723/1000000)⟩⟩, .regular ⟨.polynomial 74,[19, 438, 62],⟨areaIndex (1,8,9),true,(14211/31250)⟩⟩,
   .regular ⟨.polynomial 54,[436, 434, 18],⟨areaIndex (2,3,4),true,(212201/500000)⟩⟩, .regular ⟨.polynomial 98,[60, 13, 11],⟨areaIndex (2,4,5),true,(84353/200000)⟩⟩,
   .regular ⟨.polynomial 75,[69, 33, 424],⟨areaIndex (3,5,7),true,(104999/250000)⟩⟩, .regular ⟨.polynomial 55,[13, 37, 425],⟨areaIndex (4,5,7),true,(309403/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[5, 426, 424],⟨areaIndex (7,8,9),false,(262723/1000000)⟩⟩, .regular ⟨.polynomial 92,[455, 3, 354, 4, 353],⟨areaIndex (1,2,4),true,(260287/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[461, 56, 11, 448, 424],⟨areaIndex (4,8,9),true,(44641/250000)⟩⟩, .regular ⟨.polynomial 93,[470, 49, 11, 28, 414],⟨areaIndex (0,5,7),true,(6139/31250)⟩⟩,
   .regular ⟨.polynomial 78,[0, 428, 12, 430, 9],⟨areaIndex (0,5,8),true,(29767/250000)⟩⟩, .regular ⟨.polynomial 58,[30, 429, 11, 431, 10],⟨areaIndex (1,5,8),true,(260369/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(260369/1000000)⟩, ⟨areaIndex (0,5,8),true,(29767/250000)⟩, ⟨areaIndex (0,5,7),true,(6139/31250)⟩,
   ⟨areaIndex (4,8,9),true,(44641/250000)⟩, ⟨areaIndex (1,2,4),true,(260287/1000000)⟩, ⟨areaIndex (7,8,9),false,(262723/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(309403/1000000)⟩, ⟨areaIndex (3,5,7),true,(104999/250000)⟩, ⟨areaIndex (2,4,5),true,(84353/200000)⟩,
   ⟨areaIndex (2,3,4),true,(212201/500000)⟩, ⟨areaIndex (1,8,9),true,(14211/31250)⟩, ⟨areaIndex (5,7,9),false,(448723/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 18,[71, 430, 18, 432, 11],⟨areaIndex (2,5,8),true,(151/800)⟩⟩, .regular ⟨.polynomial 87,[36, 50, 440, 53, 7],⟨areaIndex (3,5,9),false,(229197/500000)⟩⟩,
   .regular ⟨.polynomial 100,[457, 73, 33, 448, 37],⟨areaIndex (1,2,7),true,(93351/1000000)⟩⟩, .regular ⟨.polynomial 101,[0, 55, 452, 74, 41],⟨areaIndex (2,7,9),true,(106709/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[459, 56, 453, 11, 42],⟨areaIndex (3,7,9),true,(36963/250000)⟩⟩, .regular ⟨.polynomial 81,[470, 15, 79, 457, 24],⟨areaIndex (0,1,8),true,(43539/200000)⟩⟩,
   .regular ⟨.polynomial 82,[49, 436, 5, 53, 51],⟨areaIndex (3,5,8),true,(132309/1000000)⟩⟩, .regular ⟨.polynomial 102,[51, 437, 10, 439, 12],⟨areaIndex (4,5,8),true,(103859/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[468, 473, 17, 2, 12, 474, 59],⟨areaIndex (0,2,8),true,(238193/1000000)⟩⟩, .regular ⟨.polynomial 83,[446, 3, 69, 475, 71, 474, 60],⟨areaIndex (0,8,9),true,(34999/200000)⟩⟩,
   .regular ⟨.polynomial 27,[442, 70, 440, 80, 62, 462, 429],⟨areaIndex (7,8,9),true,(44301/250000)⟩⟩, .regular ⟨.polynomial 84,[27, 460, 448, 43, 26, 466, 50],⟨areaIndex (0,3,9),true,(245319/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(245319/1000000)⟩, ⟨areaIndex (7,8,9),true,(44301/250000)⟩, ⟨areaIndex (0,8,9),true,(34999/200000)⟩,
   ⟨areaIndex (0,2,8),true,(238193/1000000)⟩, ⟨areaIndex (4,5,8),true,(103859/1000000)⟩, ⟨areaIndex (3,5,8),true,(132309/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(43539/200000)⟩, ⟨areaIndex (3,7,9),true,(36963/250000)⟩, ⟨areaIndex (2,7,9),true,(106709/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93351/1000000)⟩, ⟨areaIndex (3,5,9),false,(229197/500000)⟩, ⟨areaIndex (2,5,8),true,(151/800)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 88,[451, 9, 25, 458, 468, 456, 63],⟨areaIndex (2,5,7),true,(206041/1000000)⟩⟩, .regular ⟨.polynomial 31,[473, 19, 469, 457, 372, 41, 371],⟨areaIndex (1,4,7),true,(248707/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[474, 6, 461, 466, 373, 41, 435],⟨areaIndex (2,4,8),true,(33643/250000)⟩⟩, .regular ⟨.polynomial 32,[80, 447, 467, 17, 480, 46, 44],⟨areaIndex (0,1,8),true,(223813/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[375, 5, 28, 58, 474, 448, 427],⟨areaIndex (1,7,8),true,(37599/200000)⟩⟩, .regular ⟨.polynomial 64,[26, 69, 456, 13, 25, 12, 375],⟨areaIndex (4,7,9),true,(248087/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 483, 470],⟨areaIndex (0,1,4),true,(409813/1000000)⟩⟩, .regular ⟨.polynomial 65,[484, 9, 22],⟨areaIndex (0,4,9),true,(446559/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 10, 450],⟨areaIndex (0,5,9),true,(387063/1000000)⟩⟩, .regular ⟨.polynomial 103,[18, 476, 467],⟨areaIndex (1,2,3),true,(279351/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[477, 471, 17],⟨areaIndex (1,3,9),true,(83463/250000)⟩⟩, .regular ⟨.polynomial 66,[475, 23, 15],⟨areaIndex (1,4,5),true,(114307/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(114307/250000)⟩, ⟨areaIndex (1,3,9),true,(83463/250000)⟩, ⟨areaIndex (1,2,3),true,(279351/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(387063/1000000)⟩, ⟨areaIndex (0,4,9),true,(446559/1000000)⟩, ⟨areaIndex (0,1,4),true,(409813/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(248087/1000000)⟩, ⟨areaIndex (1,7,8),true,(37599/200000)⟩, ⟨areaIndex (0,1,8),true,(223813/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(33643/250000)⟩, ⟨areaIndex (1,4,7),true,(248707/1000000)⟩, ⟨areaIndex (2,5,7),true,(206041/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 42,[10, 473, 6],⟨areaIndex (1,4,9),true,(294897/500000)⟩⟩, .regular ⟨.polynomial 95,[477, 48, 44],⟨areaIndex (1,4,9),false,(767887/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 475, 15],⟨areaIndex (1,8,9),true,(458199/1000000)⟩⟩, .regular ⟨.polynomial 96,[12, 26, 19],⟨areaIndex (2,4,5),true,(427181/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[472, 24, 10],⟨areaIndex (2,4,9),true,(111949/250000)⟩⟩, .regular ⟨.polynomial 43,[71, 25, 18],⟨areaIndex (2,8,9),true,(196579/500000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 71, 462],⟨areaIndex (3,5,7),true,(10581/25000)⟩⟩, .regular ⟨.polynomial 45,[463, 461, 20],⟨areaIndex (5,7,9),true,(90801/250000)⟩⟩,
   .regular ⟨.polynomial 69,[13],⟨areaIndex (1,3,4),false,(73693/125000)⟩⟩, .regular ⟨.polynomial 91,[5],⟨areaIndex (2,4,9),false,(572819/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[5],⟨areaIndex (2,4,5),false,(138051/250000)⟩⟩, .regular ⟨.polynomial 46,[53],⟨areaIndex (4,5,9),false,(58181/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(58181/200000)⟩, ⟨areaIndex (2,4,5),false,(138051/250000)⟩, ⟨areaIndex (2,4,9),false,(572819/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(73693/125000)⟩, ⟨areaIndex (5,7,9),true,(90801/250000)⟩, ⟨areaIndex (3,5,7),true,(10581/25000)⟩,
   ⟨areaIndex (2,8,9),true,(196579/500000)⟩, ⟨areaIndex (2,4,9),true,(111949/250000)⟩, ⟨areaIndex (2,4,5),true,(427181/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(458199/1000000)⟩, ⟨areaIndex (1,4,9),false,(767887/1000000)⟩, ⟨areaIndex (1,4,9),true,(294897/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 47,[14],⟨areaIndex (1,2,5),true,(279351/1000000)⟩⟩, .regular ⟨.polynomial 97,[9],⟨areaIndex (2,3,4),false,(572819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[466, 490, 503, 22, 26, 15, 475],⟨areaIndex (3,8,9),true,(40479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[467, 491, 504, 23, 19, 14],⟨areaIndex (4,8,9),true,(36331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[465, 25, 505, 31, 464, 6],⟨areaIndex (2,8,9),false,(509597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[461, 36, 490, 496, 493, 68, 1],⟨areaIndex (4,7,8),true,(115703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[461, 34, 42, 494, 20, 51, 489],⟨areaIndex (2,3,8),true,(40699/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[462, 35, 43, 495, 40, 487, 30],⟨areaIndex (2,7,8),true,(27491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[463, 36, 44, 496, 499, 72, 13],⟨areaIndex (3,7,8),true,(203269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, true⟩,[462, 13, 494, 76, 518, 24],⟨areaIndex (0,5,7),true,(200611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[463, 14, 495, 77, 22, 20],⟨areaIndex (1,4,7),false,(175747/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[464, 15, 496, 78, 464],⟨areaIndex (1,5,7),false,(487219/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(487219/1000000)⟩, ⟨areaIndex (1,4,7),false,(175747/500000)⟩, ⟨areaIndex (0,5,7),true,(200611/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(203269/1000000)⟩, ⟨areaIndex (2,7,8),true,(27491/250000)⟩, ⟨areaIndex (2,3,8),true,(40699/100000)⟩,
   ⟨areaIndex (4,7,8),true,(115703/1000000)⟩, ⟨areaIndex (2,8,9),false,(509597/1000000)⟩, ⟨areaIndex (4,8,9),true,(36331/200000)⟩,
   ⟨areaIndex (3,8,9),true,(40479/250000)⟩, ⟨areaIndex (2,3,4),false,(572819/1000000)⟩, ⟨areaIndex (1,2,5),true,(279351/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 76, 492, 494, 406, 487],⟨areaIndex (3,5,7),false,(59739/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[11, 77, 493, 495, 15, 486],⟨areaIndex (4,7,9),false,(9293/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[408, 43, 49, 7, 28, 13],⟨areaIndex (1,2,8),true,(45871/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[17, 33, 47, 495, 525, 32, 68],⟨areaIndex (0,1,7),true,(39779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[18, 34, 48, 496, 15, 28, 64],⟨areaIndex (1,5,7),true,(202939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[19, 35, 49, 497, 2, 505, 26],⟨areaIndex (1,7,8),true,(4787/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[20, 36, 50, 498, 19, 18],⟨areaIndex (4,5,7),false,(406913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[466, 23, 51, 42, 64, 494, 492],⟨areaIndex (3,4,7),true,(121207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[467, 486, 26, 55, 65, 495, 493],⟨areaIndex (3,4,8),true,(65629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,9, false⟩,[16, 46, 53, 13, 471, 78],⟨areaIndex (3,7,9),false,(261793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[69, 47, 488, 490, 12, 37],⟨areaIndex (0,5,8),true,(60899/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[70, 48, 489, 491, 6, 71],⟨areaIndex (1,5,8),true,(52247/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(52247/200000)⟩, ⟨areaIndex (0,5,8),true,(60899/500000)⟩, ⟨areaIndex (3,7,9),false,(261793/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(65629/500000)⟩, ⟨areaIndex (3,4,7),true,(121207/500000)⟩, ⟨areaIndex (4,5,7),false,(406913/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4787/25000)⟩, ⟨areaIndex (1,5,7),true,(202939/500000)⟩, ⟨areaIndex (0,1,7),true,(39779/200000)⟩,
   ⟨areaIndex (1,2,8),true,(45871/250000)⟩, ⟨areaIndex (4,7,9),false,(9293/25000)⟩, ⟨areaIndex (3,5,7),false,(59739/100000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[71, 49, 490, 492, 47, 78],⟨areaIndex (2,5,8),true,(94833/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,9, false⟩,[72, 50, 491, 493, 59, 3],⟨areaIndex (3,8,9),false,(80661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,4,9, false⟩,[73, 51, 492, 494, 26, 12],⟨areaIndex (4,8,9),false,(52553/200000)⟩⟩, .regular ⟨.polynomial 50,[19, 495],⟨areaIndex (2,5,9),true,(354907/500000)⟩⟩,
   .regular ⟨.polynomial 1,[12, 525, 513],⟨areaIndex (0,1,9),true,(76979/200000)⟩⟩, .regular ⟨.polynomial 51,[531, 530, 8],⟨areaIndex (0,3,4),true,(158629/500000)⟩⟩,
   .regular ⟨.polynomial 71,[531, 56, 26],⟨areaIndex (0,4,9),true,(8993/20000)⟩⟩, .regular ⟨.polynomial 72,[8, 57, 497],⟨areaIndex (0,5,9),true,(389793/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[520, 8, 60],⟨areaIndex (1,4,5),true,(229047/500000)⟩⟩, .regular ⟨.polynomial 53,[16, 518, 37],⟨areaIndex (1,5,9),true,(431041/500000)⟩⟩,
   .regular ⟨.polynomial 53,[487, 17, 519],⟨areaIndex (5,7,9),false,(88909/200000)⟩⟩, .regular ⟨.polynomial 74,[17, 520, 60],⟨areaIndex (1,8,9),true,(115421/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(115421/250000)⟩, ⟨areaIndex (5,7,9),false,(88909/200000)⟩, ⟨areaIndex (1,5,9),true,(431041/500000)⟩,
   ⟨areaIndex (1,4,5),true,(229047/500000)⟩, ⟨areaIndex (0,5,9),true,(389793/1000000)⟩, ⟨areaIndex (0,4,9),true,(8993/20000)⟩,
   ⟨areaIndex (0,3,4),true,(158629/500000)⟩, ⟨areaIndex (0,1,9),true,(76979/200000)⟩, ⟨areaIndex (2,5,9),true,(354907/500000)⟩,
   ⟨areaIndex (4,8,9),false,(52553/200000)⟩, ⟨areaIndex (3,8,9),false,(80661/250000)⟩, ⟨areaIndex (2,5,8),true,(94833/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 54,[518, 516, 16],⟨areaIndex (2,3,4),true,(214207/500000)⟩⟩, .regular ⟨.polynomial 104,[30, 12, 66],⟨areaIndex (2,3,5),true,(145793/200000)⟩⟩,
   .regular ⟨.polynomial 98,[59, 13, 66],⟨areaIndex (2,4,5),true,(428097/1000000)⟩⟩, .regular ⟨.polynomial 75,[68, 30, 507],⟨areaIndex (3,5,7),true,(214289/500000)⟩⟩,
   .regular ⟨.polynomial 55,[68, 34, 508],⟨areaIndex (4,5,7),true,(156281/500000)⟩⟩, .regular ⟨.polynomial 99,[6, 509, 507],⟨areaIndex (7,8,9),false,(51709/200000)⟩⟩,
   .regular ⟨.polynomial 92,[56, 3, 41, 5, 436],⟨areaIndex (1,2,4),true,(1319/5000)⟩⟩, .regular ⟨.polynomial 77,[544, 54, 12, 531, 507],⟨areaIndex (4,8,9),true,(182197/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[553, 48, 12, 27, 497],⟨areaIndex (0,5,7),true,(203499/1000000)⟩⟩, .regular ⟨.polynomial 78,[0, 511, 13, 513, 10],⟨areaIndex (0,5,8),true,(62059/500000)⟩⟩,
   .regular ⟨.polynomial 58,[29, 512, 12, 514, 11],⟨areaIndex (1,5,8),true,(13263/50000)⟩⟩, .regular ⟨.polynomial 18,[70, 513, 19, 515, 12],⟨areaIndex (2,5,8),true,(191599/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(191599/1000000)⟩, ⟨areaIndex (1,5,8),true,(13263/50000)⟩, ⟨areaIndex (0,5,8),true,(62059/500000)⟩,
   ⟨areaIndex (0,5,7),true,(203499/1000000)⟩, ⟨areaIndex (4,8,9),true,(182197/1000000)⟩, ⟨areaIndex (1,2,4),true,(1319/5000)⟩,
   ⟨areaIndex (7,8,9),false,(51709/200000)⟩, ⟨areaIndex (4,5,7),true,(156281/500000)⟩, ⟨areaIndex (3,5,7),true,(214289/500000)⟩,
   ⟨areaIndex (2,4,5),true,(428097/1000000)⟩, ⟨areaIndex (2,3,5),true,(145793/200000)⟩, ⟨areaIndex (2,3,4),true,(214207/500000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 87,[35, 48, 523, 52, 7],⟨areaIndex (3,5,9),false,(44793/100000)⟩⟩, .regular ⟨.polynomial 100,[540, 72, 32, 531, 36],⟨areaIndex (1,2,7),true,(95261/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[0, 54, 535, 73, 38],⟨areaIndex (2,7,9),true,(55171/500000)⟩⟩, .regular ⟨.polynomial 80,[542, 55, 536, 11, 39],⟨areaIndex (3,7,9),true,(75567/500000)⟩⟩,
   .regular ⟨.polynomial 81,[553, 16, 78, 540, 25],⟨areaIndex (0,1,8),true,(112669/500000)⟩⟩, .regular ⟨.polynomial 82,[46, 519, 5, 50, 48],⟨areaIndex (3,5,8),true,(135151/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[48, 520, 10, 522, 12],⟨areaIndex (4,5,8),true,(26789/250000)⟩⟩, .regular ⟨.polynomial 94,[69, 556, 18, 2, 12, 557, 58],⟨areaIndex (0,2,8),true,(249431/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[529, 3, 67, 558, 69, 557, 59],⟨areaIndex (0,8,9),true,(181251/1000000)⟩⟩, .regular ⟨.polynomial 27,[525, 68, 523, 79, 61, 545, 512],⟨areaIndex (7,8,9),true,(179721/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[28, 543, 531, 42, 27, 549, 47],⟨areaIndex (0,3,9),true,(15971/62500)⟩⟩, .regular ⟨.polynomial 88,[534, 9, 26, 541, 551, 539, 62],⟨areaIndex (2,5,7),true,(105337/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(105337/500000)⟩, ⟨areaIndex (0,3,9),true,(15971/62500)⟩, ⟨areaIndex (7,8,9),true,(179721/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(181251/1000000)⟩, ⟨areaIndex (0,2,8),true,(249431/1000000)⟩, ⟨areaIndex (4,5,8),true,(26789/250000)⟩,
   ⟨areaIndex (3,5,8),true,(135151/1000000)⟩, ⟨areaIndex (0,1,8),true,(112669/500000)⟩, ⟨areaIndex (3,7,9),true,(75567/500000)⟩,
   ⟨areaIndex (2,7,9),true,(55171/500000)⟩, ⟨areaIndex (1,2,7),true,(95261/1000000)⟩, ⟨areaIndex (3,5,9),false,(44793/100000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 31,[74, 19, 552, 540, 59, 40, 454],⟨areaIndex (1,4,7),true,(31391/125000)⟩⟩, .regular ⟨.polynomial 61,[75, 6, 23, 549, 60, 40, 518],⟨areaIndex (2,4,8),true,(135991/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[79, 530, 550, 17, 563, 45, 43],⟨areaIndex (0,1,8),true,(46587/200000)⟩⟩, .regular ⟨.polynomial 105,[20, 531, 30, 55, 62, 57, 64],⟨areaIndex (1,7,8),true,(194183/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[27, 68, 539, 13, 25, 12, 458],⟨areaIndex (4,7,9),true,(63551/250000)⟩⟩, .regular ⟨.polynomial 36,[2, 566, 553],⟨areaIndex (0,1,4),true,(83787/200000)⟩⟩,
   .regular ⟨.polynomial 65,[567, 9, 22],⟨areaIndex (0,4,9),true,(7132/15625)⟩⟩, .regular ⟨.polynomial 40,[21, 10, 533],⟨areaIndex (0,5,9),true,(398369/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[18, 559, 550],⟨areaIndex (1,2,3),true,(281261/1000000)⟩⟩, .regular ⟨.polynomial 41,[560, 554, 17],⟨areaIndex (1,3,9),true,(168567/500000)⟩⟩,
   .regular ⟨.polynomial 66,[558, 23, 15],⟨areaIndex (1,4,5),true,(58177/125000)⟩⟩, .regular ⟨.polynomial 42,[10, 556, 6],⟨areaIndex (1,4,9),true,(149583/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(149583/250000)⟩, ⟨areaIndex (1,4,5),true,(58177/125000)⟩, ⟨areaIndex (1,3,9),true,(168567/500000)⟩,
   ⟨areaIndex (1,2,3),true,(281261/1000000)⟩, ⟨areaIndex (0,5,9),true,(398369/1000000)⟩, ⟨areaIndex (0,4,9),true,(7132/15625)⟩,
   ⟨areaIndex (0,1,4),true,(83787/200000)⟩, ⟨areaIndex (4,7,9),true,(63551/250000)⟩, ⟨areaIndex (1,7,8),true,(194183/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(46587/200000)⟩, ⟨areaIndex (2,4,8),true,(135991/1000000)⟩, ⟨areaIndex (1,4,7),true,(31391/125000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 67,[8, 557, 14],⟨areaIndex (1,8,9),true,(58363/125000)⟩⟩, .regular ⟨.polynomial 106,[66, 25, 19],⟨areaIndex (2,3,5),true,(36687/50000)⟩⟩,
   .regular ⟨.polynomial 96,[12, 26, 19],⟨areaIndex (2,4,5),true,(217373/500000)⟩⟩, .regular ⟨.polynomial 90,[555, 24, 10],⟨areaIndex (2,4,9),true,(228773/500000)⟩⟩,
   .regular ⟨.polynomial 43,[68, 25, 18],⟨areaIndex (2,8,9),true,(400027/1000000)⟩⟩, .regular ⟨.polynomial 44,[23, 68, 545],⟨areaIndex (3,5,7),true,(21571/50000)⟩⟩,
   .regular ⟨.polynomial 45,[546, 544, 20],⟨areaIndex (5,7,9),true,(365721/1000000)⟩⟩, .regular ⟨.polynomial 69,[13],⟨areaIndex (1,3,4),false,(290211/500000)⟩⟩,
   .regular ⟨.polynomial 91,[5],⟨areaIndex (2,4,9),false,(282627/500000)⟩⟩, .regular ⟨.polynomial 91,[5],⟨areaIndex (2,4,5),false,(271227/500000)⟩⟩,
   .regular ⟨.polynomial 46,[54],⟨areaIndex (4,5,9),false,(145093/500000)⟩⟩, .regular ⟨.polynomial 47,[14],⟨areaIndex (1,2,5),true,(281261/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(281261/1000000)⟩, ⟨areaIndex (4,5,9),false,(145093/500000)⟩, ⟨areaIndex (2,4,5),false,(271227/500000)⟩,
   ⟨areaIndex (2,4,9),false,(282627/500000)⟩, ⟨areaIndex (1,3,4),false,(290211/500000)⟩, ⟨areaIndex (5,7,9),true,(365721/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(21571/50000)⟩, ⟨areaIndex (2,8,9),true,(400027/1000000)⟩, ⟨areaIndex (2,4,9),true,(228773/500000)⟩,
   ⟨areaIndex (2,4,5),true,(217373/500000)⟩, ⟨areaIndex (2,3,5),true,(36687/50000)⟩, ⟨areaIndex (1,8,9),true,(58363/125000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 97,[9],⟨areaIndex (2,3,4),false,(282627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[549, 573, 586, 22, 26, 15, 558],⟨areaIndex (3,8,9),true,(82141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[550, 574, 587, 23, 19, 14],⟨areaIndex (4,8,9),true,(36977/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[548, 25, 588, 31, 547, 6],⟨areaIndex (2,8,9),false,(506057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[544, 36, 573, 579, 576, 67, 1],⟨areaIndex (4,7,8),true,(116407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[544, 34, 42, 577, 20, 52, 15],⟨areaIndex (2,3,8),true,(205851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[545, 35, 43, 578, 40, 570, 30],⟨areaIndex (2,7,8),true,(27747/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[546, 36, 44, 579, 582, 71, 13],⟨areaIndex (3,7,8),true,(51837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, true⟩,[545, 13, 577, 75, 601, 24],⟨areaIndex (0,5,7),true,(207437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[546, 14, 578, 76, 546],⟨areaIndex (1,5,7),false,(242351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 74, 574, 576, 488, 569],⟨areaIndex (3,5,7),false,(296623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[489, 41, 47, 5, 26, 11],⟨areaIndex (1,2,8),true,(187083/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(187083/1000000)⟩, ⟨areaIndex (3,5,7),false,(296623/500000)⟩, ⟨areaIndex (1,5,7),false,(242351/500000)⟩,
   ⟨areaIndex (0,5,7),true,(207437/1000000)⟩, ⟨areaIndex (3,7,8),true,(51837/250000)⟩, ⟨areaIndex (2,7,8),true,(27747/250000)⟩,
   ⟨areaIndex (2,3,8),true,(205851/500000)⟩, ⟨areaIndex (4,7,8),true,(116407/1000000)⟩, ⟨areaIndex (2,8,9),false,(506057/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(36977/200000)⟩, ⟨areaIndex (3,8,9),true,(82141/500000)⟩, ⟨areaIndex (2,3,4),false,(282627/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[15, 31, 45, 576, 606, 30, 67],⟨areaIndex (0,1,7),true,(204649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[16, 32, 46, 577, 13, 26, 63],⟨areaIndex (1,5,7),true,(41277/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[17, 33, 47, 578, 2, 586, 25],⟨areaIndex (1,7,8),true,(49207/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[18, 34, 48, 579, 17, 16],⟨areaIndex (4,5,7),false,(197529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[19, 35, 49, 580, 19],⟨areaIndex (4,7,9),false,(45239/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[548, 22, 50, 41, 64, 576, 574],⟨areaIndex (3,4,7),true,(24527/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[549, 568, 25, 54, 65, 577, 575],⟨areaIndex (3,4,8),true,(131721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,9, false⟩,[15, 45, 52, 12, 553, 77],⟨areaIndex (3,7,9),false,(64713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 572, 15, 49, 61, 20, 54],⟨areaIndex (1,2,8),true,(94871/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[5, 573, 16, 50, 22, 4],⟨areaIndex (4,8,9),false,(255581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[71, 48, 572, 574, 13, 38],⟨areaIndex (0,5,8),true,(7921/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[72, 49, 573, 575, 9, 73],⟨areaIndex (1,5,8),true,(133351/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(133351/500000)⟩, ⟨areaIndex (0,5,8),true,(7921/62500)⟩, ⟨areaIndex (4,8,9),false,(255581/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94871/500000)⟩, ⟨areaIndex (3,7,9),false,(64713/250000)⟩, ⟨areaIndex (3,4,8),true,(131721/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(24527/100000)⟩, ⟨areaIndex (4,7,9),false,(45239/125000)⟩, ⟨areaIndex (4,5,7),false,(197529/500000)⟩,
   ⟨areaIndex (1,7,8),true,(49207/250000)⟩, ⟨areaIndex (1,5,7),true,(41277/100000)⟩, ⟨areaIndex (0,1,7),true,(204649/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[73, 50, 574, 576, 48, 80],⟨areaIndex (2,5,8),true,(24071/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,9, false⟩,[74, 51, 575, 577, 60, 5],⟨areaIndex (3,8,9),false,(314667/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 578],⟨areaIndex (2,5,9),true,(355419/500000)⟩⟩, .regular ⟨.polynomial 1,[14, 608, 596],⟨areaIndex (0,1,9),true,(390649/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[613, 55, 25],⟨areaIndex (0,4,9),true,(7174/15625)⟩⟩, .regular ⟨.polynomial 72,[6, 56, 579],⟨areaIndex (0,5,9),true,(400987/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[602, 6, 59],⟨areaIndex (1,4,5),true,(233429/500000)⟩⟩, .regular ⟨.polynomial 53,[17, 600, 36],⟨areaIndex (1,5,9),true,(871491/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[569, 18, 601],⟨areaIndex (5,7,9),false,(437653/1000000)⟩⟩, .regular ⟨.polynomial 107,[570, 9, 583],⟨areaIndex (1,8,9),false,(583721/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[19, 603, 60],⟨areaIndex (1,8,9),true,(469549/1000000)⟩⟩, .regular ⟨.polynomial 54,[601, 599, 17],⟨areaIndex (2,3,4),true,(43127/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(43127/100000)⟩, ⟨areaIndex (1,8,9),true,(469549/1000000)⟩, ⟨areaIndex (1,8,9),false,(583721/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(437653/1000000)⟩, ⟨areaIndex (1,5,9),true,(871491/1000000)⟩, ⟨areaIndex (1,4,5),true,(233429/500000)⟩,
   ⟨areaIndex (0,5,9),true,(400987/1000000)⟩, ⟨areaIndex (0,4,9),true,(7174/15625)⟩, ⟨areaIndex (0,1,9),true,(390649/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(355419/500000)⟩, ⟨areaIndex (3,8,9),false,(314667/1000000)⟩, ⟨areaIndex (2,5,8),true,(24071/125000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 104,[30, 11, 66],⟨areaIndex (2,3,5),true,(739421/1000000)⟩⟩, .regular ⟨.polynomial 98,[59, 12, 66],⟨areaIndex (2,4,5),true,(87143/200000)⟩⟩,
   .regular ⟨.polynomial 75,[68, 30, 590],⟨areaIndex (3,5,7),true,(435499/1000000)⟩⟩, .regular ⟨.polynomial 55,[68, 34, 591],⟨areaIndex (4,5,7),true,(316563/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[7, 592, 590],⟨areaIndex (7,8,9),false,(251653/1000000)⟩⟩, .regular ⟨.polynomial 92,[56, 3, 41, 5, 519],⟨areaIndex (1,2,4),true,(67213/250000)⟩⟩,
   .regular ⟨.polynomial 77,[627, 54, 13, 614, 590],⟨areaIndex (4,8,9),true,(185357/1000000)⟩⟩, .regular ⟨.polynomial 93,[636, 48, 13, 29, 580],⟨areaIndex (0,5,7),true,(211493/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[0, 594, 14, 596, 11],⟨areaIndex (0,5,8),true,(2603/20000)⟩⟩, .regular ⟨.polynomial 58,[31, 595, 13, 597, 12],⟨areaIndex (1,5,8),true,(272901/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 596, 19, 598, 13],⟨areaIndex (2,5,8),true,(97909/500000)⟩⟩, .regular ⟨.polynomial 87,[36, 48, 606, 52, 7],⟨areaIndex (3,5,9),false,(218187/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(218187/500000)⟩, ⟨areaIndex (2,5,8),true,(97909/500000)⟩, ⟨areaIndex (1,5,8),true,(272901/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2603/20000)⟩, ⟨areaIndex (0,5,7),true,(211493/1000000)⟩, ⟨areaIndex (4,8,9),true,(185357/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(67213/250000)⟩, ⟨areaIndex (7,8,9),false,(251653/1000000)⟩, ⟨areaIndex (4,5,7),true,(316563/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(435499/1000000)⟩, ⟨areaIndex (2,4,5),true,(87143/200000)⟩, ⟨areaIndex (2,3,5),true,(739421/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 100,[623, 72, 34, 614, 37],⟨areaIndex (1,2,7),true,(97733/1000000)⟩⟩, .regular ⟨.polynomial 101,[0, 54, 618, 73, 39],⟨areaIndex (2,7,9),true,(28541/250000)⟩⟩,
   .regular ⟨.polynomial 80,[625, 55, 619, 11, 40],⟨areaIndex (3,7,9),true,(15373/100000)⟩⟩, .regular ⟨.polynomial 81,[636, 16, 78, 623, 29],⟨areaIndex (0,1,8),true,(236811/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[46, 602, 5, 50, 48],⟨areaIndex (3,5,8),true,(34807/250000)⟩⟩, .regular ⟨.polynomial 102,[48, 603, 10, 605, 12],⟨areaIndex (4,5,8),true,(55759/500000)⟩⟩,
   .regular ⟨.polynomial 94,[69, 639, 18, 2, 12, 640, 58],⟨areaIndex (0,2,8),true,(2641/10000)⟩⟩, .regular ⟨.polynomial 83,[612, 3, 67, 641, 69, 640, 59],⟨areaIndex (0,8,9),true,(187831/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[20, 10, 615, 35, 19, 628, 58],⟨areaIndex (1,3,8),true,(47033/125000)⟩⟩, .regular ⟨.polynomial 109,[609, 65, 607, 621, 62, 79, 59],⟨areaIndex (7,8,9),true,(23259/125000)⟩⟩,
   .regular ⟨.polynomial 88,[617, 9, 27, 624, 634, 622, 62],⟨areaIndex (2,5,7),true,(107893/500000)⟩⟩, .regular ⟨.polynomial 31,[74, 19, 635, 623, 59, 41, 537],⟨areaIndex (1,4,7),true,(254423/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(254423/1000000)⟩, ⟨areaIndex (2,5,7),true,(107893/500000)⟩, ⟨areaIndex (7,8,9),true,(23259/125000)⟩,
   ⟨areaIndex (1,3,8),true,(47033/125000)⟩, ⟨areaIndex (0,8,9),true,(187831/1000000)⟩, ⟨areaIndex (0,2,8),true,(2641/10000)⟩,
   ⟨areaIndex (4,5,8),true,(55759/500000)⟩, ⟨areaIndex (3,5,8),true,(34807/250000)⟩, ⟨areaIndex (0,1,8),true,(236811/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(15373/100000)⟩, ⟨areaIndex (2,7,9),true,(28541/250000)⟩, ⟨areaIndex (1,2,7),true,(97733/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 61,[75, 6, 23, 632, 60, 41, 601],⟨areaIndex (2,4,8),true,(138809/1000000)⟩⟩, .regular ⟨.polynomial 32,[79, 613, 633, 17, 646, 47, 45],⟨areaIndex (0,1,8),true,(245577/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[20, 614, 31, 55, 62, 57, 64],⟨areaIndex (1,7,8),true,(20197/100000)⟩⟩, .regular ⟨.polynomial 64,[27, 68, 622, 13, 25, 12, 541],⟨areaIndex (4,7,9),true,(259453/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 649, 636],⟨areaIndex (0,1,4),true,(431577/1000000)⟩⟩, .regular ⟨.polynomial 65,[650, 9, 22],⟨areaIndex (0,4,9),true,(116547/250000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 10, 616],⟨areaIndex (0,5,9),true,(410981/1000000)⟩⟩, .regular ⟨.polynomial 103,[18, 642, 633],⟨areaIndex (1,2,3),true,(283733/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[643, 58, 57],⟨areaIndex (1,3,5),false,(246237/250000)⟩⟩, .regular ⟨.polynomial 41,[644, 638, 18],⟨areaIndex (1,3,9),true,(33973/100000)⟩⟩,
   .regular ⟨.polynomial 66,[642, 24, 16],⟨areaIndex (1,4,5),true,(477419/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 640, 7],⟨areaIndex (1,4,9),true,(151719/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(151719/250000)⟩, ⟨areaIndex (1,4,5),true,(477419/1000000)⟩, ⟨areaIndex (1,3,9),true,(33973/100000)⟩,
   ⟨areaIndex (1,3,5),false,(246237/250000)⟩, ⟨areaIndex (1,2,3),true,(283733/1000000)⟩, ⟨areaIndex (0,5,9),true,(410981/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(116547/250000)⟩, ⟨areaIndex (0,1,4),true,(431577/1000000)⟩, ⟨areaIndex (4,7,9),true,(259453/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(20197/100000)⟩, ⟨areaIndex (0,1,8),true,(245577/1000000)⟩, ⟨areaIndex (2,4,8),true,(138809/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 95,[644, 38, 50],⟨areaIndex (1,4,9),false,(373151/500000)⟩⟩, .regular ⟨.polynomial 67,[10, 642, 15],⟨areaIndex (1,8,9),true,(240521/500000)⟩⟩,
   .regular ⟨.polynomial 106,[68, 27, 21],⟨areaIndex (2,3,5),true,(186687/250000)⟩⟩, .regular ⟨.polynomial 96,[14, 28, 21],⟨areaIndex (2,4,5),true,(89229/200000)⟩⟩,
   .regular ⟨.polynomial 90,[640, 26, 12],⟨areaIndex (2,4,9),true,(466617/1000000)⟩⟩, .regular ⟨.polynomial 43,[70, 27, 19],⟨areaIndex (2,8,9),true,(51403/125000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 70, 630],⟨areaIndex (3,5,7),true,(54947/125000)⟩⟩, .regular ⟨.polynomial 45,[631, 629, 21],⟨areaIndex (5,7,9),true,(46509/125000)⟩⟩,
   .regular ⟨.polynomial 69,[15],⟨areaIndex (1,3,4),false,(28389/50000)⟩⟩, .regular ⟨.polynomial 91,[5],⟨areaIndex (2,4,9),false,(110771/200000)⟩⟩,
   .regular ⟨.polynomial 91,[5],⟨areaIndex (2,4,5),false,(533383/1000000)⟩⟩, .regular ⟨.polynomial 46,[56],⟨areaIndex (4,5,9),false,(144581/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(144581/500000)⟩, ⟨areaIndex (2,4,5),false,(533383/1000000)⟩, ⟨areaIndex (2,4,9),false,(110771/200000)⟩,
   ⟨areaIndex (1,3,4),false,(28389/50000)⟩, ⟨areaIndex (5,7,9),true,(46509/125000)⟩, ⟨areaIndex (3,5,7),true,(54947/125000)⟩,
   ⟨areaIndex (2,8,9),true,(51403/125000)⟩, ⟨areaIndex (2,4,9),true,(466617/1000000)⟩, ⟨areaIndex (2,4,5),true,(89229/200000)⟩,
   ⟨areaIndex (2,3,5),true,(186687/250000)⟩, ⟨areaIndex (1,8,9),true,(240521/500000)⟩, ⟨areaIndex (1,4,9),false,(373151/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 47,[16],⟨areaIndex (1,2,5),true,(283733/1000000)⟩⟩, .regular ⟨.polynomial 97,[9],⟨areaIndex (2,3,4),false,(110771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[634, 658, 671, 24, 20, 14],⟨areaIndex (4,8,9),true,(18809/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[632, 26, 672, 32, 631, 5],⟨areaIndex (2,8,9),false,(125107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[628, 37, 657, 663, 660, 69, 1],⟨areaIndex (4,7,8),true,(117067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[628, 35, 43, 661, 21, 53, 14],⟨areaIndex (2,3,8),true,(417727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[629, 36, 44, 662, 41, 654, 31],⟨areaIndex (2,7,8),true,(28053/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[630, 37, 45, 663, 666, 73, 12],⟨areaIndex (3,7,8),true,(211657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,0,5, true⟩,[629, 12, 661, 78, 685, 25],⟨areaIndex (0,5,7),true,(216491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[630, 13, 662, 79, 22, 20],⟨areaIndex (1,4,7),false,(331341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[631, 14, 663, 80, 631],⟨areaIndex (1,5,7),false,(478351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 77, 659, 661, 573, 654],⟨areaIndex (3,5,7),false,(586789/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(586789/1000000)⟩, ⟨areaIndex (1,5,7),false,(478351/1000000)⟩, ⟨areaIndex (1,4,7),false,(331341/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(216491/1000000)⟩, ⟨areaIndex (3,7,8),true,(211657/1000000)⟩, ⟨areaIndex (2,7,8),true,(28053/250000)⟩,
   ⟨areaIndex (2,3,8),true,(417727/1000000)⟩, ⟨areaIndex (4,7,8),true,(117067/1000000)⟩, ⟨areaIndex (2,8,9),false,(125107/250000)⟩,
   ⟨areaIndex (4,8,9),true,(18809/100000)⟩, ⟨areaIndex (2,3,4),false,(110771/200000)⟩, ⟨areaIndex (1,2,5),true,(283733/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[574, 43, 49, 6, 28, 11],⟨areaIndex (1,2,8),true,(47983/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[15, 33, 47, 661, 691, 32, 69],⟨areaIndex (0,1,7),true,(212769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[16, 34, 48, 662, 13, 27, 66],⟨areaIndex (1,5,7),true,(422349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[17, 35, 49, 663, 2, 671, 25],⟨areaIndex (1,7,8),true,(102251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[18, 36, 50, 664, 17, 16],⟨areaIndex (4,5,7),false,(382431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[19, 37, 51, 665, 19],⟨areaIndex (4,7,9),false,(346691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[633, 22, 52, 43, 66, 661, 659],⟨areaIndex (3,4,7),true,(124617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[634, 653, 25, 56, 67, 662, 660],⟨areaIndex (3,4,8),true,(132051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,9, false⟩,[16, 46, 54, 13, 638, 78],⟨areaIndex (3,7,9),false,(255261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 657, 16, 51, 63, 20, 56],⟨areaIndex (1,2,8),true,(98141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[5, 658, 17, 52, 22, 4],⟨areaIndex (4,8,9),false,(61193/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,5, true⟩,[74, 49, 657, 659, 14, 40],⟨areaIndex (0,5,8),true,(26667/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(26667/200000)⟩, ⟨areaIndex (4,8,9),false,(61193/250000)⟩, ⟨areaIndex (1,2,8),true,(98141/500000)⟩,
   ⟨areaIndex (3,7,9),false,(255261/1000000)⟩, ⟨areaIndex (3,4,8),true,(132051/1000000)⟩, ⟨areaIndex (3,4,7),true,(124617/500000)⟩,
   ⟨areaIndex (4,7,9),false,(346691/1000000)⟩, ⟨areaIndex (4,5,7),false,(382431/1000000)⟩, ⟨areaIndex (1,7,8),true,(102251/500000)⟩,
   ⟨areaIndex (1,5,7),true,(422349/1000000)⟩, ⟨areaIndex (0,1,7),true,(212769/1000000)⟩, ⟨areaIndex (1,2,8),true,(47983/250000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,1,3, true⟩,[75, 50, 658, 660, 39, 683, 38],⟨areaIndex (1,3,8),false,(474397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[76, 51, 659, 661, 10, 77],⟨areaIndex (1,5,8),true,(274937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, true⟩,[77, 52, 660, 662, 15, 679],⟨areaIndex (1,7,8),false,(255293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[78, 53, 661, 663, 52, 84],⟨areaIndex (2,5,8),true,(24613/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,9, false⟩,[79, 54, 662, 664, 64, 7],⟨areaIndex (3,8,9),false,(7629/25000)⟩⟩, .regular ⟨.polynomial 50,[22, 665],⟨areaIndex (2,5,9),true,(356031/500000)⟩⟩,
   .regular ⟨.polynomial 51,[700, 699, 10],⟨areaIndex (0,3,4),true,(318051/1000000)⟩⟩, .regular ⟨.polynomial 71,[700, 59, 28],⟨areaIndex (0,4,9),true,(468921/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[8, 60, 666],⟨areaIndex (0,5,9),true,(207083/500000)⟩⟩, .regular ⟨.polynomial 111,[60, 7, 64],⟨areaIndex (1,3,5),true,(790429/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[690, 8, 64],⟨areaIndex (1,4,5),true,(95891/200000)⟩⟩, .regular ⟨.polynomial 53,[20, 688, 39],⟨areaIndex (1,5,9),true,(887421/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(887421/1000000)⟩, ⟨areaIndex (1,4,5),true,(95891/200000)⟩, ⟨areaIndex (1,3,5),true,(790429/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(207083/500000)⟩, ⟨areaIndex (0,4,9),true,(468921/1000000)⟩, ⟨areaIndex (0,3,4),true,(318051/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(356031/500000)⟩, ⟨areaIndex (3,8,9),false,(7629/25000)⟩, ⟨areaIndex (2,5,8),true,(24613/125000)⟩,
   ⟨areaIndex (1,7,8),false,(255293/1000000)⟩, ⟨areaIndex (1,5,8),true,(274937/1000000)⟩, ⟨areaIndex (1,3,8),false,(474397/1000000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 53,[657, 21, 689],⟨areaIndex (5,7,9),false,(214037/500000)⟩⟩, .regular ⟨.polynomial 107,[658, 11, 671],⟨areaIndex (1,8,9),false,(287743/500000)⟩⟩,
   .regular ⟨.polynomial 74,[22, 691, 64],⟨areaIndex (1,8,9),true,(241787/500000)⟩⟩, .regular ⟨.polynomial 54,[689, 687, 20],⟨areaIndex (2,3,4),true,(217617/500000)⟩⟩,
   .regular ⟨.polynomial 104,[34, 12, 71],⟨areaIndex (2,3,5),true,(753859/1000000)⟩⟩, .regular ⟨.polynomial 98,[64, 13, 71],⟨areaIndex (2,4,5),true,(447231/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[73, 34, 678],⟨areaIndex (3,5,7),true,(88777/200000)⟩⟩, .regular ⟨.polynomial 55,[73, 38, 679],⟨areaIndex (4,5,7),true,(64317/200000)⟩⟩,
   .regular ⟨.polynomial 99,[7, 680, 678],⟨areaIndex (7,8,9),false,(121037/500000)⟩⟩, .regular ⟨.polynomial 92,[61, 3, 44, 5, 607],⟨areaIndex (1,2,4),true,(276057/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[715, 58, 14, 702, 678],⟨areaIndex (4,8,9),true,(188569/1000000)⟩⟩, .regular ⟨.polynomial 112,[1, 690, 12, 7, 48],⟨areaIndex (1,3,4),true,(219681/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(219681/500000)⟩, ⟨areaIndex (4,8,9),true,(188569/1000000)⟩, ⟨areaIndex (1,2,4),true,(276057/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(121037/500000)⟩, ⟨areaIndex (4,5,7),true,(64317/200000)⟩, ⟨areaIndex (3,5,7),true,(88777/200000)⟩,
   ⟨areaIndex (2,4,5),true,(447231/1000000)⟩, ⟨areaIndex (2,3,5),true,(753859/1000000)⟩, ⟨areaIndex (2,3,4),true,(217617/500000)⟩,
   ⟨areaIndex (1,8,9),true,(241787/500000)⟩, ⟨areaIndex (1,8,9),false,(287743/500000)⟩, ⟨areaIndex (5,7,9),false,(214037/500000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 13,[725, 18, 15, 47, 669],⟨areaIndex (0,2,5),true,(3043/15625)⟩⟩, .regular ⟨.polynomial 93,[726, 53, 16, 34, 670],⟨areaIndex (0,5,7),true,(22209/100000)⟩⟩,
   .regular ⟨.polynomial 58,[35, 684, 14, 686, 13],⟨areaIndex (1,5,8),true,(5691/20000)⟩⟩, .regular ⟨.polynomial 18,[76, 685, 21, 687, 14],⟨areaIndex (2,5,8),true,(25197/125000)⟩⟩,
   .regular ⟨.polynomial 100,[711, 77, 37, 702, 40],⟨areaIndex (1,2,7),true,(101137/1000000)⟩⟩, .regular ⟨.polynomial 113,[0, 689, 38, 46, 26],⟨areaIndex (2,5,7),true,(222483/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[1, 58, 707, 0, 43],⟨areaIndex (2,7,9),true,(121921/1000000)⟩⟩, .regular ⟨.polynomial 80,[714, 59, 708, 12, 44],⟨areaIndex (3,7,9),true,(39659/250000)⟩⟩,
   .regular ⟨.polynomial 81,[725, 17, 84, 712, 33],⟨areaIndex (0,1,8),true,(255097/1000000)⟩⟩, .regular ⟨.polynomial 102,[52, 691, 10, 693, 12],⟨areaIndex (4,5,8),true,(117419/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[699, 1, 70, 728, 72, 727, 61],⟨areaIndex (0,8,9),true,(196833/1000000)⟩⟩, .regular ⟨.polynomial 84,[28, 712, 700, 45, 27, 718, 49],⟨areaIndex (0,3,9),true,(70151/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(70151/250000)⟩, ⟨areaIndex (0,8,9),true,(196833/1000000)⟩, ⟨areaIndex (4,5,8),true,(117419/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(255097/1000000)⟩, ⟨areaIndex (3,7,9),true,(39659/250000)⟩, ⟨areaIndex (2,7,9),true,(121921/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(222483/1000000)⟩, ⟨areaIndex (1,2,7),true,(101137/1000000)⟩, ⟨areaIndex (2,5,8),true,(25197/125000)⟩,
   ⟨areaIndex (1,5,8),true,(5691/20000)⟩, ⟨areaIndex (0,5,7),true,(22209/100000)⟩, ⟨areaIndex (0,2,5),true,(3043/15625)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 108,[20, 9, 703, 38, 19, 716, 35],⟨areaIndex (2,4,5),true,(447323/1000000)⟩⟩, .regular ⟨.polynomial 108,[21, 10, 704, 39, 20, 717, 62],⟨areaIndex (1,3,8),true,(198927/500000)⟩⟩,
   .regular ⟨.polynomial 29,[66, 16, 715, 1, 26, 710, 51],⟨areaIndex (2,4,9),true,(474221/1000000)⟩⟩, .regular ⟨.polynomial 109,[699, 0, 697, 711, 67, 86, 64],⟨areaIndex (7,8,9),true,(12233/62500)⟩⟩,
   .regular ⟨.polynomial 88,[707, 11, 29, 714, 30, 712, 67],⟨areaIndex (2,5,7),true,(224567/1000000)⟩⟩, .regular ⟨.polynomial 31,[81, 21, 31, 713, 64, 46, 627],⟨areaIndex (1,4,7),true,(129807/500000)⟩⟩,
   .regular ⟨.polynomial 61,[82, 8, 25, 722, 65, 46, 81],⟨areaIndex (2,4,8),true,(35761/250000)⟩⟩, .regular ⟨.polynomial 32,[86, 703, 723, 17, 736, 52, 50],⟨areaIndex (0,1,8),true,(130833/500000)⟩⟩,
   .regular ⟨.polynomial 114,[49, 702, 12, 10, 709, 704, 50],⟨areaIndex (3,5,8),true,(36383/250000)⟩⟩, .regular ⟨.polynomial 105,[23, 705, 34, 62, 68, 64, 70],⟨areaIndex (1,7,8),true,(211273/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[30, 74, 713, 15, 9, 14, 632],⟨areaIndex (4,7,9),true,(269281/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 740, 727],⟨areaIndex (0,1,4),true,(223833/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(223833/500000)⟩, ⟨areaIndex (4,7,9),true,(269281/1000000)⟩, ⟨areaIndex (1,7,8),true,(211273/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(36383/250000)⟩, ⟨areaIndex (0,1,8),true,(130833/500000)⟩, ⟨areaIndex (2,4,8),true,(35761/250000)⟩,
   ⟨areaIndex (1,4,7),true,(129807/500000)⟩, ⟨areaIndex (2,5,7),true,(224567/1000000)⟩, ⟨areaIndex (7,8,9),true,(12233/62500)⟩,
   ⟨areaIndex (2,4,9),true,(474221/1000000)⟩, ⟨areaIndex (1,3,8),true,(198927/500000)⟩, ⟨areaIndex (2,4,5),true,(447323/1000000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 65,[741, 13, 25],⟨areaIndex (0,4,9),true,(239201/500000)⟩⟩, .regular ⟨.polynomial 103,[20, 732, 723],⟨areaIndex (1,2,3),true,(287137/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[733, 63, 62],⟨areaIndex (1,3,5),false,(48607/50000)⟩⟩, .regular ⟨.polynomial 115,[13, 24, 6],⟨areaIndex (1,3,5),true,(25873/31250)⟩⟩,
   .regular ⟨.polynomial 116,[0, 90, 697],⟨areaIndex (3,5,9),true,(224243/1000000)⟩⟩, .regular ⟨.polynomial 117,[736, 15, 50],⟨areaIndex (3,7,8),true,(235561/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[737, 731, 22],⟨areaIndex (1,3,9),true,(86159/250000)⟩⟩, .regular ⟨.polynomial 118,[17, 41, 50],⟨areaIndex (1,3,9),false,(60349/125000)⟩⟩,
   .regular ⟨.polynomial 119,[14, 69, 63],⟨areaIndex (1,4,5),false,(37573/62500)⟩⟩, .regular ⟨.polynomial 66,[737, 30, 23],⟨areaIndex (1,4,5),true,(494969/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 735, 11],⟨areaIndex (1,4,9),true,(124379/200000)⟩⟩, .regular ⟨.polynomial 95,[739, 45, 60],⟨areaIndex (1,4,9),false,(363629/500000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(363629/500000)⟩, ⟨areaIndex (1,4,9),true,(124379/200000)⟩, ⟨areaIndex (1,4,5),true,(494969/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(37573/62500)⟩, ⟨areaIndex (1,3,9),false,(60349/125000)⟩, ⟨areaIndex (1,3,9),true,(86159/250000)⟩,
   ⟨areaIndex (3,7,8),true,(235561/1000000)⟩, ⟨areaIndex (3,5,9),true,(224243/1000000)⟩, ⟨areaIndex (1,3,5),true,(25873/31250)⟩,
   ⟨areaIndex (1,3,5),false,(48607/50000)⟩, ⟨areaIndex (1,2,3),true,(287137/1000000)⟩, ⟨areaIndex (0,4,9),true,(239201/500000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 67,[14, 737, 20],⟨areaIndex (1,8,9),true,(500001/1000000)⟩⟩, .regular ⟨.polynomial 120,[735, 78, 7],⟨areaIndex (2,3,8),true,(440773/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[19, 34, 28],⟨areaIndex (2,4,5),true,(462039/1000000)⟩⟩, .regular ⟨.polynomial 90,[735, 32, 16],⟨areaIndex (2,4,9),true,(242101/500000)⟩⟩,
   .regular ⟨.polynomial 121,[23, 33, 92],⟨areaIndex (2,5,9),true,(4491/6250)⟩⟩, .regular ⟨.polynomial 44,[20, 11, 725],⟨areaIndex (3,5,7),true,(474093/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[32, 85, 726],⟨areaIndex (4,5,7),true,(163743/500000)⟩⟩, .regular ⟨.polynomial 45,[727, 725, 27],⟨areaIndex (5,7,9),true,(11929/31250)⟩⟩,
   .regular ⟨.polynomial 69,[20],⟨areaIndex (1,3,4),false,(551691/1000000)⟩⟩, .regular ⟨.polynomial 91,[6],⟨areaIndex (2,4,9),false,(537961/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[6],⟨areaIndex (2,4,5),false,(257899/500000)⟩⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (4,5,9),false,(1759/6250)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(1759/6250)⟩, ⟨areaIndex (2,4,5),false,(257899/500000)⟩, ⟨areaIndex (2,4,9),false,(537961/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(551691/1000000)⟩, ⟨areaIndex (5,7,9),true,(11929/31250)⟩, ⟨areaIndex (4,5,7),true,(163743/500000)⟩,
   ⟨areaIndex (3,5,7),true,(474093/1000000)⟩, ⟨areaIndex (2,5,9),true,(4491/6250)⟩, ⟨areaIndex (2,4,9),true,(242101/500000)⟩,
   ⟨areaIndex (2,4,5),true,(462039/1000000)⟩, ⟨areaIndex (2,3,8),true,(440773/1000000)⟩, ⟨areaIndex (1,8,9),true,(500001/1000000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.support 122 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [5, 59] ⟨areaIndex (4,5,9),true,(190449/1000000)⟩, .regular ⟨.polynomial 47,[23],⟨areaIndex (1,2,5),true,(287137/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[11],⟨areaIndex (2,3,4),false,(537961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[731, 755, 768, 31, 50, 1, 4],⟨areaIndex (2,5,8),false,(250509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[732, 756, 769, 32, 69, 52],⟨areaIndex (3,4,8),true,(66381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[733, 757, 770, 33, 41, 22, 742],⟨areaIndex (3,8,9),true,(169991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[734, 758, 771, 34, 29, 19],⟨areaIndex (4,8,9),true,(6027/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[23, 47, 756, 762, 759, 2, 0],⟨areaIndex (4,7,8),true,(14987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[23, 46, 53, 760, 51, 752, 39],⟨areaIndex (2,7,8),true,(57471/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[726, 13, 758, 90, 23, 21],⟨areaIndex (1,4,7),false,(312511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[727, 14, 759, 91, 727],⟨areaIndex (1,5,7),false,(93739/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,5, false⟩,[728, 15, 760, 92, 9, 722],⟨areaIndex (2,5,7),false,(142019/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(142019/500000)⟩, ⟨areaIndex (1,5,7),false,(93739/200000)⟩, ⟨areaIndex (1,4,7),false,(312511/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(57471/500000)⟩, ⟨areaIndex (4,7,8),true,(14987/125000)⟩, ⟨areaIndex (4,8,9),true,(6027/31250)⟩,
   ⟨areaIndex (3,8,9),true,(169991/1000000)⟩, ⟨areaIndex (3,4,8),true,(66381/500000)⟩, ⟨areaIndex (2,5,8),false,(250509/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(537961/1000000)⟩, ⟨areaIndex (1,2,5),true,(287137/1000000)⟩, ⟨areaIndex (4,5,9),true,(190449/1000000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[729, 16, 761, 93, 29, 31],⟨areaIndex (3,7,9),true,(10097/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[730, 17, 762, 94, 26, 12],⟨areaIndex (4,7,9),true,(54081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,5, false⟩,[731, 744, 25, 59, 34, 33],⟨areaIndex (3,5,8),true,(597/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 92, 759, 761, 673, 754],⟨areaIndex (3,5,7),false,(36083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[674, 1, 60, 26, 38, 14],⟨areaIndex (1,2,8),true,(101677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[19, 3, 58, 761, 15, 31, 77],⟨areaIndex (1,5,7),true,(438013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[20, 4, 59, 762, 1, 770, 29],⟨areaIndex (1,7,8),true,(218829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[21, 5, 60, 763, 28, 26],⟨areaIndex (2,5,7),true,(45787/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[22, 6, 61, 764, 21, 20],⟨areaIndex (4,5,7),false,(179193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[23, 7, 62, 765, 23],⟨areaIndex (4,7,9),false,(2019/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[733, 26, 63, 2, 78, 761, 759],⟨areaIndex (3,4,7),true,(255167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 755, 15, 61, 73, 21, 66],⟨areaIndex (1,2,8),true,(208753/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(208753/1000000)⟩, ⟨areaIndex (3,4,7),true,(255167/1000000)⟩, ⟨areaIndex (4,7,9),false,(2019/6250)⟩,
   ⟨areaIndex (4,5,7),false,(179193/500000)⟩, ⟨areaIndex (2,5,7),true,(45787/200000)⟩, ⟨areaIndex (1,7,8),true,(218829/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(438013/1000000)⟩, ⟨areaIndex (1,2,8),true,(101677/500000)⟩, ⟨areaIndex (3,5,7),false,(36083/62500)⟩,
   ⟨areaIndex (3,5,8),true,(597/4000)⟩, ⟨areaIndex (4,7,9),true,(54081/200000)⟩, ⟨areaIndex (3,7,9),true,(10097/62500)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[3, 756, 16, 62, 10, 28],⟨areaIndex (7,8,9),true,(98937/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,3, true⟩,[84, 0, 755, 757, 46, 780, 42],⟨areaIndex (1,3,8),false,(56833/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[85, 1, 756, 758, 8, 86],⟨areaIndex (1,5,8),true,(287953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,7, true⟩,[86, 2, 757, 759, 16, 776],⟨areaIndex (1,7,8),false,(244841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[87, 3, 758, 760, 29, 772, 36],⟨areaIndex (2,4,8),false,(41571/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[88, 4, 759, 761, 9, 36],⟨areaIndex (2,5,8),true,(41169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,5, false⟩,[89, 5, 760, 762, 36, 49],⟨areaIndex (3,5,8),true,(30343/200000)⟩⟩, .regular ⟨.polynomial 51,[797, 796, 26],⟨areaIndex (0,3,4),true,(159381/500000)⟩⟩,
   .regular ⟨.polynomial 52,[787, 781, 19],⟨areaIndex (1,3,9),true,(10861/31250)⟩⟩, .regular ⟨.polynomial 2,[785, 6, 71],⟨areaIndex (1,4,5),true,(124593/250000)⟩⟩,
   .regular ⟨.polynomial 73,[64, 783, 20],⟨areaIndex (1,4,9),true,(623019/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 784, 39],⟨areaIndex (1,5,9),true,(912741/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(912741/1000000)⟩, ⟨areaIndex (1,4,9),true,(623019/1000000)⟩, ⟨areaIndex (1,4,5),true,(124593/250000)⟩,
   ⟨areaIndex (1,3,9),true,(10861/31250)⟩, ⟨areaIndex (0,3,4),true,(159381/500000)⟩, ⟨areaIndex (3,5,8),true,(30343/200000)⟩,
   ⟨areaIndex (2,5,8),true,(41169/200000)⟩, ⟨areaIndex (2,4,8),false,(41571/250000)⟩, ⟨areaIndex (1,7,8),false,(244841/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(287953/1000000)⟩, ⟨areaIndex (1,3,8),false,(56833/125000)⟩, ⟨areaIndex (7,8,9),true,(98937/500000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 53,[753, 18, 785],⟨areaIndex (5,7,9),false,(41241/100000)⟩⟩, .regular ⟨.polynomial 107,[754, 10, 767],⟨areaIndex (1,8,9),false,(56247/100000)⟩⟩,
   .regular ⟨.polynomial 74,[19, 787, 13],⟨areaIndex (1,8,9),true,(509703/1000000)⟩⟩, .regular ⟨.polynomial 54,[785, 783, 16],⟨areaIndex (2,3,4),true,(441167/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[786, 31, 58],⟨areaIndex (2,3,8),true,(443503/1000000)⟩⟩, .regular ⟨.polynomial 98,[70, 11, 79],⟨areaIndex (2,4,5),true,(116577/250000)⟩⟩,
   .regular ⟨.polynomial 124,[22, 83, 46],⟨areaIndex (2,5,9),true,(91573/125000)⟩⟩, .regular ⟨.polynomial 125,[34, 84, 18],⟨areaIndex (2,8,9),true,(434737/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[13, 62, 776],⟨areaIndex (3,5,7),true,(120069/250000)⟩⟩, .regular ⟨.polynomial 55,[83, 37, 777],⟨areaIndex (4,5,7),true,(66063/200000)⟩⟩,
   .regular ⟨.polynomial 99,[778, 776, 21],⟨areaIndex (5,7,9),true,(191937/500000)⟩⟩, .regular ⟨.polynomial 99,[10, 779, 777],⟨areaIndex (7,8,9),false,(22641/100000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(22641/100000)⟩, ⟨areaIndex (5,7,9),true,(191937/500000)⟩, ⟨areaIndex (4,5,7),true,(66063/200000)⟩,
   ⟨areaIndex (3,5,7),true,(120069/250000)⟩, ⟨areaIndex (2,8,9),true,(434737/1000000)⟩, ⟨areaIndex (2,5,9),true,(91573/125000)⟩,
   ⟨areaIndex (2,4,5),true,(116577/250000)⟩, ⟨areaIndex (2,3,8),true,(443503/1000000)⟩, ⟨areaIndex (2,3,4),true,(441167/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(509703/1000000)⟩, ⟨areaIndex (1,8,9),false,(56247/100000)⟩, ⟨areaIndex (5,7,9),false,(41241/100000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 92,[70, 6, 46, 8, 706],⟨areaIndex (1,2,4),true,(287287/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 90, 793, 6, 51],⟨areaIndex (2,5,7),true,(232327/1000000)⟩⟩,
   .regular ⟨.polynomial 126,[74, 10, 18, 1, 775],⟨areaIndex (1,3,4),true,(443213/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 803, 816, 0, 779],⟨areaIndex (3,4,8),true,(133561/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[3, 0, 804, 12, 55],⟨areaIndex (2,4,8),true,(143919/1000000)⟩⟩, .regular ⟨.polynomial 128,[4, 7, 19, 797, 54],⟨areaIndex (1,4,7),true,(54767/200000)⟩⟩,
   .regular ⟨.polynomial 58,[36, 784, 18, 786, 17],⟨areaIndex (1,5,8),true,(1523/5000)⟩⟩, .regular ⟨.polynomial 100,[810, 5, 37, 801, 39],⟨areaIndex (1,2,7),true,(107983/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[0, 788, 38, 47, 28],⟨areaIndex (2,5,7),true,(246643/1000000)⟩⟩, .regular ⟨.polynomial 101,[1, 10, 806, 0, 46],⟨areaIndex (2,7,9),true,(6869/50000)⟩⟩,
   .regular ⟨.polynomial 80,[813, 11, 807, 13, 47],⟨areaIndex (3,7,9),true,(171467/1000000)⟩⟩, .regular ⟨.polynomial 129,[5, 12, 808, 13, 48],⟨areaIndex (4,7,9),true,(14491/50000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(14491/50000)⟩, ⟨areaIndex (3,7,9),true,(171467/1000000)⟩, ⟨areaIndex (2,7,9),true,(6869/50000)⟩,
   ⟨areaIndex (2,5,7),true,(246643/1000000)⟩, ⟨areaIndex (1,2,7),true,(107983/1000000)⟩, ⟨areaIndex (1,5,8),true,(1523/5000)⟩,
   ⟨areaIndex (1,4,7),true,(54767/200000)⟩, ⟨areaIndex (2,4,8),true,(143919/1000000)⟩, ⟨areaIndex (3,4,8),true,(133561/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(443213/1000000)⟩, ⟨areaIndex (2,5,7),true,(232327/1000000)⟩, ⟨areaIndex (1,2,4),true,(287287/1000000)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 130,[806, 14, 804, 15, 48],⟨areaIndex (3,4,7),true,(66351/250000)⟩⟩, .regular ⟨.polynomial 131,[0, 14, 2, 15, 39],⟨areaIndex (3,5,7),true,(61339/125000)⟩⟩,
   .regular ⟨.polynomial 132,[90, 21, 828, 38, 36],⟨areaIndex (0,2,8),true,(148971/500000)⟩⟩, .regular ⟨.polynomial 133,[0, 815, 828, 39, 34],⟨areaIndex (0,1,8),true,(141693/500000)⟩⟩,
   .regular ⟨.polynomial 134,[0, 58, 830, 25, 38],⟨areaIndex (0,8,9),true,(210211/1000000)⟩⟩, .regular ⟨.polynomial 81,[830, 26, 0, 817, 771],⟨areaIndex (4,8,9),true,(97153/500000)⟩⟩,
   .regular ⟨.polynomial 135,[832, 13, 831, 25, 723],⟨areaIndex (3,4,8),true,(134137/1000000)⟩⟩, .regular ⟨.polynomial 136,[43, 0, 819, 26, 38],⟨areaIndex (1,3,8),true,(416439/1000000)⟩⟩,
   .regular ⟨.polynomial 136,[44, 1, 820, 27, 42],⟨areaIndex (2,4,8),true,(9519/62500)⟩⟩, .regular ⟨.polynomial 137,[1, 799, 14, 63, 31],⟨areaIndex (3,5,8),true,(160911/1000000)⟩⟩,
   .regular ⟨.polynomial 138,[29, 802, 61, 0, 66],⟨areaIndex (3,7,8),true,(238479/1000000)⟩⟩, .regular ⟨.polynomial 139,[62, 801, 27, 803, 23],⟨areaIndex (2,5,8),true,(45157/200000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(45157/200000)⟩, ⟨areaIndex (3,7,8),true,(238479/1000000)⟩, ⟨areaIndex (3,5,8),true,(160911/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(9519/62500)⟩, ⟨areaIndex (1,3,8),true,(416439/1000000)⟩, ⟨areaIndex (3,4,8),true,(134137/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(97153/500000)⟩, ⟨areaIndex (0,8,9),true,(210211/1000000)⟩, ⟨areaIndex (0,1,8),true,(141693/500000)⟩,
   ⟨areaIndex (0,2,8),true,(148971/500000)⟩, ⟨areaIndex (3,5,7),true,(61339/125000)⟩, ⟨areaIndex (3,4,7),true,(66351/250000)⟩] ++ state63

theorem steps64_checked : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 140,[1, 802, 66, 804, 24],⟨areaIndex (3,5,8),true,(83891/500000)⟩⟩, .regular ⟨.polynomial 102,[65, 803, 7, 805, 25],⟨areaIndex (4,5,8),true,(129061/1000000)⟩⟩,
   .regular ⟨.polynomial 141,[806, 25, 66, 72, 0, 18, 53],⟨areaIndex (1,2,8),true,(26187/125000)⟩⟩, .regular ⟨.polynomial 142,[807, 42, 805, 830, 28, 7, 27],⟨areaIndex (1,3,5),true,(35481/40000)⟩⟩,
   .regular ⟨.polynomial 27,[808, 41, 806, 22, 29, 828, 28],⟨areaIndex (1,4,5),true,(52607/100000)⟩⟩, .regular ⟨.polynomial 143,[16, 75, 821, 1, 823, 0, 66],⟨areaIndex (2,3,4),true,(88597/200000)⟩⟩,
   .regular ⟨.polynomial 144,[822, 42, 18, 76, 20, 1, 80],⟨areaIndex (1,5,7),true,(17873/40000)⟩⟩, .regular ⟨.polynomial 145,[1, 0, 818, 23, 37, 834, 69],⟨areaIndex (2,3,5),true,(402139/500000)⟩⟩,
   .regular ⟨.polynomial 108,[2, 25, 819, 5, 0, 832, 54],⟨areaIndex (2,4,5),true,(504139/1000000)⟩⟩, .regular ⟨.polynomial 108,[3, 26, 820, 6, 1, 833, 82],⟨areaIndex (1,3,8),true,(444387/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[83, 56, 4, 27, 821, 7, 834],⟨areaIndex (2,3,5),false,(430637/500000)⟩⟩, .regular ⟨.polynomial 146,[5, 47, 822, 841, 2, 50, 95],⟨areaIndex (2,3,5),true,(808783/1000000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(808783/1000000)⟩, ⟨areaIndex (2,3,5),false,(430637/500000)⟩, ⟨areaIndex (1,3,8),true,(444387/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(504139/1000000)⟩, ⟨areaIndex (2,3,5),true,(402139/500000)⟩, ⟨areaIndex (1,5,7),true,(17873/40000)⟩,
   ⟨areaIndex (2,3,4),true,(88597/200000)⟩, ⟨areaIndex (1,4,5),true,(52607/100000)⟩, ⟨areaIndex (1,3,5),true,(35481/40000)⟩,
   ⟨areaIndex (1,2,8),true,(26187/125000)⟩, ⟨areaIndex (4,5,8),true,(129061/1000000)⟩, ⟨areaIndex (3,5,8),true,(83891/500000)⟩] ++ state64

theorem steps65_checked : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 147,[22, 15, 816, 6, 11, 828, 85],⟨areaIndex (3,7,8),true,(255019/1000000)⟩⟩, .regular ⟨.polynomial 148,[59, 86, 18, 83, 837, 1, 13],⟨areaIndex (1,3,4),false,(16717/31250)⟩⟩,
   .regular ⟨.polynomial 149,[58, 3, 841, 14, 1, 84, 4],⟨areaIndex (2,5,7),false,(262501/1000000)⟩⟩, .regular ⟨.polynomial 88,[826, 31, 10, 833, 11, 831, 0],⟨areaIndex (1,3,4),true,(269447/500000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(269447/500000)⟩, ⟨areaIndex (2,5,7),false,(262501/1000000)⟩, ⟨areaIndex (1,3,4),false,(16717/31250)⟩,
   ⟨areaIndex (3,7,8),true,(255019/1000000)⟩] ++ state65

theorem steps66_checked : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (1,3,4)) (low := (269447/500000))
    (high := (16717/31250)) hb67
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmpStage1
