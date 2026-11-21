module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((27667/200000),(153/500)), ((20527/100000),(572367/1000000)), ((699369/1000000),(13692/15625)), ((569687/1000000),(907/1000)), ((699369/1000000),(13692/15625)), ((166467/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((92797/200000),(707507/1000000)), ((455053/1000000),(750653/1000000)), ((24069/125000),(113143/250000)), ((268027/500000),(396083/500000)), ((170673/200000),(1)), ((31051/200000),(250677/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (1,4,7) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(153076411/200000000)⟩, ⟨areaIndex (2,5,9),false,(325631222813/500000000000)⟩, ⟨areaIndex (2,5,7),false,(533121437957/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(13692/15625)⟩, ⟨areaIndex (2,3,5),false,(934958683/1000000000)⟩, ⟨areaIndex (1,4,8),false,(310285441443/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(13692/15625)⟩, ⟨areaIndex (1,3,8),false,(341624264039/500000000000)⟩, ⟨areaIndex (0,4,5),false,(589895859/781250000)⟩,
   ⟨areaIndex (0,3,8),false,(2229583241/3906250000)⟩, ⟨areaIndex (0,3,5),false,(172333/200000)⟩, ⟨areaIndex (0,2,9),false,(932004621/1953125000)⟩,
   ⟨areaIndex (0,2,4),false,(13692/15625)⟩, ⟨areaIndex (0,1,4),false,(332683413/500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(174368777187/500000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(699369/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(1933/15625)⟩, ⟨areaIndex (1,8,9),true,(169228874617/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(151976653/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(63501/500000)⟩, ⟨areaIndex (0,5,9),true,(17966234691/40000000000)⟩, ⟨areaIndex (0,4,9),true,(417205559253/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(1612920693/12500000000)⟩, ⟨areaIndex (0,2,5),true,(73620476523/200000000000)⟩, ⟨areaIndex (0,2,4),true,(699369/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(55001152111/125000000000)⟩, ⟨areaIndex (0,1,9),true,(4860936627/40000000000)⟩, ⟨areaIndex (0,1,5),true,(2160815709/20000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (153076411/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (325631222813/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (533121437957/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (13692/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (934958683/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) true false
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (310285441443/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (13692/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (341624264039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (589895859/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (2229583241/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (172333/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (932004621/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (13692/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (332683413/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (174368777187/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (699369/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (1933/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false true
      [((1),[10, 13]), ((-1),[1, 13]), ((-1),[11, 12]), ((1),[1, 11])] (169228874617/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (151976653/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (63501/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (17966234691/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (417205559253/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (1612920693/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (73620476523/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (699369/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (55001152111/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (4860936627/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true true
      [((-1),[1, 5]), ((1),[0, 1])] (2160815709/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,5,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 2 5 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 2 5 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 2 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 2 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 3 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 1 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 9 0 3 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 1 3 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,5,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((168949/200000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (2,5,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,5,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,8,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 3 2 5 8 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 0 3 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 1 3 8 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 7 2 3 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 9 1 4 7 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,5,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,5,7,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (4,5,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,5,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (4,5,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 3 8 2 4 5 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .six 5 9 1 3 4 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,5,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 5 9 2 4 7 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,5) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,3,8) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,3,5,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def terms66 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .affine (2,3,5,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[35, 34, 15],⟨areaIndex (1,5,9),true,(88807/250000)⟩⟩, .regular ⟨.polynomial 1,[58, 31, 53, 43, 13],⟨areaIndex (1,2,5),true,(127573/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 31, 55, 43, 13],⟨areaIndex (1,2,4),true,(77213/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 34, 44, 35, 4],⟨areaIndex (1,2,3),true,(2933/25000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 30, 35, 34, 8],⟨areaIndex (2,4,9),true,(53241/500000)⟩⟩, .regular ⟨.polynomial 5,[54, 25, 53, 27, 14],⟨areaIndex (3,5,7),true,(128231/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 27, 45, 37, 10],⟨areaIndex (1,3,9),true,(104041/1000000)⟩⟩, .regular ⟨.polynomial 7,[60, 43, 53, 4, 20],⟨areaIndex (2,4,7),true,(119337/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 23, 51, 35, 9],⟨areaIndex (0,5,8),true,(3647/31250)⟩⟩, .regular ⟨.polynomial 9,[41, 26, 36, 3, 11],⟨areaIndex (3,5,8),true,(143433/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 25, 37, 28, 11],⟨areaIndex (4,5,8),true,(149669/1000000)⟩⟩, .regular ⟨.polynomial 11,[39, 56, 28, 64, 38, 57, 19],⟨areaIndex (2,7,8),true,(65979/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(65979/500000)⟩, ⟨areaIndex (4,5,8),true,(149669/1000000)⟩, ⟨areaIndex (3,5,8),true,(143433/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3647/31250)⟩, ⟨areaIndex (2,4,7),true,(119337/1000000)⟩, ⟨areaIndex (1,3,9),true,(104041/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(128231/1000000)⟩, ⟨areaIndex (2,4,9),true,(53241/500000)⟩, ⟨areaIndex (1,2,3),true,(2933/25000)⟩,
   ⟨areaIndex (1,2,4),true,(77213/500000)⟩, ⟨areaIndex (1,2,5),true,(127573/1000000)⟩, ⟨areaIndex (1,5,9),true,(88807/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 56, 27, 65, 38, 57, 20],⟨areaIndex (2,8,9),true,(17189/100000)⟩⟩, .regular ⟨.polynomial 13,[45, 49, 7, 10, 41, 53, 19],⟨areaIndex (2,3,7),true,(144639/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 11, 40, 54, 45, 51, 18],⟨areaIndex (1,4,9),true,(32093/200000)⟩⟩, .regular ⟨.polynomial 15,[32, 55, 35, 52, 5, 51, 20],⟨areaIndex (3,5,7),true,(74137/500000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 44, 40, 14, 52, 48, 19],⟨areaIndex (1,3,7),true,(6779/50000)⟩⟩, .regular ⟨.polynomial 17,[65, 32, 37, 60, 64, 33, 17],⟨areaIndex (0,7,8),true,(1559/15625)⟩⟩,
   .regular ⟨.polynomial 18,[1, 33, 38, 17, 56, 34, 18],⟨areaIndex (1,7,8),true,(93537/1000000)⟩⟩, .regular ⟨.polynomial 19,[52, 36, 44, 7, 49, 39, 23],⟨areaIndex (4,7,8),true,(94997/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 2, 40],⟨areaIndex (0,3,8),true,(17861/62500)⟩⟩, .regular ⟨.polynomial 21,[4, 2, 41],⟨areaIndex (1,3,8),true,(322117/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 3, 2],⟨areaIndex (1,4,8),true,(140767/500000)⟩⟩, .regular ⟨.polynomial 23,[58, 4, 40],⟨areaIndex (1,5,7),true,(279537/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(279537/1000000)⟩, ⟨areaIndex (1,4,8),true,(140767/500000)⟩, ⟨areaIndex (1,3,8),true,(322117/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(17861/62500)⟩, ⟨areaIndex (4,7,8),true,(94997/1000000)⟩, ⟨areaIndex (1,7,8),true,(93537/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1559/15625)⟩, ⟨areaIndex (1,3,7),true,(6779/50000)⟩, ⟨areaIndex (3,5,7),true,(74137/500000)⟩,
   ⟨areaIndex (1,4,9),true,(32093/200000)⟩, ⟨areaIndex (2,3,7),true,(144639/1000000)⟩, ⟨areaIndex (2,8,9),true,(17189/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[10, 12, 44],⟨areaIndex (2,3,8),true,(369597/1000000)⟩⟩, .regular ⟨.polynomial 25,[28, 52, 14],⟨areaIndex (2,4,8),false,(633619/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 14, 6],⟨areaIndex (2,4,8),true,(86573/250000)⟩⟩, .regular ⟨.polynomial 27,[54, 15, 44],⟨areaIndex (2,5,7),true,(158979/500000)⟩⟩,
   .regular ⟨.polynomial 28,[55, 15, 43],⟨areaIndex (2,5,9),true,(35789/100000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (4,5,9),false,(64211/100000)⟩⟩,
   .regular ⟨.polynomial 30,[55],⟨areaIndex (3,5,9),false,(150349/200000)⟩⟩, .regular ⟨.polynomial 31,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[42, 22, 23, 11, 87, 25, 31],⟨areaIndex (1,8,9),true,(95129/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[43, 23, 24, 12, 84, 64, 4],⟨areaIndex (2,8,9),true,(3737/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[41, 54, 15, 17, 71, 59, 23],⟨areaIndex (4,5,7),true,(186049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[41, 0, 11, 71, 31, 68, 67],⟨areaIndex (2,3,7),true,(180561/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(180561/1000000)⟩, ⟨areaIndex (4,5,7),true,(186049/1000000)⟩, ⟨areaIndex (2,8,9),true,(3737/20000)⟩,
   ⟨areaIndex (1,8,9),true,(95129/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(150349/200000)⟩,
   ⟨areaIndex (4,5,9),false,(64211/100000)⟩, ⟨areaIndex (2,5,9),true,(35789/100000)⟩, ⟨areaIndex (2,5,7),true,(158979/500000)⟩,
   ⟨areaIndex (2,4,8),true,(86573/250000)⟩, ⟨areaIndex (2,4,8),false,(633619/1000000)⟩, ⟨areaIndex (2,3,8),true,(369597/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[4, 26, 63, 11, 4],⟨areaIndex (2,3,8),false,(670567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 57, 25, 1, 67, 62, 26],⟨areaIndex (4,5,7),true,(38471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[41, 27, 65, 11, 36, 75],⟨areaIndex (1,5,8),true,(95443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 19, 27, 31, 70, 62, 58],⟨areaIndex (3,7,9),true,(128031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[42, 57, 28, 67, 72, 24],⟨areaIndex (3,5,8),true,(146929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[43, 58, 29, 68, 71, 3],⟨areaIndex (4,5,8),true,(38889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[43, 57, 8, 69, 39, 48, 27],⟨areaIndex (1,4,8),false,(116211/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[44, 58, 9, 70, 11, 74],⟨areaIndex (2,3,8),false,(317341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[45, 59, 10, 71, 47, 39],⟨areaIndex (2,4,8),false,(9544/15625)⟩⟩, .regular ⟨.polynomial 32,[25, 62],⟨areaIndex (1,4,5),true,(694847/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 13, 61],⟨areaIndex (1,5,9),true,(378701/1000000)⟩⟩, .regular ⟨.polynomial 33,[74, 13, 62],⟨areaIndex (2,5,9),true,(7457/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(7457/20000)⟩, ⟨areaIndex (1,5,9),true,(378701/1000000)⟩, ⟨areaIndex (1,4,5),true,(694847/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(9544/15625)⟩, ⟨areaIndex (2,3,8),false,(317341/500000)⟩, ⟨areaIndex (1,4,8),false,(116211/200000)⟩,
   ⟨areaIndex (4,5,8),true,(38889/250000)⟩, ⟨areaIndex (3,5,8),true,(146929/1000000)⟩, ⟨areaIndex (3,7,9),true,(128031/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(95443/1000000)⟩, ⟨areaIndex (4,5,7),true,(38471/200000)⟩, ⟨areaIndex (2,3,8),false,(670567/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[32, 8, 64],⟨areaIndex (3,5,9),true,(73861/200000)⟩⟩, .regular ⟨.polynomial 35,[69, 9, 63],⟨areaIndex (3,8,9),true,(314031/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[107, 45, 103, 91, 61],⟨areaIndex (1,2,4),true,(78527/500000)⟩⟩, .regular ⟨.polynomial 36,[108, 3, 103, 92, 62],⟨areaIndex (1,2,5),true,(28881/200000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 83, 93, 84, 53],⟨areaIndex (1,2,3),true,(119723/1000000)⟩⟩, .regular ⟨.polynomial 4,[86, 5, 84, 83, 21],⟨areaIndex (2,4,9),true,(24513/200000)⟩⟩,
   .regular ⟨.polynomial 37,[108, 4, 33, 85, 10],⟨areaIndex (0,3,9),true,(4056/15625)⟩⟩, .regular ⟨.polynomial 6,[2, 6, 94, 86, 23],⟨areaIndex (1,3,9),true,(119907/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[109, 92, 102, 5, 69],⟨areaIndex (2,4,7),true,(14963/125000)⟩⟩, .regular ⟨.polynomial 38,[109, 16, 106, 84, 25],⟨areaIndex (0,5,8),true,(13079/100000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 16, 12, 85, 61],⟨areaIndex (1,5,8),true,(49689/500000)⟩⟩, .regular ⟨.polynomial 40,[91, 74, 86, 10, 60],⟨areaIndex (3,5,8),true,(151839/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(151839/1000000)⟩, ⟨areaIndex (1,5,8),true,(49689/500000)⟩, ⟨areaIndex (0,5,8),true,(13079/100000)⟩,
   ⟨areaIndex (2,4,7),true,(14963/125000)⟩, ⟨areaIndex (1,3,9),true,(119907/1000000)⟩, ⟨areaIndex (0,3,9),true,(4056/15625)⟩,
   ⟨areaIndex (2,4,9),true,(24513/200000)⟩, ⟨areaIndex (1,2,3),true,(119723/1000000)⟩, ⟨areaIndex (1,2,5),true,(28881/200000)⟩,
   ⟨areaIndex (1,2,4),true,(78527/500000)⟩, ⟨areaIndex (3,8,9),true,(314031/1000000)⟩, ⟨areaIndex (3,5,9),true,(73861/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[87, 5, 75, 114, 12, 39, 70],⟨areaIndex (2,8,9),true,(39833/200000)⟩⟩, .regular ⟨.polynomial 11,[33, 106, 78, 114, 88, 107, 69],⟨areaIndex (2,7,8),true,(34189/250000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 11, 14, 102, 93, 16, 30],⟨areaIndex (1,4,9),true,(197669/1000000)⟩⟩, .regular ⟨.polynomial 15,[80, 103, 83, 17, 3, 99, 20],⟨areaIndex (3,5,7),true,(159839/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[43, 16, 14, 116, 9, 91, 32],⟨areaIndex (0,8,9),true,(271541/1000000)⟩⟩, .regular ⟨.polynomial 16,[105, 37, 89, 13, 101, 97, 68],⟨areaIndex (1,3,7),true,(144123/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[44, 18, 16, 14, 10, 93, 34],⟨areaIndex (1,8,9),true,(48677/250000)⟩⟩, .regular ⟨.polynomial 44,[18, 10, 19, 91, 98, 29, 35],⟨areaIndex (4,7,9),true,(106693/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[116, 83, 88, 111, 47, 84, 37],⟨areaIndex (0,7,8),true,(4097/40000)⟩⟩, .regular ⟨.polynomial 45,[105, 84, 49, 22, 46, 85, 39],⟨areaIndex (1,7,8),true,(1723/15625)⟩⟩,
   .regular ⟨.polynomial 19,[103, 87, 95, 8, 100, 90, 38],⟨areaIndex (4,7,8),true,(98417/1000000)⟩⟩, .regular ⟨.polynomial 46,[81, 119, 7],⟨areaIndex (0,5,7),false,(304413/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(304413/500000)⟩, ⟨areaIndex (4,7,8),true,(98417/1000000)⟩, ⟨areaIndex (1,7,8),true,(1723/15625)⟩,
   ⟨areaIndex (0,7,8),true,(4097/40000)⟩, ⟨areaIndex (4,7,9),true,(106693/1000000)⟩, ⟨areaIndex (1,8,9),true,(48677/250000)⟩,
   ⟨areaIndex (1,3,7),true,(144123/1000000)⟩, ⟨areaIndex (0,8,9),true,(271541/1000000)⟩, ⟨areaIndex (3,5,7),true,(159839/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(197669/1000000)⟩, ⟨areaIndex (2,7,8),true,(34189/250000)⟩, ⟨areaIndex (2,8,9),true,(39833/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[120, 3, 92],⟨areaIndex (0,3,8),true,(11537/40000)⟩⟩, .regular ⟨.polynomial 47,[118, 15, 31],⟨areaIndex (0,4,5),true,(189673/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 4, 94],⟨areaIndex (1,3,8),true,(69479/200000)⟩⟩, .regular ⟨.polynomial 22,[111, 5, 4],⟨areaIndex (1,4,8),true,(301689/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 6, 93],⟨areaIndex (1,5,7),true,(6053/20000)⟩⟩, .regular ⟨.polynomial 48,[18, 10, 92],⟨areaIndex (1,5,9),true,(193543/500000)⟩⟩,
   .regular ⟨.polynomial 24,[42, 16, 98],⟨areaIndex (2,3,8),true,(410317/1000000)⟩⟩, .regular ⟨.polynomial 27,[106, 17, 96],⟨areaIndex (2,5,7),true,(80689/250000)⟩⟩,
   .regular ⟨.polynomial 28,[107, 19, 95],⟨areaIndex (2,5,9),true,(77033/200000)⟩⟩, .regular ⟨.polynomial 49,[17, 41, 97],⟨areaIndex (3,5,9),true,(38087/100000)⟩⟩,
   .regular ⟨.polynomial 50,[44, 14, 98],⟨areaIndex (4,5,9),true,(24503/62500)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(37997/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(37997/62500)⟩, ⟨areaIndex (4,5,9),true,(24503/62500)⟩, ⟨areaIndex (3,5,9),true,(38087/100000)⟩,
   ⟨areaIndex (2,5,9),true,(77033/200000)⟩, ⟨areaIndex (2,5,7),true,(80689/250000)⟩, ⟨areaIndex (2,3,8),true,(410317/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(193543/500000)⟩, ⟨areaIndex (1,5,7),true,(6053/20000)⟩, ⟨areaIndex (1,4,8),true,(301689/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(69479/200000)⟩, ⟨areaIndex (0,4,5),true,(189673/500000)⟩, ⟨areaIndex (0,3,8),true,(11537/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(122967/200000)⟩⟩, .regular ⟨.polynomial 51,[11],⟨areaIndex (0,2,5),true,(189673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[96, 26, 28, 13, 141, 30, 8],⟨areaIndex (1,8,9),true,(26203/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[15, 104, 18, 29, 137, 112, 111],⟨areaIndex (3,4,8),true,(30353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[94, 50, 11, 124, 35, 121, 120],⟨areaIndex (2,3,7),true,(5689/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[57, 29, 116, 10, 3, 138],⟨areaIndex (0,5,8),true,(26933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[46, 110, 28, 1, 120, 115, 48],⟨areaIndex (4,5,7),true,(99897/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[46, 20, 29, 34, 122, 114, 41],⟨areaIndex (3,7,9),true,(34079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[8, 107, 31, 119, 41, 98, 29],⟨areaIndex (1,4,8),false,(553929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[9, 108, 32, 120, 61, 124],⟨areaIndex (2,3,8),false,(307641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[10, 109, 33, 121, 97, 40],⟨areaIndex (2,4,8),false,(589443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[11, 110, 34, 122, 127, 13],⟨areaIndex (3,5,8),true,(6577/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(6577/40000)⟩, ⟨areaIndex (2,4,8),false,(589443/1000000)⟩, ⟨areaIndex (2,3,8),false,(307641/500000)⟩,
   ⟨areaIndex (1,4,8),false,(553929/1000000)⟩, ⟨areaIndex (3,7,9),true,(34079/250000)⟩, ⟨areaIndex (4,5,7),true,(99897/500000)⟩,
   ⟨areaIndex (0,5,8),true,(26933/200000)⟩, ⟨areaIndex (2,3,7),true,(5689/31250)⟩, ⟨areaIndex (3,4,8),true,(30353/250000)⟩,
   ⟨areaIndex (1,8,9),true,(26203/125000)⟩, ⟨areaIndex (0,2,5),true,(189673/500000)⟩, ⟨areaIndex (4,5,9),false,(122967/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 111, 35, 123, 126, 13],⟨areaIndex (4,5,8),true,(41739/250000)⟩⟩, .regular ⟨.polynomial 32,[26, 114],⟨areaIndex (1,4,5),true,(698267/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 33, 113],⟨areaIndex (0,5,9),true,(249603/500000)⟩⟩, .regular ⟨.polynomial 0,[40, 12, 114],⟨areaIndex (1,5,9),true,(201001/500000)⟩⟩,
   .regular ⟨.polynomial 34,[36, 8, 116],⟨areaIndex (3,5,9),true,(77831/200000)⟩⟩, .regular ⟨.polynomial 35,[121, 9, 115],⟨areaIndex (3,8,9),true,(80579/250000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 34, 118],⟨areaIndex (4,5,9),true,(399487/1000000)⟩⟩, .regular ⟨.polynomial 2,[160, 49, 156, 144, 114],⟨areaIndex (1,2,4),true,(40047/250000)⟩⟩,
   .regular ⟨.polynomial 36,[161, 23, 18, 145, 115],⟨areaIndex (1,2,5),true,(148997/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 136, 146, 137, 21],⟨areaIndex (1,2,3),true,(25791/200000)⟩⟩,
   .regular ⟨.polynomial 4,[139, 25, 137, 136, 74],⟨areaIndex (2,4,9),true,(24849/200000)⟩⟩, .regular ⟨.polynomial 37,[161, 5, 34, 138, 13],⟨areaIndex (0,3,9),true,(137047/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(137047/500000)⟩, ⟨areaIndex (2,4,9),true,(24849/200000)⟩, ⟨areaIndex (1,2,3),true,(25791/200000)⟩,
   ⟨areaIndex (1,2,5),true,(148997/1000000)⟩, ⟨areaIndex (1,2,4),true,(40047/250000)⟩, ⟨areaIndex (4,5,9),true,(399487/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(80579/250000)⟩, ⟨areaIndex (3,5,9),true,(77831/200000)⟩, ⟨areaIndex (1,5,9),true,(201001/500000)⟩,
   ⟨areaIndex (0,5,9),true,(249603/500000)⟩, ⟨areaIndex (1,4,5),true,(698267/1000000)⟩, ⟨areaIndex (4,5,8),true,(41739/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[2, 7, 147, 139, 76],⟨areaIndex (1,3,9),true,(15811/125000)⟩⟩, .regular ⟨.polynomial 7,[162, 145, 155, 5, 122],⟨areaIndex (2,4,7),true,(60071/500000)⟩⟩,
   .regular ⟨.polynomial 54,[140, 133, 3, 135, 25],⟨areaIndex (2,3,4),true,(124579/1000000)⟩⟩, .regular ⟨.polynomial 38,[25, 15, 160, 138, 79],⟨areaIndex (0,5,8),true,(139929/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 15, 14, 139, 115],⟨areaIndex (1,5,8),true,(51247/500000)⟩⟩, .regular ⟨.polynomial 55,[81, 28, 32, 138, 143],⟨areaIndex (3,5,9),false,(93269/125000)⟩⟩,
   .regular ⟨.polynomial 40,[146, 129, 141, 13, 30],⟨areaIndex (3,5,8),true,(165693/1000000)⟩⟩, .regular ⟨.polynomial 10,[145, 130, 142, 12, 31],⟨areaIndex (4,5,8),true,(84047/500000)⟩⟩,
   .regular ⟨.polynomial 41,[143, 8, 131, 170, 35, 43, 126],⟨areaIndex (2,8,9),true,(205999/1000000)⟩⟩, .regular ⟨.polynomial 11,[37, 162, 134, 170, 144, 163, 125],⟨areaIndex (2,7,8),true,(137347/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 14, 37, 158, 149, 20, 86],⟨areaIndex (1,4,9),true,(40973/200000)⟩⟩, .regular ⟨.polynomial 15,[136, 159, 139, 21, 4, 155, 26],⟨areaIndex (3,5,7),true,(170567/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(170567/1000000)⟩, ⟨areaIndex (1,4,9),true,(40973/200000)⟩, ⟨areaIndex (2,7,8),true,(137347/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(205999/1000000)⟩, ⟨areaIndex (4,5,8),true,(84047/500000)⟩, ⟨areaIndex (3,5,8),true,(165693/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(93269/125000)⟩, ⟨areaIndex (1,5,8),true,(51247/500000)⟩, ⟨areaIndex (0,5,8),true,(139929/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(124579/1000000)⟩, ⟨areaIndex (2,4,7),true,(60071/500000)⟩, ⟨areaIndex (1,3,9),true,(15811/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[47, 39, 18, 34, 12, 147, 88],⟨areaIndex (0,8,9),true,(17837/62500)⟩⟩, .regular ⟨.polynomial 16,[161, 41, 145, 16, 157, 153, 124],⟨areaIndex (1,3,7),true,(145443/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[47, 41, 20, 17, 13, 149, 90],⟨areaIndex (1,8,9),true,(106721/500000)⟩⟩, .regular ⟨.polynomial 56,[153, 143, 43, 35, 13, 8, 29],⟨areaIndex (4,5,7),true,(25219/125000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 14, 43, 148, 155, 0, 92],⟨areaIndex (4,7,9),true,(111727/1000000)⟩⟩, .regular ⟨.polynomial 17,[173, 140, 145, 26, 52, 141, 11],⟨areaIndex (0,7,8),true,(109761/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[162, 141, 55, 26, 50, 142, 41],⟨areaIndex (1,7,8),true,(124049/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 144, 152, 9, 157, 147, 95],⟨areaIndex (4,7,8),true,(98567/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[176, 2, 148],⟨areaIndex (0,3,8),true,(295761/1000000)⟩⟩, .regular ⟨.polynomial 47,[174, 17, 13],⟨areaIndex (0,4,5),true,(401023/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 3, 150],⟨areaIndex (1,3,8),true,(90623/250000)⟩⟩, .regular ⟨.polynomial 22,[167, 4, 3],⟨areaIndex (1,4,8),true,(9863/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(9863/31250)⟩, ⟨areaIndex (1,3,8),true,(90623/250000)⟩, ⟨areaIndex (0,4,5),true,(401023/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(295761/1000000)⟩, ⟨areaIndex (4,7,8),true,(98567/1000000)⟩, ⟨areaIndex (1,7,8),true,(124049/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(109761/1000000)⟩, ⟨areaIndex (4,7,9),true,(111727/1000000)⟩, ⟨areaIndex (4,5,7),true,(25219/125000)⟩,
   ⟨areaIndex (1,8,9),true,(106721/500000)⟩, ⟨areaIndex (1,3,7),true,(145443/1000000)⟩, ⟨areaIndex (0,8,9),true,(17837/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[19, 5, 149],⟨areaIndex (1,5,7),true,(319543/1000000)⟩⟩, .regular ⟨.polynomial 48,[20, 10, 148],⟨areaIndex (1,5,9),true,(51117/125000)⟩⟩,
   .regular ⟨.polynomial 24,[45, 16, 154],⟨areaIndex (2,3,8),true,(82479/200000)⟩⟩, .regular ⟨.polynomial 26,[25, 17, 7],⟨areaIndex (2,4,8),true,(44507/125000)⟩⟩,
   .regular ⟨.polynomial 27,[163, 18, 153],⟨areaIndex (2,5,7),true,(323347/1000000)⟩⟩, .regular ⟨.polynomial 28,[164, 20, 152],⟨areaIndex (2,5,9),true,(391999/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 46, 154],⟨areaIndex (3,5,9),true,(399883/1000000)⟩⟩, .regular ⟨.polynomial 50,[15, 14, 155],⟨areaIndex (4,5,9),true,(406479/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(593521/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(608001/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12],⟨areaIndex (0,2,5),true,(401023/1000000)⟩⟩, .regular ⟨.polynomial 57,[32],⟨areaIndex (2,4,5),false,(875421/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(875421/1000000)⟩, ⟨areaIndex (0,2,5),true,(401023/1000000)⟩, ⟨areaIndex (4,5,9),false,(608001/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(593521/1000000)⟩, ⟨areaIndex (4,5,9),true,(406479/1000000)⟩, ⟨areaIndex (3,5,9),true,(399883/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(391999/1000000)⟩, ⟨areaIndex (2,5,7),true,(323347/1000000)⟩, ⟨areaIndex (2,4,8),true,(44507/125000)⟩,
   ⟨areaIndex (2,3,8),true,(82479/200000)⟩, ⟨areaIndex (1,5,9),true,(51117/125000)⟩, ⟨areaIndex (1,5,7),true,(319543/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[154, 29, 32, 15, 199, 35, 10],⟨areaIndex (1,8,9),true,(110491/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[151, 21, 12, 181, 39, 34, 177],⟨areaIndex (2,3,7),true,(93009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[114, 31, 173, 11, 3, 195],⟨areaIndex (0,5,8),true,(144419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[53, 167, 29, 1, 177, 172, 31],⟨areaIndex (4,5,7),true,(41471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[4, 32, 175, 12, 43, 50],⟨areaIndex (1,5,8),true,(102789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[54, 21, 31, 39, 180, 172, 47],⟨areaIndex (3,7,9),true,(139739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[9, 165, 33, 177, 46, 156, 31],⟨areaIndex (1,4,8),false,(544473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[10, 166, 34, 178, 119, 182],⟨areaIndex (2,3,8),false,(608189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[11, 167, 35, 179, 8, 45],⟨areaIndex (2,4,8),false,(58161/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[12, 168, 36, 180, 185, 14],⟨areaIndex (3,5,8),true,(85701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[13, 169, 37, 181, 184, 14],⟨areaIndex (4,5,8),true,(173277/1000000)⟩⟩, .regular ⟨.polynomial 32,[27, 172],⟨areaIndex (1,4,5),true,(698417/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(698417/1000000)⟩, ⟨areaIndex (4,5,8),true,(173277/1000000)⟩, ⟨areaIndex (3,5,8),true,(85701/500000)⟩,
   ⟨areaIndex (2,4,8),false,(58161/100000)⟩, ⟨areaIndex (2,3,8),false,(608189/1000000)⟩, ⟨areaIndex (1,4,8),false,(544473/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(139739/1000000)⟩, ⟨areaIndex (1,5,8),true,(102789/1000000)⟩, ⟨areaIndex (4,5,7),true,(41471/200000)⟩,
   ⟨areaIndex (0,5,8),true,(144419/1000000)⟩, ⟨areaIndex (2,3,7),true,(93009/500000)⟩, ⟨areaIndex (1,8,9),true,(110491/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 52,[9, 35, 171],⟨areaIndex (0,5,9),true,(522811/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 12, 172],⟨areaIndex (1,5,9),true,(416771/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[38, 8, 174],⟨areaIndex (3,5,9),true,(201653/500000)⟩⟩, .regular ⟨.polynomial 35,[179, 9, 173],⟨areaIndex (3,8,9),true,(325739/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 35, 176],⟨areaIndex (4,5,9),true,(206041/500000)⟩⟩, .regular ⟨.polynomial 2,[218, 54, 214, 202, 172],⟨areaIndex (1,2,4),true,(40129/250000)⟩⟩,
   .regular ⟨.polynomial 36,[219, 24, 19, 203, 173],⟨areaIndex (1,2,5),true,(154553/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 194, 204, 195, 22],⟨areaIndex (1,2,3),true,(132961/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 26, 195, 194, 132],⟨areaIndex (2,4,9),true,(7847/62500)⟩⟩, .regular ⟨.polynomial 37,[219, 5, 36, 196, 13],⟨areaIndex (0,3,9),true,(280889/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 7, 205, 197, 134],⟨areaIndex (1,3,9),true,(65141/500000)⟩⟩, .regular ⟨.polynomial 7,[220, 203, 213, 5, 180],⟨areaIndex (2,4,7),true,(30047/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(30047/250000)⟩, ⟨areaIndex (1,3,9),true,(65141/500000)⟩, ⟨areaIndex (0,3,9),true,(280889/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(7847/62500)⟩, ⟨areaIndex (1,2,3),true,(132961/1000000)⟩, ⟨areaIndex (1,2,5),true,(154553/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(40129/250000)⟩, ⟨areaIndex (4,5,9),true,(206041/500000)⟩, ⟨areaIndex (3,8,9),true,(325739/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(201653/500000)⟩, ⟨areaIndex (1,5,9),true,(416771/1000000)⟩, ⟨areaIndex (0,5,9),true,(522811/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 54,[198, 191, 3, 193, 26],⟨areaIndex (2,3,4),true,(6309/50000)⟩⟩, .regular ⟨.polynomial 38,[26, 15, 218, 196, 137],⟨areaIndex (0,5,8),true,(146943/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 15, 14, 197, 26],⟨areaIndex (1,5,8),true,(104787/1000000)⟩⟩, .regular ⟨.polynomial 55,[139, 29, 33, 196, 201],⟨areaIndex (3,5,9),false,(36819/50000)⟩⟩,
   .regular ⟨.polynomial 40,[204, 187, 199, 13, 31],⟨areaIndex (3,5,8),true,(171939/1000000)⟩⟩, .regular ⟨.polynomial 10,[203, 188, 200, 12, 32],⟨areaIndex (4,5,8),true,(34831/200000)⟩⟩,
   .regular ⟨.polynomial 41,[201, 8, 189, 228, 36, 45, 184],⟨areaIndex (2,8,9),true,(106179/500000)⟩⟩, .regular ⟨.polynomial 11,[38, 220, 192, 228, 202, 221, 183],⟨areaIndex (2,7,8),true,(6871/50000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 14, 38, 216, 207, 20, 144],⟨areaIndex (1,4,9),true,(20867/100000)⟩⟩, .regular ⟨.polynomial 15,[194, 217, 197, 21, 4, 213, 26],⟨areaIndex (3,5,7),true,(174621/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[49, 40, 18, 35, 12, 205, 146],⟨areaIndex (0,8,9),true,(300649/1000000)⟩⟩, .regular ⟨.polynomial 43,[48, 41, 19, 16, 12, 206, 147],⟨areaIndex (1,8,9),true,(225531/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(225531/1000000)⟩, ⟨areaIndex (0,8,9),true,(300649/1000000)⟩, ⟨areaIndex (3,5,7),true,(174621/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(20867/100000)⟩, ⟨areaIndex (2,7,8),true,(6871/50000)⟩, ⟨areaIndex (2,8,9),true,(106179/500000)⟩,
   ⟨areaIndex (4,5,8),true,(34831/200000)⟩, ⟨areaIndex (3,5,8),true,(171939/1000000)⟩, ⟨areaIndex (3,5,9),false,(36819/50000)⟩,
   ⟨areaIndex (1,5,8),true,(104787/1000000)⟩, ⟨areaIndex (0,5,8),true,(146943/1000000)⟩, ⟨areaIndex (2,3,4),true,(6309/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 44,[21, 12, 42, 204, 211, 32, 148],⟨areaIndex (4,7,9),true,(114897/1000000)⟩⟩, .regular ⟨.polynomial 17,[229, 196, 201, 24, 52, 197, 9],⟨areaIndex (0,7,8),true,(921/8000)⟩⟩,
   .regular ⟨.polynomial 58,[222, 198, 206, 24, 218, 23, 40],⟨areaIndex (1,3,7),true,(29737/200000)⟩⟩, .regular ⟨.polynomial 45,[219, 198, 55, 25, 51, 199, 41],⟨areaIndex (1,7,8),true,(130067/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 201, 209, 8, 214, 204, 152],⟨areaIndex (4,7,8),true,(49369/500000)⟩⟩, .regular ⟨.polynomial 20,[233, 3, 205],⟨areaIndex (0,3,8),true,(2409/8000)⟩⟩,
   .regular ⟨.polynomial 47,[231, 16, 12],⟨areaIndex (0,4,5),true,(207049/500000)⟩⟩, .regular ⟨.polynomial 59,[17, 8, 202],⟨areaIndex (0,5,9),true,(33787/62500)⟩⟩,
   .regular ⟨.polynomial 21,[5, 4, 208],⟨areaIndex (1,3,8),true,(46469/125000)⟩⟩, .regular ⟨.polynomial 22,[225, 5, 4],⟨areaIndex (1,4,8),true,(64361/200000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 6, 207],⟨areaIndex (1,5,7),true,(163927/500000)⟩⟩, .regular ⟨.polynomial 48,[20, 11, 206],⟨areaIndex (1,5,9),true,(211659/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(211659/500000)⟩, ⟨areaIndex (1,5,7),true,(163927/500000)⟩, ⟨areaIndex (1,4,8),true,(64361/200000)⟩,
   ⟨areaIndex (1,3,8),true,(46469/125000)⟩, ⟨areaIndex (0,5,9),true,(33787/62500)⟩, ⟨areaIndex (0,4,5),true,(207049/500000)⟩,
   ⟨areaIndex (0,3,8),true,(2409/8000)⟩, ⟨areaIndex (4,7,8),true,(49369/500000)⟩, ⟨areaIndex (1,7,8),true,(130067/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(29737/200000)⟩, ⟨areaIndex (0,7,8),true,(921/8000)⟩, ⟨areaIndex (4,7,9),true,(114897/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[24, 16, 7],⟨areaIndex (2,4,8),true,(178173/500000)⟩⟩, .regular ⟨.polynomial 28,[220, 18, 208],⟨areaIndex (2,5,9),true,(199179/500000)⟩⟩,
   .regular ⟨.polynomial 50,[46, 13, 210],⟨areaIndex (4,5,9),true,(103813/250000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(146187/250000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(300821/500000)⟩⟩, .regular ⟨.polynomial 51,[10],⟨areaIndex (0,2,5),true,(207049/500000)⟩⟩,
   .regular ⟨.polynomial 57,[29],⟨areaIndex (2,4,5),false,(43691/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[209, 26, 29, 13, 254, 32, 7],⟨areaIndex (1,8,9),true,(57121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[206, 52, 9, 236, 36, 31, 232],⟨areaIndex (2,3,7),true,(188047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[49, 221, 25, 0, 231, 226, 27],⟨areaIndex (4,5,7),true,(105407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[3, 28, 229, 9, 39, 46],⟨areaIndex (1,5,8),true,(52567/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[50, 18, 27, 35, 234, 226, 43],⟨areaIndex (3,7,9),true,(70547/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(70547/500000)⟩, ⟨areaIndex (1,5,8),true,(52567/500000)⟩, ⟨areaIndex (4,5,7),true,(105407/500000)⟩,
   ⟨areaIndex (2,3,7),true,(188047/1000000)⟩, ⟨areaIndex (1,8,9),true,(57121/250000)⟩, ⟨areaIndex (2,4,5),false,(43691/50000)⟩,
   ⟨areaIndex (0,2,5),true,(207049/500000)⟩, ⟨areaIndex (4,5,9),false,(300821/500000)⟩, ⟨areaIndex (2,5,9),false,(146187/250000)⟩,
   ⟨areaIndex (4,5,9),true,(103813/250000)⟩, ⟨areaIndex (2,5,9),true,(199179/500000)⟩, ⟨areaIndex (2,4,8),true,(178173/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[8, 219, 29, 231, 6, 16],⟨areaIndex (0,5,8),true,(37959/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[9, 220, 30, 232, 43, 211, 28],⟨areaIndex (1,4,8),false,(538837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[10, 221, 31, 233, 174, 237],⟨areaIndex (2,3,8),false,(301853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[11, 222, 32, 234, 8, 42],⟨areaIndex (2,4,8),false,(575903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 223, 33, 235, 238, 13],⟨areaIndex (4,5,8),true,(22159/125000)⟩⟩, .regular ⟨.polynomial 32,[24, 226],⟨areaIndex (1,4,5),true,(174647/250000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 31, 225],⟨areaIndex (0,5,9),true,(109097/200000)⟩⟩, .regular ⟨.polynomial 0,[8, 11, 226],⟨areaIndex (1,5,9),true,(213309/500000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 8, 228],⟨areaIndex (3,5,9),true,(81743/200000)⟩⟩, .regular ⟨.polynomial 35,[233, 9, 227],⟨areaIndex (3,8,9),true,(163547/500000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 33, 230],⟨areaIndex (4,5,9),true,(418711/1000000)⟩⟩, .regular ⟨.polynomial 2,[272, 50, 268, 256, 226],⟨areaIndex (1,2,4),true,(16077/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(16077/100000)⟩, ⟨areaIndex (4,5,9),true,(418711/1000000)⟩, ⟨areaIndex (3,8,9),true,(163547/500000)⟩,
   ⟨areaIndex (3,5,9),true,(81743/200000)⟩, ⟨areaIndex (1,5,9),true,(213309/500000)⟩, ⟨areaIndex (0,5,9),true,(109097/200000)⟩,
   ⟨areaIndex (1,4,5),true,(174647/250000)⟩, ⟨areaIndex (4,5,8),true,(22159/125000)⟩, ⟨areaIndex (2,4,8),false,(575903/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(301853/500000)⟩, ⟨areaIndex (1,4,8),false,(538837/1000000)⟩, ⟨areaIndex (0,5,8),true,(37959/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[273, 22, 18, 257, 227],⟨areaIndex (1,2,5),true,(158341/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 248, 258, 249, 21],⟨areaIndex (1,2,3),true,(67779/500000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 24, 249, 248, 186],⟨areaIndex (2,4,9),true,(127129/1000000)⟩⟩, .regular ⟨.polynomial 37,[273, 5, 33, 250, 12],⟨areaIndex (0,3,9),true,(284789/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[273, 256, 266, 4, 233],⟨areaIndex (2,4,7),true,(120223/1000000)⟩⟩, .regular ⟨.polynomial 54,[251, 244, 2, 246, 24],⟨areaIndex (2,3,4),true,(127757/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[24, 237, 11, 249, 26],⟨areaIndex (0,5,8),true,(76307/500000)⟩⟩, .regular ⟨.polynomial 39,[6, 14, 13, 250, 24],⟨areaIndex (1,5,8),true,(13309/125000)⟩⟩,
   .regular ⟨.polynomial 55,[192, 27, 30, 249, 254],⟨areaIndex (3,5,9),false,(90911/125000)⟩⟩, .regular ⟨.polynomial 40,[257, 240, 252, 12, 29],⟨areaIndex (3,5,8),true,(87689/500000)⟩⟩,
   .regular ⟨.polynomial 10,[256, 241, 253, 11, 30],⟨areaIndex (4,5,8),true,(88911/500000)⟩⟩, .regular ⟨.polynomial 60,[268, 14, 15, 258, 31],⟨areaIndex (1,3,9),true,(132853/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(132853/1000000)⟩, ⟨areaIndex (4,5,8),true,(88911/500000)⟩, ⟨areaIndex (3,5,8),true,(87689/500000)⟩,
   ⟨areaIndex (3,5,9),false,(90911/125000)⟩, ⟨areaIndex (1,5,8),true,(13309/125000)⟩, ⟨areaIndex (0,5,8),true,(76307/500000)⟩,
   ⟨areaIndex (2,3,4),true,(127757/1000000)⟩, ⟨areaIndex (2,4,7),true,(120223/1000000)⟩, ⟨areaIndex (0,3,9),true,(284789/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(127129/1000000)⟩, ⟨areaIndex (1,2,3),true,(67779/500000)⟩, ⟨areaIndex (1,2,5),true,(158341/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[255, 8, 243, 282, 34, 42, 238],⟨areaIndex (2,8,9),true,(217441/1000000)⟩⟩, .regular ⟨.polynomial 14,[16, 13, 35, 269, 260, 19, 197],⟨areaIndex (1,4,9),true,(8433/40000)⟩⟩,
   .regular ⟨.polynomial 15,[247, 270, 250, 20, 4, 266, 24],⟨areaIndex (3,5,7),true,(177071/1000000)⟩⟩, .regular ⟨.polynomial 42,[45, 37, 17, 33, 11, 258, 199],⟨areaIndex (0,8,9),true,(310793/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[43, 38, 18, 15, 4, 259, 200],⟨areaIndex (1,8,9),true,(117/500)⟩⟩, .regular ⟨.polynomial 44,[20, 12, 39, 257, 264, 31, 201],⟨areaIndex (4,7,9),true,(116637/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[282, 249, 254, 23, 48, 250, 9],⟨areaIndex (0,7,8),true,(2403/20000)⟩⟩, .regular ⟨.polynomial 58,[275, 251, 259, 23, 271, 22, 38],⟨areaIndex (1,3,7),true,(30523/200000)⟩⟩,
   .regular ⟨.polynomial 45,[272, 251, 51, 24, 46, 252, 39],⟨areaIndex (1,7,8),true,(134133/1000000)⟩⟩, .regular ⟨.polynomial 61,[16, 252, 52, 43, 44, 253, 40],⟨areaIndex (2,7,8),true,(69521/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 255, 263, 0, 268, 258, 206],⟨areaIndex (4,7,8),true,(49533/500000)⟩⟩, .regular ⟨.polynomial 20,[287, 4, 259],⟨areaIndex (0,3,8),true,(6123/20000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(6123/20000)⟩, ⟨areaIndex (4,7,8),true,(49533/500000)⟩, ⟨areaIndex (2,7,8),true,(69521/500000)⟩,
   ⟨areaIndex (1,7,8),true,(134133/1000000)⟩, ⟨areaIndex (1,3,7),true,(30523/200000)⟩, ⟨areaIndex (0,7,8),true,(2403/20000)⟩,
   ⟨areaIndex (4,7,9),true,(116637/1000000)⟩, ⟨areaIndex (1,8,9),true,(117/500)⟩, ⟨areaIndex (0,8,9),true,(310793/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(177071/1000000)⟩, ⟨areaIndex (1,4,9),true,(8433/40000)⟩, ⟨areaIndex (2,8,9),true,(217441/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[285, 17, 13],⟨areaIndex (0,4,5),true,(105859/250000)⟩⟩, .regular ⟨.polynomial 59,[18, 9, 256],⟨areaIndex (0,5,9),true,(556407/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 5, 262],⟨areaIndex (1,3,8),true,(94937/250000)⟩⟩, .regular ⟨.polynomial 22,[279, 6, 4],⟨areaIndex (1,4,8),true,(326199/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 7, 261],⟨areaIndex (1,5,7),true,(66721/200000)⟩⟩, .regular ⟨.polynomial 48,[21, 12, 260],⟨areaIndex (1,5,9),true,(6773/15625)⟩⟩,
   .regular ⟨.polynomial 26,[25, 8, 7],⟨areaIndex (2,4,8),true,(358331/1000000)⟩⟩, .regular ⟨.polynomial 28,[274, 18, 262],⟨areaIndex (2,5,9),true,(403441/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[46, 14, 264],⟨areaIndex (4,5,9),true,(420451/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(579549/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(596559/1000000)⟩⟩, .regular ⟨.polynomial 51,[10],⟨areaIndex (0,2,5),true,(105859/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(105859/250000)⟩, ⟨areaIndex (4,5,9),false,(596559/1000000)⟩, ⟨areaIndex (2,5,9),false,(579549/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(420451/1000000)⟩, ⟨areaIndex (2,5,9),true,(403441/1000000)⟩, ⟨areaIndex (2,4,8),true,(358331/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(6773/15625)⟩, ⟨areaIndex (1,5,7),true,(66721/200000)⟩, ⟨areaIndex (1,4,8),true,(326199/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(94937/250000)⟩, ⟨areaIndex (0,5,9),true,(556407/1000000)⟩, ⟨areaIndex (0,4,5),true,(105859/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 57,[30],⟨areaIndex (2,4,5),false,(872243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[263, 27, 30, 13, 308, 25, 7],⟨areaIndex (1,8,9),true,(46873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[260, 52, 9, 290, 36, 32, 286],⟨areaIndex (2,3,7),true,(5929/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[48, 275, 17, 0, 285, 280, 28],⟨areaIndex (4,5,7),true,(213067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[3, 29, 283, 9, 39, 46],⟨areaIndex (1,5,8),true,(21353/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[49, 18, 19, 36, 288, 280, 43],⟨areaIndex (3,7,9),true,(35467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[8, 273, 29, 285, 6, 16],⟨areaIndex (0,5,8),true,(31447/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[9, 274, 30, 286, 43, 265, 29],⟨areaIndex (1,4,8),false,(8366/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[10, 275, 31, 287, 228, 291],⟨areaIndex (2,3,8),false,(120197/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[11, 276, 32, 288, 8, 42],⟨areaIndex (2,4,8),false,(285953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 277, 33, 289, 292, 13],⟨areaIndex (4,5,8),true,(179697/1000000)⟩⟩, .regular ⟨.polynomial 32,[24, 280],⟨areaIndex (1,4,5),true,(174729/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(174729/250000)⟩, ⟨areaIndex (4,5,8),true,(179697/1000000)⟩, ⟨areaIndex (2,4,8),false,(285953/500000)⟩,
   ⟨areaIndex (2,3,8),false,(120197/200000)⟩, ⟨areaIndex (1,4,8),false,(8366/15625)⟩, ⟨areaIndex (0,5,8),true,(31447/200000)⟩,
   ⟨areaIndex (3,7,9),true,(35467/250000)⟩, ⟨areaIndex (1,5,8),true,(21353/200000)⟩, ⟨areaIndex (4,5,7),true,(213067/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(5929/31250)⟩, ⟨areaIndex (1,8,9),true,(46873/200000)⟩, ⟨areaIndex (2,4,5),false,(872243/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 52,[5, 32, 279],⟨areaIndex (0,5,9),true,(140257/250000)⟩⟩, .regular ⟨.polynomial 0,[8, 11, 280],⟨areaIndex (1,5,9),true,(43413/100000)⟩⟩,
   .regular ⟨.polynomial 34,[35, 8, 282],⟨areaIndex (3,5,9),true,(411939/1000000)⟩⟩, .regular ⟨.polynomial 35,[287, 9, 281],⟨areaIndex (3,8,9),true,(81967/250000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 34, 284],⟨areaIndex (4,5,9),true,(26419/62500)⟩⟩, .regular ⟨.polynomial 2,[326, 50, 322, 310, 280],⟨areaIndex (1,2,4),true,(80539/500000)⟩⟩,
   .regular ⟨.polynomial 36,[327, 22, 18, 311, 281],⟨areaIndex (1,2,5),true,(2518/15625)⟩⟩, .regular ⟨.polynomial 3,[0, 302, 312, 303, 21],⟨areaIndex (1,2,3),true,(5489/40000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 24, 303, 302, 240],⟨areaIndex (2,4,9),true,(128537/1000000)⟩⟩, .regular ⟨.polynomial 37,[327, 5, 33, 304, 12],⟨areaIndex (0,3,9),true,(143711/500000)⟩⟩,
   .regular ⟨.polynomial 7,[327, 310, 320, 4, 287],⟨areaIndex (2,4,7),true,(60133/500000)⟩⟩, .regular ⟨.polynomial 54,[305, 298, 2, 300, 24],⟨areaIndex (2,3,4),true,(25813/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(25813/200000)⟩, ⟨areaIndex (2,4,7),true,(60133/500000)⟩, ⟨areaIndex (0,3,9),true,(143711/500000)⟩,
   ⟨areaIndex (2,4,9),true,(128537/1000000)⟩, ⟨areaIndex (1,2,3),true,(5489/40000)⟩, ⟨areaIndex (1,2,5),true,(2518/15625)⟩,
   ⟨areaIndex (1,2,4),true,(80539/500000)⟩, ⟨areaIndex (4,5,9),true,(26419/62500)⟩, ⟨areaIndex (3,8,9),true,(81967/250000)⟩,
   ⟨areaIndex (3,5,9),true,(411939/1000000)⟩, ⟨areaIndex (1,5,9),true,(43413/100000)⟩, ⟨areaIndex (0,5,9),true,(140257/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 8,[24, 291, 11, 303, 26],⟨areaIndex (0,5,8),true,(19747/125000)⟩⟩, .regular ⟨.polynomial 39,[6, 14, 13, 304, 24],⟨areaIndex (1,5,8),true,(107719/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[246, 27, 30, 303, 308],⟨areaIndex (3,5,9),false,(36001/50000)⟩⟩, .regular ⟨.polynomial 40,[311, 294, 306, 12, 29],⟨areaIndex (3,5,8),true,(177469/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[310, 295, 307, 11, 30],⟨areaIndex (4,5,8),true,(90029/500000)⟩⟩, .regular ⟨.polynomial 60,[322, 14, 15, 312, 31],⟨areaIndex (1,3,9),true,(16971/125000)⟩⟩,
   .regular ⟨.polynomial 41,[309, 8, 297, 336, 34, 42, 292],⟨areaIndex (2,8,9),true,(110927/500000)⟩⟩, .regular ⟨.polynomial 14,[16, 13, 35, 323, 314, 19, 251],⟨areaIndex (1,4,9),true,(106211/500000)⟩⟩,
   .regular ⟨.polynomial 15,[301, 324, 304, 20, 4, 320, 24],⟨areaIndex (3,5,7),true,(8931/50000)⟩⟩, .regular ⟨.polynomial 42,[45, 37, 17, 33, 11, 312, 253],⟨areaIndex (0,8,9),true,(63743/200000)⟩⟩,
   .regular ⟨.polynomial 43,[43, 38, 18, 15, 4, 313, 254],⟨areaIndex (1,8,9),true,(24109/100000)⟩⟩, .regular ⟨.polynomial 44,[20, 12, 39, 311, 318, 31, 255],⟨areaIndex (4,7,9),true,(29459/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(29459/250000)⟩, ⟨areaIndex (1,8,9),true,(24109/100000)⟩, ⟨areaIndex (0,8,9),true,(63743/200000)⟩,
   ⟨areaIndex (3,5,7),true,(8931/50000)⟩, ⟨areaIndex (1,4,9),true,(106211/500000)⟩, ⟨areaIndex (2,8,9),true,(110927/500000)⟩,
   ⟨areaIndex (1,3,9),true,(16971/125000)⟩, ⟨areaIndex (4,5,8),true,(90029/500000)⟩, ⟨areaIndex (3,5,8),true,(177469/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(36001/50000)⟩, ⟨areaIndex (1,5,8),true,(107719/1000000)⟩, ⟨areaIndex (0,5,8),true,(19747/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[336, 303, 308, 23, 48, 304, 9],⟨areaIndex (0,7,8),true,(124019/1000000)⟩⟩, .regular ⟨.polynomial 58,[329, 305, 313, 23, 325, 22, 38],⟨areaIndex (1,3,7),true,(155589/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[326, 305, 51, 24, 46, 306, 39],⟨areaIndex (1,7,8),true,(137443/1000000)⟩⟩, .regular ⟨.polynomial 61,[16, 306, 52, 43, 44, 307, 40],⟨areaIndex (2,7,8),true,(70803/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 309, 317, 0, 322, 312, 260],⟨areaIndex (4,7,8),true,(99463/1000000)⟩⟩, .regular ⟨.polynomial 20,[341, 4, 313],⟨areaIndex (0,3,8),true,(310019/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[339, 17, 13],⟨areaIndex (0,4,5),true,(215517/500000)⟩⟩, .regular ⟨.polynomial 59,[18, 9, 310],⟨areaIndex (0,5,9),true,(569691/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 5, 316],⟨areaIndex (1,3,8),true,(24127/62500)⟩⟩, .regular ⟨.polynomial 22,[333, 6, 4],⟨areaIndex (1,4,8),true,(164953/500000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 7, 315],⟨areaIndex (1,5,7),true,(169081/500000)⟩⟩, .regular ⟨.polynomial 26,[24, 7, 6],⟨areaIndex (2,4,8),true,(72267/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(72267/200000)⟩, ⟨areaIndex (1,5,7),true,(169081/500000)⟩, ⟨areaIndex (1,4,8),true,(164953/500000)⟩,
   ⟨areaIndex (1,3,8),true,(24127/62500)⟩, ⟨areaIndex (0,5,9),true,(569691/1000000)⟩, ⟨areaIndex (0,4,5),true,(215517/500000)⟩,
   ⟨areaIndex (0,3,8),true,(310019/1000000)⟩, ⟨areaIndex (4,7,8),true,(99463/1000000)⟩, ⟨areaIndex (2,7,8),true,(70803/500000)⟩,
   ⟨areaIndex (1,7,8),true,(137443/1000000)⟩, ⟨areaIndex (1,3,7),true,(155589/1000000)⟩, ⟨areaIndex (0,7,8),true,(124019/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[327, 8, 317],⟨areaIndex (2,5,7),true,(163803/500000)⟩⟩, .regular ⟨.polynomial 28,[328, 18, 316],⟨areaIndex (2,5,9),true,(203927/500000)⟩⟩,
   .regular ⟨.polynomial 50,[46, 14, 318],⟨areaIndex (4,5,9),true,(423903/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(576097/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(296073/500000)⟩⟩, .regular ⟨.polynomial 51,[10],⟨areaIndex (0,2,5),true,(215517/500000)⟩⟩,
   .regular ⟨.polynomial 57,[30],⟨areaIndex (2,4,5),false,(174187/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[313, 51, 8, 343, 35, 31, 339],⟨areaIndex (2,3,7),true,(38201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[47, 328, 16, 0, 338, 333, 27],⟨areaIndex (4,5,7),true,(214501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[2, 28, 336, 9, 38, 45],⟨areaIndex (1,5,8),true,(26987/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[48, 17, 18, 35, 341, 333, 42],⟨areaIndex (3,7,9),true,(14239/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[7, 326, 28, 338, 5, 15],⟨areaIndex (0,5,8),true,(40387/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(40387/250000)⟩, ⟨areaIndex (3,7,9),true,(14239/100000)⟩, ⟨areaIndex (1,5,8),true,(26987/250000)⟩,
   ⟨areaIndex (4,5,7),true,(214501/1000000)⟩, ⟨areaIndex (2,3,7),true,(38201/200000)⟩, ⟨areaIndex (2,4,5),false,(174187/200000)⟩,
   ⟨areaIndex (0,2,5),true,(215517/500000)⟩, ⟨areaIndex (4,5,9),false,(296073/500000)⟩, ⟨areaIndex (2,5,9),false,(576097/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(423903/1000000)⟩, ⟨areaIndex (2,5,9),true,(203927/500000)⟩, ⟨areaIndex (2,5,7),true,(163803/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[8, 327, 29, 339, 42, 318, 28],⟨areaIndex (1,4,8),false,(266537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[9, 328, 30, 340, 281, 344],⟨areaIndex (2,3,8),false,(599151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[10, 329, 31, 341, 7, 41],⟨areaIndex (2,4,8),false,(284497/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[11, 330, 32, 342, 11],⟨areaIndex (2,8,9),false,(390097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[12, 331, 33, 343, 346, 13],⟨areaIndex (4,5,8),true,(181331/1000000)⟩⟩, .regular ⟨.polynomial 32,[24, 334],⟨areaIndex (1,4,5),true,(699313/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 32, 333],⟨areaIndex (0,5,9),true,(573263/1000000)⟩⟩, .regular ⟨.polynomial 0,[9, 32, 334],⟨areaIndex (1,5,9),true,(221019/500000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 19, 35],⟨areaIndex (2,3,5),true,(697231/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 29, 341],⟨areaIndex (2,3,8),true,(425611/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 11, 338],⟨areaIndex (3,5,9),true,(41401/100000)⟩⟩, .regular ⟨.polynomial 35,[343, 12, 337],⟨areaIndex (3,8,9),true,(32839/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(32839/100000)⟩, ⟨areaIndex (3,5,9),true,(41401/100000)⟩, ⟨areaIndex (2,3,8),true,(425611/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(697231/1000000)⟩, ⟨areaIndex (1,5,9),true,(221019/500000)⟩, ⟨areaIndex (0,5,9),true,(573263/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(699313/1000000)⟩, ⟨areaIndex (4,5,8),true,(181331/1000000)⟩, ⟨areaIndex (2,8,9),false,(390097/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(284497/500000)⟩, ⟨areaIndex (2,3,8),false,(599151/1000000)⟩, ⟨areaIndex (1,4,8),false,(266537/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 53,[15, 36, 340],⟨areaIndex (4,5,9),true,(425337/1000000)⟩⟩, .regular ⟨.polynomial 2,[382, 52, 378, 366, 336],⟨areaIndex (1,2,4),true,(20169/125000)⟩⟩,
   .regular ⟨.polynomial 36,[383, 24, 20, 367, 337],⟨areaIndex (1,2,5),true,(40873/250000)⟩⟩, .regular ⟨.polynomial 3,[0, 358, 368, 6, 23],⟨areaIndex (1,2,3),true,(138947/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 26, 359, 358, 296],⟨areaIndex (2,4,9),true,(129747/1000000)⟩⟩, .regular ⟨.polynomial 37,[383, 5, 35, 360, 15],⟨areaIndex (0,3,9),true,(144643/500000)⟩⟩,
   .regular ⟨.polynomial 7,[383, 366, 376, 4, 343],⟨areaIndex (2,4,7),true,(24061/200000)⟩⟩, .regular ⟨.polynomial 54,[361, 354, 2, 356, 26],⟨areaIndex (2,3,4),true,(130217/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 347, 13, 359, 28],⟨areaIndex (0,5,8),true,(40531/250000)⟩⟩, .regular ⟨.polynomial 39,[6, 16, 15, 360, 26],⟨areaIndex (1,5,8),true,(108713/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[302, 29, 32, 359, 364],⟨areaIndex (3,5,9),false,(71371/100000)⟩⟩, .regular ⟨.polynomial 10,[365, 350, 362, 10, 31],⟨areaIndex (4,5,8),true,(90781/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(90781/500000)⟩, ⟨areaIndex (3,5,9),false,(71371/100000)⟩, ⟨areaIndex (1,5,8),true,(108713/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(40531/250000)⟩, ⟨areaIndex (2,3,4),true,(130217/1000000)⟩, ⟨areaIndex (2,4,7),true,(24061/200000)⟩,
   ⟨areaIndex (0,3,9),true,(144643/500000)⟩, ⟨areaIndex (2,4,9),true,(129747/1000000)⟩, ⟨areaIndex (1,2,3),true,(138947/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(40873/250000)⟩, ⟨areaIndex (1,2,4),true,(20169/125000)⟩, ⟨areaIndex (4,5,9),true,(425337/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 64,[14, 351, 363, 12, 20],⟨areaIndex (3,5,8),true,(35951/200000)⟩⟩, .regular ⟨.polynomial 60,[378, 14, 17, 368, 33],⟨areaIndex (1,3,9),true,(8637/62500)⟩⟩,
   .regular ⟨.polynomial 41,[365, 8, 353, 392, 36, 44, 348],⟨areaIndex (2,8,9),true,(45091/200000)⟩⟩, .regular ⟨.polynomial 14,[16, 13, 37, 379, 370, 21, 307],⟨areaIndex (1,4,9),true,(42739/200000)⟩⟩,
   .regular ⟨.polynomial 15,[357, 380, 360, 22, 3, 376, 27],⟨areaIndex (3,5,7),true,(1439/8000)⟩⟩, .regular ⟨.polynomial 42,[47, 39, 17, 35, 11, 368, 309],⟨areaIndex (0,8,9),true,(32513/100000)⟩⟩,
   .regular ⟨.polynomial 43,[45, 40, 18, 15, 4, 369, 310],⟨areaIndex (1,8,9),true,(30869/125000)⟩⟩, .regular ⟨.polynomial 44,[20, 12, 41, 367, 374, 34, 311],⟨areaIndex (4,7,9),true,(14841/125000)⟩⟩,
   .regular ⟨.polynomial 17,[392, 359, 364, 25, 50, 360, 9],⟨areaIndex (0,7,8),true,(63607/500000)⟩⟩, .regular ⟨.polynomial 45,[381, 360, 52, 25, 47, 361, 40],⟨areaIndex (1,7,8),true,(140669/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 361, 53, 44, 46, 362, 41],⟨areaIndex (2,7,8),true,(144151/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 364, 372, 0, 377, 367, 315],⟨areaIndex (4,7,8),true,(49921/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49921/500000)⟩, ⟨areaIndex (2,7,8),true,(144151/1000000)⟩, ⟨areaIndex (1,7,8),true,(140669/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(63607/500000)⟩, ⟨areaIndex (4,7,9),true,(14841/125000)⟩, ⟨areaIndex (1,8,9),true,(30869/125000)⟩,
   ⟨areaIndex (0,8,9),true,(32513/100000)⟩, ⟨areaIndex (3,5,7),true,(1439/8000)⟩, ⟨areaIndex (1,4,9),true,(42739/200000)⟩,
   ⟨areaIndex (2,8,9),true,(45091/200000)⟩, ⟨areaIndex (1,3,9),true,(8637/62500)⟩, ⟨areaIndex (3,5,8),true,(35951/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 20,[396, 3, 368],⟨areaIndex (0,3,8),true,(156607/500000)⟩⟩, .regular ⟨.polynomial 47,[394, 16, 13],⟨areaIndex (0,4,5),true,(218343/500000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 8, 365],⟨areaIndex (0,5,9),true,(290127/500000)⟩⟩, .regular ⟨.polynomial 22,[387, 5, 3],⟨areaIndex (1,4,8),true,(333511/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 6, 369],⟨areaIndex (1,5,7),true,(171191/500000)⟩⟩, .regular ⟨.polynomial 65,[45, 52, 12],⟨areaIndex (2,3,5),true,(349243/500000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 7, 6],⟨areaIndex (2,4,8),true,(182149/500000)⟩⟩, .regular ⟨.polynomial 27,[382, 8, 372],⟨areaIndex (2,5,7),true,(330151/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[383, 17, 371],⟨areaIndex (2,5,9),true,(82291/200000)⟩⟩, .regular ⟨.polynomial 50,[48, 13, 373],⟨areaIndex (4,5,9),true,(426229/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(573771/1000000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(117709/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(117709/200000)⟩, ⟨areaIndex (2,5,9),false,(573771/1000000)⟩, ⟨areaIndex (4,5,9),true,(426229/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(82291/200000)⟩, ⟨areaIndex (2,5,7),true,(330151/1000000)⟩, ⟨areaIndex (2,4,8),true,(182149/500000)⟩,
   ⟨areaIndex (2,3,5),true,(349243/500000)⟩, ⟨areaIndex (1,5,7),true,(171191/500000)⟩, ⟨areaIndex (1,4,8),true,(333511/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(290127/500000)⟩, ⟨areaIndex (0,4,5),true,(218343/500000)⟩, ⟨areaIndex (0,3,8),true,(156607/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 51,[10],⟨areaIndex (0,2,5),true,(218343/500000)⟩⟩, .regular ⟨.polynomial 57,[29],⟨areaIndex (2,4,5),false,(869783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[368, 53, 9, 398, 34, 30, 8],⟨areaIndex (2,3,7),true,(24083/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[49, 383, 16, 0, 393, 388, 27],⟨areaIndex (4,5,7),true,(107799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[2, 28, 391, 9, 37, 46],⟨areaIndex (1,5,8),true,(1089/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[50, 17, 18, 34, 396, 388, 41],⟨areaIndex (3,7,9),true,(142769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[7, 381, 27, 393, 5, 15],⟨areaIndex (0,5,8),true,(164831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, true⟩,[8, 382, 28, 394, 41, 373, 27],⟨areaIndex (1,4,8),false,(66429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[9, 383, 29, 395, 336, 399],⟨areaIndex (2,3,8),false,(597903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[10, 384, 30, 396, 10],⟨areaIndex (2,8,9),false,(387771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[11, 385, 31, 397, 400, 12],⟨areaIndex (4,5,8),true,(182443/1000000)⟩⟩, .regular ⟨.polynomial 32,[23, 388],⟨areaIndex (1,4,5),true,(174923/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(174923/250000)⟩, ⟨areaIndex (4,5,8),true,(182443/1000000)⟩, ⟨areaIndex (2,8,9),false,(387771/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(597903/1000000)⟩, ⟨areaIndex (1,4,8),false,(66429/125000)⟩, ⟨areaIndex (0,5,8),true,(164831/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(142769/1000000)⟩, ⟨areaIndex (1,5,8),true,(1089/10000)⟩, ⟨areaIndex (4,5,7),true,(107799/500000)⟩,
   ⟨areaIndex (2,3,7),true,(24083/125000)⟩, ⟨areaIndex (2,4,5),false,(869783/1000000)⟩, ⟨areaIndex (0,2,5),true,(218343/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 66,[24, 389],⟨areaIndex (2,4,5),true,(174923/250000)⟩⟩, .regular ⟨.polynomial 52,[6, 31, 388],⟨areaIndex (0,5,9),true,(582961/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[9, 31, 389],⟨areaIndex (1,5,9),true,(112213/250000)⟩⟩, .regular ⟨.polynomial 62,[12, 19, 34],⟨areaIndex (2,3,5),true,(70269/100000)⟩⟩,
   .regular ⟨.polynomial 63,[13, 29, 396],⟨areaIndex (2,3,8),true,(85963/200000)⟩⟩, .regular ⟨.polynomial 34,[36, 11, 393],⟨areaIndex (3,5,9),true,(103911/250000)⟩⟩,
   .regular ⟨.polynomial 35,[398, 12, 392],⟨areaIndex (3,8,9),true,(328769/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 35, 395],⟨areaIndex (4,5,9),true,(213663/500000)⟩⟩,
   .regular ⟨.polynomial 2,[437, 51, 433, 421, 391],⟨areaIndex (1,2,4),true,(40397/250000)⟩⟩, .regular ⟨.polynomial 36,[438, 24, 20, 422, 392],⟨areaIndex (1,2,5),true,(10331/62500)⟩⟩,
   .regular ⟨.polynomial 3,[0, 413, 423, 6, 23],⟨areaIndex (1,2,3),true,(8793/62500)⟩⟩, .regular ⟨.polynomial 4,[51, 26, 414, 10, 351],⟨areaIndex (2,4,9),true,(26163/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(26163/200000)⟩, ⟨areaIndex (1,2,3),true,(8793/62500)⟩, ⟨areaIndex (1,2,5),true,(10331/62500)⟩,
   ⟨areaIndex (1,2,4),true,(40397/250000)⟩, ⟨areaIndex (4,5,9),true,(213663/500000)⟩, ⟨areaIndex (3,8,9),true,(328769/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(103911/250000)⟩, ⟨areaIndex (2,3,8),true,(85963/200000)⟩, ⟨areaIndex (2,3,5),true,(70269/100000)⟩,
   ⟨areaIndex (1,5,9),true,(112213/250000)⟩, ⟨areaIndex (0,5,9),true,(582961/1000000)⟩, ⟨areaIndex (2,4,5),true,(174923/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 37,[438, 5, 35, 415, 15],⟨areaIndex (0,3,9),true,(145333/500000)⟩⟩, .regular ⟨.polynomial 7,[438, 421, 431, 4, 398],⟨areaIndex (2,4,7),true,(60169/500000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 409, 2, 411, 26],⟨areaIndex (2,3,4),true,(65617/500000)⟩⟩, .regular ⟨.polynomial 8,[26, 402, 13, 414, 28],⟨areaIndex (0,5,8),true,(16527/100000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 17, 16, 415, 26],⟨areaIndex (1,5,8),true,(21897/200000)⟩⟩, .regular ⟨.polynomial 55,[357, 29, 32, 414, 16],⟨areaIndex (3,5,9),false,(354117/500000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 405, 417, 10, 31],⟨areaIndex (4,5,8),true,(182673/1000000)⟩⟩, .regular ⟨.polynomial 64,[14, 406, 418, 12, 21],⟨areaIndex (3,5,8),true,(45483/250000)⟩⟩,
   .regular ⟨.polynomial 60,[433, 14, 17, 423, 33],⟨areaIndex (1,3,9),true,(70061/500000)⟩⟩, .regular ⟨.polynomial 41,[420, 8, 408, 447, 36, 44, 403],⟨areaIndex (2,8,9),true,(9137/40000)⟩⟩,
   .regular ⟨.polynomial 15,[411, 434, 414, 22, 2, 430, 26],⟨areaIndex (3,5,7),true,(90439/500000)⟩⟩, .regular ⟨.polynomial 42,[46, 38, 16, 34, 10, 422, 363],⟨areaIndex (0,8,9),true,(330181/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(330181/1000000)⟩, ⟨areaIndex (3,5,7),true,(90439/500000)⟩, ⟨areaIndex (2,8,9),true,(9137/40000)⟩,
   ⟨areaIndex (1,3,9),true,(70061/500000)⟩, ⟨areaIndex (3,5,8),true,(45483/250000)⟩, ⟨areaIndex (4,5,8),true,(182673/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(354117/500000)⟩, ⟨areaIndex (1,5,8),true,(21897/200000)⟩, ⟨areaIndex (0,5,8),true,(16527/100000)⟩,
   ⟨areaIndex (2,3,4),true,(65617/500000)⟩, ⟨areaIndex (2,4,7),true,(60169/500000)⟩, ⟨areaIndex (0,3,9),true,(145333/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 44,[18, 10, 39, 420, 427, 32, 364],⟨areaIndex (4,7,9),true,(119441/1000000)⟩⟩, .regular ⟨.polynomial 17,[445, 412, 417, 23, 48, 413, 7],⟨areaIndex (0,7,8),true,(129891/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[434, 413, 50, 23, 46, 414, 38],⟨areaIndex (1,7,8),true,(7177/50000)⟩⟩, .regular ⟨.polynomial 61,[13, 414, 51, 42, 44, 415, 39],⟨areaIndex (2,7,8),true,(7319/50000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 417, 425, 0, 27, 420, 368],⟨areaIndex (4,7,8),true,(6263/62500)⟩⟩, .regular ⟨.polynomial 20,[449, 3, 421],⟨areaIndex (0,3,8),true,(315891/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[447, 14, 11],⟨areaIndex (0,4,5),true,(440943/1000000)⟩⟩, .regular ⟨.polynomial 59,[15, 7, 418],⟨areaIndex (0,5,9),true,(588451/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 5, 421],⟨areaIndex (1,5,7),true,(13841/40000)⟩⟩, .regular ⟨.polynomial 67,[28, 432, 13],⟨areaIndex (2,3,5),true,(704747/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 6, 5],⟨areaIndex (2,4,8),true,(183463/500000)⟩⟩, .regular ⟨.polynomial 28,[434, 13, 422],⟨areaIndex (2,5,9),true,(16577/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(16577/40000)⟩, ⟨areaIndex (2,4,8),true,(183463/500000)⟩, ⟨areaIndex (2,3,5),true,(704747/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(13841/40000)⟩, ⟨areaIndex (0,5,9),true,(588451/1000000)⟩, ⟨areaIndex (0,4,5),true,(440943/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(315891/1000000)⟩, ⟨areaIndex (4,7,8),true,(6263/62500)⟩, ⟨areaIndex (2,7,8),true,(7319/50000)⟩,
   ⟨areaIndex (1,7,8),true,(7177/50000)⟩, ⟨areaIndex (0,7,8),true,(129891/1000000)⟩, ⟨areaIndex (4,7,9),true,(119441/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 50,[44, 11, 424],⟨areaIndex (4,5,9),true,(428039/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(571961/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(23423/40000)⟩⟩, .regular ⟨.polynomial 51,[8],⟨areaIndex (0,2,5),true,(440943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[418, 48, 7, 448, 29, 25, 6],⟨areaIndex (2,3,7),true,(97213/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,3,9, true⟩,[45, 12, 14, 449, 20, 436, 34],⟨areaIndex (3,7,9),true,(17893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[45, 434, 14, 1, 41, 439, 23],⟨areaIndex (4,5,7),true,(108263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[5, 430, 21, 442, 3, 11],⟨areaIndex (0,5,8),true,(167377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[6, 431, 22, 443, 384, 447],⟨areaIndex (2,3,8),false,(23877/40000)⟩⟩, .regular ⟨.polynomial 66,[16, 434],⟨areaIndex (2,4,5),true,(350029/500000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 22, 433],⟨areaIndex (0,5,9),true,(295279/500000)⟩⟩, .regular ⟨.polynomial 34,[24, 5, 435],⟨areaIndex (3,5,9),true,(208511/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(208511/500000)⟩, ⟨areaIndex (0,5,9),true,(295279/500000)⟩, ⟨areaIndex (2,4,5),true,(350029/500000)⟩,
   ⟨areaIndex (2,3,8),false,(23877/40000)⟩, ⟨areaIndex (0,5,8),true,(167377/1000000)⟩, ⟨areaIndex (4,5,7),true,(108263/500000)⟩,
   ⟨areaIndex (3,7,9),true,(17893/125000)⟩, ⟨areaIndex (2,3,7),true,(97213/500000)⟩, ⟨areaIndex (0,2,5),true,(440943/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(23423/40000)⟩, ⟨areaIndex (2,5,9),false,(571961/1000000)⟩, ⟨areaIndex (4,5,9),true,(428039/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 35,[440, 6, 434],⟨areaIndex (3,8,9),true,(41143/125000)⟩⟩, .regular ⟨.polynomial 53,[6, 24, 437],⟨areaIndex (4,5,9),true,(428967/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[479, 38, 475, 463, 433],⟨areaIndex (1,2,4),true,(40449/250000)⟩⟩, .regular ⟨.polynomial 4,[36, 15, 454, 5, 391],⟨areaIndex (2,4,9),true,(4117/31250)⟩⟩,
   .regular ⟨.polynomial 37,[478, 3, 22, 455, 7],⟨areaIndex (0,3,9),true,(72959/250000)⟩⟩, .regular ⟨.polynomial 7,[478, 461, 471, 2, 438],⟨areaIndex (2,4,7),true,(120367/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 449, 2, 451, 15],⟨areaIndex (2,3,4),true,(26421/200000)⟩⟩, .regular ⟨.polynomial 8,[15, 442, 8, 454, 17],⟨areaIndex (0,5,8),true,(4193/25000)⟩⟩,
   .regular ⟨.polynomial 55,[396, 17, 20, 453, 10],⟨areaIndex (3,5,9),false,(703621/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 444, 456, 7, 19],⟨areaIndex (4,5,8),true,(183577/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[457, 5, 445, 484, 22, 28, 440],⟨areaIndex (2,8,9),true,(115459/500000)⟩⟩, .regular ⟨.polynomial 42,[29, 23, 10, 19, 6, 458, 399],⟨areaIndex (0,8,9),true,(13371/40000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(13371/40000)⟩, ⟨areaIndex (2,8,9),true,(115459/500000)⟩, ⟨areaIndex (4,5,8),true,(183577/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(703621/1000000)⟩, ⟨areaIndex (0,5,8),true,(4193/25000)⟩, ⟨areaIndex (2,3,4),true,(26421/200000)⟩,
   ⟨areaIndex (2,4,7),true,(120367/1000000)⟩, ⟨areaIndex (0,3,9),true,(72959/250000)⟩, ⟨areaIndex (2,4,9),true,(4117/31250)⟩,
   ⟨areaIndex (1,2,4),true,(40449/250000)⟩, ⟨areaIndex (4,5,9),true,(428967/1000000)⟩, ⟨areaIndex (3,8,9),true,(41143/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 44,[12, 6, 24, 456, 463, 17, 400],⟨areaIndex (4,7,9),true,(120037/1000000)⟩⟩, .regular ⟨.polynomial 17,[481, 448, 453, 14, 31, 449, 4],⟨areaIndex (0,7,8),true,(1321/10000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 449, 33, 26, 27, 450, 23],⟨areaIndex (2,7,8),true,(14831/100000)⟩⟩, .regular ⟨.polynomial 19,[8, 452, 460, 0, 17, 455, 403],⟨areaIndex (4,7,8),true,(100533/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[484, 2, 456],⟨areaIndex (0,3,8),true,(3181/10000)⟩⟩, .regular ⟨.polynomial 47,[482, 9, 7],⟨areaIndex (0,4,5),true,(444297/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 6, 453],⟨areaIndex (0,5,9),true,(118999/200000)⟩⟩, .regular ⟨.polynomial 28,[466, 8, 454],⟨areaIndex (2,5,9),true,(208459/500000)⟩⟩,
   .regular ⟨.polynomial 50,[25, 7, 456],⟨areaIndex (4,5,9),true,(429563/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(570437/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(291541/500000)⟩⟩, .regular ⟨.polynomial 51,[5],⟨areaIndex (0,2,5),true,(444297/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(444297/1000000)⟩, ⟨areaIndex (4,5,9),false,(291541/500000)⟩, ⟨areaIndex (2,5,9),false,(570437/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(429563/1000000)⟩, ⟨areaIndex (2,5,9),true,(208459/500000)⟩, ⟨areaIndex (0,5,9),true,(118999/200000)⟩,
   ⟨areaIndex (0,4,5),true,(444297/1000000)⟩, ⟨areaIndex (0,3,8),true,(3181/10000)⟩, ⟨areaIndex (4,7,8),true,(100533/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(14831/100000)⟩, ⟨areaIndex (0,7,8),true,(1321/10000)⟩, ⟨areaIndex (4,7,9),true,(120037/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[2, 459, 13, 471, 0, 5],⟨areaIndex (0,5,8),true,(84719/500000)⟩⟩, .regular ⟨.polynomial 66,[9, 462],⟨areaIndex (2,4,5),true,(700383/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 14, 461],⟨areaIndex (0,5,9),true,(596713/1000000)⟩⟩, .regular ⟨.polynomial 55,[415, 4, 7, 472, 1],⟨areaIndex (3,5,9),false,(139947/200000)⟩⟩,
   .regular ⟨.polynomial 17,[496, 463, 468, 1, 11, 464, 0],⟨areaIndex (0,7,8),true,(26789/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(26789/200000)⟩, ⟨areaIndex (3,5,9),false,(139947/200000)⟩, ⟨areaIndex (0,5,9),true,(596713/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(700383/1000000)⟩, ⟨areaIndex (0,5,8),true,(84719/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(2160815709/20000000000)⟩, ⟨areaIndex (0,3,5),false,(172333/200000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(26789/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpppmpStage1
