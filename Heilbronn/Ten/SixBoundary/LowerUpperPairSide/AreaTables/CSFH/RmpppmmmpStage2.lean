module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31999/250000),(440601/1000000)), ((2133/20000),(245481/500000)), ((196281/500000),(51923/62500)), ((41641/100000),(73079/100000)), ((196281/500000),(737623/1000000)), ((137479/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((242781/500000),(169139/200000)), ((216047/1000000),(593013/1000000)), ((180593/1000000),(534497/1000000)), ((635423/1000000),(221487/250000)), ((762807/1000000),(1)), ((16011/125000),(229359/500000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(102497953731/200000000000)⟩, ⟨areaIndex (2,4,9),false,(303719/500000)⟩, ⟨areaIndex (2,4,5),false,(30669623709/40000000000)⟩,
   ⟨areaIndex (2,3,9),false,(91526024369/250000000000)⟩, ⟨areaIndex (2,3,5),false,(44715919199/50000000000)⟩, ⟨areaIndex (2,3,4),false,(303719/500000)⟩,
   ⟨areaIndex (1,5,9),false,(9422722747/10000000000)⟩, ⟨areaIndex (1,4,9),false,(13386376621/15625000000)⟩, ⟨areaIndex (1,3,9),false,(5384238317/10000000000)⟩,
   ⟨areaIndex (1,3,5),false,(1942577507/2000000000)⟩, ⟨areaIndex (1,3,4),false,(9678667301/12500000000)⟩, ⟨areaIndex (1,2,3),false,(26458909661/50000000000)⟩,
   ⟨areaIndex (0,5,9),false,(218001/250000)⟩, ⟨areaIndex (0,4,9),false,(108995985537/125000000000)⟩, ⟨areaIndex (0,4,5),false,(160802551623/250000000000)⟩,
   ⟨areaIndex (0,3,9),false,(301351/500000)⟩, ⟨areaIndex (0,3,5),false,(218001/250000)⟩, ⟨areaIndex (0,3,4),false,(189695905833/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(28478251491/62500000000)⟩, ⟨areaIndex (0,2,4),false,(40942290629/50000000000)⟩, ⟨areaIndex (0,2,3),false,(42605045947/62500000000)⟩,
   ⟨areaIndex (0,1,9),false,(224747879277/500000000000)⟩, ⟨areaIndex (0,1,8),false,(454148366511/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(53515103481/125000000000)⟩,
   ⟨areaIndex (0,1,3),false,(291536385909/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(196281/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(5778366669/12500000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(7579611981/25000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(55435166243/100000000000)⟩,
   ⟨areaIndex (1,3,4),true,(32878060781/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(29958447057/250000000000)⟩,
   ⟨areaIndex (0,4,9),true,(206674978551/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(123397/500000)⟩,
   ⟨areaIndex (0,3,4),true,(345348919253/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(196281/500000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(4476424761/31250000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (102497953731/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (303719/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (30669623709/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (91526024369/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (44715919199/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (303719/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (9422722747/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (13386376621/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (5384238317/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1942577507/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (9678667301/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (26458909661/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (218001/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (108995985537/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (160802551623/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (301351/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (218001/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (189695905833/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (28478251491/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (40942290629/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (42605045947/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (224747879277/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (454148366511/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (53515103481/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (291536385909/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (196281/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (5778366669/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (7579611981/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (55435166243/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32878060781/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (29958447057/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (206674978551/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (123397/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (345348919253/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (196281/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (4476424761/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 4 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 0 1 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 0 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 1 2 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 7 0 3 4 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 8 0 3 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,7,9)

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

def terms30 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (4,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 7 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 3 0 2 4 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,4,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1156/625),[(0,5,9)]), ((1156/625),[(0,3,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 4 8 0 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 5 8 0 2 3 4

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (3,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 7 0 4 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 7 0 3 4 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 3 7 0 4 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,4,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 1 3 0 2 5 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation61 : Relation := .fan (1,3,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,5,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 4 8 0 1 3 5

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 5 8 0 1 3 4

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,4,5,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 7 2 3 5 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 0 8 2 3 4 5

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 7 2 3 5 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,3,4,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,4,7,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def terms73 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   clause73_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 52, 27],⟨areaIndex (0,5,8),false,(457211/1000000)⟩⟩, .regular ⟨.polynomial 1,[51, 50, 26],⟨areaIndex (0,5,9),true,(305833/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 32, 29],⟨areaIndex (3,4,8),false,(32649/100000)⟩⟩, .regular ⟨.polynomial 3,[66, 38, 61, 49, 21],⟨areaIndex (1,2,4),true,(137067/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 40, 62, 43, 9],⟨areaIndex (0,2,7),true,(102817/1000000)⟩⟩, .regular ⟨.polynomial 5,[62, 48, 60, 50, 29],⟨areaIndex (3,4,7),true,(107523/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 49, 61, 50, 30],⟨areaIndex (3,5,7),true,(63891/500000)⟩⟩, .regular ⟨.polynomial 7,[63, 38, 61, 40, 24],⟨areaIndex (3,5,9),true,(66417/500000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 36, 61, 44, 10],⟨areaIndex (0,4,7),true,(35337/200000)⟩⟩, .regular ⟨.polynomial 9,[67, 36, 61, 46, 23],⟨areaIndex (2,4,8),true,(56759/500000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 36, 61, 37, 24],⟨areaIndex (4,8,9),true,(12513/125000)⟩⟩, .regular ⟨.polynomial 11,[67, 38, 64, 41, 11],⟨areaIndex (0,5,8),true,(47707/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(47707/500000)⟩, ⟨areaIndex (4,8,9),true,(12513/125000)⟩, ⟨areaIndex (2,4,8),true,(56759/500000)⟩,
   ⟨areaIndex (0,4,7),true,(35337/200000)⟩, ⟨areaIndex (3,5,9),true,(66417/500000)⟩, ⟨areaIndex (3,5,7),true,(63891/500000)⟩,
   ⟨areaIndex (3,4,7),true,(107523/1000000)⟩, ⟨areaIndex (0,2,7),true,(102817/1000000)⟩, ⟨areaIndex (1,2,4),true,(137067/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(32649/100000)⟩, ⟨areaIndex (0,5,9),true,(305833/1000000)⟩, ⟨areaIndex (0,5,8),false,(457211/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 39, 54, 42, 12],⟨areaIndex (1,5,8),true,(77807/500000)⟩⟩, .regular ⟨.polynomial 13,[53, 40, 50, 43, 13],⟨areaIndex (2,5,8),true,(155123/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 57, 42, 62, 50, 58, 24],⟨areaIndex (2,5,7),true,(147243/1000000)⟩⟩, .regular ⟨.polynomial 15,[77, 51, 58, 73, 70, 11, 20],⟨areaIndex (0,1,7),true,(61901/500000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 74, 65, 53, 14, 52, 17],⟨areaIndex (0,5,7),true,(167027/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 10, 53, 61, 64, 50, 21],⟨areaIndex (1,4,7),true,(26561/250000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 43, 49, 1, 72, 46, 31],⟨areaIndex (3,5,7),true,(71959/500000)⟩⟩, .regular ⟨.polynomial 19,[50, 7, 70, 49, 73, 46, 36],⟨areaIndex (5,8,9),true,(96551/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[61, 45, 53, 54, 57, 49, 24],⟨areaIndex (4,7,9),true,(3089/31250)⟩⟩, .regular ⟨.polynomial 21,[5, 76, 64],⟨areaIndex (0,1,3),true,(154901/500000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 77, 61],⟨areaIndex (0,2,3),true,(288817/1000000)⟩⟩, .regular ⟨.polynomial 23,[75, 11, 50],⟨areaIndex (0,4,5),true,(140707/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(140707/500000)⟩, ⟨areaIndex (0,2,3),true,(288817/1000000)⟩, ⟨areaIndex (0,1,3),true,(154901/500000)⟩,
   ⟨areaIndex (4,7,9),true,(3089/31250)⟩, ⟨areaIndex (5,8,9),true,(96551/1000000)⟩, ⟨areaIndex (3,5,7),true,(71959/500000)⟩,
   ⟨areaIndex (1,4,7),true,(26561/250000)⟩, ⟨areaIndex (0,5,7),true,(167027/1000000)⟩, ⟨areaIndex (0,1,7),true,(61901/500000)⟩,
   ⟨areaIndex (2,5,7),true,(147243/1000000)⟩, ⟨areaIndex (2,5,8),true,(155123/1000000)⟩, ⟨areaIndex (1,5,8),true,(77807/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7, 73, 49],⟨areaIndex (0,5,9),true,(353027/1000000)⟩⟩, .regular ⟨.polynomial 25,[64, 61, 19],⟨areaIndex (2,3,4),true,(293523/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[62, 60, 5],⟨areaIndex (2,4,9),true,(17803/62500)⟩⟩, .regular ⟨.polynomial 27,[12, 61, 52],⟨areaIndex (2,5,9),true,(333243/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[55, 17, 8],⟨areaIndex (4,5,9),true,(57931/200000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (0,3,4),false,(345099/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,5,9),false,(142069/200000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(666757/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [86, 56] ⟨areaIndex (1,3,9),true,(5999/50000)⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (0,2,5),true,(140707/500000)⟩⟩,
   .regular ⟨.polynomial 33,[67],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (2,4,5),false,(706477/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(706477/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(140707/500000)⟩,
   ⟨areaIndex (1,3,9),true,(5999/50000)⟩, ⟨areaIndex (4,5,9),false,(666757/1000000)⟩, ⟨areaIndex (2,5,9),false,(142069/200000)⟩,
   ⟨areaIndex (0,3,4),false,(345099/500000)⟩, ⟨areaIndex (4,5,9),true,(57931/200000)⟩, ⟨areaIndex (2,5,9),true,(333243/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(17803/62500)⟩, ⟨areaIndex (2,3,4),true,(293523/1000000)⟩, ⟨areaIndex (0,5,9),true,(353027/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[60, 79, 91, 20, 59, 52],⟨areaIndex (0,5,7),false,(662121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[61, 80, 92, 21, 25, 24, 67],⟨areaIndex (5,7,8),true,(103371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[58, 77, 93, 33, 14, 75, 71],⟨areaIndex (4,5,7),true,(147411/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[59, 78, 94, 34, 91, 29, 71],⟨areaIndex (4,7,8),true,(95799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[54, 67, 28, 92, 17, 14, 80],⟨areaIndex (2,3,8),true,(157297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[55, 68, 29, 93, 95, 72, 33],⟨areaIndex (3,8,9),true,(31413/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[56, 69, 30, 94, 93, 13],⟨areaIndex (4,8,9),true,(20329/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[56, 22, 92, 34, 106, 39, 89],⟨areaIndex (1,2,7),true,(97699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[56, 69, 93, 27, 101, 77, 75],⟨areaIndex (3,4,7),true,(559/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[55, 0, 27, 88, 91, 83, 18],⟨areaIndex (2,7,9),true,(58021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[51, 1, 82, 85, 23, 104],⟨areaIndex (0,2,7),true,(326/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 28, 32, 86, 110, 25, 107],⟨areaIndex (0,1,7),true,(5491/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(5491/40000)⟩, ⟨areaIndex (0,2,7),true,(326/3125)⟩, ⟨areaIndex (2,7,9),true,(58021/500000)⟩,
   ⟨areaIndex (3,4,7),true,(559/4000)⟩, ⟨areaIndex (1,2,7),true,(97699/1000000)⟩, ⟨areaIndex (4,8,9),true,(20329/200000)⟩,
   ⟨areaIndex (3,8,9),true,(31413/250000)⟩, ⟨areaIndex (2,3,8),true,(157297/500000)⟩, ⟨areaIndex (4,7,8),true,(95799/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(147411/500000)⟩, ⟨areaIndex (5,7,8),true,(103371/1000000)⟩, ⟨areaIndex (0,5,7),false,(662121/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[49, 27, 2, 84, 14, 24, 23],⟨areaIndex (0,5,7),true,(146189/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[50, 28, 3, 85, 13, 17],⟨areaIndex (4,5,7),false,(282717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[19, 75, 4, 35, 24, 83, 81],⟨areaIndex (3,4,7),true,(149637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[20, 76, 5, 36, 10, 81, 9],⟨areaIndex (3,7,8),true,(128779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[52, 79, 82, 84, 30, 113, 112],⟨areaIndex (0,1,8),true,(7073/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[53, 80, 83, 85, 58, 18],⟨areaIndex (2,3,8),false,(113911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 16, 14, 81, 30, 5],⟨areaIndex (0,5,8),true,(6221/62500)⟩⟩, .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [33, 65] ⟨areaIndex (0,1,4),true,(18011/100000)⟩,
   .regular ⟨.polynomial 36,[8, 111, 99],⟨areaIndex (0,1,3),true,(12931/40000)⟩⟩, .regular ⟨.polynomial 37,[10, 112, 96],⟨areaIndex (0,2,3),true,(3629/12500)⟩⟩,
   .regular ⟨.polynomial 0,[110, 3, 85],⟨areaIndex (0,4,5),true,(8923/31250)⟩⟩, .regular ⟨.polynomial 1,[10, 108, 84],⟨areaIndex (0,5,9),true,(239189/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(239189/500000)⟩, ⟨areaIndex (0,4,5),true,(8923/31250)⟩, ⟨areaIndex (0,2,3),true,(3629/12500)⟩,
   ⟨areaIndex (0,1,3),true,(12931/40000)⟩, ⟨areaIndex (0,1,4),true,(18011/100000)⟩, ⟨areaIndex (0,5,8),true,(6221/62500)⟩,
   ⟨areaIndex (2,3,8),false,(113911/200000)⟩, ⟨areaIndex (0,1,8),true,(7073/50000)⟩, ⟨areaIndex (3,7,8),true,(128779/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(149637/1000000)⟩, ⟨areaIndex (4,5,7),false,(282717/500000)⟩, ⟨areaIndex (0,5,7),true,(146189/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[99, 96, 9],⟨areaIndex (2,3,4),true,(335637/1000000)⟩⟩, .regular ⟨.polynomial 39,[97, 15, 40],⟨areaIndex (2,4,9),true,(30789/100000)⟩⟩,
   .regular ⟨.polynomial 40,[89, 19, 42],⟨areaIndex (4,5,9),true,(72799/250000)⟩⟩, .regular ⟨.polynomial 41,[120, 3, 117, 4, 76],⟨areaIndex (0,3,5),true,(140413/500000)⟩⟩,
   .regular ⟨.polynomial 3,[127, 2, 122, 110, 82],⟨areaIndex (1,2,4),true,(35741/250000)⟩⟩, .regular ⟨.polynomial 4,[7, 101, 123, 104, 70],⟨areaIndex (0,2,7),true,(2091/20000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 97, 120, 99, 36],⟨areaIndex (3,5,9),true,(7531/50000)⟩⟩, .regular ⟨.polynomial 10,[119, 4, 118, 94, 81],⟨areaIndex (4,8,9),true,(25467/250000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 48, 8, 95, 36],⟨areaIndex (0,5,8),true,(13509/125000)⟩⟩, .regular ⟨.polynomial 43,[8, 20, 102, 3, 106, 124, 34],⟨areaIndex (0,4,7),true,(227199/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[128, 113, 106, 13, 0, 118, 80],⟨areaIndex (0,2,7),true,(113267/1000000)⟩⟩, .regular ⟨.polynomial 14,[108, 114, 32, 119, 107, 115, 81],⟨areaIndex (2,5,7),true,(18643/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(18643/125000)⟩, ⟨areaIndex (0,2,7),true,(113267/1000000)⟩, ⟨areaIndex (0,4,7),true,(227199/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(13509/125000)⟩, ⟨areaIndex (4,8,9),true,(25467/250000)⟩, ⟨areaIndex (3,5,9),true,(7531/50000)⟩,
   ⟨areaIndex (0,2,7),true,(2091/20000)⟩, ⟨areaIndex (1,2,4),true,(35741/250000)⟩, ⟨areaIndex (0,3,5),true,(140413/500000)⟩,
   ⟨areaIndex (4,5,9),true,(72799/250000)⟩, ⟨areaIndex (2,4,9),true,(30789/100000)⟩, ⟨areaIndex (2,3,4),true,(335637/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[7, 53, 108, 116, 28, 105, 37],⟨areaIndex (1,4,7),true,(137847/1000000)⟩⟩, .regular ⟨.polynomial 18,[130, 98, 104, 24, 127, 34, 86],⟨areaIndex (3,5,7),true,(162349/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[105, 5, 125, 104, 128, 101, 44],⟨areaIndex (5,8,9),true,(26963/250000)⟩⟩, .regular ⟨.polynomial 20,[14, 100, 108, 29, 112, 104, 40],⟨areaIndex (4,7,9),true,(8677/62500)⟩⟩,
   .regular ⟨.polynomial 22,[5, 131, 115],⟨areaIndex (0,2,3),true,(299267/1000000)⟩⟩, .regular ⟨.polynomial 23,[129, 8, 104],⟨areaIndex (0,4,5),true,(36759/125000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 127, 2],⟨areaIndex (0,4,9),true,(459031/1000000)⟩⟩, .regular ⟨.polynomial 26,[115, 33, 3],⟨areaIndex (2,4,9),true,(173937/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 34, 105],⟨areaIndex (2,5,9),true,(179093/500000)⟩⟩, .regular ⟨.polynomial 28,[108, 13, 6],⟨areaIndex (4,5,9),true,(946/3125)⟩⟩,
   .regular ⟨.polynomial 29,[25],⟨areaIndex (0,3,4),false,(27069/40000)⟩⟩, .regular ⟨.polynomial 46,[3],⟨areaIndex (2,4,5),false,(326063/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(326063/500000)⟩, ⟨areaIndex (0,3,4),false,(27069/40000)⟩, ⟨areaIndex (4,5,9),true,(946/3125)⟩,
   ⟨areaIndex (2,5,9),true,(179093/500000)⟩, ⟨areaIndex (2,4,9),true,(173937/500000)⟩, ⟨areaIndex (0,4,9),true,(459031/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(36759/125000)⟩, ⟨areaIndex (0,2,3),true,(299267/1000000)⟩, ⟨areaIndex (4,7,9),true,(8677/62500)⟩,
   ⟨areaIndex (5,8,9),true,(26963/250000)⟩, ⟨areaIndex (3,5,7),true,(162349/1000000)⟩, ⟨areaIndex (1,4,7),true,(137847/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[2],⟨areaIndex (2,5,9),false,(2179/3125)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (4,5,9),false,(320907/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8],⟨areaIndex (0,2,5),true,(36759/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[107, 126, 142, 16, 9, 124, 120],⟨areaIndex (4,5,7),true,(296549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[102, 115, 19, 140, 11, 27, 128],⟨areaIndex (2,3,8),true,(65789/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[103, 116, 20, 141, 18, 125, 17],⟨areaIndex (2,7,8),true,(6503/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[104, 117, 21, 142, 144, 121, 23],⟨areaIndex (3,8,9),true,(4007/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[105, 118, 22, 143, 12, 9],⟨areaIndex (4,8,9),true,(110139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[105, 16, 141, 22, 155, 27, 138],⟨areaIndex (1,2,7),true,(12291/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[103, 42, 20, 136, 139, 131, 13],⟨areaIndex (2,7,9),true,(30903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[40, 42, 4, 133, 157, 37, 41],⟨areaIndex (0,1,7),true,(7149/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[11, 122, 81, 85, 34, 128],⟨areaIndex (3,4,8),true,(96431/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(96431/1000000)⟩, ⟨areaIndex (0,1,7),true,(7149/50000)⟩, ⟨areaIndex (2,7,9),true,(30903/250000)⟩,
   ⟨areaIndex (1,2,7),true,(12291/125000)⟩, ⟨areaIndex (4,8,9),true,(110139/1000000)⟩, ⟨areaIndex (3,8,9),true,(4007/31250)⟩,
   ⟨areaIndex (2,7,8),true,(6503/62500)⟩, ⟨areaIndex (2,3,8),true,(65789/200000)⟩, ⟨areaIndex (4,5,7),true,(296549/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(36759/125000)⟩, ⟨areaIndex (4,5,9),false,(320907/500000)⟩, ⟨areaIndex (2,5,9),false,(2179/3125)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[97, 20, 2, 132, 9, 18, 36],⟨areaIndex (0,5,7),true,(322289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[12, 122, 3, 25, 36, 130, 128],⟨areaIndex (3,4,7),true,(31667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[13, 123, 4, 26, 9, 128, 7],⟨areaIndex (3,7,8),true,(132003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[99, 126, 129, 3, 42, 43, 159],⟨areaIndex (0,1,8),true,(75297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[14, 25, 8, 127, 22, 40],⟨areaIndex (0,5,8),true,(59367/500000)⟩⟩, .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [44, 111] ⟨areaIndex (0,1,4),true,(187943/1000000)⟩,
   .support 47 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [42, 117] ⟨areaIndex (0,3,5),true,(64499/200000)⟩, .regular ⟨.polynomial 36,[8, 158, 146],⟨areaIndex (0,1,3),true,(16449/50000)⟩⟩,
   .regular ⟨.polynomial 0,[156, 3, 131],⟨areaIndex (0,4,5),true,(152367/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 154, 130],⟨areaIndex (0,5,9),true,(508289/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[145, 142, 8],⟨areaIndex (2,3,4),true,(68867/200000)⟩⟩, .regular ⟨.polynomial 39,[143, 13, 31],⟨areaIndex (2,4,9),true,(88861/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(88861/250000)⟩, ⟨areaIndex (2,3,4),true,(68867/200000)⟩, ⟨areaIndex (0,5,9),true,(508289/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(152367/500000)⟩, ⟨areaIndex (0,1,3),true,(16449/50000)⟩, ⟨areaIndex (0,3,5),true,(64499/200000)⟩,
   ⟨areaIndex (0,1,4),true,(187943/1000000)⟩, ⟨areaIndex (0,5,8),true,(59367/500000)⟩, ⟨areaIndex (0,1,8),true,(75297/500000)⟩,
   ⟨areaIndex (3,7,8),true,(132003/1000000)⟩, ⟨areaIndex (3,4,7),true,(31667/200000)⟩, ⟨areaIndex (0,5,7),true,(322289/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[12, 138, 135],⟨areaIndex (3,4,5),true,(282431/1000000)⟩⟩, .regular ⟨.polynomial 40,[136, 17, 34],⟨areaIndex (4,5,9),true,(310991/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[173, 2, 168, 156, 128],⟨areaIndex (1,2,4),true,(15267/100000)⟩⟩, .regular ⟨.polynomial 7,[8, 142, 165, 2, 28],⟨areaIndex (3,5,9),true,(160759/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[164, 2, 33, 139, 126],⟨areaIndex (4,8,9),true,(22267/200000)⟩⟩, .regular ⟨.polynomial 48,[6, 140, 103, 4, 29],⟨areaIndex (3,4,8),true,(98269/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 5, 9, 154, 30],⟨areaIndex (0,3,5),true,(2747/8000)⟩⟩, .regular ⟨.polynomial 42,[10, 40, 9, 142, 29],⟨areaIndex (0,5,8),true,(6243/50000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 19, 7, 45, 153, 171, 81],⟨areaIndex (0,4,7),true,(248923/1000000)⟩⟩, .regular ⟨.polynomial 44,[175, 160, 153, 13, 0, 165, 127],⟨areaIndex (0,2,7),true,(58281/500000)⟩⟩,
   .regular ⟨.polynomial 14,[155, 161, 30, 166, 154, 162, 128],⟨areaIndex (2,5,7),true,(149351/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 45, 155, 163, 26, 10, 84],⟨areaIndex (1,4,7),true,(72199/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(72199/500000)⟩, ⟨areaIndex (2,5,7),true,(149351/1000000)⟩, ⟨areaIndex (0,2,7),true,(58281/500000)⟩,
   ⟨areaIndex (0,4,7),true,(248923/1000000)⟩, ⟨areaIndex (0,5,8),true,(6243/50000)⟩, ⟨areaIndex (0,3,5),true,(2747/8000)⟩,
   ⟨areaIndex (3,4,8),true,(98269/1000000)⟩, ⟨areaIndex (4,8,9),true,(22267/200000)⟩, ⟨areaIndex (3,5,9),true,(160759/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(15267/100000)⟩, ⟨areaIndex (4,5,9),true,(310991/1000000)⟩, ⟨areaIndex (3,4,5),true,(282431/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 50,[43, 147, 160, 172, 33, 6, 136],⟨areaIndex (2,4,8),true,(57179/500000)⟩⟩, .regular ⟨.polynomial 18,[178, 146, 152, 24, 175, 33, 134],⟨areaIndex (3,5,7),true,(41523/250000)⟩⟩,
   .regular ⟨.polynomial 51,[45, 149, 15, 6, 180, 152, 39],⟨areaIndex (2,5,8),true,(158607/1000000)⟩⟩, .regular ⟨.polynomial 19,[154, 7, 44, 153, 177, 150, 40],⟨areaIndex (5,8,9),true,(14823/125000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 149, 15, 30, 161, 153, 89],⟨areaIndex (4,7,9),true,(143471/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 180, 164],⟨areaIndex (0,2,3),true,(151281/500000)⟩⟩,
   .regular ⟨.polynomial 23,[178, 10, 153],⟨areaIndex (0,4,5),true,(15543/50000)⟩⟩, .regular ⟨.polynomial 45,[10, 176, 2],⟨areaIndex (0,4,9),true,(242697/500000)⟩⟩,
   .regular ⟨.polynomial 26,[164, 34, 3],⟨areaIndex (2,4,9),true,(360083/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 35, 154],⟨areaIndex (2,5,9),true,(365963/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 160, 157],⟨areaIndex (3,4,5),true,(284269/1000000)⟩⟩, .regular ⟨.polynomial 28,[158, 18, 7],⟨areaIndex (4,5,9),true,(322919/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(322919/1000000)⟩, ⟨areaIndex (3,4,5),true,(284269/1000000)⟩, ⟨areaIndex (2,5,9),true,(365963/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(360083/1000000)⟩, ⟨areaIndex (0,4,9),true,(242697/500000)⟩, ⟨areaIndex (0,4,5),true,(15543/50000)⟩,
   ⟨areaIndex (0,2,3),true,(151281/500000)⟩, ⟨areaIndex (4,7,9),true,(143471/1000000)⟩, ⟨areaIndex (5,8,9),true,(14823/125000)⟩,
   ⟨areaIndex (2,5,8),true,(158607/1000000)⟩, ⟨areaIndex (3,5,7),true,(41523/250000)⟩, ⟨areaIndex (2,4,8),true,(57179/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[28],⟨areaIndex (0,3,4),false,(33551/50000)⟩⟩, .regular ⟨.polynomial 46,[4],⟨areaIndex (2,4,5),false,(639917/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (2,5,9),false,(677081/1000000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (4,5,9),false,(634037/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9],⟨areaIndex (0,2,5),true,(15543/50000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,5),false,(715731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[158, 177, 193, 20, 11, 175, 7],⟨areaIndex (4,5,7),true,(30267/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[153, 166, 23, 191, 13, 32, 179],⟨areaIndex (2,3,8),true,(166881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[154, 167, 24, 192, 22, 176, 21],⟨areaIndex (2,7,8),true,(52277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[155, 168, 25, 193, 195, 172, 29],⟨areaIndex (3,8,9),true,(12969/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[156, 169, 26, 194, 14, 10],⟨areaIndex (4,8,9),true,(116871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[156, 18, 192, 26, 206, 32, 189],⟨areaIndex (1,2,7),true,(24841/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24841/250000)⟩, ⟨areaIndex (4,8,9),true,(116871/1000000)⟩, ⟨areaIndex (3,8,9),true,(12969/100000)⟩,
   ⟨areaIndex (2,7,8),true,(52277/500000)⟩, ⟨areaIndex (2,3,8),true,(166881/500000)⟩, ⟨areaIndex (4,5,7),true,(30267/100000)⟩,
   ⟨areaIndex (2,3,5),false,(715731/1000000)⟩, ⟨areaIndex (0,2,5),true,(15543/50000)⟩, ⟨areaIndex (4,5,9),false,(634037/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(677081/1000000)⟩, ⟨areaIndex (2,4,5),false,(639917/1000000)⟩, ⟨areaIndex (0,3,4),false,(33551/50000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[154, 46, 24, 187, 190, 182, 15],⟨areaIndex (2,7,9),true,(125079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[91, 46, 4, 184, 208, 41, 45],⟨areaIndex (0,1,7),true,(145723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 173, 23, 25, 39, 15],⟨areaIndex (3,4,8),true,(100843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[148, 22, 2, 183, 10, 20, 41],⟨areaIndex (0,5,7),true,(170543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 173, 3, 29, 41, 17, 179],⟨areaIndex (3,4,7),true,(32571/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 174, 4, 30, 9, 179, 7],⟨areaIndex (3,7,8),true,(67081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[150, 177, 180, 3, 46, 48, 210],⟨areaIndex (0,1,8),true,(153051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[151, 178, 181, 4, 156, 13],⟨areaIndex (2,3,8),false,(283099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 28, 9, 179, 25, 46],⟨areaIndex (0,5,8),true,(26539/200000)⟩⟩, .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [49, 163] ⟨areaIndex (0,1,4),true,(191259/1000000)⟩,
   .regular ⟨.polynomial 36,[8, 209, 197],⟨areaIndex (0,1,3),true,(331723/1000000)⟩⟩, .regular ⟨.polynomial 0,[207, 2, 182],⟨areaIndex (0,4,5),true,(63739/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(63739/200000)⟩, ⟨areaIndex (0,1,3),true,(331723/1000000)⟩, ⟨areaIndex (0,1,4),true,(191259/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(26539/200000)⟩, ⟨areaIndex (2,3,8),false,(283099/500000)⟩, ⟨areaIndex (0,1,8),true,(153051/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(67081/500000)⟩, ⟨areaIndex (3,4,7),true,(32571/200000)⟩, ⟨areaIndex (0,5,7),true,(170543/500000)⟩,
   ⟨areaIndex (3,4,8),true,(100843/1000000)⟩, ⟨areaIndex (0,1,7),true,(145723/1000000)⟩, ⟨areaIndex (2,7,9),true,(125079/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 1,[8, 205, 181],⟨areaIndex (0,5,9),true,(263543/500000)⟩⟩, .regular ⟨.polynomial 38,[196, 193, 8],⟨areaIndex (2,3,4),true,(69771/200000)⟩⟩,
   .regular ⟨.polynomial 39,[194, 13, 33],⟨areaIndex (2,4,9),true,(7231/20000)⟩⟩, .regular ⟨.polynomial 2,[12, 189, 186],⟨areaIndex (3,4,5),true,(286843/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[187, 17, 36],⟨areaIndex (4,5,9),true,(65691/200000)⟩⟩, .regular ⟨.polynomial 53,[224, 128, 6, 207, 182],⟨areaIndex (1,2,3),true,(5841/62500)⟩⟩,
   .regular ⟨.polynomial 3,[225, 3, 220, 208, 180],⟨areaIndex (1,2,4),true,(38479/250000)⟩⟩, .regular ⟨.polynomial 7,[48, 194, 217, 3, 30],⟨areaIndex (3,5,9),true,(33371/200000)⟩⟩,
   .regular ⟨.polynomial 54,[222, 4, 8, 6, 30],⟨areaIndex (0,3,4),true,(43713/125000)⟩⟩, .regular ⟨.polynomial 10,[217, 4, 37, 192, 179],⟨areaIndex (4,8,9),true,(14709/125000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 193, 45, 6, 32],⟨areaIndex (3,4,8),true,(2549/25000)⟩⟩, .regular ⟨.polynomial 49,[30, 7, 11, 207, 33],⟨areaIndex (0,3,5),true,(73913/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(73913/200000)⟩, ⟨areaIndex (3,4,8),true,(2549/25000)⟩, ⟨areaIndex (4,8,9),true,(14709/125000)⟩,
   ⟨areaIndex (0,3,4),true,(43713/125000)⟩, ⟨areaIndex (3,5,9),true,(33371/200000)⟩, ⟨areaIndex (1,2,4),true,(38479/250000)⟩,
   ⟨areaIndex (1,2,3),true,(5841/62500)⟩, ⟨areaIndex (4,5,9),true,(65691/200000)⟩, ⟨areaIndex (3,4,5),true,(286843/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(7231/20000)⟩, ⟨areaIndex (2,3,4),true,(69771/200000)⟩, ⟨areaIndex (0,5,9),true,(263543/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[12, 44, 11, 195, 32],⟨areaIndex (0,5,8),true,(68459/500000)⟩⟩, .regular ⟨.polynomial 43,[11, 21, 9, 51, 206, 224, 31],⟨areaIndex (0,4,7),true,(263971/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[228, 213, 206, 15, 0, 8, 180],⟨areaIndex (0,2,7),true,(59427/500000)⟩⟩, .regular ⟨.polynomial 14,[208, 214, 32, 9, 207, 215, 181],⟨areaIndex (2,5,7),true,(30053/200000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 50, 208, 216, 28, 12, 34],⟨areaIndex (1,4,7),true,(14757/100000)⟩⟩, .regular ⟨.polynomial 50,[47, 200, 213, 225, 36, 6, 189],⟨areaIndex (2,4,8),true,(117917/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 199, 205, 26, 228, 35, 187],⟨areaIndex (3,5,7),true,(4263/25000)⟩⟩, .regular ⟨.polynomial 51,[49, 202, 17, 6, 233, 205, 42],⟨areaIndex (2,5,8),true,(83761/500000)⟩⟩,
   .regular ⟨.polynomial 19,[207, 7, 48, 206, 230, 203, 43],⟨areaIndex (5,8,9),true,(124917/1000000)⟩⟩, .regular ⟨.polynomial 20,[19, 202, 17, 32, 214, 206, 39],⟨areaIndex (4,7,9),true,(29293/200000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 233, 217],⟨areaIndex (0,2,3),true,(152427/500000)⟩⟩, .regular ⟨.polynomial 23,[231, 10, 206],⟨areaIndex (0,4,5),true,(161459/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(161459/500000)⟩, ⟨areaIndex (0,2,3),true,(152427/500000)⟩, ⟨areaIndex (4,7,9),true,(29293/200000)⟩,
   ⟨areaIndex (5,8,9),true,(124917/1000000)⟩, ⟨areaIndex (2,5,8),true,(83761/500000)⟩, ⟨areaIndex (3,5,7),true,(4263/25000)⟩,
   ⟨areaIndex (2,4,8),true,(117917/1000000)⟩, ⟨areaIndex (1,4,7),true,(14757/100000)⟩, ⟨areaIndex (2,5,7),true,(30053/200000)⟩,
   ⟨areaIndex (0,2,7),true,(59427/500000)⟩, ⟨areaIndex (0,4,7),true,(263971/1000000)⟩, ⟨areaIndex (0,5,8),true,(68459/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 45,[10, 229, 2],⟨areaIndex (0,4,9),true,(125859/250000)⟩⟩, .regular ⟨.polynomial 26,[217, 36, 3],⟨areaIndex (2,4,9),true,(5696/15625)⟩⟩,
   .regular ⟨.polynomial 27,[10, 37, 207],⟨areaIndex (2,5,9),true,(46043/125000)⟩⟩, .regular ⟨.polynomial 52,[16, 213, 210],⟨areaIndex (3,4,5),true,(7199/25000)⟩⟩,
   .regular ⟨.polynomial 28,[211, 18, 7],⟨areaIndex (4,5,9),true,(335589/1000000)⟩⟩, .regular ⟨.polynomial 29,[30],⟨areaIndex (0,3,4),false,(668277/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[4],⟨areaIndex (2,4,5),false,(9929/15625)⟩⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (2,5,9),false,(664411/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (4,5,9),false,(78957/125000)⟩⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (0,2,5),true,(161459/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,5),false,(17801/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[211, 230, 246, 20, 11, 228, 7],⟨areaIndex (4,5,7),true,(306999/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(306999/1000000)⟩, ⟨areaIndex (2,3,5),false,(17801/25000)⟩, ⟨areaIndex (0,2,5),true,(161459/500000)⟩,
   ⟨areaIndex (4,5,9),false,(78957/125000)⟩, ⟨areaIndex (2,5,9),false,(664411/1000000)⟩, ⟨areaIndex (2,4,5),false,(9929/15625)⟩,
   ⟨areaIndex (0,3,4),false,(668277/1000000)⟩, ⟨areaIndex (4,5,9),true,(335589/1000000)⟩, ⟨areaIndex (3,4,5),true,(7199/25000)⟩,
   ⟨areaIndex (2,5,9),true,(46043/125000)⟩, ⟨areaIndex (2,4,9),true,(5696/15625)⟩, ⟨areaIndex (0,4,9),true,(125859/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[206, 219, 23, 244, 13, 34, 232],⟨areaIndex (2,3,8),true,(16849/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[207, 220, 24, 245, 22, 229, 21],⟨areaIndex (2,7,8),true,(105017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[208, 221, 25, 246, 248, 225, 30],⟨areaIndex (3,8,9),true,(130571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[209, 222, 26, 247, 14, 10],⟨areaIndex (4,8,9),true,(3791/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[209, 18, 245, 26, 259, 33, 242],⟨areaIndex (1,2,7),true,(99497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[207, 48, 24, 240, 243, 235, 15],⟨areaIndex (2,7,9),true,(25123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[46, 48, 4, 237, 261, 43, 47],⟨areaIndex (0,1,7),true,(147141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 226, 23, 25, 41, 15],⟨areaIndex (3,4,8),true,(10449/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[201, 22, 2, 236, 10, 20, 43],⟨areaIndex (0,5,7),true,(5534/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 226, 3, 29, 43, 17, 232],⟨areaIndex (3,4,7),true,(20709/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 227, 4, 30, 9, 232, 7],⟨areaIndex (3,7,8),true,(135647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[203, 230, 233, 3, 48, 49, 263],⟨areaIndex (0,1,8),true,(154151/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(154151/1000000)⟩, ⟨areaIndex (3,7,8),true,(135647/1000000)⟩, ⟨areaIndex (3,4,7),true,(20709/125000)⟩,
   ⟨areaIndex (0,5,7),true,(5534/15625)⟩, ⟨areaIndex (3,4,8),true,(10449/100000)⟩, ⟨areaIndex (0,1,7),true,(147141/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25123/200000)⟩, ⟨areaIndex (1,2,7),true,(99497/1000000)⟩, ⟨areaIndex (4,8,9),true,(3791/31250)⟩,
   ⟨areaIndex (3,8,9),true,(130571/1000000)⟩, ⟨areaIndex (2,7,8),true,(105017/1000000)⟩, ⟨areaIndex (2,3,8),true,(16849/50000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[204, 231, 234, 4, 209, 13],⟨areaIndex (2,3,8),false,(563847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 28, 9, 232, 25, 48],⟨areaIndex (0,5,8),true,(17683/125000)⟩⟩,
   .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [51, 216] ⟨areaIndex (0,1,4),true,(96427/500000)⟩, .regular ⟨.polynomial 36,[8, 262, 250],⟨areaIndex (0,1,3),true,(333141/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[260, 2, 235],⟨areaIndex (0,4,5),true,(40933/125000)⟩⟩, .regular ⟨.polynomial 1,[8, 258, 234],⟨areaIndex (0,5,9),true,(33761/62500)⟩⟩,
   .regular ⟨.polynomial 38,[249, 246, 8],⟨areaIndex (2,3,4),true,(43959/125000)⟩⟩, .regular ⟨.polynomial 39,[247, 13, 33],⟨areaIndex (2,4,9),true,(9127/25000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 242, 239],⟨areaIndex (3,4,5),true,(29049/100000)⟩⟩, .regular ⟨.polynomial 40,[240, 17, 36],⟨areaIndex (4,5,9),true,(339229/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[277, 181, 6, 260, 235],⟨areaIndex (1,2,3),true,(3/32)⟩⟩, .regular ⟨.polynomial 3,[278, 3, 273, 261, 233],⟨areaIndex (1,2,4),true,(154637/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(154637/1000000)⟩, ⟨areaIndex (1,2,3),true,(3/32)⟩, ⟨areaIndex (4,5,9),true,(339229/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(29049/100000)⟩, ⟨areaIndex (2,4,9),true,(9127/25000)⟩, ⟨areaIndex (2,3,4),true,(43959/125000)⟩,
   ⟨areaIndex (0,5,9),true,(33761/62500)⟩, ⟨areaIndex (0,4,5),true,(40933/125000)⟩, ⟨areaIndex (0,1,3),true,(333141/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(96427/500000)⟩, ⟨areaIndex (0,5,8),true,(17683/125000)⟩, ⟨areaIndex (2,3,8),false,(563847/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 7,[48, 247, 270, 3, 30],⟨areaIndex (3,5,9),true,(172707/1000000)⟩⟩, .regular ⟨.polynomial 54,[275, 4, 8, 6, 30],⟨areaIndex (0,3,4),true,(180339/500000)⟩⟩,
   .regular ⟨.polynomial 10,[270, 4, 37, 245, 232],⟨areaIndex (4,8,9),true,(60919/500000)⟩⟩, .regular ⟨.polynomial 48,[8, 246, 45, 6, 32],⟨areaIndex (3,4,8),true,(105371/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 7, 11, 260, 33],⟨areaIndex (0,3,5),true,(192917/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 44, 11, 248, 32],⟨areaIndex (0,5,8),true,(14429/100000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 21, 9, 51, 259, 277, 31],⟨areaIndex (0,4,7),true,(137343/500000)⟩⟩, .regular ⟨.polynomial 44,[281, 266, 259, 15, 0, 8, 233],⟨areaIndex (0,2,7),true,(60211/500000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 26, 10, 0, 14, 260, 237],⟨areaIndex (2,5,7),true,(30327/200000)⟩⟩, .regular ⟨.polynomial 17,[9, 50, 261, 269, 28, 12, 34],⟨areaIndex (1,4,7),true,(37507/250000)⟩⟩,
   .regular ⟨.polynomial 50,[47, 253, 266, 278, 36, 6, 242],⟨areaIndex (2,4,8),true,(24167/200000)⟩⟩, .regular ⟨.polynomial 18,[9, 252, 258, 26, 281, 35, 240],⟨areaIndex (3,5,7),true,(21809/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(21809/125000)⟩, ⟨areaIndex (2,4,8),true,(24167/200000)⟩, ⟨areaIndex (1,4,7),true,(37507/250000)⟩,
   ⟨areaIndex (2,5,7),true,(30327/200000)⟩, ⟨areaIndex (0,2,7),true,(60211/500000)⟩, ⟨areaIndex (0,4,7),true,(137343/500000)⟩,
   ⟨areaIndex (0,5,8),true,(14429/100000)⟩, ⟨areaIndex (0,3,5),true,(192917/500000)⟩, ⟨areaIndex (3,4,8),true,(105371/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(60919/500000)⟩, ⟨areaIndex (0,3,4),true,(180339/500000)⟩, ⟨areaIndex (3,5,9),true,(172707/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 51,[49, 255, 17, 6, 286, 258, 42],⟨areaIndex (2,5,8),true,(34597/200000)⟩⟩, .regular ⟨.polynomial 19,[260, 7, 48, 259, 283, 256, 43],⟨areaIndex (5,8,9),true,(64483/500000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 255, 17, 32, 267, 259, 39],⟨areaIndex (4,7,9),true,(148451/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 286, 270],⟨areaIndex (0,2,3),true,(153211/500000)⟩⟩,
   .regular ⟨.polynomial 23,[284, 10, 259],⟨areaIndex (0,4,5),true,(33029/100000)⟩⟩, .regular ⟨.polynomial 45,[10, 282, 2],⟨areaIndex (0,4,9),true,(516137/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[270, 36, 3],⟨areaIndex (2,4,9),true,(183533/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 37, 260],⟨areaIndex (2,5,9),true,(1481/4000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 266, 263],⟨areaIndex (3,4,5),true,(291371/1000000)⟩⟩, .regular ⟨.polynomial 28,[264, 18, 7],⟨areaIndex (4,5,9),true,(85951/250000)⟩⟩,
   .regular ⟨.polynomial 29,[30],⟨areaIndex (0,3,4),false,(666859/1000000)⟩⟩, .regular ⟨.polynomial 46,[4],⟨areaIndex (2,4,5),false,(316467/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(316467/500000)⟩, ⟨areaIndex (0,3,4),false,(666859/1000000)⟩, ⟨areaIndex (4,5,9),true,(85951/250000)⟩,
   ⟨areaIndex (3,4,5),true,(291371/1000000)⟩, ⟨areaIndex (2,5,9),true,(1481/4000)⟩, ⟨areaIndex (2,4,9),true,(183533/500000)⟩,
   ⟨areaIndex (0,4,9),true,(516137/1000000)⟩, ⟨areaIndex (0,4,5),true,(33029/100000)⟩, ⟨areaIndex (0,2,3),true,(153211/500000)⟩,
   ⟨areaIndex (4,7,9),true,(148451/1000000)⟩, ⟨areaIndex (5,8,9),true,(64483/500000)⟩, ⟨areaIndex (2,5,8),true,(34597/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[2],⟨areaIndex (2,5,9),false,(164049/250000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (4,5,9),false,(2519/4000)⟩⟩,
   .regular ⟨.polynomial 32,[9],⟨areaIndex (0,2,5),true,(33029/100000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,5),false,(708629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[258, 271, 22, 296, 12, 33, 284],⟨areaIndex (2,3,8),true,(169553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[259, 272, 23, 297, 21, 281, 20],⟨areaIndex (2,7,8),true,(52721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[260, 273, 24, 298, 300, 277, 29],⟨areaIndex (3,8,9),true,(131417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[261, 274, 25, 299, 13, 9],⟨areaIndex (4,8,9),true,(7771/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[261, 17, 297, 25, 311, 32, 294],⟨areaIndex (1,2,7),true,(99573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[259, 47, 23, 292, 295, 287, 14],⟨areaIndex (2,7,9),true,(125917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[45, 47, 4, 289, 313, 42, 46],⟨areaIndex (0,1,7),true,(147993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[11, 278, 22, 24, 40, 14],⟨areaIndex (3,4,8),true,(107299/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(107299/1000000)⟩, ⟨areaIndex (0,1,7),true,(147993/1000000)⟩, ⟨areaIndex (2,7,9),true,(125917/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(99573/1000000)⟩, ⟨areaIndex (4,8,9),true,(7771/62500)⟩, ⟨areaIndex (3,8,9),true,(131417/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52721/500000)⟩, ⟨areaIndex (2,3,8),true,(169553/500000)⟩, ⟨areaIndex (2,3,5),false,(708629/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(33029/100000)⟩, ⟨areaIndex (4,5,9),false,(2519/4000)⟩, ⟨areaIndex (2,5,9),false,(164049/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[253, 21, 2, 288, 9, 19, 42],⟨areaIndex (0,5,7),true,(362423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[12, 278, 3, 28, 42, 16, 284],⟨areaIndex (3,4,7),true,(6709/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[13, 279, 4, 29, 9, 284, 7],⟨areaIndex (3,7,8),true,(136757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[255, 282, 285, 3, 47, 48, 315],⟨areaIndex (0,1,8),true,(154697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[256, 283, 286, 4, 261, 12],⟨areaIndex (2,3,8),false,(280837/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[15, 27, 9, 284, 24, 47],⟨areaIndex (0,5,8),true,(147411/1000000)⟩⟩,
   .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [50, 268] ⟨areaIndex (0,1,4),true,(193679/1000000)⟩, .regular ⟨.polynomial 36,[8, 314, 302],⟨areaIndex (0,1,3),true,(333993/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[312, 2, 287],⟨areaIndex (0,4,5),true,(333411/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 310, 286],⟨areaIndex (0,5,9),true,(548423/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[301, 298, 8],⟨areaIndex (2,3,4),true,(14149/40000)⟩⟩, .regular ⟨.polynomial 39,[299, 13, 32],⟨areaIndex (2,4,9),true,(45921/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(45921/125000)⟩, ⟨areaIndex (2,3,4),true,(14149/40000)⟩, ⟨areaIndex (0,5,9),true,(548423/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(333411/1000000)⟩, ⟨areaIndex (0,1,3),true,(333993/1000000)⟩, ⟨areaIndex (0,1,4),true,(193679/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(147411/1000000)⟩, ⟨areaIndex (2,3,8),false,(280837/500000)⟩, ⟨areaIndex (0,1,8),true,(154697/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(136757/1000000)⟩, ⟨areaIndex (3,4,7),true,(6709/40000)⟩, ⟨areaIndex (0,5,7),true,(362423/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 2,[12, 294, 291],⟨areaIndex (3,4,5),true,(293299/1000000)⟩⟩, .regular ⟨.polynomial 40,[292, 17, 35],⟨areaIndex (4,5,9),true,(173151/500000)⟩⟩,
   .regular ⟨.polynomial 53,[329, 233, 6, 312, 287],⟨areaIndex (1,2,3),true,(46963/500000)⟩⟩, .regular ⟨.polynomial 3,[330, 3, 325, 313, 285],⟨areaIndex (1,2,4),true,(4847/31250)⟩⟩,
   .regular ⟨.polynomial 7,[47, 299, 322, 3, 29],⟨areaIndex (3,5,9),true,(88259/500000)⟩⟩, .regular ⟨.polynomial 10,[321, 3, 35, 296, 283],⟨areaIndex (4,8,9),true,(124697/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 297, 43, 5, 30],⟨areaIndex (3,4,8),true,(1687/15625)⟩⟩, .regular ⟨.polynomial 49,[28, 6, 10, 311, 31],⟨areaIndex (0,3,5),true,(99141/250000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 42, 10, 299, 30],⟨areaIndex (0,5,8),true,(37317/250000)⟩⟩, .regular ⟨.polynomial 43,[10, 20, 8, 49, 310, 328, 29],⟨areaIndex (0,4,7),true,(282271/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[332, 317, 310, 14, 0, 7, 284],⟨areaIndex (0,2,7),true,(121507/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 0, 14, 314, 3, 311, 36],⟨areaIndex (2,5,7),true,(155243/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(155243/1000000)⟩, ⟨areaIndex (0,2,7),true,(121507/1000000)⟩, ⟨areaIndex (0,4,7),true,(282271/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(37317/250000)⟩, ⟨areaIndex (0,3,5),true,(99141/250000)⟩, ⟨areaIndex (3,4,8),true,(1687/15625)⟩,
   ⟨areaIndex (4,8,9),true,(124697/1000000)⟩, ⟨areaIndex (3,5,9),true,(88259/500000)⟩, ⟨areaIndex (1,2,4),true,(4847/31250)⟩,
   ⟨areaIndex (1,2,3),true,(46963/500000)⟩, ⟨areaIndex (4,5,9),true,(173151/500000)⟩, ⟨areaIndex (3,4,5),true,(293299/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[8, 48, 312, 320, 27, 11, 32],⟨areaIndex (1,4,7),true,(152153/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 306, 11, 332, 15, 23, 290],⟨areaIndex (3,5,7),true,(35597/200000)⟩⟩,
   .regular ⟨.polynomial 50,[46, 305, 318, 330, 35, 7, 294],⟨areaIndex (2,4,8),true,(30719/250000)⟩⟩, .regular ⟨.polynomial 51,[47, 306, 16, 6, 337, 309, 40],⟨areaIndex (2,5,8),true,(176657/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[311, 7, 46, 310, 334, 307, 41],⟨areaIndex (5,8,9),true,(65853/500000)⟩⟩, .regular ⟨.polynomial 20,[18, 306, 16, 31, 318, 310, 37],⟨areaIndex (4,7,9),true,(75029/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 337, 321],⟨areaIndex (0,2,3),true,(307507/1000000)⟩⟩, .regular ⟨.polynomial 23,[335, 10, 310],⟨areaIndex (0,4,5),true,(83817/250000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 333, 2],⟨areaIndex (0,4,9),true,(525329/1000000)⟩⟩, .regular ⟨.polynomial 26,[321, 35, 3],⟨areaIndex (2,4,9),true,(14759/40000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 36, 311],⟨areaIndex (2,5,9),true,(4677/12500)⟩⟩, .regular ⟨.polynomial 52,[16, 317, 314],⟨areaIndex (3,4,5),true,(18373/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(18373/62500)⟩, ⟨areaIndex (2,5,9),true,(4677/12500)⟩, ⟨areaIndex (2,4,9),true,(14759/40000)⟩,
   ⟨areaIndex (0,4,9),true,(525329/1000000)⟩, ⟨areaIndex (0,4,5),true,(83817/250000)⟩, ⟨areaIndex (0,2,3),true,(307507/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(75029/500000)⟩, ⟨areaIndex (5,8,9),true,(65853/500000)⟩, ⟨areaIndex (2,5,8),true,(176657/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(30719/250000)⟩, ⟨areaIndex (3,5,7),true,(35597/200000)⟩, ⟨areaIndex (1,4,7),true,(152153/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[315, 18, 7],⟨areaIndex (4,5,9),true,(349403/1000000)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (0,3,4),false,(666007/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[4],⟨areaIndex (2,4,5),false,(25241/40000)⟩⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (2,5,9),false,(650597/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (4,5,9),false,(7823/12500)⟩⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (0,2,5),true,(83817/250000)⟩⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,5),false,(44127/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[309, 322, 22, 347, 12, 32, 335],⟨areaIndex (2,3,8),true,(340609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[310, 323, 23, 348, 21, 332, 20],⟨areaIndex (2,7,8),true,(106121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[311, 324, 24, 349, 351, 328, 28],⟨areaIndex (3,8,9),true,(2062/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[312, 325, 25, 350, 13, 9],⟨areaIndex (4,8,9),true,(5059/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[312, 17, 348, 25, 362, 31, 345],⟨areaIndex (1,2,7),true,(99623/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(99623/1000000)⟩, ⟨areaIndex (4,8,9),true,(5059/40000)⟩, ⟨areaIndex (3,8,9),true,(2062/15625)⟩,
   ⟨areaIndex (2,7,8),true,(106121/1000000)⟩, ⟨areaIndex (2,3,8),true,(340609/1000000)⟩, ⟨areaIndex (2,3,5),false,(44127/62500)⟩,
   ⟨areaIndex (0,2,5),true,(83817/250000)⟩, ⟨areaIndex (4,5,9),false,(7823/12500)⟩, ⟨areaIndex (2,5,9),false,(650597/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(25241/40000)⟩, ⟨areaIndex (0,3,4),false,(666007/1000000)⟩, ⟨areaIndex (4,5,9),true,(349403/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[310, 46, 23, 343, 346, 338, 14],⟨areaIndex (2,7,9),true,(126147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[44, 46, 4, 340, 364, 41, 45],⟨areaIndex (0,1,7),true,(37187/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[11, 329, 22, 23, 39, 14],⟨areaIndex (3,4,8),true,(54687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[304, 21, 2, 339, 9, 19, 41],⟨areaIndex (0,5,7),true,(183951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[12, 329, 3, 28, 41, 16, 335],⟨areaIndex (3,4,7),true,(42309/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[13, 330, 4, 29, 9, 335, 7],⟨areaIndex (3,7,8),true,(137693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[306, 333, 336, 3, 46, 47, 366],⟨areaIndex (0,1,8),true,(77501/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[307, 334, 337, 4, 312, 12],⟨areaIndex (2,3,8),false,(560019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[15, 27, 9, 335, 24, 46],⟨areaIndex (0,5,8),true,(152051/1000000)⟩⟩, .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [49, 319] ⟨areaIndex (0,1,4),true,(97087/500000)⟩,
   .regular ⟨.polynomial 36,[8, 365, 353],⟨areaIndex (0,1,3),true,(83687/250000)⟩⟩, .regular ⟨.polynomial 0,[363, 2, 338],⟨areaIndex (0,4,5),true,(338051/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(338051/1000000)⟩, ⟨areaIndex (0,1,3),true,(83687/250000)⟩, ⟨areaIndex (0,1,4),true,(97087/500000)⟩,
   ⟨areaIndex (0,5,8),true,(152051/1000000)⟩, ⟨areaIndex (2,3,8),false,(560019/1000000)⟩, ⟨areaIndex (0,1,8),true,(77501/500000)⟩,
   ⟨areaIndex (3,7,8),true,(137693/1000000)⟩, ⟨areaIndex (3,4,7),true,(42309/250000)⟩, ⟨areaIndex (0,5,7),true,(183951/500000)⟩,
   ⟨areaIndex (3,4,8),true,(54687/500000)⟩, ⟨areaIndex (0,1,7),true,(37187/250000)⟩, ⟨areaIndex (2,7,9),true,(126147/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 1,[8, 361, 337],⟨areaIndex (0,5,9),true,(276951/500000)⟩⟩, .regular ⟨.polynomial 38,[352, 349, 8],⟨areaIndex (2,3,4),true,(88809/250000)⟩⟩,
   .regular ⟨.polynomial 39,[350, 13, 32],⟨areaIndex (2,4,9),true,(73841/200000)⟩⟩, .regular ⟨.polynomial 2,[12, 345, 342],⟨areaIndex (3,4,5),true,(147687/500000)⟩⟩,
   .regular ⟨.polynomial 40,[343, 17, 35],⟨areaIndex (4,5,9),true,(351181/1000000)⟩⟩, .regular ⟨.polynomial 53,[380, 284, 6, 363, 338],⟨areaIndex (1,2,3),true,(47041/500000)⟩⟩,
   .regular ⟨.polynomial 3,[381, 3, 376, 364, 336],⟨areaIndex (1,2,4),true,(155479/1000000)⟩⟩, .regular ⟨.polynomial 7,[47, 350, 373, 3, 29],⟨areaIndex (3,5,9),true,(179111/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[372, 3, 35, 347, 334],⟨areaIndex (4,8,9),true,(31683/250000)⟩⟩, .regular ⟨.polynomial 48,[7, 348, 42, 5, 30],⟨areaIndex (3,4,8),true,(10987/100000)⟩⟩,
   .regular ⟨.polynomial 49,[28, 6, 10, 362, 31],⟨areaIndex (0,3,5),true,(404579/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 42, 10, 350, 30],⟨areaIndex (0,5,8),true,(153451/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(153451/1000000)⟩, ⟨areaIndex (0,3,5),true,(404579/1000000)⟩, ⟨areaIndex (3,4,8),true,(10987/100000)⟩,
   ⟨areaIndex (4,8,9),true,(31683/250000)⟩, ⟨areaIndex (3,5,9),true,(179111/1000000)⟩, ⟨areaIndex (1,2,4),true,(155479/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(47041/500000)⟩, ⟨areaIndex (4,5,9),true,(351181/1000000)⟩, ⟨areaIndex (3,4,5),true,(147687/500000)⟩,
   ⟨areaIndex (2,4,9),true,(73841/200000)⟩, ⟨areaIndex (2,3,4),true,(88809/250000)⟩, ⟨areaIndex (0,5,9),true,(276951/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[10, 20, 8, 49, 361, 379, 29],⟨areaIndex (0,4,7),true,(5753/20000)⟩⟩, .regular ⟨.polynomial 44,[383, 368, 361, 14, 0, 7, 335],⟨areaIndex (0,2,7),true,(30577/250000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 0, 14, 365, 3, 362, 36],⟨areaIndex (2,5,7),true,(157943/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 49, 363, 371, 27, 11, 32],⟨areaIndex (1,4,7),true,(153893/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 357, 11, 383, 15, 23, 341],⟨areaIndex (3,5,7),true,(90507/500000)⟩⟩, .regular ⟨.polynomial 50,[46, 356, 369, 381, 35, 7, 345],⟨areaIndex (2,4,8),true,(6217/50000)⟩⟩,
   .regular ⟨.polynomial 51,[47, 357, 16, 6, 388, 360, 40],⟨areaIndex (2,5,8),true,(44901/250000)⟩⟩, .regular ⟨.polynomial 19,[362, 7, 46, 361, 385, 358, 41],⟨areaIndex (5,8,9),true,(66871/500000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 357, 16, 31, 369, 361, 37],⟨areaIndex (4,7,9),true,(37819/250000)⟩⟩, .regular ⟨.polynomial 22,[7, 388, 372],⟨areaIndex (0,2,3),true,(77077/250000)⟩⟩,
   .regular ⟨.polynomial 23,[386, 10, 361],⟨areaIndex (0,4,5),true,(339451/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 384, 2],⟨areaIndex (0,4,9),true,(265963/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(265963/500000)⟩, ⟨areaIndex (0,4,5),true,(339451/1000000)⟩, ⟨areaIndex (0,2,3),true,(77077/250000)⟩,
   ⟨areaIndex (4,7,9),true,(37819/250000)⟩, ⟨areaIndex (5,8,9),true,(66871/500000)⟩, ⟨areaIndex (2,5,8),true,(44901/250000)⟩,
   ⟨areaIndex (2,4,8),true,(6217/50000)⟩, ⟨areaIndex (3,5,7),true,(90507/500000)⟩, ⟨areaIndex (1,4,7),true,(153893/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(157943/1000000)⟩, ⟨areaIndex (0,2,7),true,(30577/250000)⟩, ⟨areaIndex (0,4,7),true,(5753/20000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 58,[6, 5, 363],⟨areaIndex (2,4,5),true,(24809/62500)⟩⟩, .regular ⟨.polynomial 26,[373, 36, 4],⟨areaIndex (2,4,9),true,(370423/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 37, 363],⟨areaIndex (2,5,9),true,(37709/100000)⟩⟩, .regular ⟨.polynomial 52,[17, 369, 366],⟨areaIndex (3,4,5),true,(29587/100000)⟩⟩,
   .regular ⟨.polynomial 28,[367, 19, 8],⟨areaIndex (4,5,9),true,(176737/500000)⟩⟩, .regular ⟨.polynomial 29,[30],⟨areaIndex (0,3,4),false,(166313/250000)⟩⟩,
   .regular ⟨.polynomial 46,[5],⟨areaIndex (2,4,9),false,(37691/62500)⟩⟩, .regular ⟨.polynomial 46,[5],⟨areaIndex (2,4,5),false,(629577/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(323263/500000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (4,5,9),false,(62291/100000)⟩⟩,
   .regular ⟨.polynomial 32,[11],⟨areaIndex (0,2,5),true,(339451/1000000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (2,3,5),false,(70413/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(70413/100000)⟩, ⟨areaIndex (0,2,5),true,(339451/1000000)⟩, ⟨areaIndex (4,5,9),false,(62291/100000)⟩,
   ⟨areaIndex (2,5,9),false,(323263/500000)⟩, ⟨areaIndex (2,4,5),false,(629577/1000000)⟩, ⟨areaIndex (2,4,9),false,(37691/62500)⟩,
   ⟨areaIndex (0,3,4),false,(166313/250000)⟩, ⟨areaIndex (4,5,9),true,(176737/500000)⟩, ⟨areaIndex (3,4,5),true,(29587/100000)⟩,
   ⟨areaIndex (2,5,9),true,(37709/100000)⟩, ⟨areaIndex (2,4,9),true,(370423/1000000)⟩, ⟨areaIndex (2,4,5),true,(24809/62500)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 34,[11],⟨areaIndex (2,3,4),false,(37691/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[363, 376, 25, 401, 15, 35, 389],⟨areaIndex (2,3,8),true,(85441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[364, 377, 26, 402, 24, 386, 23],⟨areaIndex (2,7,8),true,(106627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[365, 378, 27, 403, 405, 382, 31],⟨areaIndex (3,8,9),true,(132343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[366, 379, 28, 404, 16, 11],⟨areaIndex (4,8,9),true,(128017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[366, 20, 402, 28, 416, 34, 399],⟨areaIndex (1,2,7),true,(99663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[364, 49, 26, 397, 400, 392, 16],⟨areaIndex (2,7,9),true,(126321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[47, 49, 4, 394, 418, 44, 48],⟨areaIndex (0,1,7),true,(37331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 383, 25, 26, 42, 16],⟨areaIndex (3,4,8),true,(27727/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[14, 24, 2, 393, 10, 22, 44],⟨areaIndex (0,5,7),true,(186261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 383, 3, 31, 44, 18, 389],⟨areaIndex (3,4,7),true,(170359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 384, 4, 32, 9, 389, 7],⟨areaIndex (3,7,8),true,(69197/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(69197/500000)⟩, ⟨areaIndex (3,4,7),true,(170359/1000000)⟩, ⟨areaIndex (0,5,7),true,(186261/500000)⟩,
   ⟨areaIndex (3,4,8),true,(27727/250000)⟩, ⟨areaIndex (0,1,7),true,(37331/250000)⟩, ⟨areaIndex (2,7,9),true,(126321/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(99663/1000000)⟩, ⟨areaIndex (4,8,9),true,(128017/1000000)⟩, ⟨areaIndex (3,8,9),true,(132343/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(106627/1000000)⟩, ⟨areaIndex (2,3,8),true,(85441/250000)⟩, ⟨areaIndex (2,3,4),false,(37691/62500)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[360, 387, 390, 3, 49, 50, 420],⟨areaIndex (0,1,8),true,(155229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[361, 388, 391, 4, 12, 13],⟨areaIndex (2,3,8),false,(558013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 30, 9, 389, 27, 49],⟨areaIndex (0,5,8),true,(155579/1000000)⟩⟩, .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [52, 373] ⟨areaIndex (0,1,4),true,(194613/1000000)⟩,
   .regular ⟨.polynomial 36,[8, 419, 407],⟨areaIndex (0,1,3),true,(83831/250000)⟩⟩, .regular ⟨.polynomial 0,[417, 2, 392],⟨areaIndex (0,4,5),true,(341579/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 415, 391],⟨areaIndex (0,5,9),true,(279261/500000)⟩⟩, .regular ⟨.polynomial 38,[406, 403, 8],⟨areaIndex (2,3,4),true,(356359/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[404, 13, 35],⟨areaIndex (2,4,9),true,(370597/1000000)⟩⟩, .regular ⟨.polynomial 2,[12, 399, 396],⟨areaIndex (3,4,5),true,(74227/250000)⟩⟩,
   .regular ⟨.polynomial 40,[397, 17, 38],⟨areaIndex (4,5,9),true,(354759/1000000)⟩⟩, .regular ⟨.polynomial 53,[434, 338, 6, 417, 392],⟨areaIndex (1,2,3),true,(94201/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(94201/1000000)⟩, ⟨areaIndex (4,5,9),true,(354759/1000000)⟩, ⟨areaIndex (3,4,5),true,(74227/250000)⟩,
   ⟨areaIndex (2,4,9),true,(370597/1000000)⟩, ⟨areaIndex (2,3,4),true,(356359/1000000)⟩, ⟨areaIndex (0,5,9),true,(279261/500000)⟩,
   ⟨areaIndex (0,4,5),true,(341579/1000000)⟩, ⟨areaIndex (0,1,3),true,(83831/250000)⟩, ⟨areaIndex (0,1,4),true,(194613/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(155579/1000000)⟩, ⟨areaIndex (2,3,8),false,(558013/1000000)⟩, ⟨areaIndex (0,1,8),true,(155229/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 3,[435, 3, 430, 418, 390],⟨areaIndex (1,2,4),true,(155763/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 404, 427, 3, 31],⟨areaIndex (3,5,9),true,(181079/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[426, 3, 38, 401, 388],⟨areaIndex (4,8,9),true,(128203/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 402, 45, 5, 31],⟨areaIndex (3,4,8),true,(111279/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[29, 6, 10, 416, 32],⟨areaIndex (0,3,5),true,(41089/100000)⟩⟩, .regular ⟨.polynomial 42,[11, 45, 10, 404, 31],⟨areaIndex (0,5,8),true,(6269/40000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 20, 8, 52, 41, 433, 30],⟨areaIndex (0,4,7),true,(292533/1000000)⟩⟩, .regular ⟨.polynomial 59,[32, 422, 52, 14, 21, 7, 388],⟨areaIndex (0,2,7),true,(123159/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 0, 14, 419, 3, 416, 38],⟨areaIndex (2,5,7),true,(160159/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 52, 417, 425, 27, 11, 33],⟨areaIndex (1,4,7),true,(38821/250000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 411, 11, 437, 15, 23, 395],⟨areaIndex (3,5,7),true,(45847/250000)⟩⟩, .regular ⟨.polynomial 50,[49, 410, 423, 435, 36, 7, 399],⟨areaIndex (2,4,8),true,(125501/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(125501/1000000)⟩, ⟨areaIndex (3,5,7),true,(45847/250000)⟩, ⟨areaIndex (1,4,7),true,(38821/250000)⟩,
   ⟨areaIndex (2,5,7),true,(160159/1000000)⟩, ⟨areaIndex (0,2,7),true,(123159/1000000)⟩, ⟨areaIndex (0,4,7),true,(292533/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(6269/40000)⟩, ⟨areaIndex (0,3,5),true,(41089/100000)⟩, ⟨areaIndex (3,4,8),true,(111279/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(128203/1000000)⟩, ⟨areaIndex (3,5,9),true,(181079/1000000)⟩, ⟨areaIndex (1,2,4),true,(155763/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 51,[50, 411, 16, 6, 442, 414, 42],⟨areaIndex (2,5,8),true,(45483/250000)⟩⟩, .regular ⟨.polynomial 19,[416, 7, 49, 415, 439, 412, 43],⟨areaIndex (5,8,9),true,(67637/500000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 411, 16, 31, 49, 415, 38],⟨areaIndex (4,7,9),true,(152759/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 442, 426],⟨areaIndex (0,2,3),true,(309159/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[440, 10, 415],⟨areaIndex (0,4,5),true,(13709/40000)⟩⟩, .regular ⟨.polynomial 45,[10, 438, 2],⟨areaIndex (0,4,9),true,(134573/250000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 5, 417],⟨areaIndex (2,4,5),true,(400433/1000000)⟩⟩, .regular ⟨.polynomial 26,[427, 36, 4],⟨areaIndex (2,4,9),true,(4651/12500)⟩⟩,
   .regular ⟨.polynomial 27,[11, 37, 417],⟨areaIndex (2,5,9),true,(9487/25000)⟩⟩, .regular ⟨.polynomial 52,[17, 423, 420],⟨areaIndex (3,4,5),true,(297279/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[421, 19, 8],⟨areaIndex (4,5,9),true,(356477/1000000)⟩⟩, .regular ⟨.polynomial 29,[30],⟨areaIndex (0,3,4),false,(166169/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(166169/250000)⟩, ⟨areaIndex (4,5,9),true,(356477/1000000)⟩, ⟨areaIndex (3,4,5),true,(297279/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(9487/25000)⟩, ⟨areaIndex (2,4,9),true,(4651/12500)⟩, ⟨areaIndex (2,4,5),true,(400433/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(134573/250000)⟩, ⟨areaIndex (0,4,5),true,(13709/40000)⟩, ⟨areaIndex (0,2,3),true,(309159/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(152759/1000000)⟩, ⟨areaIndex (5,8,9),true,(67637/500000)⟩, ⟨areaIndex (2,5,8),true,(45483/250000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 46,[5],⟨areaIndex (2,4,9),false,(599567/1000000)⟩⟩, .regular ⟨.polynomial 46,[5],⟨areaIndex (2,4,5),false,(7849/12500)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(643523/1000000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (4,5,9),false,(15513/25000)⟩⟩,
   .support 60 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [35, 415] ⟨areaIndex (0,1,9),true,(137767/1000000)⟩, .regular ⟨.polynomial 32,[12],⟨areaIndex (0,2,5),true,(13709/40000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,5),false,(702721/1000000)⟩⟩, .regular ⟨.polynomial 34,[12],⟨areaIndex (2,3,4),false,(599567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[418, 431, 26, 456, 16, 36, 444],⟨areaIndex (2,3,8),true,(342797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[419, 432, 27, 457, 25, 441, 24],⟨areaIndex (2,7,8),true,(10707/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[420, 433, 28, 458, 460, 437, 32],⟨areaIndex (3,8,9),true,(33157/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[421, 434, 29, 459, 17, 12],⟨areaIndex (4,8,9),true,(32343/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(32343/250000)⟩, ⟨areaIndex (3,8,9),true,(33157/250000)⟩, ⟨areaIndex (2,7,8),true,(10707/100000)⟩,
   ⟨areaIndex (2,3,8),true,(342797/1000000)⟩, ⟨areaIndex (2,3,4),false,(599567/1000000)⟩, ⟨areaIndex (2,3,5),false,(702721/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(13709/40000)⟩, ⟨areaIndex (0,1,9),true,(137767/1000000)⟩, ⟨areaIndex (4,5,9),false,(15513/25000)⟩,
   ⟨areaIndex (2,5,9),false,(643523/1000000)⟩, ⟨areaIndex (2,4,5),false,(7849/12500)⟩, ⟨areaIndex (2,4,9),false,(599567/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[421, 21, 457, 29, 471, 35, 454],⟨areaIndex (1,2,7),true,(49847/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[419, 50, 27, 452, 455, 447, 17],⟨areaIndex (2,7,9),true,(3163/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[48, 50, 4, 449, 473, 45, 49],⟨areaIndex (0,1,7),true,(149867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[13, 438, 26, 27, 43, 17],⟨areaIndex (3,4,8),true,(28049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[15, 25, 2, 448, 10, 23, 45],⟨areaIndex (0,5,7),true,(376197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[14, 438, 3, 32, 45, 19, 444],⟨areaIndex (3,4,7),true,(85611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[15, 439, 4, 33, 9, 444, 7],⟨areaIndex (3,7,8),true,(69481/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[415, 442, 445, 3, 50, 51, 475],⟨areaIndex (0,1,8),true,(155413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[416, 443, 446, 4, 12, 13],⟨areaIndex (2,3,8),false,(278241/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[17, 31, 9, 444, 28, 50],⟨areaIndex (0,5,8),true,(79211/500000)⟩⟩,
   .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [53, 428] ⟨areaIndex (0,1,4),true,(48737/250000)⟩, .regular ⟨.polynomial 36,[8, 474, 462],⟨areaIndex (0,1,3),true,(335867/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(335867/1000000)⟩, ⟨areaIndex (0,1,4),true,(48737/250000)⟩, ⟨areaIndex (0,5,8),true,(79211/500000)⟩,
   ⟨areaIndex (2,3,8),false,(278241/500000)⟩, ⟨areaIndex (0,1,8),true,(155413/1000000)⟩, ⟨areaIndex (3,7,8),true,(69481/500000)⟩,
   ⟨areaIndex (3,4,7),true,(85611/500000)⟩, ⟨areaIndex (0,5,7),true,(376197/1000000)⟩, ⟨areaIndex (3,4,8),true,(28049/250000)⟩,
   ⟨areaIndex (0,1,7),true,(149867/1000000)⟩, ⟨areaIndex (2,7,9),true,(3163/25000)⟩, ⟨areaIndex (1,2,7),true,(49847/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 0,[472, 2, 447],⟨areaIndex (0,4,5),true,(172211/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 470, 446],⟨areaIndex (0,5,9),true,(562197/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[465, 40, 8],⟨areaIndex (1,3,4),true,(209753/500000)⟩⟩, .regular ⟨.polynomial 38,[462, 459, 9],⟨areaIndex (2,3,4),true,(178611/500000)⟩⟩,
   .regular ⟨.polynomial 39,[460, 14, 37],⟨areaIndex (2,4,9),true,(372279/1000000)⟩⟩, .regular ⟨.polynomial 62,[44, 15, 450],⟨areaIndex (2,5,9),true,(379679/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 456, 453],⟨areaIndex (3,4,5),true,(74549/250000)⟩⟩, .regular ⟨.polynomial 40,[454, 19, 41],⟨areaIndex (4,5,9),true,(178823/500000)⟩⟩,
   .regular ⟨.polynomial 53,[491, 395, 8, 474, 449],⟨areaIndex (1,2,3),true,(47157/500000)⟩⟩, .regular ⟨.polynomial 3,[492, 4, 487, 475, 447],⟨areaIndex (1,2,4),true,(78053/500000)⟩⟩,
   .regular ⟨.polynomial 63,[493, 4, 28, 476, 448],⟨areaIndex (1,2,5),true,(36861/250000)⟩⟩, .regular ⟨.polynomial 7,[54, 462, 485, 4, 35],⟨areaIndex (3,5,9),true,(182659/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(182659/1000000)⟩, ⟨areaIndex (1,2,5),true,(36861/250000)⟩, ⟨areaIndex (1,2,4),true,(78053/500000)⟩,
   ⟨areaIndex (1,2,3),true,(47157/500000)⟩, ⟨areaIndex (4,5,9),true,(178823/500000)⟩, ⟨areaIndex (3,4,5),true,(74549/250000)⟩,
   ⟨areaIndex (2,5,9),true,(379679/1000000)⟩, ⟨areaIndex (2,4,9),true,(372279/1000000)⟩, ⟨areaIndex (2,3,4),true,(178611/500000)⟩,
   ⟨areaIndex (1,3,4),true,(209753/500000)⟩, ⟨areaIndex (0,5,9),true,(562197/1000000)⟩, ⟨areaIndex (0,4,5),true,(172211/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 10,[484, 4, 42, 459, 446],⟨areaIndex (4,8,9),true,(129541/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 460, 49, 6, 35],⟨areaIndex (3,4,8),true,(112507/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[32, 7, 13, 474, 36],⟨areaIndex (0,3,5),true,(208159/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 49, 13, 462, 35],⟨areaIndex (0,5,8),true,(159343/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[35, 11, 46, 482, 443],⟨areaIndex (0,2,9),true,(118297/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 24, 10, 57, 46, 492, 34],⟨areaIndex (0,4,7),true,(74123/250000)⟩⟩,
   .regular ⟨.polynomial 59,[36, 481, 57, 18, 25, 9, 447],⟨areaIndex (0,2,7),true,(124727/1000000)⟩⟩, .regular ⟨.polynomial 56,[12, 0, 18, 478, 4, 475, 43],⟨areaIndex (2,5,7),true,(162397/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 57, 476, 484, 31, 13, 37],⟨areaIndex (1,4,7),true,(156407/1000000)⟩⟩, .regular ⟨.polynomial 57,[20, 470, 13, 496, 19, 27, 454],⟨areaIndex (3,5,7),true,(185273/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[22, 469, 486, 494, 502, 8, 458],⟨areaIndex (1,4,8),true,(106941/1000000)⟩⟩, .regular ⟨.polynomial 50,[55, 470, 483, 495, 41, 9, 459],⟨areaIndex (2,4,8),true,(31623/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(31623/250000)⟩, ⟨areaIndex (1,4,8),true,(106941/1000000)⟩, ⟨areaIndex (3,5,7),true,(185273/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(156407/1000000)⟩, ⟨areaIndex (2,5,7),true,(162397/1000000)⟩, ⟨areaIndex (0,2,7),true,(124727/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(74123/250000)⟩, ⟨areaIndex (0,2,9),true,(118297/1000000)⟩, ⟨areaIndex (0,5,8),true,(159343/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(208159/500000)⟩, ⟨areaIndex (3,4,8),true,(112507/1000000)⟩, ⟨areaIndex (4,8,9),true,(129541/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 66,[24, 471, 21, 8, 25, 474, 48],⟨areaIndex (1,5,8),true,(87419/500000)⟩⟩, .regular ⟨.polynomial 51,[57, 472, 21, 9, 503, 475, 49],⟨areaIndex (2,5,8),true,(9191/50000)⟩⟩,
   .regular ⟨.polynomial 19,[477, 10, 56, 476, 500, 473, 50],⟨areaIndex (5,8,9),true,(17081/125000)⟩⟩, .regular ⟨.polynomial 20,[23, 472, 20, 37, 56, 476, 44],⟨areaIndex (4,7,9),true,(76979/500000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 503, 487],⟨areaIndex (0,2,3),true,(310727/1000000)⟩⟩, .regular ⟨.polynomial 23,[501, 13, 476],⟨areaIndex (0,4,5),true,(345343/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 499, 2],⟨areaIndex (0,4,9),true,(10869/20000)⟩⟩, .regular ⟨.polynomial 67,[8, 6, 478],⟨areaIndex (1,4,5),true,(374779/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 6, 479],⟨areaIndex (2,4,5),true,(25207/62500)⟩⟩, .regular ⟨.polynomial 26,[489, 43, 5],⟨areaIndex (2,4,9),true,(186739/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 44, 479],⟨areaIndex (2,5,9),true,(381917/1000000)⟩⟩, .regular ⟨.polynomial 52,[21, 485, 482],⟨areaIndex (3,4,5),true,(298507/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(298507/1000000)⟩, ⟨areaIndex (2,5,9),true,(381917/1000000)⟩, ⟨areaIndex (2,4,9),true,(186739/500000)⟩,
   ⟨areaIndex (2,4,5),true,(25207/62500)⟩, ⟨areaIndex (1,4,5),true,(374779/1000000)⟩, ⟨areaIndex (0,4,9),true,(10869/20000)⟩,
   ⟨areaIndex (0,4,5),true,(345343/1000000)⟩, ⟨areaIndex (0,2,3),true,(310727/1000000)⟩, ⟨areaIndex (4,7,9),true,(76979/500000)⟩,
   ⟨areaIndex (5,8,9),true,(17081/125000)⟩, ⟨areaIndex (2,5,8),true,(9191/50000)⟩, ⟨areaIndex (1,5,8),true,(87419/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 28,[483, 23, 9],⟨areaIndex (4,5,9),true,(359189/1000000)⟩⟩, .regular ⟨.polynomial 29,[37],⟨areaIndex (0,3,4),false,(664133/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[5],⟨areaIndex (2,4,9),false,(37293/62500)⟩⟩, .regular ⟨.polynomial 46,[5],⟨areaIndex (2,4,5),false,(313261/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(640811/1000000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (4,5,9),false,(618083/1000000)⟩⟩,
   .support 60 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [42, 477] ⟨areaIndex (0,1,9),true,(13799/100000)⟩, .regular ⟨.polynomial 32,[13],⟨areaIndex (0,2,5),true,(345343/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8],⟨areaIndex (2,3,5),false,(701493/1000000)⟩⟩, .regular ⟨.polynomial 34,[12],⟨areaIndex (2,3,4),false,(37293/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[480, 493, 30, 518, 17, 42, 506],⟨areaIndex (2,3,8),true,(86039/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[481, 494, 31, 519, 28, 503, 27],⟨areaIndex (2,7,8),true,(107621/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(107621/1000000)⟩, ⟨areaIndex (2,3,8),true,(86039/250000)⟩, ⟨areaIndex (2,3,4),false,(37293/62500)⟩,
   ⟨areaIndex (2,3,5),false,(701493/1000000)⟩, ⟨areaIndex (0,2,5),true,(345343/1000000)⟩, ⟨areaIndex (0,1,9),true,(13799/100000)⟩,
   ⟨areaIndex (4,5,9),false,(618083/1000000)⟩, ⟨areaIndex (2,5,9),false,(640811/1000000)⟩, ⟨areaIndex (2,4,5),false,(313261/500000)⟩,
   ⟨areaIndex (2,4,9),false,(37293/62500)⟩, ⟨areaIndex (0,3,4),false,(664133/1000000)⟩, ⟨areaIndex (4,5,9),true,(359189/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[482, 495, 32, 520, 522, 499, 36],⟨areaIndex (3,8,9),true,(16607/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[483, 496, 33, 521, 18, 12],⟨areaIndex (4,8,9),true,(13051/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[483, 22, 519, 32, 533, 40, 516],⟨areaIndex (1,2,7),true,(9973/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[481, 57, 30, 514, 517, 509, 17],⟨areaIndex (2,7,9),true,(3959/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 58, 508, 511, 41, 516, 20],⟨areaIndex (1,5,7),true,(246297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[56, 58, 5, 512, 536, 53, 57],⟨areaIndex (0,1,7),true,(150399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[14, 501, 28, 30, 37, 487, 486],⟨areaIndex (0,8,9),false,(144999/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[15, 502, 29, 31, 51, 19],⟨areaIndex (3,4,8),true,(28323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[17, 28, 4, 512, 12, 26, 54],⟨areaIndex (0,5,7),true,(379141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[16, 502, 5, 37, 53, 21, 508],⟨areaIndex (3,4,7),true,(85987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[17, 503, 6, 38, 11, 508, 9],⟨areaIndex (3,7,8),true,(2791/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[479, 506, 509, 3, 59, 60, 539],⟨areaIndex (0,1,8),true,(38893/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(38893/250000)⟩, ⟨areaIndex (3,7,8),true,(2791/20000)⟩, ⟨areaIndex (3,4,7),true,(85987/500000)⟩,
   ⟨areaIndex (0,5,7),true,(379141/1000000)⟩, ⟨areaIndex (3,4,8),true,(28323/250000)⟩, ⟨areaIndex (0,8,9),false,(144999/200000)⟩,
   ⟨areaIndex (0,1,7),true,(150399/1000000)⟩, ⟨areaIndex (1,5,7),true,(246297/1000000)⟩, ⟨areaIndex (2,7,9),true,(3959/31250)⟩,
   ⟨areaIndex (1,2,7),true,(9973/100000)⟩, ⟨areaIndex (4,8,9),true,(13051/100000)⟩, ⟨areaIndex (3,8,9),true,(16607/125000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[480, 507, 510, 4, 31, 538, 16],⟨areaIndex (0,2,8),true,(333229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[481, 508, 511, 5, 15, 16],⟨areaIndex (2,3,8),false,(555177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[482, 509, 512, 6, 511, 34, 507],⟨areaIndex (7,8,9),true,(104061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 36, 13, 510, 33, 61],⟨areaIndex (0,5,8),true,(8047/50000)⟩⟩,
   .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [64, 494] ⟨areaIndex (0,1,4),true,(195263/1000000)⟩, .regular ⟨.polynomial 36,[11, 540, 528],⟨areaIndex (0,1,3),true,(336399/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[510, 12, 541],⟨areaIndex (1,3,7),false,(169837/500000)⟩⟩, .regular ⟨.polynomial 0,[539, 3, 514],⟨areaIndex (0,4,5),true,(17347/50000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 537, 513],⟨areaIndex (0,5,9),true,(565141/1000000)⟩⟩, .regular ⟨.polynomial 61,[532, 48, 11],⟨areaIndex (1,3,4),true,(421381/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[529, 526, 12],⟨areaIndex (2,3,4),true,(178987/500000)⟩⟩, .regular ⟨.polynomial 39,[527, 19, 43],⟨areaIndex (2,4,9),true,(186823/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(186823/500000)⟩, ⟨areaIndex (2,3,4),true,(178987/500000)⟩, ⟨areaIndex (1,3,4),true,(421381/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(565141/1000000)⟩, ⟨areaIndex (0,4,5),true,(17347/50000)⟩, ⟨areaIndex (1,3,7),false,(169837/500000)⟩,
   ⟨areaIndex (0,1,3),true,(336399/1000000)⟩, ⟨areaIndex (0,1,4),true,(195263/1000000)⟩, ⟨areaIndex (0,5,8),true,(8047/50000)⟩,
   ⟨areaIndex (7,8,9),true,(104061/1000000)⟩, ⟨areaIndex (2,3,8),false,(555177/1000000)⟩, ⟨areaIndex (0,2,8),true,(333229/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 62,[52, 20, 517],⟨areaIndex (2,5,9),true,(76417/200000)⟩⟩, .regular ⟨.polynomial 2,[17, 523, 520],⟨areaIndex (3,4,5),true,(74823/250000)⟩⟩,
   .regular ⟨.polynomial 40,[521, 24, 47],⟨areaIndex (4,5,9),true,(180079/500000)⟩⟩, .regular ⟨.polynomial 53,[558, 462, 9, 541, 516],⟨areaIndex (1,2,3),true,(11803/125000)⟩⟩,
   .regular ⟨.polynomial 3,[559, 4, 554, 542, 514],⟨areaIndex (1,2,4),true,(31277/200000)⟩⟩, .regular ⟨.polynomial 63,[560, 4, 33, 543, 515],⟨areaIndex (1,2,5),true,(14847/100000)⟩⟩,
   .regular ⟨.polynomial 7,[63, 529, 552, 4, 40],⟨areaIndex (3,5,9),true,(184029/1000000)⟩⟩, .regular ⟨.polynomial 10,[551, 4, 48, 526, 513],⟨areaIndex (4,8,9),true,(2613/20000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 527, 56, 6, 40],⟨areaIndex (3,4,8),true,(56781/500000)⟩⟩, .regular ⟨.polynomial 49,[37, 7, 13, 541, 41],⟨areaIndex (0,3,5),true,(84191/200000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 55, 13, 529, 40],⟨areaIndex (0,5,8),true,(20217/125000)⟩⟩, .regular ⟨.polynomial 64,[40, 11, 52, 549, 510],⟨areaIndex (0,2,9),true,(59587/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(59587/500000)⟩, ⟨areaIndex (0,5,8),true,(20217/125000)⟩, ⟨areaIndex (0,3,5),true,(84191/200000)⟩,
   ⟨areaIndex (3,4,8),true,(56781/500000)⟩, ⟨areaIndex (4,8,9),true,(2613/20000)⟩, ⟨areaIndex (3,5,9),true,(184029/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(14847/100000)⟩, ⟨areaIndex (1,2,4),true,(31277/200000)⟩, ⟨areaIndex (1,2,3),true,(11803/125000)⟩,
   ⟨areaIndex (4,5,9),true,(180079/500000)⟩, ⟨areaIndex (3,4,5),true,(74823/250000)⟩, ⟨areaIndex (2,5,9),true,(76417/200000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 43,[13, 27, 10, 65, 51, 559, 39],⟨areaIndex (0,4,7),true,(938/3125)⟩⟩, .regular ⟨.polynomial 68,[535, 66, 59, 560, 38, 28, 40],⟨areaIndex (0,7,8),true,(226913/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[15, 3, 12, 25, 546, 558, 46],⟨areaIndex (0,3,8),true,(320213/1000000)⟩⟩, .regular ⟨.polynomial 59,[43, 550, 67, 21, 30, 11, 516],⟨areaIndex (0,2,7),true,(126169/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 37, 15, 551, 546, 35, 43],⟨areaIndex (1,7,9),true,(10947/100000)⟩⟩, .regular ⟨.polynomial 56,[15, 1, 21, 548, 7, 545, 51],⟨areaIndex (2,5,7),true,(41097/250000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 68, 546, 554, 39, 16, 45],⟨areaIndex (1,4,7),true,(31469/200000)⟩⟩, .regular ⟨.polynomial 57,[23, 540, 16, 566, 22, 33, 524],⟨areaIndex (3,5,7),true,(299/1600)⟩⟩,
   .regular ⟨.polynomial 65,[26, 539, 556, 564, 572, 11, 528],⟨areaIndex (1,4,8),true,(10711/100000)⟩⟩, .regular ⟨.polynomial 50,[64, 540, 553, 565, 49, 12, 529],⟨areaIndex (2,4,8),true,(25483/200000)⟩⟩,
   .regular ⟨.polynomial 66,[28, 541, 24, 11, 29, 544, 56],⟨areaIndex (1,5,8),true,(44267/250000)⟩⟩, .regular ⟨.polynomial 51,[66, 542, 24, 12, 573, 545, 57],⟨areaIndex (2,5,8),true,(9283/50000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(9283/50000)⟩, ⟨areaIndex (1,5,8),true,(44267/250000)⟩, ⟨areaIndex (2,4,8),true,(25483/200000)⟩,
   ⟨areaIndex (1,4,8),true,(10711/100000)⟩, ⟨areaIndex (3,5,7),true,(299/1600)⟩, ⟨areaIndex (1,4,7),true,(31469/200000)⟩,
   ⟨areaIndex (2,5,7),true,(41097/250000)⟩, ⟨areaIndex (1,7,9),true,(10947/100000)⟩, ⟨areaIndex (0,2,7),true,(126169/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(320213/1000000)⟩, ⟨areaIndex (0,7,8),true,(226913/1000000)⟩, ⟨areaIndex (0,4,7),true,(938/3125)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 19,[547, 13, 65, 546, 570, 543, 58],⟨areaIndex (5,8,9),true,(137817/1000000)⟩⟩, .regular ⟨.polynomial 20,[26, 542, 23, 45, 64, 546, 52],⟨areaIndex (4,7,9),true,(77489/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 573, 557],⟨areaIndex (0,2,3),true,(312169/1000000)⟩⟩, .regular ⟨.polynomial 23,[571, 16, 546],⟨areaIndex (0,4,5),true,(43467/125000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 569, 2],⟨areaIndex (0,4,9),true,(274069/500000)⟩⟩, .regular ⟨.polynomial 71,[564, 10, 43],⟨areaIndex (1,3,4),true,(422319/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 7, 549],⟨areaIndex (1,4,5),true,(188589/500000)⟩⟩, .regular ⟨.polynomial 72,[12, 14, 5],⟨areaIndex (1,4,9),true,(421793/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 8, 551],⟨areaIndex (2,4,5),true,(16243/40000)⟩⟩, .regular ⟨.polynomial 26,[561, 53, 7],⟨areaIndex (2,4,9),true,(187333/500000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 54, 551],⟨areaIndex (2,5,9),true,(96019/250000)⟩⟩, .regular ⟨.polynomial 52,[26, 557, 554],⟨areaIndex (3,4,5),true,(149781/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(149781/500000)⟩, ⟨areaIndex (2,5,9),true,(96019/250000)⟩, ⟨areaIndex (2,4,9),true,(187333/500000)⟩,
   ⟨areaIndex (2,4,5),true,(16243/40000)⟩, ⟨areaIndex (1,4,9),true,(421793/1000000)⟩, ⟨areaIndex (1,4,5),true,(188589/500000)⟩,
   ⟨areaIndex (1,3,4),true,(422319/1000000)⟩, ⟨areaIndex (0,4,9),true,(274069/500000)⟩, ⟨areaIndex (0,4,5),true,(43467/125000)⟩,
   ⟨areaIndex (0,2,3),true,(312169/1000000)⟩, ⟨areaIndex (4,7,9),true,(77489/500000)⟩, ⟨areaIndex (5,8,9),true,(137817/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 28,[555, 28, 11],⟨areaIndex (4,5,9),true,(361467/1000000)⟩⟩, .regular ⟨.polynomial 29,[43],⟨areaIndex (0,3,4),false,(663601/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[8],⟨areaIndex (0,1,4),false,(577681/1000000)⟩⟩, .regular ⟨.polynomial 46,[6],⟨areaIndex (2,4,9),false,(23757/40000)⟩⟩,
   .regular ⟨.polynomial 46,[6],⟨areaIndex (2,4,5),false,(312667/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,5,9),false,(638533/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (4,5,9),false,(153981/250000)⟩⟩, .support 60 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [49, 550] ⟨areaIndex (0,1,9),true,(138209/1000000)⟩,
   .regular ⟨.polynomial 32,[16],⟨areaIndex (0,2,5),true,(43467/125000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (2,3,5),false,(350219/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13],⟨areaIndex (2,3,4),false,(23757/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[563, 582, 594, 65, 54, 549],⟨areaIndex (1,4,7),false,(9923/20000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(9923/20000)⟩, ⟨areaIndex (2,3,4),false,(23757/40000)⟩, ⟨areaIndex (2,3,5),false,(350219/500000)⟩,
   ⟨areaIndex (0,2,5),true,(43467/125000)⟩, ⟨areaIndex (0,1,9),true,(138209/1000000)⟩, ⟨areaIndex (4,5,9),false,(153981/250000)⟩,
   ⟨areaIndex (2,5,9),false,(638533/1000000)⟩, ⟨areaIndex (2,4,5),false,(312667/500000)⟩, ⟨areaIndex (2,4,9),false,(23757/40000)⟩,
   ⟨areaIndex (0,1,4),false,(577681/1000000)⟩, ⟨areaIndex (0,3,4),false,(663601/1000000)⟩, ⟨areaIndex (4,5,9),true,(361467/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[560, 579, 595, 32, 20, 15, 12],⟨areaIndex (4,5,7),true,(64133/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[555, 568, 38, 593, 4, 8],⟨areaIndex (2,5,8),false,(197113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[556, 569, 39, 594, 34, 578, 32],⟨areaIndex (2,7,8),true,(108117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[557, 570, 40, 595, 22, 14],⟨areaIndex (4,8,9),true,(131517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[69, 61, 593, 38, 566, 565],⟨areaIndex (0,1,7),false,(387507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[555, 67, 34, 588, 591, 583, 19],⟨areaIndex (2,7,9),true,(12683/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 68, 582, 585, 48, 590, 23],⟨areaIndex (1,5,7),true,(247837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[65, 68, 4, 586, 610, 61, 67],⟨areaIndex (0,1,7),true,(75441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[66, 69, 5, 587, 66],⟨areaIndex (2,3,7),false,(30751/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[16, 576, 33, 35, 58, 21],⟨areaIndex (3,4,8),true,(4571/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[18, 32, 4, 586, 13, 30, 61],⟨areaIndex (0,5,7),true,(190889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[17, 576, 5, 41, 60, 23, 582],⟨areaIndex (3,4,7),true,(172621/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(172621/1000000)⟩, ⟨areaIndex (0,5,7),true,(190889/500000)⟩, ⟨areaIndex (3,4,8),true,(4571/40000)⟩,
   ⟨areaIndex (2,3,7),false,(30751/100000)⟩, ⟨areaIndex (0,1,7),true,(75441/500000)⟩, ⟨areaIndex (1,5,7),true,(247837/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12683/100000)⟩, ⟨areaIndex (0,1,7),false,(387507/1000000)⟩, ⟨areaIndex (4,8,9),true,(131517/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(108117/1000000)⟩, ⟨areaIndex (2,5,8),false,(197113/500000)⟩, ⟨areaIndex (4,5,7),true,(64133/200000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[552, 579, 582, 2, 61, 19],⟨areaIndex (2,4,8),false,(333419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[18, 36, 9, 580, 33, 64],⟨areaIndex (0,5,8),true,(8157/50000)⟩⟩,
   .support 35 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [68, 564] ⟨areaIndex (0,1,4),true,(195573/1000000)⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(195573/1000000)⟩, ⟨areaIndex (0,5,8),true,(8157/50000)⟩, ⟨areaIndex (2,4,8),false,(333419/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(336399/1000000)⟩, ⟨areaIndex (0,1,3),false,(291536385909/500000000000)⟩,
   ⟨areaIndex (0,1,4),true,(195573/1000000)⟩, ⟨areaIndex (0,1,4),false,(577681/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(75441/500000)⟩, ⟨areaIndex (0,1,7),false,(387507/1000000)⟩, ⟨areaIndex (0,1,9),true,(138209/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(224747879277/500000000000)⟩, ⟨areaIndex (0,2,3),true,(312169/1000000)⟩, ⟨areaIndex (0,2,4),true,(196281/500000)⟩,
   ⟨areaIndex (0,2,4),false,(40942290629/50000000000)⟩, ⟨areaIndex (0,2,5),true,(43467/125000)⟩, ⟨areaIndex (0,2,9),true,(59587/500000)⟩,
   ⟨areaIndex (0,2,9),false,(28478251491/62500000000)⟩, ⟨areaIndex (0,3,4),false,(663601/1000000)⟩, ⟨areaIndex (0,3,5),true,(84191/200000)⟩,
   ⟨areaIndex (0,3,5),false,(218001/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(320213/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,9),false,(301351/500000)⟩, ⟨areaIndex (0,4,5),true,(43467/125000)⟩,
   ⟨areaIndex (0,4,7),true,(938/3125)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(274069/500000)⟩,
   ⟨areaIndex (0,4,9),false,(108995985537/125000000000)⟩, ⟨areaIndex (0,5,7),true,(190889/500000)⟩, ⟨areaIndex (0,5,7),false,(662121/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(8157/50000)⟩, ⟨areaIndex (0,5,8),false,(457211/1000000)⟩, ⟨areaIndex (0,5,9),true,(565141/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(218001/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(11803/125000)⟩,
   ⟨areaIndex (1,2,3),false,(26458909661/50000000000)⟩, ⟨areaIndex (1,2,4),true,(31277/200000)⟩, ⟨areaIndex (1,2,5),true,(14847/100000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(422319/1000000)⟩, ⟨areaIndex (1,3,4),false,(9678667301/12500000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(169837/500000)⟩, ⟨areaIndex (1,3,9),false,(5384238317/10000000000)⟩,
   ⟨areaIndex (1,4,7),true,(31469/200000)⟩, ⟨areaIndex (1,4,7),false,(9923/20000)⟩, ⟨areaIndex (1,4,9),true,(421793/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(13386376621/15625000000)⟩, ⟨areaIndex (1,5,7),true,(247837/1000000)⟩, ⟨areaIndex (1,5,9),false,(9422722747/10000000000)⟩,
   ⟨areaIndex (2,3,4),true,(178987/500000)⟩, ⟨areaIndex (2,3,4),false,(23757/40000)⟩, ⟨areaIndex (2,3,5),true,(5778366669/12500000000)⟩,
   ⟨areaIndex (2,3,5),false,(350219/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),false,(30751/100000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(91526024369/250000000000)⟩, ⟨areaIndex (2,4,5),true,(16243/40000)⟩,
   ⟨areaIndex (2,4,5),false,(312667/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(333419/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(41097/250000)⟩, ⟨areaIndex (2,5,8),true,(9283/50000)⟩, ⟨areaIndex (2,5,8),false,(197113/500000)⟩,
   ⟨areaIndex (2,5,9),true,(96019/250000)⟩, ⟨areaIndex (2,5,9),false,(638533/1000000)⟩, ⟨areaIndex (3,4,5),true,(149781/500000)⟩,
   ⟨areaIndex (3,4,5),false,(102497953731/200000000000)⟩, ⟨areaIndex (3,4,7),true,(172621/1000000)⟩, ⟨areaIndex (3,4,8),true,(4571/40000)⟩,
   ⟨areaIndex (3,4,8),false,(32649/100000)⟩, ⟨areaIndex (3,5,7),true,(299/1600)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(64133/200000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(361467/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmmpStage2
