module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24561/200000),(572343/1000000)), ((106019/1000000),(132807/250000)), ((350757/500000),(53899/62500)), ((43951/100000),(396781/500000)), ((350757/500000),(53899/62500)), ((275231/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((260109/1000000),(521111/1000000)), ((273089/1000000),(594623/1000000)), ((313279/1000000),(650953/1000000)), ((698821/1000000),(223059/250000)), ((215969/250000),(1)), ((122857/1000000),(115193/250000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(10228721379/12500000000)⟩, ⟨areaIndex (3,4,5),false,(532442607/976562500)⟩, ⟨areaIndex (2,5,8),false,(326532659751/500000000000)⟩,
   ⟨areaIndex (2,4,9),false,(149243/500000)⟩, ⟨areaIndex (2,4,5),false,(53899/62500)⟩, ⟨areaIndex (2,3,5),false,(213795213217/250000000000)⟩,
   ⟨areaIndex (1,5,8),false,(159881992121/250000000000)⟩, ⟨areaIndex (1,4,5),false,(53899/62500)⟩, ⟨areaIndex (1,2,7),false,(89950405079/200000000000)⟩,
   ⟨areaIndex (0,4,9),false,(109644815159/125000000000)⟩, ⟨areaIndex (0,4,5),false,(9455986661/12500000000)⟩, ⟨areaIndex (0,2,9),false,(247037190753/500000000000)⟩,
   ⟨areaIndex (0,2,8),false,(743485266669/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(53899/62500)⟩, ⟨areaIndex (0,2,3),false,(47694920381/62500000000)⟩,
   ⟨areaIndex (0,1,8),false,(542504511483/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(23299527273/50000000000)⟩, ⟨areaIndex (0,1,4),false,(180190704627/250000000000)⟩,
   ⟨areaIndex (0,1,3),false,(172465181733/250000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(47284498899/125000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(63119038403/500000000000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(180403/1000000)⟩, ⟨areaIndex (2,4,5),true,(350757/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(20100270723/125000000000)⟩, ⟨areaIndex (2,3,5),true,(444119893/976562500)⟩, ⟨areaIndex (2,3,4),true,(8601/62500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(11253786723/62500000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(15360037217/31250000000)⟩, ⟨areaIndex (1,3,4),true,(25747397791/125000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(85143/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(223855618513/500000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(14805079619/62500000000)⟩, ⟨areaIndex (0,2,9),true,(26531192727/250000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(350757/500000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (10228721379/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (532442607/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (326532659751/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (149243/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (53899/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (213795213217/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (159881992121/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (53899/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (89950405079/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (109644815159/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (9455986661/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (247037190753/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (743485266669/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (53899/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (47694920381/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (542504511483/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (23299527273/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (180190704627/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (172465181733/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (47284498899/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (63119038403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,7) true true
      [((-1),[4, 9]), ((1),[2, 9]), ((1),[8]), ((-1),[2])] (180403/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (350757/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,7) true true
      [((-1),[9]), ((1),[2, 9]), ((1),[3, 8]), ((-1),[2, 3])] (20100270723/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (444119893/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (8601/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (11253786723/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (15360037217/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (25747397791/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (85143/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (223855618513/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (14805079619/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (26531192727/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (350757/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 1 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 7 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 0 2 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 7 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 1 4 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 7 0 1 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 1 2 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def terms32 : SignedPoly := [((-1),[(0,4,5),(0,5,7)]), ((-1408969/1000000),[(0,4,5)]), ((1408969/1000000),[(4,5,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 7)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 7) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := box_seed hbox hs (3,4,7) true true
          [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (63119038403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((71/200) : ℝ)^2 ≤ sarea (W 7) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (71/200))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(1,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,1,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,5,8) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,5,8) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 7 2 3 5 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 8 0 2 3 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 5 0 1 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 0 3 4 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 4 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 1 3 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 3 7 0 2 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,1,4,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,2,4,7)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (0,1,4) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,3,5) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 2 1 3 4 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 4 1 2 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 4 1 3 7 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 5 0 1 4 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,3,5,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((1),[(0,5,8),(0,5,7)]), ((1023/1000),[(0,5,8)]), ((1023/1000),[(5,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 3) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation65 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 4 1 2 5 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,4,5,7)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (4,5,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,4,5) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (4,5,7) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 1 8 2 4 5 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,1,4,5)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,2,4,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,2,5,7)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,4,5,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (0,2,4) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,2,8) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 8 2 3 4 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 1 8 0 3 5 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 2 5 0 3 7 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 7 8 0 1 3 4

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,1,7,8)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (2,3,5,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (3,4,5) 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨2,0,1,5,7⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (0,1,4,8)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (1,4,5,8)

def clause92 : Clause := [(relation92.index facts true).getD []]

def terms93 : SignedPoly := [((-1),[(0,1,5),(0,5,7)]), ((-1023/1000),[(0,1,5)]), ((1023/1000),[(0,1,7)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms94 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(1,5,7)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   clause93_holds S hs,
   clause94_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 51, 21],⟨areaIndex (0,5,8),false,(570479/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 31, 30],⟨areaIndex (4,5,7),false,(588981/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 30, 23],⟨areaIndex (2,4,8),false,(30649/62500)⟩⟩, .regular ⟨.polynomial 3,[64, 55, 63, 60, 20],⟨areaIndex (0,2,5),true,(25303/200000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 55, 62, 61, 21],⟨areaIndex (0,2,8),true,(70887/250000)⟩⟩, .regular ⟨.polynomial 5,[62, 58, 61, 59, 19],⟨areaIndex (0,4,7),true,(2859/25000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 47, 66, 52, 23],⟨areaIndex (1,2,5),true,(55759/500000)⟩⟩, .regular ⟨.polynomial 7,[48, 43, 47, 45, 13],⟨areaIndex (1,4,7),true,(22889/200000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 40, 63, 43, 22],⟨areaIndex (2,4,9),true,(10463/100000)⟩⟩, .regular ⟨.polynomial 9,[66, 38, 5, 39, 13],⟨areaIndex (0,2,7),true,(102117/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[56, 42, 54, 45, 13],⟨areaIndex (1,2,3),true,(95933/1000000)⟩⟩, .regular ⟨.polynomial 11,[68, 38, 63, 46, 15],⟨areaIndex (0,3,4),true,(67869/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(67869/250000)⟩, ⟨areaIndex (1,2,3),true,(95933/1000000)⟩, ⟨areaIndex (0,2,7),true,(102117/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(10463/100000)⟩, ⟨areaIndex (1,4,7),true,(22889/200000)⟩, ⟨areaIndex (1,2,5),true,(55759/500000)⟩,
   ⟨areaIndex (0,4,7),true,(2859/25000)⟩, ⟨areaIndex (0,2,8),true,(70887/250000)⟩, ⟨areaIndex (0,2,5),true,(25303/200000)⟩,
   ⟨areaIndex (2,4,8),false,(30649/62500)⟩, ⟨areaIndex (4,5,7),false,(588981/1000000)⟩, ⟨areaIndex (0,5,8),false,(570479/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[69, 33, 63, 43, 22],⟨areaIndex (2,4,8),true,(34497/200000)⟩⟩, .regular ⟨.polynomial 13,[64, 33, 63, 34, 23],⟨areaIndex (4,8,9),true,(20309/200000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 33, 6, 35, 12],⟨areaIndex (1,4,8),true,(127653/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 37, 56, 44, 19],⟨areaIndex (1,5,7),true,(110919/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 37, 67, 44, 13],⟨areaIndex (0,5,8),true,(21337/200000)⟩⟩, .regular ⟨.polynomial 17,[1, 68, 53, 69, 54, 11, 34],⟨areaIndex (5,7,8),true,(47289/500000)⟩⟩,
   .regular ⟨.polynomial 18,[53, 67, 45, 8, 49, 71, 23],⟨areaIndex (0,4,7),true,(124569/1000000)⟩⟩, .regular ⟨.polynomial 19,[76, 55, 6, 78, 70, 64, 31],⟨areaIndex (1,4,7),true,(60479/500000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 4, 47, 65, 54, 0, 24],⟨areaIndex (1,3,7),true,(55787/500000)⟩⟩, .regular ⟨.polynomial 21,[40, 14, 57, 52, 6, 50, 23],⟨areaIndex (1,4,7),true,(66979/500000)⟩⟩,
   .regular ⟨.polynomial 22,[63, 75, 74, 1, 82, 48, 39],⟨areaIndex (3,5,7),true,(4657/31250)⟩⟩, .regular ⟨.polynomial 23,[84, 42, 69, 71, 80, 59, 40],⟨areaIndex (2,7,8),true,(15561/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(15561/125000)⟩, ⟨areaIndex (3,5,7),true,(4657/31250)⟩, ⟨areaIndex (1,4,7),true,(66979/500000)⟩,
   ⟨areaIndex (1,3,7),true,(55787/500000)⟩, ⟨areaIndex (1,4,7),true,(60479/500000)⟩, ⟨areaIndex (0,4,7),true,(124569/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(47289/500000)⟩, ⟨areaIndex (0,5,8),true,(21337/200000)⟩, ⟨areaIndex (1,5,7),true,(110919/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(127653/1000000)⟩, ⟨areaIndex (4,8,9),true,(20309/200000)⟩, ⟨areaIndex (2,4,8),true,(34497/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[83, 77, 3],⟨areaIndex (0,1,3),true,(148787/500000)⟩⟩, .regular ⟨.polynomial 25,[15, 78, 58],⟨areaIndex (0,2,3),true,(355919/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 9, 47],⟨areaIndex (0,4,5),true,(58537/200000)⟩⟩, .regular ⟨.polynomial 27,[11, 63, 9],⟨areaIndex (1,5,8),true,(298497/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[32, 15, 49],⟨areaIndex (2,5,8),false,(596899/1000000)⟩⟩, .regular ⟨.polynomial 29,[58, 5, 11],⟨areaIndex (2,5,8),true,(156033/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (0,2,5),true,(58537/200000)⟩⟩, .regular ⟨.polynomial 31,[58],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[50, 11, 85, 91, 5, 73, 59],⟨areaIndex (4,5,7),true,(337159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[51, 12, 86, 92, 16, 5, 56],⟨areaIndex (5,7,8),true,(30729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[49, 70, 82, 93, 50, 33],⟨areaIndex (0,5,7),false,(113693/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[50, 71, 83, 94, 92, 81, 22],⟨areaIndex (2,4,7),true,(261729/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(261729/1000000)⟩, ⟨areaIndex (0,5,7),false,(113693/250000)⟩, ⟨areaIndex (5,7,8),true,(30729/250000)⟩,
   ⟨areaIndex (4,5,7),true,(337159/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(58537/200000)⟩,
   ⟨areaIndex (2,5,8),true,(156033/500000)⟩, ⟨areaIndex (2,5,8),false,(596899/1000000)⟩, ⟨areaIndex (1,5,8),true,(298497/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(58537/200000)⟩, ⟨areaIndex (0,2,3),true,(355919/1000000)⟩, ⟨areaIndex (0,1,3),true,(148787/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[51, 72, 84, 95, 24, 79, 61],⟨areaIndex (3,4,7),true,(142963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[52, 73, 85, 96, 87, 76, 23],⟨areaIndex (4,7,9),true,(87173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[52, 71, 91, 28, 89, 25, 63],⟨areaIndex (4,7,8),true,(51343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[49, 60, 22, 90, 14, 82, 81],⟨areaIndex (1,3,8),true,(252343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[50, 61, 23, 91, 100, 47],⟨areaIndex (1,5,8),false,(9983/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[51, 62, 24, 92, 15, 76, 75],⟨areaIndex (2,3,8),true,(40689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[52, 63, 25, 93, 95, 5, 19],⟨areaIndex (3,7,8),true,(106933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[52, 5, 90, 24, 104, 89, 87],⟨areaIndex (1,2,7),true,(50597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[51, 11, 28, 22, 51],⟨areaIndex (1,5,7),false,(391267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[4, 11, 81, 29, 34, 79, 3],⟨areaIndex (2,3,7),true,(166831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[50, 13, 75, 10, 103, 15],⟨areaIndex (0,2,7),true,(514/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[51, 14, 76, 11, 16, 20],⟨areaIndex (0,5,7),true,(145991/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(145991/1000000)⟩, ⟨areaIndex (0,2,7),true,(514/3125)⟩, ⟨areaIndex (2,3,7),true,(166831/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(391267/1000000)⟩, ⟨areaIndex (1,2,7),true,(50597/500000)⟩, ⟨areaIndex (3,7,8),true,(106933/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(40689/200000)⟩, ⟨areaIndex (1,5,8),false,(9983/15625)⟩, ⟨areaIndex (1,3,8),true,(252343/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(51343/500000)⟩, ⟨areaIndex (4,7,9),true,(87173/500000)⟩, ⟨areaIndex (3,4,7),true,(142963/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[52, 15, 77, 12, 41, 89],⟨areaIndex (1,5,7),true,(2961/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[53, 16, 78, 13, 53],⟨areaIndex (2,4,7),false,(17289/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[54, 17, 79, 14, 54],⟨areaIndex (2,5,7),false,(32937/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[55, 18, 80, 15, 55],⟨areaIndex (4,5,7),false,(101531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[56, 73, 22, 39, 21, 25],⟨areaIndex (0,5,8),true,(5499/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[24, 19, 29, 82, 114, 113, 111],⟨areaIndex (0,1,7),true,(121979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[55, 75, 77, 79, 107, 35, 6],⟨areaIndex (0,7,8),true,(107423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 21, 16, 76, 65, 20],⟨areaIndex (0,5,8),false,(548191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 22, 17, 77, 102, 49, 12],⟨areaIndex (1,2,8),true,(120011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[5, 23, 18, 78, 98, 35],⟨areaIndex (1,4,8),true,(164919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[6, 24, 19, 79, 65, 13],⟨areaIndex (1,5,8),false,(601639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[7, 25, 20, 80, 94, 93, 13],⟨areaIndex (2,3,8),true,(103561/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(103561/500000)⟩, ⟨areaIndex (1,5,8),false,(601639/1000000)⟩, ⟨areaIndex (1,4,8),true,(164919/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(120011/1000000)⟩, ⟨areaIndex (0,5,8),false,(548191/1000000)⟩, ⟨areaIndex (0,7,8),true,(107423/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(121979/1000000)⟩, ⟨areaIndex (0,5,8),true,(5499/40000)⟩, ⟨areaIndex (4,5,7),false,(101531/200000)⟩,
   ⟨areaIndex (2,5,7),false,(32937/125000)⟩, ⟨areaIndex (2,4,7),false,(17289/40000)⟩, ⟨areaIndex (1,5,7),true,(2961/25000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[8, 26, 21, 81, 64, 9],⟨areaIndex (2,5,8),false,(72279/125000)⟩⟩, .support 32 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1408969/1000000)⟩ [9, 26] ⟨areaIndex (0,4,5),false,(149921/200000)⟩,
   .regular ⟨.polynomial 33,[98, 23],⟨areaIndex (1,4,5),true,(87817/125000)⟩⟩, .regular ⟨.polynomial 34,[39, 24],⟨areaIndex (2,4,5),true,(91753/125000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 9, 100],⟨areaIndex (0,1,8),true,(161201/500000)⟩⟩, .regular ⟨.polynomial 36,[18, 118, 19],⟨areaIndex (0,2,3),true,(424311/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[117, 13, 87],⟨areaIndex (0,4,5),true,(12939/40000)⟩⟩, .regular ⟨.polynomial 37,[18, 103, 33],⟨areaIndex (1,5,8),true,(83589/250000)⟩⟩,
   .regular ⟨.polynomial 38,[97, 44, 34],⟨areaIndex (2,5,8),true,(85101/250000)⟩⟩, .regular ⟨.polynomial 5,[126, 122, 22, 57, 83],⟨areaIndex (0,4,7),true,(28801/200000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 106, 12, 21, 11],⟨areaIndex (1,4,7),true,(70531/500000)⟩⟩, .regular ⟨.polynomial 39,[132, 103, 5, 115, 82],⟨areaIndex (1,2,3),true,(97373/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(97373/1000000)⟩, ⟨areaIndex (1,4,7),true,(70531/500000)⟩, ⟨areaIndex (0,4,7),true,(28801/200000)⟩,
   ⟨areaIndex (2,5,8),true,(85101/250000)⟩, ⟨areaIndex (1,5,8),true,(83589/250000)⟩, ⟨areaIndex (0,4,5),true,(12939/40000)⟩,
   ⟨areaIndex (0,2,3),true,(424311/1000000)⟩, ⟨areaIndex (0,1,8),true,(161201/500000)⟩, ⟨areaIndex (2,4,5),true,(91753/125000)⟩,
   ⟨areaIndex (1,4,5),true,(87817/125000)⟩, ⟨areaIndex (0,4,5),false,(149921/200000)⟩, ⟨areaIndex (2,5,8),false,(72279/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[133, 8, 41, 118, 85],⟨areaIndex (1,2,5),true,(136951/1000000)⟩⟩, .regular ⟨.polynomial 41,[42, 64, 128, 9, 86],⟨areaIndex (2,5,9),true,(125839/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[109, 0, 106, 10, 42],⟨areaIndex (2,4,9),true,(59349/500000)⟩⟩, .regular ⟨.polynomial 11,[132, 102, 8, 110, 79],⟨areaIndex (0,3,4),true,(278573/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 37, 5, 97, 24],⟨areaIndex (1,4,8),true,(167947/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 38, 41, 98, 25],⟨areaIndex (2,4,8),true,(98211/500000)⟩⟩,
   .regular ⟨.polynomial 44,[47, 45, 11, 107, 82],⟨areaIndex (0,5,7),true,(2333/15625)⟩⟩, .regular ⟨.polynomial 45,[48, 100, 12, 10, 83],⟨areaIndex (0,5,8),true,(79623/500000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 47, 17, 109, 84],⟨areaIndex (1,5,7),true,(16163/125000)⟩⟩, .regular ⟨.polynomial 17,[0, 132, 117, 14, 13, 11, 98],⟨areaIndex (5,7,8),true,(15653/125000)⟩⟩,
   .regular ⟨.polynomial 46,[105, 35, 13, 135, 22, 3, 50],⟨areaIndex (0,7,8),true,(6751/62500)⟩⟩, .regular ⟨.polynomial 47,[17, 119, 136, 26, 36, 43, 98],⟨areaIndex (2,3,7),true,(84909/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(84909/500000)⟩, ⟨areaIndex (0,7,8),true,(6751/62500)⟩, ⟨areaIndex (5,7,8),true,(15653/125000)⟩,
   ⟨areaIndex (1,5,7),true,(16163/125000)⟩, ⟨areaIndex (0,5,8),true,(79623/500000)⟩, ⟨areaIndex (0,5,7),true,(2333/15625)⟩,
   ⟨areaIndex (2,4,8),true,(98211/500000)⟩, ⟨areaIndex (1,4,8),true,(167947/1000000)⟩, ⟨areaIndex (0,3,4),true,(278573/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(59349/500000)⟩, ⟨areaIndex (2,5,9),true,(125839/1000000)⟩, ⟨areaIndex (1,2,5),true,(136951/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[120, 53, 1, 11, 19, 113, 23],⟨areaIndex (0,1,7),true,(12451/100000)⟩⟩, .regular ⟨.polynomial 49,[9, 114, 48, 54, 138, 21, 53],⟨areaIndex (0,4,7),true,(188647/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 17, 47, 55, 137, 115, 90],⟨areaIndex (0,7,8),true,(119343/1000000)⟩⟩, .regular ⟨.polynomial 51,[44, 14, 123, 121, 47, 116, 26],⟨areaIndex (1,3,7),true,(8691/62500)⟩⟩,
   .regular ⟨.polynomial 21,[49, 15, 124, 24, 11, 117, 27],⟨areaIndex (1,4,7),true,(169389/1000000)⟩⟩, .regular ⟨.polynomial 52,[25, 142, 22, 5, 58, 52, 102],⟨areaIndex (3,5,7),true,(1531/8000)⟩⟩,
   .regular ⟨.polynomial 23,[151, 51, 136, 3, 147, 126, 107],⟨areaIndex (2,7,8),true,(131961/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 144, 3],⟨areaIndex (0,1,3),true,(178283/500000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 6, 3],⟨areaIndex (0,1,4),true,(241273/500000)⟩⟩, .regular ⟨.polynomial 25,[46, 146, 9],⟨areaIndex (0,2,3),true,(213649/500000)⟩⟩,
   .regular ⟨.polynomial 26,[145, 14, 115],⟨areaIndex (0,4,5),true,(172623/500000)⟩⟩, .regular ⟨.polynomial 54,[103, 6, 45],⟨areaIndex (1,2,4),false,(712589/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(712589/1000000)⟩, ⟨areaIndex (0,4,5),true,(172623/500000)⟩, ⟨areaIndex (0,2,3),true,(213649/500000)⟩,
   ⟨areaIndex (0,1,4),true,(241273/500000)⟩, ⟨areaIndex (0,1,3),true,(178283/500000)⟩, ⟨areaIndex (2,7,8),true,(131961/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(1531/8000)⟩, ⟨areaIndex (1,4,7),true,(169389/1000000)⟩, ⟨areaIndex (1,3,7),true,(8691/62500)⟩,
   ⟨areaIndex (0,7,8),true,(119343/1000000)⟩, ⟨areaIndex (0,4,7),true,(188647/1000000)⟩, ⟨areaIndex (0,1,7),true,(12451/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[15, 132, 14],⟨areaIndex (1,5,8),true,(43441/125000)⟩⟩, .regular ⟨.polynomial 29,[126, 6, 15],⟨areaIndex (2,5,8),true,(70037/200000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (0,2,5),true,(172623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[117, 11, 152, 14, 19, 2, 122],⟨areaIndex (5,7,8),true,(70333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[117, 11, 14, 15, 6, 28, 135],⟨areaIndex (2,3,7),true,(181861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[116, 137, 14, 16, 117, 45],⟨areaIndex (0,5,7),false,(218067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[117, 138, 15, 17, 159, 148, 24],⟨areaIndex (2,4,7),true,(267351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[118, 139, 16, 18, 27, 146, 128],⟨areaIndex (3,4,7),true,(74833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[118, 3, 157, 57, 9, 40, 131],⟨areaIndex (4,5,7),true,(2189/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[119, 4, 158, 58, 156, 27, 130],⟨areaIndex (4,7,8),true,(105603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[44, 127, 26, 157, 14, 149, 148],⟨areaIndex (1,3,8),true,(260087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[114, 2, 26, 18, 114],⟨areaIndex (1,5,7),false,(68551/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(68551/200000)⟩, ⟨areaIndex (1,3,8),true,(260087/1000000)⟩, ⟨areaIndex (4,7,8),true,(105603/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(2189/6250)⟩, ⟨areaIndex (3,4,7),true,(74833/500000)⟩, ⟨areaIndex (2,4,7),true,(267351/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(218067/500000)⟩, ⟨areaIndex (2,3,7),true,(181861/1000000)⟩, ⟨areaIndex (5,7,8),true,(70333/500000)⟩,
   ⟨areaIndex (0,2,5),true,(172623/500000)⟩, ⟨areaIndex (2,5,8),true,(70037/200000)⟩, ⟨areaIndex (1,5,8),true,(43441/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[112, 3, 137, 5, 169, 15, 168],⟨areaIndex (0,1,7),true,(4219/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[113, 4, 138, 6, 166, 10],⟨areaIndex (0,2,7),true,(91341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[114, 5, 139, 7, 37, 47],⟨areaIndex (1,5,7),true,(131381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[115, 6, 140, 8, 115],⟨areaIndex (2,4,7),false,(52393/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[116, 7, 141, 9, 116],⟨areaIndex (4,5,7),false,(502033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[117, 134, 15, 35, 14, 18],⟨areaIndex (0,5,8),true,(11089/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 14, 8, 135, 160, 41, 70],⟨areaIndex (1,2,8),true,(64037/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[2, 15, 9, 136, 122, 7],⟨areaIndex (1,5,8),false,(292361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[3, 16, 10, 137, 52, 13],⟨areaIndex (2,4,8),true,(25491/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,7, true⟩,[4, 17, 11, 138, 4],⟨areaIndex (5,7,8),false,(30343/100000)⟩⟩,
   .support 32 ⟨areaIndex (0,4,5), areaIndex (0,5,7), areaIndex (4,5,7), (1408969/1000000)⟩ [5, 16] ⟨areaIndex (0,4,5),false,(727101/1000000)⟩, .regular ⟨.polynomial 33,[155, 13],⟨areaIndex (1,4,5),true,(705453/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(705453/1000000)⟩, ⟨areaIndex (0,4,5),false,(727101/1000000)⟩, ⟨areaIndex (5,7,8),false,(30343/100000)⟩,
   ⟨areaIndex (2,4,8),true,(25491/125000)⟩, ⟨areaIndex (1,5,8),false,(292361/500000)⟩, ⟨areaIndex (1,2,8),true,(64037/500000)⟩,
   ⟨areaIndex (0,5,8),true,(11089/62500)⟩, ⟨areaIndex (4,5,7),false,(502033/1000000)⟩, ⟨areaIndex (2,4,7),false,(52393/125000)⟩,
   ⟨areaIndex (1,5,7),true,(131381/1000000)⟩, ⟨areaIndex (0,2,7),true,(91341/500000)⟩, ⟨areaIndex (0,1,7),true,(4219/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[29, 14],⟨areaIndex (2,4,5),true,(372207/500000)⟩⟩, .regular ⟨.polynomial 55,[12, 35, 32],⟨areaIndex (0,1,4),true,(123261/250000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 175, 21],⟨areaIndex (0,2,3),true,(457543/1000000)⟩⟩, .regular ⟨.polynomial 0,[174, 9, 144],⟨areaIndex (0,4,5),true,(11357/31250)⟩⟩,
   .regular ⟨.polynomial 37,[13, 160, 24],⟨areaIndex (1,5,8),true,(365047/1000000)⟩⟩, .regular ⟨.polynomial 56,[24, 154, 35],⟨areaIndex (2,3,5),true,(116559/250000)⟩⟩,
   .regular ⟨.polynomial 2,[130, 9, 147],⟨areaIndex (2,5,8),false,(35341/62500)⟩⟩, .regular ⟨.polynomial 38,[156, 36, 27],⟨areaIndex (2,5,8),true,(365627/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[189, 160, 5, 172, 139],⟨areaIndex (1,2,3),true,(103629/1000000)⟩⟩, .regular ⟨.polynomial 40,[190, 8, 30, 175, 142],⟨areaIndex (1,2,5),true,(2969/20000)⟩⟩,
   .regular ⟨.polynomial 57,[191, 55, 187, 174, 34],⟨areaIndex (0,2,9),true,(21409/200000)⟩⟩, .regular ⟨.polynomial 41,[32, 56, 0, 10, 144],⟨areaIndex (2,5,9),true,(139921/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(139921/1000000)⟩, ⟨areaIndex (0,2,9),true,(21409/200000)⟩, ⟨areaIndex (1,2,5),true,(2969/20000)⟩,
   ⟨areaIndex (1,2,3),true,(103629/1000000)⟩, ⟨areaIndex (2,5,8),true,(365627/1000000)⟩, ⟨areaIndex (2,5,8),false,(35341/62500)⟩,
   ⟨areaIndex (2,3,5),true,(116559/250000)⟩, ⟨areaIndex (1,5,8),true,(365047/1000000)⟩, ⟨areaIndex (0,4,5),true,(11357/31250)⟩,
   ⟨areaIndex (0,2,3),true,(457543/1000000)⟩, ⟨areaIndex (0,1,4),true,(123261/250000)⟩, ⟨areaIndex (2,4,5),true,(372207/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[167, 0, 164, 11, 100],⟨areaIndex (2,4,9),true,(61363/500000)⟩⟩, .regular ⟨.polynomial 11,[190, 160, 9, 168, 137],⟨areaIndex (0,3,4),true,(71237/250000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 28, 45, 155, 21],⟨areaIndex (1,4,8),true,(179771/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 29, 32, 156, 22],⟨areaIndex (2,4,8),true,(206113/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[37, 31, 12, 165, 140],⟨areaIndex (0,5,7),true,(89703/500000)⟩⟩, .regular ⟨.polynomial 45,[38, 158, 13, 9, 141],⟨areaIndex (0,5,8),true,(191313/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 33, 18, 167, 142],⟨areaIndex (1,5,7),true,(68183/500000)⟩⟩, .regular ⟨.polynomial 58,[31, 27, 50, 168, 34],⟨areaIndex (1,2,7),false,(365209/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[183, 30, 36, 201, 51, 17, 153],⟨areaIndex (1,3,7),true,(149643/1000000)⟩⟩, .regular ⟨.polynomial 60,[97, 192, 177, 198, 26, 55, 158],⟨areaIndex (2,7,8),true,(68547/500000)⟩⟩,
   .regular ⟨.polynomial 61,[1, 193, 178, 8, 35, 56, 159],⟨areaIndex (3,7,8),true,(31037/250000)⟩⟩, .regular ⟨.polynomial 17,[4, 194, 179, 19, 18, 57, 160],⟨areaIndex (5,7,8),true,(5001/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(5001/31250)⟩, ⟨areaIndex (3,7,8),true,(31037/250000)⟩, ⟨areaIndex (2,7,8),true,(68547/500000)⟩,
   ⟨areaIndex (1,3,7),true,(149643/1000000)⟩, ⟨areaIndex (1,2,7),false,(365209/1000000)⟩, ⟨areaIndex (1,5,7),true,(68183/500000)⟩,
   ⟨areaIndex (0,5,8),true,(191313/1000000)⟩, ⟨areaIndex (0,5,7),true,(89703/500000)⟩, ⟨areaIndex (2,4,8),true,(206113/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(179771/1000000)⟩, ⟨areaIndex (0,3,4),true,(71237/250000)⟩, ⟨areaIndex (2,4,9),true,(61363/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[179, 7, 171, 34, 23, 197, 112],⟨areaIndex (0,4,7),true,(100477/500000)⟩⟩, .regular ⟨.polynomial 47,[22, 181, 198, 30, 35, 38, 160],⟨areaIndex (2,3,7),true,(187971/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[24, 175, 57, 47, 1, 16, 150],⟨areaIndex (0,1,7),true,(6223/40000)⟩⟩, .regular ⟨.polynomial 49,[13, 176, 43, 48, 200, 26, 115],⟨areaIndex (0,4,7),true,(204441/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 20, 42, 49, 199, 177, 152],⟨areaIndex (0,7,8),true,(138983/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 19, 185, 23, 42, 178, 22],⟨areaIndex (1,3,7),true,(3041/20000)⟩⟩,
   .regular ⟨.polynomial 21,[44, 20, 186, 29, 15, 179, 23],⟨areaIndex (1,4,7),true,(179723/1000000)⟩⟩, .regular ⟨.polynomial 52,[30, 204, 27, 5, 52, 47, 164],⟨areaIndex (3,5,7),true,(219409/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 205, 2],⟨areaIndex (0,1,3),true,(641/1600)⟩⟩, .regular ⟨.polynomial 53,[6, 5, 2],⟨areaIndex (0,1,4),true,(539739/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[44, 207, 8],⟨areaIndex (0,2,3),true,(463653/1000000)⟩⟩, .regular ⟨.polynomial 26,[206, 17, 176],⟨areaIndex (0,4,5),true,(377313/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(377313/1000000)⟩, ⟨areaIndex (0,2,3),true,(463653/1000000)⟩, ⟨areaIndex (0,1,4),true,(539739/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(641/1600)⟩, ⟨areaIndex (3,5,7),true,(219409/1000000)⟩, ⟨areaIndex (1,4,7),true,(179723/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(3041/20000)⟩, ⟨areaIndex (0,7,8),true,(138983/1000000)⟩, ⟨areaIndex (0,4,7),true,(204441/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(6223/40000)⟩, ⟨areaIndex (2,3,7),true,(187971/1000000)⟩, ⟨areaIndex (0,4,7),true,(100477/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[16, 5, 44],⟨areaIndex (1,2,4),false,(60463/100000)⟩⟩, .regular ⟨.polynomial 63,[7, 18, 5],⟨areaIndex (1,3,5),true,(20313/40000)⟩⟩,
   .regular ⟨.polynomial 28,[162, 22, 179],⟨areaIndex (2,5,8),false,(563271/1000000)⟩⟩, .regular ⟨.polynomial 29,[188, 17, 15],⟨areaIndex (2,5,8),true,(195063/500000)⟩⟩,
   .support 64 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [42, 58] ⟨areaIndex (0,5,8),false,(528927/1000000)⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (0,2,5),true,(377313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[179, 11, 14, 15, 7, 33, 197],⟨areaIndex (2,3,7),true,(200737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[178, 199, 14, 16, 179, 2],⟨areaIndex (0,5,7),false,(105533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[179, 200, 15, 17, 224, 48],⟨areaIndex (1,5,7),false,(39843/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[180, 201, 16, 18, 222, 211, 29],⟨areaIndex (2,4,7),true,(271627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[181, 202, 17, 19, 4, 36, 7],⟨areaIndex (2,5,7),false,(13731/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[182, 203, 18, 20, 33, 210, 192],⟨areaIndex (3,4,7),true,(4839/31250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4839/31250)⟩, ⟨areaIndex (2,5,7),false,(13731/62500)⟩, ⟨areaIndex (2,4,7),true,(271627/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(39843/125000)⟩, ⟨areaIndex (0,5,7),false,(105533/250000)⟩, ⟨areaIndex (2,3,7),true,(200737/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(377313/1000000)⟩, ⟨areaIndex (0,5,8),false,(528927/1000000)⟩, ⟨areaIndex (2,5,8),true,(195063/500000)⟩,
   ⟨areaIndex (2,5,8),false,(563271/1000000)⟩, ⟨areaIndex (1,3,5),true,(20313/40000)⟩, ⟨areaIndex (1,2,4),false,(60463/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[182, 5, 221, 58, 12, 47, 195],⟨areaIndex (4,5,7),true,(18079/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[183, 6, 222, 59, 220, 33, 194],⟨areaIndex (4,7,8),true,(3337/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[51, 191, 32, 221, 17, 213, 12],⟨areaIndex (1,3,8),true,(269483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[175, 2, 200, 5, 228, 9],⟨areaIndex (0,2,7),true,(97247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[176, 3, 201, 6, 42, 52],⟨areaIndex (1,5,7),true,(69159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[177, 4, 202, 7, 177],⟨areaIndex (2,4,7),false,(101951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[178, 5, 203, 8, 178],⟨areaIndex (4,5,7),false,(497757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[179, 196, 15, 39, 13, 19],⟨areaIndex (0,5,8),true,(105689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 32, 6, 197, 222, 46, 132],⟨areaIndex (1,2,8),true,(26709/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[2, 33, 7, 198, 181, 10],⟨areaIndex (2,5,8),false,(278649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,7, true⟩,[3, 34, 8, 199, 3],⟨areaIndex (5,7,8),false,(297973/1000000)⟩⟩, .regular ⟨.polynomial 33,[215, 9],⟨areaIndex (1,4,5),true,(353317/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(353317/500000)⟩, ⟨areaIndex (5,7,8),false,(297973/1000000)⟩, ⟨areaIndex (2,5,8),false,(278649/500000)⟩,
   ⟨areaIndex (1,2,8),true,(26709/200000)⟩, ⟨areaIndex (0,5,8),true,(105689/500000)⟩, ⟨areaIndex (4,5,7),false,(497757/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(101951/250000)⟩, ⟨areaIndex (1,5,7),true,(69159/500000)⟩, ⟨areaIndex (0,2,7),true,(97247/500000)⟩,
   ⟨areaIndex (1,3,8),true,(269483/1000000)⟩, ⟨areaIndex (4,7,8),true,(3337/31250)⟩, ⟨areaIndex (4,5,7),true,(18079/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[38, 10],⟨areaIndex (2,4,5),true,(93841/125000)⟩⟩, .regular ⟨.polynomial 36,[9, 234, 18],⟨areaIndex (0,2,3),true,(488231/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[233, 6, 203],⟨areaIndex (0,4,5),true,(198689/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 219, 39],⟨areaIndex (1,5,8),true,(7827/20000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 213, 32],⟨areaIndex (2,3,5),true,(256573/500000)⟩⟩, .regular ⟨.polynomial 39,[246, 217, 3, 229, 196],⟨areaIndex (1,2,3),true,(21881/200000)⟩⟩,
   .regular ⟨.polynomial 40,[247, 5, 24, 232, 199],⟨areaIndex (1,2,5),true,(155463/1000000)⟩⟩, .regular ⟨.polynomial 57,[248, 54, 244, 231, 30],⟨areaIndex (0,2,9),true,(63389/500000)⟩⟩,
   .regular ⟨.polynomial 65,[201, 156, 26, 223, 7],⟨areaIndex (0,2,3),false,(75907/100000)⟩⟩, .regular ⟨.polynomial 41,[27, 56, 1, 8, 202],⟨areaIndex (2,5,9),true,(164059/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[225, 0, 222, 9, 158],⟨areaIndex (2,4,9),true,(32037/250000)⟩⟩, .regular ⟨.polynomial 11,[248, 218, 8, 226, 195],⟨areaIndex (0,3,4),true,(290367/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(290367/1000000)⟩, ⟨areaIndex (2,4,9),true,(32037/250000)⟩, ⟨areaIndex (2,5,9),true,(164059/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(75907/100000)⟩, ⟨areaIndex (0,2,9),true,(63389/500000)⟩, ⟨areaIndex (1,2,5),true,(155463/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21881/200000)⟩, ⟨areaIndex (2,3,5),true,(256573/500000)⟩, ⟨areaIndex (1,5,8),true,(7827/20000)⟩,
   ⟨areaIndex (0,4,5),true,(198689/500000)⟩, ⟨areaIndex (0,2,3),true,(488231/1000000)⟩, ⟨areaIndex (2,4,5),true,(93841/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[12, 22, 41, 213, 17],⟨areaIndex (1,4,8),true,(185173/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 23, 27, 214, 18],⟨areaIndex (2,4,8),true,(52951/250000)⟩⟩,
   .regular ⟨.polynomial 44,[32, 25, 11, 223, 198],⟨areaIndex (0,5,7),true,(201053/1000000)⟩⟩, .regular ⟨.polynomial 45,[33, 216, 12, 35, 199],⟨areaIndex (0,5,8),true,(44091/200000)⟩⟩,
   .regular ⟨.polynomial 58,[31, 22, 45, 225, 27],⟨areaIndex (1,2,7),false,(313267/1000000)⟩⟩, .regular ⟨.polynomial 59,[240, 25, 29, 258, 46, 15, 210],⟨areaIndex (1,3,7),true,(82451/500000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 50, 227, 44, 154, 15, 211],⟨areaIndex (1,5,7),true,(141689/1000000)⟩⟩, .regular ⟨.polynomial 60,[155, 250, 235, 256, 22, 51, 216],⟨areaIndex (2,7,8),true,(35363/250000)⟩⟩,
   .regular ⟨.polynomial 61,[2, 251, 236, 8, 29, 52, 217],⟨areaIndex (3,7,8),true,(6759/50000)⟩⟩, .regular ⟨.polynomial 17,[2, 252, 237, 18, 17, 53, 218],⟨areaIndex (5,7,8),true,(2257/12500)⟩⟩,
   .regular ⟨.polynomial 18,[237, 7, 229, 30, 21, 255, 170],⟨areaIndex (0,4,7),true,(210471/1000000)⟩⟩, .regular ⟨.polynomial 47,[21, 239, 256, 26, 31, 32, 218],⟨areaIndex (2,3,7),true,(203201/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(203201/1000000)⟩, ⟨areaIndex (0,4,7),true,(210471/1000000)⟩, ⟨areaIndex (5,7,8),true,(2257/12500)⟩,
   ⟨areaIndex (3,7,8),true,(6759/50000)⟩, ⟨areaIndex (2,7,8),true,(35363/250000)⟩, ⟨areaIndex (1,5,7),true,(141689/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(82451/500000)⟩, ⟨areaIndex (1,2,7),false,(313267/1000000)⟩, ⟨areaIndex (0,5,8),true,(44091/200000)⟩,
   ⟨areaIndex (0,5,7),true,(201053/1000000)⟩, ⟨areaIndex (2,4,8),true,(52951/250000)⟩, ⟨areaIndex (1,4,8),true,(185173/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 62,[50, 233, 53, 42, 1, 17, 208],⟨areaIndex (0,1,7),true,(8739/50000)⟩⟩, .regular ⟨.polynomial 49,[13, 234, 37, 43, 258, 24, 173],⟨areaIndex (0,4,7),true,(215323/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 46, 36, 44, 257, 235, 210],⟨areaIndex (0,7,8),true,(154157/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 20, 243, 22, 36, 236, 29],⟨areaIndex (1,3,7),true,(21039/125000)⟩⟩,
   .regular ⟨.polynomial 21,[38, 21, 244, 27, 15, 237, 30],⟨areaIndex (1,4,7),true,(11623/62500)⟩⟩, .regular ⟨.polynomial 52,[28, 262, 26, 5, 47, 41, 222],⟨areaIndex (3,5,7),true,(242341/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 263, 2],⟨areaIndex (0,1,3),true,(109023/250000)⟩⟩, .regular ⟨.polynomial 53,[6, 5, 2],⟨areaIndex (0,1,4),true,(576071/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[40, 265, 8],⟨areaIndex (0,2,3),true,(98139/200000)⟩⟩, .regular ⟨.polynomial 67,[7, 49, 38],⟨areaIndex (0,4,5),false,(352283/500000)⟩⟩,
   .regular ⟨.polynomial 26,[265, 18, 235],⟨areaIndex (0,4,5),true,(81291/200000)⟩⟩, .regular ⟨.polynomial 54,[18, 6, 41],⟨areaIndex (1,2,4),false,(535103/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(535103/1000000)⟩, ⟨areaIndex (0,4,5),true,(81291/200000)⟩, ⟨areaIndex (0,4,5),false,(352283/500000)⟩,
   ⟨areaIndex (0,2,3),true,(98139/200000)⟩, ⟨areaIndex (0,1,4),true,(576071/1000000)⟩, ⟨areaIndex (0,1,3),true,(109023/250000)⟩,
   ⟨areaIndex (3,5,7),true,(242341/1000000)⟩, ⟨areaIndex (1,4,7),true,(11623/62500)⟩, ⟨areaIndex (1,3,7),true,(21039/125000)⟩,
   ⟨areaIndex (0,7,8),true,(154157/1000000)⟩, ⟨areaIndex (0,4,7),true,(215323/1000000)⟩, ⟨areaIndex (0,1,7),true,(8739/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 63,[8, 17, 6],⟨areaIndex (1,3,5),true,(276171/500000)⟩⟩, .regular ⟨.polynomial 29,[246, 17, 15],⟨areaIndex (2,5,8),true,(103753/250000)⟩⟩,
   .regular ⟨.polynomial 68,[239, 48, 16],⟨areaIndex (4,5,7),true,(47543/125000)⟩⟩, .support 64 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [40, 55] ⟨areaIndex (0,5,8),false,(507311/1000000)⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (0,2,5),true,(81291/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[238, 12, 15, 16, 282, 234],⟨areaIndex (0,2,7),false,(177231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[239, 13, 16, 17, 9, 36, 257],⟨areaIndex (2,3,7),true,(6707/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[238, 259, 16, 18, 239, 3],⟨areaIndex (0,5,7),false,(408603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[239, 260, 17, 19, 281, 270, 30],⟨areaIndex (2,4,7),true,(34341/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[240, 261, 18, 20, 4, 38, 47],⟨areaIndex (2,5,7),false,(47387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[241, 262, 19, 21, 34, 269, 251],⟨areaIndex (3,4,7),true,(79469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[38, 4, 280, 55, 278, 33, 252],⟨areaIndex (4,7,8),true,(21511/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(21511/200000)⟩, ⟨areaIndex (3,4,7),true,(79469/500000)⟩, ⟨areaIndex (2,5,7),false,(47387/250000)⟩,
   ⟨areaIndex (2,4,7),true,(34341/125000)⟩, ⟨areaIndex (0,5,7),false,(408603/1000000)⟩, ⟨areaIndex (2,3,7),true,(6707/31250)⟩,
   ⟨areaIndex (0,2,7),false,(177231/500000)⟩, ⟨areaIndex (0,2,5),true,(81291/200000)⟩, ⟨areaIndex (0,5,8),false,(507311/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(47543/125000)⟩, ⟨areaIndex (2,5,8),true,(103753/250000)⟩, ⟨areaIndex (1,3,5),true,(276171/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[14, 249, 32, 279, 17, 271, 11],⟨areaIndex (1,3,8),true,(282071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[236, 10, 30, 20, 236],⟨areaIndex (1,5,7),false,(37009/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[234, 11, 259, 5, 287, 9],⟨areaIndex (0,2,7),true,(41027/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[235, 12, 260, 6, 44, 51],⟨areaIndex (1,5,7),true,(2262/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[236, 13, 261, 7, 236],⟨areaIndex (2,4,7),false,(4863/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[237, 14, 262, 8, 237],⟨areaIndex (4,5,7),false,(7729/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[238, 255, 16, 40, 13, 19],⟨areaIndex (0,5,8),true,(239433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 33, 7, 256, 281, 48, 191],⟨areaIndex (1,2,8),true,(138213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[2, 34, 8, 257, 243, 6],⟨areaIndex (1,5,8),false,(568401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[3, 35, 9, 258, 241, 11],⟨areaIndex (2,5,8),false,(548373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,7, true⟩,[4, 36, 10, 259, 4],⟨areaIndex (5,7,8),false,(294101/1000000)⟩⟩, .regular ⟨.polynomial 34,[39, 11],⟨areaIndex (2,4,5),true,(755857/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(755857/1000000)⟩, ⟨areaIndex (5,7,8),false,(294101/1000000)⟩, ⟨areaIndex (2,5,8),false,(548373/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(568401/1000000)⟩, ⟨areaIndex (1,2,8),true,(138213/1000000)⟩, ⟨areaIndex (0,5,8),true,(239433/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(7729/15625)⟩, ⟨areaIndex (2,4,7),false,(4863/12500)⟩, ⟨areaIndex (1,5,7),true,(2262/15625)⟩,
   ⟨areaIndex (0,2,7),true,(41027/200000)⟩, ⟨areaIndex (1,5,7),false,(37009/125000)⟩, ⟨areaIndex (1,3,8),true,(282071/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[9, 293, 17],⟨areaIndex (0,2,3),true,(512759/1000000)⟩⟩, .regular ⟨.polynomial 0,[292, 6, 262],⟨areaIndex (0,4,5),true,(425433/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[33, 10, 23],⟨areaIndex (1,4,5),true,(17777/25000)⟩⟩, .regular ⟨.polynomial 37,[11, 279, 41],⟨areaIndex (1,5,8),true,(52291/125000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 273, 34],⟨areaIndex (2,3,5),true,(109993/200000)⟩⟩, .regular ⟨.polynomial 70,[266, 17, 43],⟨areaIndex (4,5,7),true,(76223/200000)⟩⟩,
   .regular ⟨.polynomial 39,[307, 278, 5, 290, 257],⟨areaIndex (1,2,3),true,(57011/500000)⟩⟩, .regular ⟨.polynomial 40,[308, 7, 26, 293, 260],⟨areaIndex (1,2,5),true,(16177/100000)⟩⟩,
   .regular ⟨.polynomial 57,[309, 57, 305, 292, 32],⟨areaIndex (0,2,9),true,(144193/1000000)⟩⟩, .regular ⟨.polynomial 65,[262, 217, 28, 284, 9],⟨areaIndex (0,2,3),false,(748613/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[29, 59, 1, 10, 263],⟨areaIndex (2,5,9),true,(186779/1000000)⟩⟩, .regular ⟨.polynomial 42,[286, 0, 283, 11, 219],⟨areaIndex (2,4,9),true,(66573/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(66573/500000)⟩, ⟨areaIndex (2,5,9),true,(186779/1000000)⟩, ⟨areaIndex (0,2,3),false,(748613/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(144193/1000000)⟩, ⟨areaIndex (1,2,5),true,(16177/100000)⟩, ⟨areaIndex (1,2,3),true,(57011/500000)⟩,
   ⟨areaIndex (4,5,7),true,(76223/200000)⟩, ⟨areaIndex (2,3,5),true,(109993/200000)⟩, ⟨areaIndex (1,5,8),true,(52291/125000)⟩,
   ⟨areaIndex (1,4,5),true,(17777/25000)⟩, ⟨areaIndex (0,4,5),true,(425433/1000000)⟩, ⟨areaIndex (0,2,3),true,(512759/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 11,[309, 279, 10, 287, 256],⟨areaIndex (0,3,4),true,(73711/250000)⟩⟩, .regular ⟨.polynomial 14,[10, 25, 44, 274, 19],⟨areaIndex (1,4,8),true,(23697/125000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 26, 29, 275, 20],⟨areaIndex (2,4,8),true,(27/125)⟩⟩, .regular ⟨.polynomial 44,[34, 9, 13, 284, 259],⟨areaIndex (0,5,7),true,(7047/31250)⟩⟩,
   .regular ⟨.polynomial 45,[35, 277, 14, 38, 260],⟨areaIndex (0,5,8),true,(124283/500000)⟩⟩, .regular ⟨.polynomial 59,[300, 26, 30, 318, 48, 16, 270],⟨areaIndex (1,3,7),true,(176709/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[10, 52, 287, 46, 214, 16, 271],⟨areaIndex (1,5,7),true,(38109/250000)⟩⟩, .regular ⟨.polynomial 60,[215, 310, 295, 316, 23, 53, 276],⟨areaIndex (2,7,8),true,(144863/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[2, 311, 296, 7, 31, 54, 277],⟨areaIndex (3,7,8),true,(145111/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 312, 297, 19, 17, 55, 278],⟨areaIndex (5,7,8),true,(39907/200000)⟩⟩,
   .regular ⟨.polynomial 18,[297, 6, 289, 31, 22, 315, 230],⟨areaIndex (0,4,7),true,(219917/1000000)⟩⟩, .regular ⟨.polynomial 47,[22, 299, 316, 27, 32, 34, 278],⟨areaIndex (2,3,7),true,(54563/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(54563/250000)⟩, ⟨areaIndex (0,4,7),true,(219917/1000000)⟩, ⟨areaIndex (5,7,8),true,(39907/200000)⟩,
   ⟨areaIndex (3,7,8),true,(145111/1000000)⟩, ⟨areaIndex (2,7,8),true,(144863/1000000)⟩, ⟨areaIndex (1,5,7),true,(38109/250000)⟩,
   ⟨areaIndex (1,3,7),true,(176709/1000000)⟩, ⟨areaIndex (0,5,8),true,(124283/500000)⟩, ⟨areaIndex (0,5,7),true,(7047/31250)⟩,
   ⟨areaIndex (2,4,8),true,(27/125)⟩, ⟨areaIndex (1,4,8),true,(23697/125000)⟩, ⟨areaIndex (0,3,4),true,(73711/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 71,[31, 27, 24, 300, 293, 10, 18],⟨areaIndex (1,2,8),false,(87379/250000)⟩⟩, .regular ⟨.polynomial 62,[53, 294, 56, 44, 2, 17, 269],⟨areaIndex (0,1,7),true,(95513/500000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 295, 39, 45, 319, 26, 234],⟨areaIndex (0,4,7),true,(112563/500000)⟩⟩, .regular ⟨.polynomial 50,[0, 49, 39, 46, 318, 296, 271],⟨areaIndex (0,7,8),true,(8453/50000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 20, 304, 23, 39, 297, 30],⟨areaIndex (1,3,7),true,(91957/500000)⟩⟩, .regular ⟨.polynomial 21,[41, 21, 305, 29, 15, 298, 31],⟨areaIndex (1,4,7),true,(192067/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[30, 323, 28, 6, 49, 43, 283],⟨areaIndex (3,5,7),true,(26409/100000)⟩⟩, .regular ⟨.polynomial 24,[5, 324, 2],⟨areaIndex (0,1,3),true,(23397/50000)⟩⟩,
   .regular ⟨.polynomial 72,[60, 30, 279],⟨areaIndex (0,1,5),true,(1739/12500)⟩⟩, .regular ⟨.polynomial 53,[7, 6, 3],⟨areaIndex (0,1,4),true,(608219/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[43, 327, 10],⟨areaIndex (0,2,3),true,(516387/1000000)⟩⟩, .regular ⟨.polynomial 73,[44, 8, 50],⟨areaIndex (0,2,4),true,(704989/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(704989/1000000)⟩, ⟨areaIndex (0,2,3),true,(516387/1000000)⟩, ⟨areaIndex (0,1,4),true,(608219/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(1739/12500)⟩, ⟨areaIndex (0,1,3),true,(23397/50000)⟩, ⟨areaIndex (3,5,7),true,(26409/100000)⟩,
   ⟨areaIndex (1,4,7),true,(192067/1000000)⟩, ⟨areaIndex (1,3,7),true,(91957/500000)⟩, ⟨areaIndex (0,7,8),true,(8453/50000)⟩,
   ⟨areaIndex (0,4,7),true,(112563/500000)⟩, ⟨areaIndex (0,1,7),true,(95513/500000)⟩, ⟨areaIndex (1,2,8),false,(87379/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 74,[54, 52, 305],⟨areaIndex (0,2,5),false,(134013/200000)⟩⟩, .regular ⟨.polynomial 26,[328, 20, 298],⟨areaIndex (0,4,5),true,(217283/500000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 19, 7],⟨areaIndex (1,3,5),true,(15011/25000)⟩⟩, .regular ⟨.polynomial 75,[9, 20, 33],⟨areaIndex (1,4,5),true,(362809/500000)⟩⟩,
   .regular ⟨.polynomial 29,[309, 20, 18],⟨areaIndex (2,5,8),true,(218699/500000)⟩⟩, .regular ⟨.polynomial 68,[302, 53, 19],⟨areaIndex (4,5,7),true,(40009/100000)⟩⟩,
   .support 64 ⟨areaIndex (0,5,8), areaIndex (0,5,7), areaIndex (5,7,8), (1023/1000)⟩ [43, 58] ⟨areaIndex (0,5,8),false,(489693/1000000)⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (0,2,5),true,(217283/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (0,4,5),false,(134013/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[302, 15, 18, 19, 346, 298],⟨areaIndex (0,2,7),false,(33417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[303, 16, 19, 20, 11, 39, 321],⟨areaIndex (2,3,7),true,(28437/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[302, 323, 19, 21, 303, 4],⟨areaIndex (0,5,7),false,(9959/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(9959/25000)⟩, ⟨areaIndex (2,3,7),true,(28437/125000)⟩, ⟨areaIndex (0,2,7),false,(33417/100000)⟩,
   ⟨areaIndex (0,4,5),false,(134013/200000)⟩, ⟨areaIndex (0,2,5),true,(217283/500000)⟩, ⟨areaIndex (0,5,8),false,(489693/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(40009/100000)⟩, ⟨areaIndex (2,5,8),true,(218699/500000)⟩, ⟨areaIndex (1,4,5),true,(362809/500000)⟩,
   ⟨areaIndex (1,3,5),true,(15011/25000)⟩, ⟨areaIndex (0,4,5),true,(217283/500000)⟩, ⟨areaIndex (0,2,5),false,(134013/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[303, 324, 20, 22, 15, 51],⟨areaIndex (1,5,7),false,(269983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[304, 325, 21, 23, 5, 41, 51],⟨areaIndex (2,5,7),false,(15857/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[40, 3, 343, 59, 341, 35, 315],⟨areaIndex (4,7,8),true,(2707/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[6, 312, 34, 342, 19, 334, 12],⟨areaIndex (1,3,8),true,(59417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[7, 313, 35, 343, 43, 40, 41],⟨areaIndex (2,8,9),true,(142123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[56, 31, 329, 34, 339, 53, 38],⟨areaIndex (2,4,7),true,(55671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[57, 32, 330, 35, 337, 321, 319],⟨areaIndex (3,4,7),true,(163093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[299, 13, 324, 1, 19, 11],⟨areaIndex (0,2,7),true,(54073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[300, 14, 325, 2, 48, 16],⟨areaIndex (1,5,7),true,(153301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[301, 15, 326, 3, 301],⟨areaIndex (2,4,7),false,(184647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[302, 16, 327, 4, 302],⟨areaIndex (4,5,7),false,(491029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[303, 320, 18, 44, 15, 21],⟨areaIndex (0,5,8),true,(133637/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(133637/500000)⟩, ⟨areaIndex (4,5,7),false,(491029/1000000)⟩, ⟨areaIndex (2,4,7),false,(184647/500000)⟩,
   ⟨areaIndex (1,5,7),true,(153301/1000000)⟩, ⟨areaIndex (0,2,7),true,(54073/250000)⟩, ⟨areaIndex (3,4,7),true,(163093/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(55671/200000)⟩, ⟨areaIndex (2,8,9),true,(142123/1000000)⟩, ⟨areaIndex (1,3,8),true,(59417/200000)⟩,
   ⟨areaIndex (4,7,8),true,(2707/25000)⟩, ⟨areaIndex (2,5,7),false,(15857/100000)⟩, ⟨areaIndex (1,5,7),false,(269983/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 38, 9, 321, 346, 52, 256],⟨areaIndex (1,2,8),true,(35657/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[2, 39, 10, 322, 308, 12],⟨areaIndex (1,5,8),false,(112003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[3, 40, 11, 323, 306, 12],⟨areaIndex (2,5,8),false,(269457/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[4, 41, 12, 324, 5, 332],⟨areaIndex (2,7,8),false,(197407/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 357, 17],⟨areaIndex (0,2,3),true,(134197/250000)⟩⟩, .regular ⟨.polynomial 76,[9, 38, 11],⟨areaIndex (0,2,4),true,(719773/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[10, 38, 46],⟨areaIndex (0,2,8),true,(106043/200000)⟩⟩, .regular ⟨.polynomial 0,[358, 7, 328],⟨areaIndex (0,4,5),true,(226637/500000)⟩⟩,
   .regular ⟨.polynomial 69,[38, 11, 26],⟨areaIndex (1,4,5),true,(372729/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 345, 47],⟨areaIndex (1,5,8),true,(111459/250000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 339, 39],⟨areaIndex (2,3,5),true,(292293/500000)⟩⟩, .regular ⟨.polynomial 1,[17, 340, 29],⟨areaIndex (2,4,5),true,(154289/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(154289/200000)⟩, ⟨areaIndex (2,3,5),true,(292293/500000)⟩, ⟨areaIndex (1,5,8),true,(111459/250000)⟩,
   ⟨areaIndex (1,4,5),true,(372729/500000)⟩, ⟨areaIndex (0,4,5),true,(226637/500000)⟩, ⟨areaIndex (0,2,8),true,(106043/200000)⟩,
   ⟨areaIndex (0,2,4),true,(719773/1000000)⟩, ⟨areaIndex (0,2,3),true,(134197/250000)⟩, ⟨areaIndex (2,7,8),false,(197407/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(269457/500000)⟩, ⟨areaIndex (1,5,8),false,(112003/200000)⟩, ⟨areaIndex (1,2,8),true,(35657/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 70,[333, 21, 50],⟨areaIndex (4,5,7),true,(80163/200000)⟩⟩, .regular ⟨.polynomial 39,[374, 345, 8, 357, 324],⟨areaIndex (1,2,3),true,(23709/200000)⟩⟩,
   .regular ⟨.polynomial 40,[375, 2, 30, 360, 327],⟨areaIndex (1,2,5),true,(84501/500000)⟩⟩, .regular ⟨.polynomial 78,[376, 22, 8, 359, 50],⟨areaIndex (0,2,9),true,(178897/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[329, 284, 32, 351, 4],⟨areaIndex (0,2,3),false,(91059/125000)⟩⟩, .regular ⟨.polynomial 9,[11, 346, 33, 23, 321],⟨areaIndex (0,2,7),true,(217887/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 66, 2, 6, 331],⟨areaIndex (2,5,9),true,(113563/500000)⟩⟩, .regular ⟨.polynomial 42,[354, 0, 351, 7, 287],⟨areaIndex (2,4,9),true,(142857/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 347, 12, 355, 324],⟨areaIndex (0,3,4),true,(305193/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 30, 51, 342, 22],⟨areaIndex (1,4,8),true,(100381/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 31, 28, 343, 23],⟨areaIndex (2,4,8),true,(55709/250000)⟩⟩, .regular ⟨.polynomial 79,[39, 350, 15, 12, 327],⟨areaIndex (0,3,5),true,(447853/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(447853/1000000)⟩, ⟨areaIndex (2,4,8),true,(55709/250000)⟩, ⟨areaIndex (1,4,8),true,(100381/500000)⟩,
   ⟨areaIndex (0,3,4),true,(305193/1000000)⟩, ⟨areaIndex (2,4,9),true,(142857/1000000)⟩, ⟨areaIndex (2,5,9),true,(113563/500000)⟩,
   ⟨areaIndex (0,2,7),true,(217887/1000000)⟩, ⟨areaIndex (0,2,3),false,(91059/125000)⟩, ⟨areaIndex (0,2,9),true,(178897/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(84501/500000)⟩, ⟨areaIndex (1,2,3),true,(23709/200000)⟩, ⟨areaIndex (4,5,7),true,(80163/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 44,[40, 11, 16, 353, 328],⟨areaIndex (0,5,7),true,(31357/125000)⟩⟩, .regular ⟨.polynomial 45,[41, 346, 17, 44, 329],⟨areaIndex (0,5,8),true,(138381/500000)⟩⟩,
   .regular ⟨.polynomial 59,[369, 8, 31, 387, 56, 21, 339],⟨areaIndex (1,3,7),true,(189181/1000000)⟩⟩, .regular ⟨.polynomial 66,[12, 60, 356, 53, 283, 19, 340],⟨areaIndex (1,5,7),true,(10181/62500)⟩⟩,
   .regular ⟨.polynomial 61,[1, 379, 364, 7, 36, 61, 345],⟨areaIndex (3,7,8),true,(156581/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 380, 365, 21, 19, 62, 346],⟨areaIndex (5,7,8),true,(109379/500000)⟩⟩,
   .regular ⟨.polynomial 18,[365, 5, 357, 12, 18, 383, 298],⟨areaIndex (0,4,7),true,(231701/1000000)⟩⟩, .regular ⟨.polynomial 80,[366, 5, 358, 24, 20, 382, 335],⟨areaIndex (0,3,8),true,(139371/500000)⟩⟩,
   .regular ⟨.polynomial 47,[27, 368, 385, 31, 14, 40, 347],⟨areaIndex (2,3,7),true,(235789/1000000)⟩⟩, .regular ⟨.polynomial 81,[9, 369, 8, 41, 386, 23, 348],⟨areaIndex (3,5,7),true,(11623/40000)⟩⟩,
   .regular ⟨.polynomial 62,[60, 363, 64, 50, 3, 19, 338],⟨areaIndex (0,1,7),true,(103891/500000)⟩⟩, .regular ⟨.polynomial 49,[14, 364, 40, 51, 388, 23, 303],⟨areaIndex (0,4,7),true,(237173/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(237173/1000000)⟩, ⟨areaIndex (0,1,7),true,(103891/500000)⟩, ⟨areaIndex (3,5,7),true,(11623/40000)⟩,
   ⟨areaIndex (2,3,7),true,(235789/1000000)⟩, ⟨areaIndex (0,3,8),true,(139371/500000)⟩, ⟨areaIndex (0,4,7),true,(231701/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(109379/500000)⟩, ⟨areaIndex (3,7,8),true,(156581/1000000)⟩, ⟨areaIndex (1,5,7),true,(10181/62500)⟩,
   ⟨areaIndex (1,3,7),true,(189181/1000000)⟩, ⟨areaIndex (0,5,8),true,(138381/500000)⟩, ⟨areaIndex (0,5,7),true,(31357/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 82,[389, 55, 7, 52, 4, 365, 304],⟨areaIndex (0,7,8),true,(46687/250000)⟩⟩, .regular ⟨.polynomial 51,[8, 22, 373, 26, 45, 366, 34],⟨areaIndex (1,3,7),true,(50313/250000)⟩⟩,
   .regular ⟨.polynomial 21,[47, 23, 374, 26, 16, 367, 35],⟨areaIndex (1,4,7),true,(201729/1000000)⟩⟩, .regular ⟨.polynomial 23,[356, 35, 400, 48, 33, 375, 2],⟨areaIndex (1,2,4),false,(174767/500000)⟩⟩,
   .regular ⟨.polynomial 23,[401, 49, 386, 3, 34, 376, 357],⟨areaIndex (2,7,8),true,(37741/250000)⟩⟩, .regular ⟨.polynomial 83,[69, 50, 384, 4, 20, 377, 358],⟨areaIndex (3,7,8),true,(81523/500000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 395, 4],⟨areaIndex (0,1,3),true,(251017/500000)⟩⟩, .regular ⟨.polynomial 53,[8, 7, 4],⟨areaIndex (0,1,4),true,(161671/250000)⟩⟩,
   .regular ⟨.polynomial 84,[9, 7, 380],⟨areaIndex (0,1,8),true,(48753/100000)⟩⟩, .regular ⟨.polynomial 25,[27, 398, 12],⟨areaIndex (0,2,3),true,(136669/250000)⟩⟩,
   .regular ⟨.polynomial 73,[28, 10, 52],⟨areaIndex (0,2,4),true,(146683/200000)⟩⟩, .regular ⟨.polynomial 74,[61, 59, 376],⟨areaIndex (0,2,5),false,(63953/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,5),false,(63953/100000)⟩, ⟨areaIndex (0,2,4),true,(146683/200000)⟩, ⟨areaIndex (0,2,3),true,(136669/250000)⟩,
   ⟨areaIndex (0,1,8),true,(48753/100000)⟩, ⟨areaIndex (0,1,4),true,(161671/250000)⟩, ⟨areaIndex (0,1,3),true,(251017/500000)⟩,
   ⟨areaIndex (3,7,8),true,(81523/500000)⟩, ⟨areaIndex (2,7,8),true,(37741/250000)⟩, ⟨areaIndex (1,2,4),false,(174767/500000)⟩,
   ⟨areaIndex (1,4,7),true,(201729/1000000)⟩, ⟨areaIndex (1,3,7),true,(50313/250000)⟩, ⟨areaIndex (0,7,8),true,(46687/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[399, 22, 369],⟨areaIndex (0,4,5),true,(231381/500000)⟩⟩, .regular ⟨.polynomial 63,[11, 21, 15],⟨areaIndex (1,3,5),true,(654723/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 22, 37],⟨areaIndex (1,4,5),true,(2392/3125)⟩⟩, .regular ⟨.polynomial 85,[18, 380, 17],⟨areaIndex (2,3,5),true,(154841/250000)⟩⟩,
   .regular ⟨.polynomial 29,[381, 11, 22],⟨areaIndex (2,5,8),true,(231361/500000)⟩⟩, .regular ⟨.polynomial 68,[374, 62, 23],⟨areaIndex (4,5,7),true,(210019/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (0,2,5),true,(231381/500000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (0,4,5),false,(63953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[373, 17, 20, 21, 417, 369],⟨areaIndex (0,2,7),false,(306641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,8, true⟩,[374, 18, 21, 22, 12, 408],⟨areaIndex (0,7,8),true,(37447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[375, 19, 22, 23, 12, 44, 393],⟨areaIndex (2,3,7),true,(243869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,1, true⟩,[374, 395, 1, 24, 374],⟨areaIndex (0,1,7),false,(26227/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(26227/100000)⟩, ⟨areaIndex (2,3,7),true,(243869/1000000)⟩, ⟨areaIndex (0,7,8),true,(37447/200000)⟩,
   ⟨areaIndex (0,2,7),false,(306641/1000000)⟩, ⟨areaIndex (0,4,5),false,(63953/100000)⟩, ⟨areaIndex (0,2,5),true,(231381/500000)⟩,
   ⟨areaIndex (4,5,7),true,(210019/500000)⟩, ⟨areaIndex (2,5,8),true,(231361/500000)⟩, ⟨areaIndex (2,3,5),true,(154841/250000)⟩,
   ⟨areaIndex (1,4,5),true,(2392/3125)⟩, ⟨areaIndex (1,3,5),true,(654723/1000000)⟩, ⟨areaIndex (0,4,5),true,(231381/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[375, 396, 2, 25, 377, 411],⟨areaIndex (0,4,7),false,(28553/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[376, 397, 3, 26, 14, 407, 38],⟨areaIndex (2,4,7),true,(71737/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[377, 398, 4, 27, 7, 47, 59],⟨areaIndex (2,5,7),false,(30719/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[378, 399, 5, 28, 42, 406, 388],⟨areaIndex (3,4,7),true,(10523/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[47, 5, 417, 46, 415, 41, 389],⟨areaIndex (4,7,8),true,(4383/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[9, 386, 39, 416, 22, 408, 15],⟨areaIndex (1,3,8),true,(314287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[10, 387, 40, 417, 20, 401, 14],⟨areaIndex (2,3,8),true,(66789/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[65, 37, 403, 39, 53, 15, 0],⟨areaIndex (2,3,7),true,(122471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[372, 14, 397, 6, 21, 13],⟨areaIndex (0,2,7),true,(23307/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[373, 15, 398, 7, 54, 18],⟨areaIndex (1,5,7),true,(8243/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[374, 16, 399, 8, 374],⟨areaIndex (2,4,7),false,(174673/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[375, 17, 400, 9, 339, 398],⟨areaIndex (3,5,7),false,(46657/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(46657/125000)⟩, ⟨areaIndex (2,4,7),false,(174673/500000)⟩, ⟨areaIndex (1,5,7),true,(8243/50000)⟩,
   ⟨areaIndex (0,2,7),true,(23307/100000)⟩, ⟨areaIndex (2,3,7),true,(122471/500000)⟩, ⟨areaIndex (2,3,8),true,(66789/250000)⟩,
   ⟨areaIndex (1,3,8),true,(314287/1000000)⟩, ⟨areaIndex (4,7,8),true,(4383/40000)⟩, ⟨areaIndex (3,4,7),true,(10523/62500)⟩,
   ⟨areaIndex (2,5,7),false,(30719/250000)⟩, ⟨areaIndex (2,4,7),true,(71737/250000)⟩, ⟨areaIndex (0,4,7),false,(28553/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[376, 18, 401, 10, 376],⟨areaIndex (4,5,7),false,(120609/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[377, 394, 20, 50, 18, 24],⟨areaIndex (0,5,8),true,(74551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[378, 395, 21, 51, 378],⟨areaIndex (2,4,8),false,(153331/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 45, 10, 396, 410, 23, 7],⟨areaIndex (2,3,8),true,(66931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[3, 46, 11, 397, 380, 13],⟨areaIndex (2,5,8),false,(130989/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[4, 47, 12, 398, 6, 406],⟨areaIndex (2,7,8),false,(181533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, false⟩,[5, 48, 13, 399, 405, 14],⟨areaIndex (3,4,8),true,(3833/40000)⟩⟩, .regular ⟨.polynomial 35,[44, 21, 415],⟨areaIndex (0,1,8),true,(488017/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[11, 44, 18],⟨areaIndex (0,2,4),true,(757191/1000000)⟩⟩, .regular ⟨.polynomial 77,[12, 23, 40],⟨areaIndex (0,2,8),true,(571269/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[433, 8, 403],⟨areaIndex (0,4,5),true,(121051/250000)⟩⟩, .regular ⟨.polynomial 69,[44, 13, 29],⟨areaIndex (1,4,5),true,(786627/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(786627/1000000)⟩, ⟨areaIndex (0,4,5),true,(121051/250000)⟩, ⟨areaIndex (0,2,8),true,(571269/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(757191/1000000)⟩, ⟨areaIndex (0,1,8),true,(488017/1000000)⟩, ⟨areaIndex (3,4,8),true,(3833/40000)⟩,
   ⟨areaIndex (2,7,8),false,(181533/1000000)⟩, ⟨areaIndex (2,5,8),false,(130989/250000)⟩, ⟨areaIndex (2,3,8),true,(66931/250000)⟩,
   ⟨areaIndex (2,4,8),false,(153331/500000)⟩, ⟨areaIndex (0,5,8),true,(74551/250000)⟩, ⟨areaIndex (4,5,7),false,(120609/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 37,[14, 420, 54],⟨areaIndex (1,5,8),true,(238309/500000)⟩⟩, .regular ⟨.polynomial 56,[17, 414, 51],⟨areaIndex (2,3,5),true,(628517/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[24, 415, 32],⟨areaIndex (2,4,5),true,(399993/500000)⟩⟩, .regular ⟨.polynomial 86,[8, 410, 408],⟨areaIndex (3,4,5),true,(11273/40000)⟩⟩,
   .regular ⟨.polynomial 70,[409, 23, 58],⟨areaIndex (4,5,7),true,(421333/1000000)⟩⟩, .regular ⟨.polynomial 57,[450, 69, 8, 433, 49],⟨areaIndex (0,2,9),true,(119737/500000)⟩⟩,
   .regular ⟨.polynomial 87,[451, 419, 35, 346, 33],⟨areaIndex (1,2,5),true,(4523/25000)⟩⟩, .regular ⟨.polynomial 65,[404, 359, 36, 426, 4],⟨areaIndex (0,2,3),false,(21801/31250)⟩⟩,
   .regular ⟨.polynomial 8,[11, 424, 2, 427, 0],⟨areaIndex (2,4,9),true,(74089/500000)⟩⟩, .regular ⟨.polynomial 9,[12, 422, 38, 31, 397],⟨areaIndex (0,2,7),true,(117817/500000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 1, 4, 7, 407],⟨areaIndex (2,5,9),true,(15083/50000)⟩⟩, .regular ⟨.polynomial 42,[430, 0, 427, 8, 363],⟨areaIndex (2,4,9),true,(32153/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(32153/200000)⟩, ⟨areaIndex (2,5,9),true,(15083/50000)⟩, ⟨areaIndex (0,2,7),true,(117817/500000)⟩,
   ⟨areaIndex (2,4,9),true,(74089/500000)⟩, ⟨areaIndex (0,2,3),false,(21801/31250)⟩, ⟨areaIndex (1,2,5),true,(4523/25000)⟩,
   ⟨areaIndex (0,2,9),true,(119737/500000)⟩, ⟨areaIndex (4,5,7),true,(421333/1000000)⟩, ⟨areaIndex (3,4,5),true,(11273/40000)⟩,
   ⟨areaIndex (2,4,5),true,(399993/500000)⟩, ⟨areaIndex (2,3,5),true,(628517/1000000)⟩, ⟨areaIndex (1,5,8),true,(238309/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 88,[52, 8, 13, 439, 403],⟨areaIndex (0,3,4),true,(163493/500000)⟩⟩, .regular ⟨.polynomial 14,[13, 32, 58, 418, 24],⟨areaIndex (1,4,8),true,(217553/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[11, 422, 2, 10, 398],⟨areaIndex (2,3,4),true,(73143/500000)⟩⟩, .regular ⟨.polynomial 79,[44, 11, 16, 13, 403],⟨areaIndex (0,3,5),true,(504123/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[45, 11, 17, 429, 404],⟨areaIndex (0,5,7),true,(278307/1000000)⟩⟩, .regular ⟨.polynomial 90,[357, 59, 437, 33, 23],⟨areaIndex (1,3,7),true,(216373/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 423, 453, 49, 27],⟨areaIndex (0,5,8),true,(313573/1000000)⟩⟩, .regular ⟨.polynomial 66,[12, 67, 432, 59, 359, 20, 416],⟨areaIndex (1,5,7),true,(22039/125000)⟩⟩,
   .regular ⟨.polynomial 61,[2, 455, 440, 7, 38, 68, 421],⟨areaIndex (3,7,8),true,(21691/125000)⟩⟩, .regular ⟨.polynomial 17,[1, 456, 441, 22, 20, 69, 422],⟨areaIndex (5,7,8),true,(242061/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 5, 18, 12, 19, 459, 45],⟨areaIndex (2,3,5),true,(25429/40000)⟩⟩, .regular ⟨.polynomial 46,[430, 13, 54, 460, 31, 6, 375],⟨areaIndex (0,7,8),true,(193421/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(193421/1000000)⟩, ⟨areaIndex (2,3,5),true,(25429/40000)⟩, ⟨areaIndex (5,7,8),true,(242061/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(21691/125000)⟩, ⟨areaIndex (1,5,7),true,(22039/125000)⟩, ⟨areaIndex (0,5,8),true,(313573/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(216373/1000000)⟩, ⟨areaIndex (0,5,7),true,(278307/1000000)⟩, ⟨areaIndex (0,3,5),true,(504123/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(73143/500000)⟩, ⟨areaIndex (1,4,8),true,(217553/1000000)⟩, ⟨areaIndex (0,3,4),true,(163493/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 80,[9, 5, 20, 26, 1, 459, 412],⟨areaIndex (0,3,8),true,(308437/1000000)⟩⟩, .regular ⟨.polynomial 81,[37, 424, 9, 445, 462, 24, 43],⟨areaIndex (0,5,7),false,(70817/200000)⟩⟩,
   .regular ⟨.polynomial 48,[446, 55, 2, 19, 30, 439, 33],⟨areaIndex (0,1,7),true,(117773/500000)⟩⟩, .regular ⟨.polynomial 48,[447, 56, 3, 20, 31, 440, 51],⟨areaIndex (2,5,8),true,(470569/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 441, 48, 57, 465, 25, 380],⟨areaIndex (0,4,7),true,(253429/1000000)⟩⟩, .regular ⟨.polynomial 82,[466, 1, 8, 58, 4, 442, 381],⟨areaIndex (0,7,8),true,(105929/500000)⟩⟩,
   .regular ⟨.polynomial 21,[49, 23, 450, 27, 16, 443, 37],⟨areaIndex (1,4,7),true,(54611/250000)⟩⟩, .regular ⟨.polynomial 53,[4, 2, 0],⟨areaIndex (0,1,4),true,(707419/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[0, 431, 467],⟨areaIndex (1,4,8),true,(128957/500000)⟩⟩, .regular ⟨.polynomial 84,[432, 3, 453],⟨areaIndex (0,1,7),false,(237647/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[425, 1, 439],⟨areaIndex (1,5,8),false,(51147/100000)⟩⟩, .regular ⟨.polynomial 27,[0, 455, 13],⟨areaIndex (1,5,7),false,(176409/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(176409/1000000)⟩, ⟨areaIndex (1,5,8),false,(51147/100000)⟩, ⟨areaIndex (0,1,7),false,(237647/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(128957/500000)⟩, ⟨areaIndex (0,1,4),true,(707419/1000000)⟩, ⟨areaIndex (1,4,7),true,(54611/250000)⟩,
   ⟨areaIndex (0,7,8),true,(105929/500000)⟩, ⟨areaIndex (0,4,7),true,(253429/1000000)⟩, ⟨areaIndex (2,5,8),true,(470569/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(117773/500000)⟩, ⟨areaIndex (0,5,7),false,(70817/200000)⟩, ⟨areaIndex (0,3,8),true,(308437/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.support 93 ⟨areaIndex (0,1,5), areaIndex (0,5,7), areaIndex (0,1,7), (1023/1000)⟩ [2, 10] ⟨areaIndex (0,1,5),false,(90861/250000)⟩, .support 94 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [20, 1] ⟨areaIndex (0,1,5),true,(93639/250000)⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93639/250000)⟩, ⟨areaIndex (0,1,5),false,(90861/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,1,5)) (low := (93639/250000))
    (high := (90861/250000)) hb36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppmmStage1
