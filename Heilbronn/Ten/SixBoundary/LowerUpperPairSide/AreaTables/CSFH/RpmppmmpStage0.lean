module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rpmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(12531/20000)), ((21139/200000),(282587/500000)), ((501337/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((501337/1000000),(881577/1000000)), ((493313/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8007/25000),(788577/1000000)), ((307313/1000000),(366897/500000)), ((12267/100000),(602577/1000000)), ((67463/125000),(907/1000)), ((71/100),(1)), ((119863/1000000),(7159/10000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(610656927399/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(143718804449/250000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(953375659/1000000000)⟩, ⟨areaIndex (2,3,4),false,(498663/1000000)⟩, ⟨areaIndex (1,5,9),false,(1939944101/2000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(72973177547/100000000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),false,(37540708383/50000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(365845055813/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(15268325993/20000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(106281195551/250000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(150435170973/500000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(501337/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(134154944187/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(76558918523/500000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (610656927399/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (143718804449/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (953375659/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (498663/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1939944101/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (72973177547/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (37540708383/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (365845055813/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (15268325993/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (106281195551/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (150435170973/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (501337/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (134154944187/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (76558918523/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 4 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 0 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 3 4 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,5,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((1),[(3,4,5),(4,5,7)]), ((-1023/1000),[(3,4,5)]), ((1023/1000),[(3,4,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 8 0 3 5 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 8 0 3 7 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 8 2 3 5 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 5 7 2 3 4 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 5 8 2 3 4 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 9 0 2 3 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 5 9 2 4 7 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 8 0 2 3 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,3,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,4,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (4,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 7 3 4 5 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 5 0 1 4 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 3 5 0 2 7 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 3 5 2 4 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,3,4,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,3,5,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def terms68 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation69 : Relation := .fan (2,3,5) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (4,5,7) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,3,4,7,8⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 7 8 2 3 4 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (2,4,8) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨4,3,5,7,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 2 7 4 5 8 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 2 8 3 4 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 3 8 2 4 5 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 3 8 2 5 7 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 31, 20],⟨areaIndex (2,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 25, 21],⟨areaIndex (3,4,8),false,(97219/250000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 51, 58, 55, 16],⟨areaIndex (0,2,5),true,(95061/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 36, 0, 47, 16],⟨areaIndex (1,2,5),true,(1614/15625)⟩⟩,
   .regular ⟨.polynomial 4,[41, 30, 38, 31, 8],⟨areaIndex (3,5,9),true,(65659/500000)⟩⟩, .regular ⟨.polynomial 5,[61, 38, 54, 1, 11],⟨areaIndex (0,2,5),true,(52951/500000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 26, 39, 30, 7],⟨areaIndex (2,5,8),true,(36209/200000)⟩⟩, .regular ⟨.polynomial 7,[42, 27, 38, 31, 6],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 24, 36, 28, 7],⟨areaIndex (4,8,9),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 9,[50, 59, 30, 67, 49, 60, 21],⟨areaIndex (1,5,7),true,(131341/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 50, 35, 67, 60, 51, 18],⟨areaIndex (0,5,7),true,(18683/200000)⟩⟩, .regular ⟨.polynomial 11,[38, 41, 31, 47, 35, 43, 9],⟨areaIndex (2,5,7),true,(22241/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(22241/200000)⟩, ⟨areaIndex (0,5,7),true,(18683/200000)⟩, ⟨areaIndex (1,5,7),true,(131341/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(101837/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (2,5,8),true,(36209/200000)⟩,
   ⟨areaIndex (0,2,5),true,(52951/500000)⟩, ⟨areaIndex (3,5,9),true,(65659/500000)⟩, ⟨areaIndex (1,2,5),true,(1614/15625)⟩,
   ⟨areaIndex (0,2,5),true,(95061/1000000)⟩, ⟨areaIndex (3,4,8),false,(97219/250000)⟩, ⟨areaIndex (2,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 30, 61, 42, 6, 31, 14],⟨areaIndex (0,7,8),true,(93491/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 30, 40, 42, 46, 35, 16],⟨areaIndex (4,7,9),true,(53233/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 59, 31],⟨areaIndex (0,5,9),true,(55883/200000)⟩⟩, .regular ⟨.polynomial 15,[55, 54, 1],⟨areaIndex (1,4,9),true,(146233/500000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 9, 36],⟨areaIndex (2,4,8),false,(151883/250000)⟩⟩, .regular ⟨.polynomial 17,[5, 46, 34],⟨areaIndex (2,5,9),true,(59441/200000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 42, 38],⟨areaIndex (3,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 19,[39, 10, 35],⟨areaIndex (4,5,9),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(140559/200000)⟩⟩, .support 22 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [44, 24] ⟨areaIndex (3,5,7),true,(24443/200000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(24443/200000)⟩, ⟨areaIndex (4,5,9),false,(140559/200000)⟩, ⟨areaIndex (2,5,9),false,(712163/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(287837/1000000)⟩, ⟨areaIndex (3,4,5),true,(287837/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(59441/200000)⟩, ⟨areaIndex (2,4,8),false,(151883/250000)⟩, ⟨areaIndex (1,4,9),true,(146233/500000)⟩,
   ⟨areaIndex (0,5,9),true,(55883/200000)⟩, ⟨areaIndex (4,7,9),true,(53233/500000)⟩, ⟨areaIndex (0,7,8),true,(93491/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 23 ⟨areaIndex (3,4,5), areaIndex (4,5,7), areaIndex (3,4,7), (1023/1000)⟩ [5, 24] ⟨areaIndex (3,4,7),true,(116019/1000000)⟩, .regular ⟨.polynomial 24,[74],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,5),false,(712163/1000000)⟩⟩, .regular ⟨.polynomial 26,[60],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[40, 3, 76, 78, 83, 70, 12],⟨areaIndex (1,7,9),true,(7397/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[39, 52, 16, 79, 81, 63, 57],⟨areaIndex (2,7,9),true,(58019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[35, 47, 1, 20, 73, 11, 56],⟨areaIndex (3,4,7),true,(67303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[33, 52, 19, 63, 65, 57, 26],⟨areaIndex (3,7,9),true,(48521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[34, 52, 25, 63, 11, 10],⟨areaIndex (2,8,9),false,(69203/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[35, 53, 26, 64, 71, 14],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[36, 54, 27, 65, 68, 60, 29],⟨areaIndex (3,8,9),true,(52563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[18, 54, 65, 67, 68, 28],⟨areaIndex (2,5,7),true,(2679/20000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(2679/20000)⟩, ⟨areaIndex (3,8,9),true,(52563/500000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩,
   ⟨areaIndex (2,8,9),false,(69203/125000)⟩, ⟨areaIndex (3,7,9),true,(48521/500000)⟩, ⟨areaIndex (3,4,7),true,(67303/500000)⟩,
   ⟨areaIndex (2,7,9),true,(58019/500000)⟩, ⟨areaIndex (1,7,9),true,(7397/62500)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(712163/1000000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(116019/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 53, 6, 0, 71, 60, 1],⟨areaIndex (3,7,8),true,(11957/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 52, 7, 67, 11, 83, 22],⟨areaIndex (0,5,7),true,(155559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[39, 58, 62, 4, 96, 95, 94],⟨areaIndex (0,1,8),true,(56067/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[40, 59, 63, 5, 93, 92, 13],⟨areaIndex (0,2,8),true,(307933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,3, true⟩,[41, 60, 64, 6, 52, 51],⟨areaIndex (0,3,8),false,(713739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[42, 61, 65, 7, 13, 14],⟨areaIndex (2,3,8),false,(531247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[43, 62, 66, 8, 80, 44],⟨areaIndex (2,4,8),false,(577187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[44, 63, 67, 9, 11, 29, 60],⟨areaIndex (7,8,9),true,(11979/125000)⟩⟩,
   .regular ⟨.polynomial 27,[94, 92, 13],⟨areaIndex (0,3,4),true,(160303/500000)⟩⟩, .regular ⟨.polynomial 28,[95, 7, 21],⟨areaIndex (0,3,5),true,(185387/500000)⟩⟩,
   .regular ⟨.polynomial 29,[82, 76, 9],⟨areaIndex (2,3,8),true,(30557/100000)⟩⟩, .regular ⟨.polynomial 30,[11, 17, 64],⟨areaIndex (2,5,9),true,(85747/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(85747/250000)⟩, ⟨areaIndex (2,3,8),true,(30557/100000)⟩, ⟨areaIndex (0,3,5),true,(185387/500000)⟩,
   ⟨areaIndex (0,3,4),true,(160303/500000)⟩, ⟨areaIndex (7,8,9),true,(11979/125000)⟩, ⟨areaIndex (2,4,8),false,(577187/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(531247/1000000)⟩, ⟨areaIndex (0,3,8),false,(713739/1000000)⟩, ⟨areaIndex (0,2,8),true,(307933/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(56067/500000)⟩, ⟨areaIndex (0,5,7),true,(155559/1000000)⟩, ⟨areaIndex (3,7,8),true,(11957/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[78, 18, 4],⟨areaIndex (2,8,9),true,(30487/100000)⟩⟩, .regular ⟨.polynomial 1,[15, 73, 69],⟨areaIndex (3,4,5),true,(144793/500000)⟩⟩,
   .regular ⟨.polynomial 32,[103, 80, 10, 82, 7],⟨areaIndex (0,2,7),true,(65197/500000)⟩⟩, .regular ⟨.polynomial 33,[89, 3, 85, 84, 24],⟨areaIndex (2,4,9),true,(73831/500000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 82, 84, 45, 9],⟨areaIndex (2,5,7),true,(2203/15625)⟩⟩, .regular ⟨.polynomial 35,[107, 79, 8, 87, 25],⟨areaIndex (0,3,9),true,(22373/125000)⟩⟩,
   .regular ⟨.polynomial 4,[91, 80, 88, 4, 26],⟨areaIndex (3,5,9),true,(3394/15625)⟩⟩, .regular ⟨.polynomial 36,[93, 75, 86, 5, 57],⟨areaIndex (3,4,8),true,(5207/50000)⟩⟩,
   .regular ⟨.polynomial 37,[89, 82, 4, 6, 33],⟨areaIndex (2,3,4),true,(3817/25000)⟩⟩, .regular ⟨.polynomial 38,[88, 83, 5, 1, 29],⟨areaIndex (4,8,9),true,(135047/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 78, 107, 82, 59],⟨areaIndex (0,5,8),true,(26279/250000)⟩⟩, .regular ⟨.polynomial 40,[92, 4, 11, 9, 32],⟨areaIndex (4,5,9),true,(43893/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(43893/125000)⟩, ⟨areaIndex (0,5,8),true,(26279/250000)⟩, ⟨areaIndex (4,8,9),true,(135047/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(3817/25000)⟩, ⟨areaIndex (3,4,8),true,(5207/50000)⟩, ⟨areaIndex (3,5,9),true,(3394/15625)⟩,
   ⟨areaIndex (0,3,9),true,(22373/125000)⟩, ⟨areaIndex (2,5,7),true,(2203/15625)⟩, ⟨areaIndex (2,4,9),true,(73831/500000)⟩,
   ⟨areaIndex (0,2,7),true,(65197/500000)⟩, ⟨areaIndex (3,4,5),true,(144793/500000)⟩, ⟨areaIndex (2,8,9),true,(30487/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[10, 77, 5, 81, 37],⟨areaIndex (3,5,7),true,(15569/125000)⟩⟩, .regular ⟨.polynomial 7,[14, 81, 92, 85, 60],⟨areaIndex (3,4,8),true,(53343/500000)⟩⟩,
   .regular ⟨.polynomial 42,[96, 4, 13, 88, 41],⟨areaIndex (3,8,9),true,(1337/10000)⟩⟩, .regular ⟨.polynomial 43,[17, 93, 2, 23, 113, 56, 21],⟨areaIndex (0,5,7),true,(42199/250000)⟩⟩,
   .regular ⟨.polynomial 44,[114, 15, 32, 24, 10, 94, 22],⟨areaIndex (0,7,9),true,(17619/125000)⟩⟩, .regular ⟨.polynomial 45,[10, 96, 17, 3, 99, 85, 38],⟨areaIndex (4,8,9),true,(148623/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 83, 92, 13, 100, 87, 45],⟨areaIndex (3,5,7),true,(174047/1000000)⟩⟩, .regular ⟨.polynomial 47,[93, 60, 15, 91, 101, 87, 39],⟨areaIndex (5,8,9),true,(25633/200000)⟩⟩,
   .regular ⟨.polynomial 48,[122, 85, 118, 20, 17, 13, 77],⟨areaIndex (2,3,7),true,(96773/1000000)⟩⟩, .regular ⟨.polynomial 49,[101, 1, 99, 9, 100, 86, 47],⟨areaIndex (4,7,8),true,(49513/500000)⟩⟩,
   .regular ⟨.polynomial 50,[124, 88, 24, 100, 44, 33, 43],⟨areaIndex (0,7,8),true,(130299/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 88, 21, 41, 104, 39, 44],⟨areaIndex (4,7,9),true,(161689/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(161689/1000000)⟩, ⟨areaIndex (0,7,8),true,(130299/1000000)⟩, ⟨areaIndex (4,7,8),true,(49513/500000)⟩,
   ⟨areaIndex (2,3,7),true,(96773/1000000)⟩, ⟨areaIndex (5,8,9),true,(25633/200000)⟩, ⟨areaIndex (3,5,7),true,(174047/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(148623/1000000)⟩, ⟨areaIndex (0,7,9),true,(17619/125000)⟩, ⟨areaIndex (0,5,7),true,(42199/250000)⟩,
   ⟨areaIndex (3,8,9),true,(1337/10000)⟩, ⟨areaIndex (3,4,8),true,(53343/500000)⟩, ⟨areaIndex (3,5,7),true,(15569/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[122, 8, 5],⟨areaIndex (0,3,5),true,(435843/1000000)⟩⟩, .regular ⟨.polynomial 52,[123, 2, 36],⟨areaIndex (0,3,8),true,(342869/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[121, 15, 94],⟨areaIndex (0,4,5),true,(72779/250000)⟩⟩, .regular ⟨.polynomial 54,[6, 105, 38],⟨areaIndex (2,3,8),true,(309343/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[108, 106, 6],⟨areaIndex (2,4,8),true,(142513/500000)⟩⟩, .regular ⟨.polynomial 17,[24, 47, 94],⟨areaIndex (2,5,9),true,(35003/100000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 102, 98],⟨areaIndex (3,4,5),true,(146343/500000)⟩⟩, .regular ⟨.polynomial 56,[99, 9, 97],⟨areaIndex (4,5,7),true,(142513/500000)⟩⟩,
   .regular ⟨.polynomial 19,[100, 14, 12],⟨areaIndex (4,5,9),true,(92447/250000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(157553/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(64997/100000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (0,2,5),true,(72779/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(72779/250000)⟩, ⟨areaIndex (4,5,9),false,(64997/100000)⟩, ⟨areaIndex (2,5,9),false,(157553/250000)⟩,
   ⟨areaIndex (4,5,9),true,(92447/250000)⟩, ⟨areaIndex (4,5,7),true,(142513/500000)⟩, ⟨areaIndex (3,4,5),true,(146343/500000)⟩,
   ⟨areaIndex (2,5,9),true,(35003/100000)⟩, ⟨areaIndex (2,4,8),true,(142513/500000)⟩, ⟨areaIndex (2,3,8),true,(309343/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(72779/250000)⟩, ⟨areaIndex (0,3,8),true,(342869/1000000)⟩, ⟨areaIndex (0,3,5),true,(435843/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(353657/500000)⟩⟩, .regular ⟨.polynomial 26,[28],⟨areaIndex (2,4,5),false,(21183/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[97, 19, 22, 136, 140, 123],⟨areaIndex (2,3,7),true,(97979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[46, 50, 16, 137, 139, 121, 38],⟨areaIndex (2,7,9),true,(60303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[97, 105, 23, 24, 43, 9, 114],⟨areaIndex (3,4,7),true,(149029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[98, 106, 24, 25, 15, 113, 26],⟨areaIndex (3,7,8),true,(15901/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[48, 0, 120, 3, 149, 148, 51],⟨areaIndex (0,1,7),true,(10671/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[49, 1, 121, 4, 7, 18, 32],⟨areaIndex (0,5,7),true,(207551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 12, 39, 124, 126, 118, 37],⟨areaIndex (3,7,9),true,(106633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[7, 113, 86, 16, 7],⟨areaIndex (2,4,8),false,(22931/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 114, 87, 17, 8],⟨areaIndex (2,5,8),false,(234647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[9, 115, 88, 18, 38, 16],⟨areaIndex (3,4,8),true,(115213/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(115213/1000000)⟩, ⟨areaIndex (2,5,8),false,(234647/500000)⟩, ⟨areaIndex (2,4,8),false,(22931/40000)⟩,
   ⟨areaIndex (3,7,9),true,(106633/1000000)⟩, ⟨areaIndex (0,5,7),true,(207551/1000000)⟩, ⟨areaIndex (0,1,7),true,(10671/100000)⟩,
   ⟨areaIndex (3,7,8),true,(15901/125000)⟩, ⟨areaIndex (3,4,7),true,(149029/1000000)⟩, ⟨areaIndex (2,7,9),true,(60303/500000)⟩,
   ⟨areaIndex (2,3,7),true,(97979/1000000)⟩, ⟨areaIndex (2,4,5),false,(21183/25000)⟩, ⟨areaIndex (2,3,5),false,(353657/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 116, 89, 19, 130, 122, 41],⟨areaIndex (3,8,9),true,(2106/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 27, 127, 129, 130, 90],⟨areaIndex (2,5,7),true,(70977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[16, 115, 10, 0, 22, 122, 1],⟨areaIndex (3,7,8),true,(134337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[100, 119, 123, 3, 153, 152, 15],⟨areaIndex (0,2,8),true,(155289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[101, 120, 124, 4, 27, 25],⟨areaIndex (0,5,8),true,(117603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[102, 121, 125, 5, 8, 29, 118],⟨areaIndex (7,8,9),true,(106317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[19, 34, 36, 122, 114, 113, 48],⟨areaIndex (0,3,8),false,(699323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[20, 35, 37, 123, 75, 18, 137],⟨areaIndex (2,3,8),false,(513669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[21, 36, 38, 124, 18, 52],⟨areaIndex (2,4,8),false,(4303/8000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[22, 37, 39, 125, 138, 27],⟨areaIndex (2,5,8),true,(18693/100000)⟩⟩,
   .regular ⟨.polynomial 27,[156, 154, 17],⟨areaIndex (0,3,4),true,(335029/1000000)⟩⟩, .regular ⟨.polynomial 28,[157, 15, 40],⟨areaIndex (0,3,5),true,(237299/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(237299/500000)⟩, ⟨areaIndex (0,3,4),true,(335029/1000000)⟩, ⟨areaIndex (2,5,8),true,(18693/100000)⟩,
   ⟨areaIndex (2,4,8),false,(4303/8000)⟩, ⟨areaIndex (2,3,8),false,(513669/1000000)⟩, ⟨areaIndex (0,3,8),false,(699323/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(106317/1000000)⟩, ⟨areaIndex (0,5,8),true,(117603/1000000)⟩, ⟨areaIndex (0,2,8),true,(155289/500000)⟩,
   ⟨areaIndex (3,7,8),true,(134337/1000000)⟩, ⟨areaIndex (2,5,7),true,(70977/500000)⟩, ⟨areaIndex (3,8,9),true,(2106/15625)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 57,[155, 7, 128],⟨areaIndex (0,4,5),true,(303603/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 139, 10],⟨areaIndex (2,3,8),true,(81329/250000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 22, 127],⟨areaIndex (2,5,9),true,(8889/25000)⟩⟩, .regular ⟨.polynomial 31,[141, 23, 9],⟨areaIndex (2,8,9),true,(319923/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 136, 132],⟨areaIndex (3,4,5),true,(301213/1000000)⟩⟩, .regular ⟨.polynomial 32,[166, 143, 13, 145, 8],⟨areaIndex (0,2,7),true,(70191/500000)⟩⟩,
   .regular ⟨.polynomial 33,[57, 3, 148, 147, 29],⟨areaIndex (2,4,9),true,(21/125)⟩⟩, .regular ⟨.polynomial 34,[148, 145, 147, 9, 10],⟨areaIndex (2,5,7),true,(30463/200000)⟩⟩,
   .regular ⟨.polynomial 35,[170, 142, 9, 150, 88],⟨areaIndex (0,3,9),true,(183367/1000000)⟩⟩, .regular ⟨.polynomial 36,[60, 137, 40, 4, 31],⟨areaIndex (3,4,8),true,(118081/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[151, 144, 3, 5, 35],⟨areaIndex (2,3,4),true,(35431/200000)⟩⟩, .regular ⟨.polynomial 37,[152, 145, 4, 6, 91],⟨areaIndex (4,5,9),true,(376293/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(376293/1000000)⟩, ⟨areaIndex (2,3,4),true,(35431/200000)⟩, ⟨areaIndex (3,4,8),true,(118081/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(183367/1000000)⟩, ⟨areaIndex (2,5,7),true,(30463/200000)⟩, ⟨areaIndex (2,4,9),true,(21/125)⟩,
   ⟨areaIndex (0,2,7),true,(70191/500000)⟩, ⟨areaIndex (3,4,5),true,(301213/1000000)⟩, ⟨areaIndex (2,8,9),true,(319923/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(8889/25000)⟩, ⟨areaIndex (2,3,8),true,(81329/250000)⟩, ⟨areaIndex (0,4,5),true,(303603/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[43, 146, 5, 2, 92],⟨areaIndex (4,8,9),true,(75727/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 141, 12, 145, 122],⟨areaIndex (0,5,8),true,(31473/250000)⟩⟩,
   .regular ⟨.polynomial 58,[155, 54, 11, 142, 39],⟨areaIndex (2,5,8),true,(187721/1000000)⟩⟩, .regular ⟨.polynomial 7,[13, 143, 46, 147, 28],⟨areaIndex (3,4,8),true,(120951/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[158, 4, 13, 150, 103],⟨areaIndex (3,5,9),true,(8897/40000)⟩⟩, .regular ⟨.polynomial 42,[159, 4, 13, 151, 104],⟨areaIndex (3,8,9),true,(143261/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 38, 1, 158, 152, 10, 43],⟨areaIndex (2,3,7),true,(109511/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 157, 60, 27, 177, 4, 23],⟨areaIndex (0,5,7),true,(112573/500000)⟩⟩,
   .regular ⟨.polynomial 44,[178, 16, 35, 28, 11, 158, 24],⟨areaIndex (0,7,9),true,(77797/500000)⟩⟩, .regular ⟨.polynomial 61,[186, 62, 169, 21, 38, 16, 136],⟨areaIndex (0,4,7),true,(103951/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[16, 154, 160, 22, 30, 63, 45],⟨areaIndex (0,7,8),true,(78641/500000)⟩⟩, .regular ⟨.polynomial 63,[163, 155, 161, 18, 54, 64, 46],⟨areaIndex (4,7,8),true,(7623/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(7623/62500)⟩, ⟨areaIndex (0,7,8),true,(78641/500000)⟩, ⟨areaIndex (0,4,7),true,(103951/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(77797/500000)⟩, ⟨areaIndex (0,5,7),true,(112573/500000)⟩, ⟨areaIndex (2,3,7),true,(109511/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(143261/1000000)⟩, ⟨areaIndex (3,5,9),true,(8897/40000)⟩, ⟨areaIndex (3,4,8),true,(120951/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(187721/1000000)⟩, ⟨areaIndex (0,5,8),true,(31473/250000)⟩, ⟨areaIndex (4,8,9),true,(75727/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[7, 55, 21, 8, 166, 152, 47],⟨areaIndex (4,8,9),true,(162659/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 150, 159, 17, 167, 53, 112],⟨areaIndex (3,5,7),true,(93379/500000)⟩⟩,
   .regular ⟨.polynomial 47,[160, 11, 19, 158, 168, 154, 106],⟨areaIndex (5,8,9),true,(1091/8000)⟩⟩, .regular ⟨.polynomial 13,[16, 152, 22, 47, 168, 42, 50],⟨areaIndex (4,7,9),true,(179279/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[186, 6, 47],⟨areaIndex (0,3,4),true,(17299/50000)⟩⟩, .regular ⟨.polynomial 51,[187, 9, 3],⟨areaIndex (0,3,5),true,(63113/125000)⟩⟩,
   .regular ⟨.polynomial 52,[188, 7, 39],⟨areaIndex (0,3,8),true,(384619/1000000)⟩⟩, .regular ⟨.polynomial 53,[186, 17, 159],⟨areaIndex (0,4,5),true,(77973/250000)⟩⟩,
   .regular ⟨.polynomial 65,[13, 24, 6],⟨areaIndex (2,3,5),true,(56073/125000)⟩⟩, .regular ⟨.polynomial 54,[14, 171, 42],⟨areaIndex (2,3,8),true,(21053/62500)⟩⟩,
   .regular ⟨.polynomial 55,[174, 172, 10],⟨areaIndex (2,4,8),true,(4812/15625)⟩⟩, .regular ⟨.polynomial 17,[27, 55, 160],⟨areaIndex (2,5,9),true,(365921/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(365921/1000000)⟩, ⟨areaIndex (2,4,8),true,(4812/15625)⟩, ⟨areaIndex (2,3,8),true,(21053/62500)⟩,
   ⟨areaIndex (2,3,5),true,(56073/125000)⟩, ⟨areaIndex (0,4,5),true,(77973/250000)⟩, ⟨areaIndex (0,3,8),true,(384619/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(63113/125000)⟩, ⟨areaIndex (0,3,4),true,(17299/50000)⟩, ⟨areaIndex (4,7,9),true,(179279/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(1091/8000)⟩, ⟨areaIndex (3,5,7),true,(93379/500000)⟩, ⟨areaIndex (4,8,9),true,(162659/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[20, 168, 164],⟨areaIndex (3,4,5),true,(306951/1000000)⟩⟩, .regular ⟨.polynomial 56,[165, 13, 163],⟨areaIndex (4,5,7),true,(4812/15625)⟩⟩,
   .regular ⟨.polynomial 19,[166, 13, 11],⟨areaIndex (4,5,9),true,(196017/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(303983/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(634079/1000000)⟩⟩, .regular ⟨.polynomial 24,[9],⟨areaIndex (0,2,5),true,(77973/250000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(693049/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (3,4,5),false,(68927/125000)⟩⟩,
   .regular ⟨.polynomial 26,[33],⟨areaIndex (2,4,5),false,(164569/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[50, 54, 22, 203, 205, 187, 41],⟨areaIndex (2,7,9),true,(123177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[163, 171, 25, 26, 17, 9, 180],⟨areaIndex (3,4,7),true,(78777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[164, 172, 26, 27, 16, 179, 29],⟨areaIndex (3,7,8),true,(136671/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(136671/1000000)⟩, ⟨areaIndex (3,4,7),true,(78777/500000)⟩, ⟨areaIndex (2,7,9),true,(123177/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(164569/200000)⟩, ⟨areaIndex (3,4,5),false,(68927/125000)⟩, ⟨areaIndex (2,3,5),false,(693049/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(77973/250000)⟩, ⟨areaIndex (4,5,9),false,(634079/1000000)⟩, ⟨areaIndex (2,5,9),false,(303983/500000)⟩,
   ⟨areaIndex (4,5,9),true,(196017/500000)⟩, ⟨areaIndex (4,5,7),true,(4812/15625)⟩, ⟨areaIndex (3,4,5),true,(306951/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[52, 0, 186, 29, 6, 18, 34],⟨areaIndex (0,5,7),true,(61/250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 11, 41, 189, 191, 183, 32],⟨areaIndex (3,7,9),true,(107627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 178, 35, 15, 5],⟨areaIndex (2,5,8),false,(421877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[6, 179, 36, 16, 40, 14],⟨areaIndex (3,4,8),true,(26981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[7, 180, 37, 17, 45, 13],⟨areaIndex (4,8,9),true,(33143/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[56, 29, 191, 193, 194, 38],⟨areaIndex (2,5,7),true,(152451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 179, 8, 0, 20, 186, 36],⟨areaIndex (3,7,8),true,(17863/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[11, 183, 187, 3, 217, 216, 13],⟨areaIndex (0,2,8),true,(318273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[12, 184, 188, 4, 26, 24],⟨areaIndex (0,5,8),true,(68879/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[13, 185, 189, 5, 7, 29, 182],⟨areaIndex (7,8,9),true,(55009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[17, 31, 5, 186, 178, 177, 49],⟨areaIndex (0,3,8),false,(692227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[18, 32, 6, 187, 139, 16, 201],⟨areaIndex (2,3,8),false,(98903/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(98903/200000)⟩, ⟨areaIndex (0,3,8),false,(692227/1000000)⟩, ⟨areaIndex (7,8,9),true,(55009/500000)⟩,
   ⟨areaIndex (0,5,8),true,(68879/500000)⟩, ⟨areaIndex (0,2,8),true,(318273/1000000)⟩, ⟨areaIndex (3,7,8),true,(17863/125000)⟩,
   ⟨areaIndex (2,5,7),true,(152451/1000000)⟩, ⟨areaIndex (4,8,9),true,(33143/200000)⟩, ⟨areaIndex (3,4,8),true,(26981/200000)⟩,
   ⟨areaIndex (2,5,8),false,(421877/1000000)⟩, ⟨areaIndex (3,7,9),true,(107627/1000000)⟩, ⟨areaIndex (0,5,7),true,(61/250)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[19, 33, 7, 188, 15, 53],⟨areaIndex (2,4,8),false,(100109/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[20, 34, 8, 189, 202, 25],⟨areaIndex (2,5,8),true,(202931/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[220, 40, 15],⟨areaIndex (0,3,4),true,(70901/200000)⟩⟩, .regular ⟨.polynomial 28,[221, 14, 37],⟨areaIndex (0,3,5),true,(261879/500000)⟩⟩,
   .regular ⟨.polynomial 57,[219, 7, 192],⟨areaIndex (0,4,5),true,(161879/500000)⟩⟩, .regular ⟨.polynomial 29,[46, 203, 10],⟨areaIndex (2,3,8),true,(69083/200000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 20, 191],⟨areaIndex (2,5,9),true,(92157/250000)⟩⟩, .regular ⟨.polynomial 31,[205, 21, 9],⟨areaIndex (2,8,9),true,(65239/200000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 200, 196],⟨areaIndex (3,4,5),true,(64181/200000)⟩⟩, .regular ⟨.polynomial 32,[230, 207, 13, 209, 8],⟨areaIndex (0,2,7),true,(152281/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[59, 3, 212, 211, 27],⟨areaIndex (2,4,9),true,(37471/200000)⟩⟩, .regular ⟨.polynomial 34,[212, 209, 211, 9, 10],⟨areaIndex (2,5,7),true,(166647/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(166647/1000000)⟩, ⟨areaIndex (2,4,9),true,(37471/200000)⟩, ⟨areaIndex (0,2,7),true,(152281/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(64181/200000)⟩, ⟨areaIndex (2,8,9),true,(65239/200000)⟩, ⟨areaIndex (2,5,9),true,(92157/250000)⟩,
   ⟨areaIndex (2,3,8),true,(69083/200000)⟩, ⟨areaIndex (0,4,5),true,(161879/500000)⟩, ⟨areaIndex (0,3,5),true,(261879/500000)⟩,
   ⟨areaIndex (0,3,4),true,(70901/200000)⟩, ⟨areaIndex (2,5,8),true,(202931/1000000)⟩, ⟨areaIndex (2,4,8),false,(100109/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[234, 206, 9, 214, 152],⟨areaIndex (0,3,9),true,(94643/500000)⟩⟩, .regular ⟨.polynomial 66,[7, 207, 215, 21, 153],⟨areaIndex (3,8,9),true,(145979/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[215, 208, 3, 5, 33],⟨areaIndex (2,3,4),true,(3072/15625)⟩⟩, .regular ⟨.polynomial 37,[216, 209, 4, 6, 155],⟨areaIndex (4,5,9),true,(203701/500000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 204, 11, 208, 32],⟨areaIndex (0,5,8),true,(142939/1000000)⟩⟩, .regular ⟨.polynomial 58,[218, 50, 10, 205, 36],⟨areaIndex (2,5,8),true,(203329/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 206, 43, 210, 27],⟨areaIndex (3,4,8),true,(144033/1000000)⟩⟩, .regular ⟨.polynomial 67,[44, 5, 11, 0, 19],⟨areaIndex (4,8,9),true,(92959/500000)⟩⟩,
   .regular ⟨.polynomial 59,[222, 4, 13, 214, 167],⟨areaIndex (3,5,9),true,(58963/250000)⟩⟩, .regular ⟨.polynomial 42,[223, 1, 13, 215, 168],⟨areaIndex (3,8,9),true,(77821/500000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 36, 1, 222, 216, 10, 41],⟨areaIndex (2,3,7),true,(121373/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 221, 57, 27, 241, 5, 23],⟨areaIndex (0,5,7),true,(32117/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(32117/125000)⟩, ⟨areaIndex (2,3,7),true,(121373/1000000)⟩, ⟨areaIndex (3,8,9),true,(77821/500000)⟩,
   ⟨areaIndex (3,5,9),true,(58963/250000)⟩, ⟨areaIndex (4,8,9),true,(92959/500000)⟩, ⟨areaIndex (3,4,8),true,(144033/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(203329/1000000)⟩, ⟨areaIndex (0,5,8),true,(142939/1000000)⟩, ⟨areaIndex (4,5,9),true,(203701/500000)⟩,
   ⟨areaIndex (2,3,4),true,(3072/15625)⟩, ⟨areaIndex (3,8,9),true,(145979/1000000)⟩, ⟨areaIndex (0,3,9),true,(94643/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 44,[242, 16, 34, 28, 11, 222, 24],⟨areaIndex (0,7,9),true,(41553/250000)⟩⟩, .regular ⟨.polynomial 62,[15, 217, 223, 21, 29, 59, 42],⟨areaIndex (0,7,8),true,(176483/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[226, 218, 224, 17, 51, 60, 43],⟨areaIndex (4,7,8),true,(13853/100000)⟩⟩, .regular ⟨.polynomial 45,[6, 52, 20, 8, 229, 215, 44],⟨areaIndex (4,8,9),true,(96947/500000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 213, 222, 16, 230, 50, 175],⟨areaIndex (3,5,7),true,(203999/1000000)⟩⟩, .regular ⟨.polynomial 47,[223, 11, 18, 221, 231, 217, 169],⟨areaIndex (5,8,9),true,(73501/500000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 215, 21, 44, 231, 40, 47],⟨areaIndex (4,7,9),true,(23899/125000)⟩⟩, .regular ⟨.polynomial 51,[249, 7, 2],⟨areaIndex (0,3,5),true,(110787/200000)⟩⟩,
   .regular ⟨.polynomial 52,[250, 6, 37],⟨areaIndex (0,3,8),true,(412387/1000000)⟩⟩, .regular ⟨.polynomial 53,[248, 16, 221],⟨areaIndex (0,4,5),true,(328939/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 22, 5],⟨areaIndex (2,3,5),true,(492019/1000000)⟩⟩, .regular ⟨.polynomial 54,[12, 233, 40],⟨areaIndex (2,3,8),true,(357277/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(357277/1000000)⟩, ⟨areaIndex (2,3,5),true,(492019/1000000)⟩, ⟨areaIndex (0,4,5),true,(328939/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(412387/1000000)⟩, ⟨areaIndex (0,3,5),true,(110787/200000)⟩, ⟨areaIndex (4,7,9),true,(23899/125000)⟩,
   ⟨areaIndex (5,8,9),true,(73501/500000)⟩, ⟨areaIndex (3,5,7),true,(203999/1000000)⟩, ⟨areaIndex (4,8,9),true,(96947/500000)⟩,
   ⟨areaIndex (4,7,8),true,(13853/100000)⟩, ⟨areaIndex (0,7,8),true,(176483/1000000)⟩, ⟨areaIndex (0,7,9),true,(41553/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 55,[236, 234, 9],⟨areaIndex (2,4,8),true,(32453/100000)⟩⟩, .regular ⟨.polynomial 17,[25, 51, 222],⟨areaIndex (2,5,9),true,(47853/125000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 230, 226],⟨areaIndex (3,4,5),true,(330033/1000000)⟩⟩, .regular ⟨.polynomial 56,[227, 12, 225],⟨areaIndex (4,5,7),true,(32453/100000)⟩⟩,
   .regular ⟨.polynomial 19,[228, 12, 10],⟨areaIndex (4,5,9),true,(54237/125000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (2,5,9),false,(70763/125000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(77147/125000)⟩⟩, .regular ⟨.polynomial 24,[9],⟨areaIndex (0,2,5),true,(328939/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(669967/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (3,4,5),false,(507981/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[31],⟨areaIndex (2,4,5),false,(12553/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[48, 52, 21, 265, 267, 249, 39],⟨areaIndex (2,7,9),true,(124329/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(124329/1000000)⟩, ⟨areaIndex (2,4,5),false,(12553/15625)⟩, ⟨areaIndex (3,4,5),false,(507981/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(669967/1000000)⟩, ⟨areaIndex (0,2,5),true,(328939/1000000)⟩, ⟨areaIndex (4,5,9),false,(77147/125000)⟩,
   ⟨areaIndex (2,5,9),false,(70763/125000)⟩, ⟨areaIndex (4,5,9),true,(54237/125000)⟩, ⟨areaIndex (4,5,7),true,(32453/100000)⟩,
   ⟨areaIndex (3,4,5),true,(330033/1000000)⟩, ⟨areaIndex (2,5,9),true,(47853/125000)⟩, ⟨areaIndex (2,4,8),true,(32453/100000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[225, 233, 23, 24, 15, 240, 26],⟨areaIndex (3,7,8),true,(29007/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[49, 0, 247, 26, 5, 17, 32],⟨areaIndex (0,5,7),true,(274783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 10, 38, 250, 252, 244, 29],⟨areaIndex (3,7,9),true,(3423/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 239, 33, 14, 4],⟨areaIndex (2,5,8),false,(192931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[5, 240, 34, 15, 37, 13],⟨areaIndex (3,4,8),true,(6243/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[6, 241, 35, 16, 42, 12],⟨areaIndex (4,8,9),true,(1231/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[53, 27, 252, 254, 255, 36],⟨areaIndex (2,5,7),true,(166721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[13, 240, 7, 0, 19, 247, 33],⟨areaIndex (3,7,8),true,(9679/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[10, 244, 248, 3, 278, 277, 12],⟨areaIndex (0,2,8),true,(329599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,7, false⟩,[11, 245, 249, 4, 28, 17],⟨areaIndex (5,7,8),true,(96761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[12, 246, 250, 5, 7, 27, 243],⟨areaIndex (7,8,9),true,(28501/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[16, 29, 5, 247, 199, 14, 261],⟨areaIndex (2,3,8),false,(468307/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(468307/1000000)⟩, ⟨areaIndex (7,8,9),true,(28501/250000)⟩, ⟨areaIndex (5,7,8),true,(96761/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(329599/1000000)⟩, ⟨areaIndex (3,7,8),true,(9679/62500)⟩, ⟨areaIndex (2,5,7),true,(166721/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(1231/6250)⟩, ⟨areaIndex (3,4,8),true,(6243/40000)⟩, ⟨areaIndex (2,5,8),false,(192931/500000)⟩,
   ⟨areaIndex (3,7,9),true,(3423/31250)⟩, ⟨areaIndex (0,5,7),true,(274783/1000000)⟩, ⟨areaIndex (3,7,8),true,(29007/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[17, 30, 6, 248, 13, 49],⟨areaIndex (2,4,8),false,(92549/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[18, 31, 7, 249, 262, 23],⟨areaIndex (2,5,8),true,(111493/500000)⟩⟩,
   .regular ⟨.polynomial 68,[260, 4],⟨areaIndex (2,4,5),true,(696611/1000000)⟩⟩, .regular ⟨.polynomial 28,[281, 13, 34],⟨areaIndex (0,3,5),true,(285891/500000)⟩⟩,
   .regular ⟨.polynomial 69,[41, 9, 35],⟨areaIndex (2,3,5),true,(492093/1000000)⟩⟩, .regular ⟨.polynomial 29,[42, 263, 9],⟨areaIndex (2,3,8),true,(369237/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 18, 251],⟨areaIndex (2,5,9),true,(7681/20000)⟩⟩, .regular ⟨.polynomial 31,[265, 19, 8],⟨areaIndex (2,8,9),true,(331333/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 260, 256],⟨areaIndex (3,4,5),true,(13683/40000)⟩⟩, .regular ⟨.polynomial 70,[257, 42, 11],⟨areaIndex (4,5,7),true,(328291/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[55, 3, 272, 7, 25],⟨areaIndex (2,4,9),true,(209401/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 269, 271, 9, 10],⟨areaIndex (2,5,7),true,(36963/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(36963/200000)⟩, ⟨areaIndex (2,4,9),true,(209401/1000000)⟩, ⟨areaIndex (4,5,7),true,(328291/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(13683/40000)⟩, ⟨areaIndex (2,8,9),true,(331333/1000000)⟩, ⟨areaIndex (2,5,9),true,(7681/20000)⟩,
   ⟨areaIndex (2,3,8),true,(369237/1000000)⟩, ⟨areaIndex (2,3,5),true,(492093/1000000)⟩, ⟨areaIndex (0,3,5),true,(285891/500000)⟩,
   ⟨areaIndex (2,4,5),true,(696611/1000000)⟩, ⟨areaIndex (2,5,8),true,(111493/500000)⟩, ⟨areaIndex (2,4,8),false,(92549/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 4,[7, 266, 274, 3, 212],⟨areaIndex (3,5,9),true,(253521/1000000)⟩⟩, .regular ⟨.polynomial 66,[7, 267, 275, 20, 213],⟨areaIndex (3,8,9),true,(159653/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 268, 3, 5, 31],⟨areaIndex (2,3,4),true,(27629/125000)⟩⟩, .regular ⟨.polynomial 40,[12, 2, 8, 6, 30],⟨areaIndex (4,5,9),true,(459693/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 46, 9, 264, 33],⟨areaIndex (2,5,8),true,(223793/1000000)⟩⟩, .regular ⟨.polynomial 71,[48, 265, 269, 7, 31],⟨areaIndex (5,7,8),true,(1949/20000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 266, 41, 270, 26],⟨areaIndex (3,4,8),true,(16721/100000)⟩⟩, .regular ⟨.polynomial 67,[42, 5, 11, 0, 19],⟨areaIndex (4,8,9),true,(11447/50000)⟩⟩,
   .regular ⟨.polynomial 59,[282, 4, 13, 274, 227],⟨areaIndex (3,5,9),true,(256431/1000000)⟩⟩, .regular ⟨.polynomial 42,[283, 1, 13, 275, 228],⟨areaIndex (3,8,9),true,(170279/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 34, 1, 282, 276, 10, 39],⟨areaIndex (2,3,7),true,(677/5000)⟩⟩, .regular ⟨.polynomial 43,[19, 281, 54, 26, 301, 6, 23],⟨areaIndex (0,5,7),true,(301567/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(301567/1000000)⟩, ⟨areaIndex (2,3,7),true,(677/5000)⟩, ⟨areaIndex (3,8,9),true,(170279/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(256431/1000000)⟩, ⟨areaIndex (4,8,9),true,(11447/50000)⟩, ⟨areaIndex (3,4,8),true,(16721/100000)⟩,
   ⟨areaIndex (5,7,8),true,(1949/20000)⟩, ⟨areaIndex (2,5,8),true,(223793/1000000)⟩, ⟨areaIndex (4,5,9),true,(459693/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(27629/125000)⟩, ⟨areaIndex (3,8,9),true,(159653/1000000)⟩, ⟨areaIndex (3,5,9),true,(253521/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 63,[284, 276, 282, 15, 47, 55, 39],⟨areaIndex (4,7,8),true,(15921/100000)⟩⟩, .regular ⟨.polynomial 45,[4, 48, 18, 6, 287, 273, 40],⟨areaIndex (4,8,9),true,(116487/500000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 271, 280, 14, 288, 16, 233],⟨areaIndex (3,5,7),true,(2789/12500)⟩⟩, .regular ⟨.polynomial 47,[281, 10, 16, 279, 289, 275, 227],⟨areaIndex (5,8,9),true,(159921/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 29, 282, 286, 290, 3, 235],⟨areaIndex (3,7,8),true,(159/1000)⟩⟩, .regular ⟨.polynomial 13,[14, 274, 20, 41, 26, 38, 44],⟨areaIndex (4,7,9),true,(104027/500000)⟩⟩,
   .regular ⟨.polynomial 65,[7, 18, 3],⟨areaIndex (2,3,5),true,(108667/200000)⟩⟩, .regular ⟨.polynomial 54,[8, 289, 2],⟨areaIndex (2,3,8),true,(1937/5000)⟩⟩,
   .regular ⟨.polynomial 55,[292, 290, 7],⟨areaIndex (2,4,8),true,(34521/100000)⟩⟩, .regular ⟨.polynomial 17,[21, 45, 278],⟨areaIndex (2,5,9),true,(12567/31250)⟩⟩,
   .regular ⟨.polynomial 18,[15, 286, 282],⟨areaIndex (3,4,5),true,(35321/100000)⟩⟩, .regular ⟨.polynomial 56,[283, 10, 17],⟨areaIndex (4,5,7),true,(17483/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(17483/50000)⟩, ⟨areaIndex (3,4,5),true,(35321/100000)⟩, ⟨areaIndex (2,5,9),true,(12567/31250)⟩,
   ⟨areaIndex (2,4,8),true,(34521/100000)⟩, ⟨areaIndex (2,3,8),true,(1937/5000)⟩, ⟨areaIndex (2,3,5),true,(108667/200000)⟩,
   ⟨areaIndex (4,7,9),true,(104027/500000)⟩, ⟨areaIndex (3,7,8),true,(159/1000)⟩, ⟨areaIndex (5,8,9),true,(159921/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(2789/12500)⟩, ⟨areaIndex (4,8,9),true,(116487/500000)⟩, ⟨areaIndex (4,7,8),true,(15921/100000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[284, 10, 8],⟨areaIndex (4,5,9),true,(97179/200000)⟩⟩, .regular ⟨.polynomial 20,[34],⟨areaIndex (2,4,9),false,(303389/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(102821/200000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (4,5,9),false,(18683/31250)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(64679/100000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (3,4,5),false,(91333/200000)⟩⟩,
   .regular ⟨.polynomial 26,[27],⟨areaIndex (2,4,5),false,(97371/125000)⟩⟩, .regular ⟨.polynomial 26,[40],⟨areaIndex (2,3,4),false,(303389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[283, 17, 20, 322, 324, 306, 10],⟨areaIndex (2,7,9),true,(25133/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[2, 9, 33, 305, 307, 299, 24],⟨areaIndex (3,7,9),true,(112511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[3, 294, 29, 13, 3],⟨areaIndex (2,4,8),false,(18487/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 295, 30, 14, 4],⟨areaIndex (2,5,8),false,(170379/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(170379/500000)⟩, ⟨areaIndex (2,4,8),false,(18487/40000)⟩, ⟨areaIndex (3,7,9),true,(112511/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25133/200000)⟩, ⟨areaIndex (2,3,4),false,(303389/1000000)⟩, ⟨areaIndex (2,4,5),false,(97371/125000)⟩,
   ⟨areaIndex (3,4,5),false,(91333/200000)⟩, ⟨areaIndex (2,3,5),false,(64679/100000)⟩, ⟨areaIndex (4,5,9),false,(18683/31250)⟩,
   ⟨areaIndex (2,5,9),false,(102821/200000)⟩, ⟨areaIndex (2,4,9),false,(303389/1000000)⟩, ⟨areaIndex (4,5,9),true,(97179/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[5, 296, 31, 15, 10, 9],⟨areaIndex (2,8,9),false,(39219/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[6, 297, 32, 16, 34, 14],⟨areaIndex (3,4,8),true,(91459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[7, 298, 33, 17, 39, 13],⟨areaIndex (4,8,9),true,(24033/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[8, 299, 34, 18, 17, 11],⟨areaIndex (5,8,9),false,(2669/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 27, 310, 312, 49, 35],⟨areaIndex (2,5,7),true,(37041/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 298, 8, 0, 21, 305, 31],⟨areaIndex (3,7,8),true,(34819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[5, 55, 9, 312, 51, 302, 17],⟨areaIndex (4,5,7),true,(90407/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[13, 303, 307, 5, 40, 12],⟨areaIndex (2,4,8),false,(416681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[14, 304, 308, 6, 310, 16],⟨areaIndex (4,8,9),false,(33541/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,7, false⟩,[15, 305, 309, 7, 30, 2],⟨areaIndex (5,7,8),true,(29771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[16, 306, 310, 8, 12, 28, 303],⟨areaIndex (7,8,9),true,(30101/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,3, true⟩,[19, 31, 8, 307, 15, 18, 321],⟨areaIndex (2,3,8),false,(87971/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(87971/200000)⟩, ⟨areaIndex (7,8,9),true,(30101/250000)⟩, ⟨areaIndex (5,7,8),true,(29771/250000)⟩,
   ⟨areaIndex (4,8,9),false,(33541/100000)⟩, ⟨areaIndex (2,4,8),false,(416681/1000000)⟩, ⟨areaIndex (4,5,7),true,(90407/250000)⟩,
   ⟨areaIndex (3,7,8),true,(34819/200000)⟩, ⟨areaIndex (2,5,7),true,(37041/200000)⟩, ⟨areaIndex (5,8,9),false,(2669/12500)⟩,
   ⟨areaIndex (4,8,9),true,(24033/100000)⟩, ⟨areaIndex (3,4,8),true,(91459/500000)⟩, ⟨areaIndex (2,8,9),false,(39219/100000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 68,[318, 2],⟨areaIndex (2,4,5),true,(359467/500000)⟩⟩, .regular ⟨.polynomial 69,[38, 8, 34],⟨areaIndex (2,3,5),true,(21749/40000)⟩⟩,
   .regular ⟨.polynomial 29,[39, 320, 8],⟨areaIndex (2,3,8),true,(80499/200000)⟩⟩, .regular ⟨.polynomial 29,[3, 321, 9],⟨areaIndex (2,3,7),false,(4319/25000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 41, 322],⟨areaIndex (3,7,8),false,(42291/200000)⟩⟩, .regular ⟨.polynomial 73,[9, 325, 323],⟨areaIndex (4,7,8),false,(230681/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 21, 311],⟨areaIndex (2,5,9),true,(40387/100000)⟩⟩, .regular ⟨.polynomial 31,[325, 22, 8],⟨areaIndex (2,8,9),true,(339069/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 320, 316],⟨areaIndex (3,4,5),true,(184459/500000)⟩⟩, .regular ⟨.polynomial 70,[317, 44, 11],⟨areaIndex (4,5,7),true,(185647/500000)⟩⟩,
   .regular ⟨.polynomial 74,[10, 32, 332, 37, 2],⟨areaIndex (2,3,4),false,(149443/500000)⟩⟩, .regular ⟨.polynomial 4,[9, 325, 333, 2, 0],⟨areaIndex (3,5,9),true,(283973/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(283973/1000000)⟩, ⟨areaIndex (2,3,4),false,(149443/500000)⟩, ⟨areaIndex (4,5,7),true,(185647/500000)⟩,
   ⟨areaIndex (3,4,5),true,(184459/500000)⟩, ⟨areaIndex (2,8,9),true,(339069/1000000)⟩, ⟨areaIndex (2,5,9),true,(40387/100000)⟩,
   ⟨areaIndex (4,7,8),false,(230681/1000000)⟩, ⟨areaIndex (3,7,8),false,(42291/200000)⟩, ⟨areaIndex (2,3,7),false,(4319/25000)⟩,
   ⟨areaIndex (2,3,8),true,(80499/200000)⟩, ⟨areaIndex (2,3,5),true,(21749/40000)⟩, ⟨areaIndex (2,4,5),true,(359467/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 66,[9, 326, 334, 22, 1],⟨areaIndex (3,8,9),true,(91077/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 33, 12, 327, 4],⟨areaIndex (2,4,9),false,(30313/100000)⟩⟩,
   .regular ⟨.polynomial 75,[5, 44, 328, 4, 34],⟨areaIndex (3,4,7),true,(9307/50000)⟩⟩, .regular ⟨.polynomial 6,[13, 323, 14, 327, 33],⟨areaIndex (2,5,8),true,(12857/50000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 4, 9, 7, 35],⟨areaIndex (4,5,9),true,(68251/125000)⟩⟩, .regular ⟨.polynomial 40,[36, 37, 10, 8, 16],⟨areaIndex (3,5,9),false,(165309/500000)⟩⟩,
   .regular ⟨.polynomial 76,[2, 6, 11, 330, 37],⟨areaIndex (5,8,9),true,(21371/125000)⟩⟩, .regular ⟨.polynomial 58,[18, 0, 12, 327, 39],⟨areaIndex (2,5,8),true,(4194/15625)⟩⟩,
   .regular ⟨.polynomial 77,[340, 26, 338, 5, 14],⟨areaIndex (2,3,7),true,(14523/100000)⟩⟩, .regular ⟨.polynomial 78,[341, 22, 339, 51, 15],⟨areaIndex (2,7,9),true,(132419/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[19, 330, 49, 334, 34],⟨areaIndex (3,4,8),true,(6377/31250)⟩⟩, .regular ⟨.polynomial 67,[50, 10, 15, 0, 23],⟨areaIndex (4,8,9),true,(60053/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(60053/200000)⟩, ⟨areaIndex (3,4,8),true,(6377/31250)⟩, ⟨areaIndex (2,7,9),true,(132419/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(14523/100000)⟩, ⟨areaIndex (2,5,8),true,(4194/15625)⟩, ⟨areaIndex (5,8,9),true,(21371/125000)⟩,
   ⟨areaIndex (3,5,9),false,(165309/500000)⟩, ⟨areaIndex (4,5,9),true,(68251/125000)⟩, ⟨areaIndex (2,5,8),true,(12857/50000)⟩,
   ⟨areaIndex (3,4,7),true,(9307/50000)⟩, ⟨areaIndex (2,4,9),false,(30313/100000)⟩, ⟨areaIndex (3,8,9),true,(91077/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 67,[24, 27, 51, 11, 16],⟨areaIndex (3,4,8),false,(31207/125000)⟩⟩, .regular ⟨.polynomial 79,[5, 12, 17, 337, 25],⟨areaIndex (5,8,9),true,(182847/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 0, 18, 334, 29],⟨areaIndex (2,5,8),true,(282203/1000000)⟩⟩, .regular ⟨.polynomial 80,[339, 3, 14, 335, 35],⟨areaIndex (3,4,8),true,(5253/25000)⟩⟩,
   .regular ⟨.polynomial 59,[350, 11, 21, 342, 10],⟨areaIndex (2,4,9),true,(33399/125000)⟩⟩, .regular ⟨.polynomial 59,[351, 12, 22, 343, 15],⟨areaIndex (3,5,9),true,(291421/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[352, 6, 22, 344, 16],⟨areaIndex (3,8,9),true,(196147/1000000)⟩⟩, .regular ⟨.polynomial 11,[22, 349, 339, 10, 343, 351, 6],⟨areaIndex (2,5,7),true,(22617/100000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 10, 2, 352, 346, 0, 28],⟨areaIndex (4,5,9),true,(561401/1000000)⟩⟩, .regular ⟨.polynomial 81,[341, 11, 7, 353, 0, 351, 36],⟨areaIndex (2,5,7),true,(9723/40000)⟩⟩,
   .regular ⟨.polynomial 82,[25, 26, 4, 61, 348, 7, 54],⟨areaIndex (2,3,8),true,(421397/1000000)⟩⟩, .regular ⟨.polynomial 83,[55, 35, 34, 4, 6, 347, 7],⟨areaIndex (2,5,9),false,(231069/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(231069/500000)⟩, ⟨areaIndex (2,3,8),true,(421397/1000000)⟩, ⟨areaIndex (2,5,7),true,(9723/40000)⟩,
   ⟨areaIndex (4,5,9),true,(561401/1000000)⟩, ⟨areaIndex (2,5,7),true,(22617/100000)⟩, ⟨areaIndex (3,8,9),true,(196147/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(291421/1000000)⟩, ⟨areaIndex (2,4,9),true,(33399/125000)⟩, ⟨areaIndex (3,4,8),true,(5253/25000)⟩,
   ⟨areaIndex (2,5,8),true,(282203/1000000)⟩, ⟨areaIndex (5,8,9),true,(182847/1000000)⟩, ⟨areaIndex (3,4,8),false,(31207/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 84,[0, 31, 341, 1, 14, 348, 5],⟨areaIndex (2,5,7),false,(117811/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(117811/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (2,5,7)) (low := (9723/40000))
    (high := (117811/500000)) hb28
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmppmmpStage0
