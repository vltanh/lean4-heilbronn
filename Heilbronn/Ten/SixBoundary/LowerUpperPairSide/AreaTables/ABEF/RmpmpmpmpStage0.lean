module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((12389/100000),(621319/1000000)), ((106151/1000000),(299233/1000000)), ((93/250),(881847/1000000)), ((416177/1000000),(907/1000)), ((106151/1000000),(299233/1000000)), ((603047/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((145031/500000),(733481/1000000)), ((183973/1000000),(329017/500000)), ((216207/500000),(907/1000)), ((171639/500000),(86201/100000)), ((278773/500000),(1)), ((119889/1000000),(591763/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(212033959/250000000)⟩, ⟨areaIndex (2,4,9),false,(785319601787/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869125043/1000000000)⟩, ⟨areaIndex (1,5,9),false,(956665234213/1000000000000)⟩,
   ⟨areaIndex (1,3,4),false,(893849/1000000)⟩, ⟨areaIndex (0,5,9),false,(87611/100000)⟩, ⟨areaIndex (0,4,9),false,(877307231233/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(87611/100000)⟩, ⟨areaIndex (0,3,4),false,(845083442663/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(635559023003/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (0,1,3),false,(706804182673/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(106151/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(106151/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(293195817327/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(206822965169/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(106151/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (212033959/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (785319601787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869125043/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (956665234213/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (893849/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (87611/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (877307231233/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (87611/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (845083442663/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (635559023003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (706804182673/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (106151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (106151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (293195817327/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (206822965169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (106151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 8 2 3 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 1 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 1 3 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 7 1 3 4 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 0 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 1 2 3 4

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,4,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,4,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 3 4 5 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 5 0 2 4 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 3 5 1 2 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 7 0 1 3 4

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (1,5,8) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 3 1 5 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 0 7 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 9 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (3,5,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 41, 25],⟨areaIndex (1,4,8),false,(707849/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 36, 32],⟨areaIndex (3,4,7),false,(341563/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 36, 27],⟨areaIndex (2,4,8),false,(341563/500000)⟩⟩, .regular ⟨.polynomial 3,[67, 46, 66, 50, 16],⟨areaIndex (1,2,4),true,(26543/250000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 46, 66, 51, 17],⟨areaIndex (1,2,5),true,(1618/15625)⟩⟩, .regular ⟨.polynomial 5,[48, 43, 46, 44, 4],⟨areaIndex (1,3,7),true,(3259/31250)⟩⟩,
   .regular ⟨.polynomial 6,[2, 39, 50, 42, 8],⟨areaIndex (1,2,3),true,(47379/500000)⟩⟩, .regular ⟨.polynomial 7,[0, 31, 50, 40, 11],⟨areaIndex (1,3,9),true,(105403/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 29, 2, 33, 6],⟨areaIndex (1,3,8),true,(109599/1000000)⟩⟩, .regular ⟨.polynomial 9,[68, 35, 65, 40, 13],⟨areaIndex (0,4,7),true,(19553/200000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 36, 53, 41, 14],⟨areaIndex (1,4,7),true,(109067/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 49, 37, 56, 42, 2, 10],⟨areaIndex (2,3,7),true,(35559/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(35559/250000)⟩, ⟨areaIndex (1,4,7),true,(109067/1000000)⟩, ⟨areaIndex (0,4,7),true,(19553/200000)⟩,
   ⟨areaIndex (1,3,8),true,(109599/1000000)⟩, ⟨areaIndex (1,3,9),true,(105403/1000000)⟩, ⟨areaIndex (1,2,3),true,(47379/500000)⟩,
   ⟨areaIndex (1,3,7),true,(3259/31250)⟩, ⟨areaIndex (1,2,5),true,(1618/15625)⟩, ⟨areaIndex (1,2,4),true,(26543/250000)⟩,
   ⟨areaIndex (2,4,8),false,(341563/500000)⟩, ⟨areaIndex (3,4,7),false,(341563/500000)⟩, ⟨areaIndex (1,4,8),false,(707849/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 42, 34, 71, 65, 44, 16],⟨areaIndex (0,5,8),true,(30763/250000)⟩⟩, .regular ⟨.polynomial 13,[55, 44, 36, 9, 7, 45, 17],⟨areaIndex (1,5,7),true,(3027/25000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 10, 52, 50, 5, 45, 11],⟨areaIndex (1,3,7),true,(24771/200000)⟩⟩, .regular ⟨.polynomial 15,[42, 61, 55, 3, 57, 46, 21],⟨areaIndex (2,5,7),true,(49387/500000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 38, 46, 71, 73, 43, 19],⟨areaIndex (0,4,8),true,(127431/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 34, 53, 55, 13, 38, 23],⟨areaIndex (2,7,8),true,(11639/125000)⟩⟩,
   .regular ⟨.polynomial 18,[79, 72, 3],⟨areaIndex (0,1,3),true,(61971/200000)⟩⟩, .regular ⟨.polynomial 19,[77, 73, 7],⟨areaIndex (0,2,3),true,(82059/250000)⟩⟩,
   .regular ⟨.polynomial 20,[78, 69, 2],⟨areaIndex (0,2,8),true,(34889/125000)⟩⟩, .regular ⟨.polynomial 21,[74, 8, 43],⟨areaIndex (0,3,5),true,(77263/250000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 60, 39],⟨areaIndex (1,4,8),true,(295067/1000000)⟩⟩, .regular ⟨.polynomial 23,[54, 5, 40],⟨areaIndex (2,4,8),true,(34889/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(34889/125000)⟩, ⟨areaIndex (1,4,8),true,(295067/1000000)⟩, ⟨areaIndex (0,3,5),true,(77263/250000)⟩,
   ⟨areaIndex (0,2,8),true,(34889/125000)⟩, ⟨areaIndex (0,2,3),true,(82059/250000)⟩, ⟨areaIndex (0,1,3),true,(61971/200000)⟩,
   ⟨areaIndex (2,7,8),true,(11639/125000)⟩, ⟨areaIndex (0,4,8),true,(127431/1000000)⟩, ⟨areaIndex (2,5,7),true,(49387/500000)⟩,
   ⟨areaIndex (1,3,7),true,(24771/200000)⟩, ⟨areaIndex (1,5,7),true,(3027/25000)⟩, ⟨areaIndex (0,5,8),true,(30763/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[8, 52, 38],⟨areaIndex (2,5,9),true,(142387/500000)⟩⟩, .regular ⟨.polynomial 25,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[37, 64, 75, 87, 78, 18, 46],⟨areaIndex (3,7,9),true,(122031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[38, 65, 76, 88, 78, 67, 46],⟨areaIndex (4,5,7),true,(23731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[38, 53, 11, 81, 9, 71],⟨areaIndex (1,3,8),true,(111217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[39, 54, 12, 82, 9, 65],⟨areaIndex (2,3,8),true,(22499/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[39, 52, 17, 83, 93, 36, 70],⟨areaIndex (1,4,8),false,(681547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[40, 53, 18, 84, 90, 35, 63],⟨areaIndex (2,4,8),false,(325693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[40, 48, 80, 22, 96, 28, 76],⟨areaIndex (1,2,7),true,(23599/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[40, 47, 81, 83, 16, 52, 48],⟨areaIndex (4,7,8),true,(48327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[40, 59, 11, 5, 47, 46],⟨areaIndex (0,1,8),false,(291277/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[41, 60, 12, 6, 97, 13, 86],⟨areaIndex (0,5,8),true,(1027/6250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1027/6250)⟩, ⟨areaIndex (0,1,8),false,(291277/500000)⟩, ⟨areaIndex (4,7,8),true,(48327/500000)⟩,
   ⟨areaIndex (1,2,7),true,(23599/250000)⟩, ⟨areaIndex (2,4,8),false,(325693/500000)⟩, ⟨areaIndex (1,4,8),false,(681547/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(22499/200000)⟩, ⟨areaIndex (1,3,8),true,(111217/1000000)⟩, ⟨areaIndex (4,5,7),true,(23731/250000)⟩,
   ⟨areaIndex (3,7,9),true,(122031/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,9),true,(142387/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[42, 61, 13, 7, 80, 69, 65],⟨areaIndex (2,8,9),true,(116143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 3, 75, 26, 30, 73, 7],⟨areaIndex (2,3,7),true,(35873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[7, 4, 76, 27, 82, 67, 1],⟨areaIndex (2,7,9),true,(30521/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[44, 53, 76, 25, 16, 58, 54],⟨areaIndex (4,7,8),true,(112643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[44, 66, 71, 2, 35, 82, 80],⟨areaIndex (1,5,7),true,(41817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[45, 67, 72, 3, 45],⟨areaIndex (3,4,7),false,(596761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[46, 68, 73, 4, 16, 69],⟨areaIndex (3,5,7),false,(301787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[11, 3, 25, 74, 107, 106, 103],⟨areaIndex (0,1,7),true,(24287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[45, 58, 5, 28, 20, 63, 59],⟨areaIndex (4,7,8),true,(113407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 0, 66, 70, 88, 30],⟨areaIndex (1,3,8),true,(12851/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 1, 67, 71, 82, 8],⟨areaIndex (2,3,8),true,(68053/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[47, 62, 67, 72, 70, 19, 61],⟨areaIndex (5,7,8),true,(59091/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(59091/500000)⟩, ⟨areaIndex (2,3,8),true,(68053/500000)⟩, ⟨areaIndex (1,3,8),true,(12851/100000)⟩,
   ⟨areaIndex (4,7,8),true,(113407/1000000)⟩, ⟨areaIndex (0,1,7),true,(24287/200000)⟩, ⟨areaIndex (3,5,7),false,(301787/500000)⟩,
   ⟨areaIndex (3,4,7),false,(596761/1000000)⟩, ⟨areaIndex (1,5,7),true,(41817/250000)⟩, ⟨areaIndex (4,7,8),true,(112643/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(30521/250000)⟩, ⟨areaIndex (2,3,7),true,(35873/200000)⟩, ⟨areaIndex (2,8,9),true,(116143/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 0, 69, 70, 81, 23, 9],⟨areaIndex (2,8,9),true,(12703/100000)⟩⟩, .regular ⟨.polynomial 26,[5, 98, 87],⟨areaIndex (0,1,8),true,(61487/200000)⟩⟩,
   .regular ⟨.polynomial 27,[103, 14, 72],⟨areaIndex (0,3,5),true,(4379/12500)⟩⟩, .regular ⟨.polynomial 28,[105, 99, 24],⟨areaIndex (0,3,9),true,(308031/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[58, 6, 77],⟨areaIndex (1,4,8),false,(672339/1000000)⟩⟩, .regular ⟨.polynomial 2,[57, 6, 78],⟨areaIndex (2,4,8),false,(32001/50000)⟩⟩,
   .regular ⟨.polynomial 29,[85, 36, 9],⟨areaIndex (2,4,8),true,(299519/1000000)⟩⟩, .regular ⟨.polynomial 30,[80, 76, 10],⟨areaIndex (3,4,7),true,(299407/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[78, 77, 8],⟨areaIndex (3,5,7),true,(152091/500000)⟩⟩, .regular ⟨.polynomial 3,[121, 100, 120, 50, 70],⟨areaIndex (1,2,4),true,(26609/250000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 91, 102, 94, 60],⟨areaIndex (1,2,3),true,(9479/100000)⟩⟩, .regular ⟨.polynomial 7,[0, 83, 102, 92, 63],⟨areaIndex (1,3,9),true,(105413/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(105413/1000000)⟩, ⟨areaIndex (1,2,3),true,(9479/100000)⟩, ⟨areaIndex (1,2,4),true,(26609/250000)⟩,
   ⟨areaIndex (3,5,7),true,(152091/500000)⟩, ⟨areaIndex (3,4,7),true,(299407/1000000)⟩, ⟨areaIndex (2,4,8),true,(299519/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(32001/50000)⟩, ⟨areaIndex (1,4,8),false,(672339/1000000)⟩, ⟨areaIndex (0,3,9),true,(308031/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(4379/12500)⟩, ⟨areaIndex (0,1,8),true,(61487/200000)⟩, ⟨areaIndex (2,8,9),true,(12703/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[32, 93, 74, 96, 78, 22, 34],⟨areaIndex (4,7,9),true,(24821/250000)⟩⟩, .regular ⟨.polynomial 14,[82, 3, 99, 97, 15, 92, 7],⟨areaIndex (1,3,7),true,(134983/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[89, 29, 102, 24, 104, 93, 68],⟨areaIndex (2,5,7),true,(103329/1000000)⟩⟩, .regular ⟨.polynomial 33,[122, 6, 94, 12, 121, 90, 37],⟨areaIndex (0,4,7),true,(57409/500000)⟩⟩,
   .regular ⟨.polynomial 16,[123, 86, 9, 13, 43, 91, 38],⟨areaIndex (0,4,8),true,(20689/125000)⟩⟩, .regular ⟨.polynomial 34,[7, 8, 96, 107, 32, 92, 39],⟨areaIndex (1,4,7),true,(58267/500000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 21, 102, 104, 8, 87, 72],⟨areaIndex (2,7,8),true,(95307/1000000)⟩⟩, .regular ⟨.polynomial 20,[125, 116, 0],⟨areaIndex (0,2,8),true,(281307/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[121, 3, 93],⟨areaIndex (0,3,4),true,(43939/125000)⟩⟩, .regular ⟨.polynomial 22,[3, 107, 24],⟨areaIndex (1,4,8),true,(322941/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[101, 3, 25],⟨areaIndex (2,4,8),true,(150857/500000)⟩⟩, .regular ⟨.polynomial 36,[102, 32, 10],⟨areaIndex (2,4,9),true,(4912/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(4912/15625)⟩, ⟨areaIndex (2,4,8),true,(150857/500000)⟩, ⟨areaIndex (1,4,8),true,(322941/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(43939/125000)⟩, ⟨areaIndex (0,2,8),true,(281307/1000000)⟩, ⟨areaIndex (2,7,8),true,(95307/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(58267/500000)⟩, ⟨areaIndex (0,4,8),true,(20689/125000)⟩, ⟨areaIndex (0,4,7),true,(57409/500000)⟩,
   ⟨areaIndex (2,5,7),true,(103329/1000000)⟩, ⟨areaIndex (1,3,7),true,(134983/1000000)⟩, ⟨areaIndex (4,7,9),true,(24821/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 37,[9, 5, 24],⟨areaIndex (2,5,8),true,(158409/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 34, 87],⟨areaIndex (2,5,9),true,(318413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[39, 112, 123, 30, 137, 21],⟨areaIndex (1,4,7),false,(220363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[40, 113, 124, 31, 23, 15, 95],⟨areaIndex (3,7,9),true,(129309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[41, 114, 125, 32, 127, 116, 95],⟨areaIndex (4,5,7),true,(95099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[85, 16, 125, 13, 141, 19, 121],⟨areaIndex (1,2,7),true,(11803/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[84, 103, 8, 32, 91, 90],⟨areaIndex (0,1,8),false,(574669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[85, 104, 9, 33, 141, 28, 130],⟨areaIndex (0,5,8),true,(185967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[27, 35, 118, 14, 21, 116, 33],⟨areaIndex (2,3,7),true,(36967/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[28, 36, 119, 15, 125, 9, 32],⟨areaIndex (2,7,9),true,(64759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[87, 96, 119, 41, 12, 101, 97],⟨areaIndex (4,7,8),true,(115353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[87, 27, 114, 2, 87],⟨areaIndex (3,4,7),false,(591291/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(591291/1000000)⟩, ⟨areaIndex (4,7,8),true,(115353/1000000)⟩, ⟨areaIndex (2,7,9),true,(64759/500000)⟩,
   ⟨areaIndex (2,3,7),true,(36967/200000)⟩, ⟨areaIndex (0,5,8),true,(185967/1000000)⟩, ⟨areaIndex (0,1,8),false,(574669/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11803/125000)⟩, ⟨areaIndex (4,5,7),true,(95099/1000000)⟩, ⟨areaIndex (3,7,9),true,(129309/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(220363/500000)⟩, ⟨areaIndex (2,5,9),true,(318413/1000000)⟩, ⟨areaIndex (2,5,8),true,(158409/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[88, 28, 115, 3, 58, 111],⟨areaIndex (3,5,7),false,(3733/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[59, 107, 12, 38, 89, 117],⟨areaIndex (2,4,8),false,(633657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 3, 19, 117, 150, 149, 36],⟨areaIndex (0,1,7),true,(2529/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[88, 101, 5, 24, 16, 106, 102],⟨areaIndex (4,7,8),true,(23177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 109, 113, 131, 26],⟨areaIndex (1,3,8),true,(131449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[89, 104, 109, 114, 32, 12, 103],⟨areaIndex (5,7,8),true,(6079/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 0, 111, 112, 96, 130, 15],⟨areaIndex (1,4,8),false,(66759/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 112, 113, 124, 17, 9],⟨areaIndex (2,8,9),true,(16723/125000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 113],⟨areaIndex (2,3,4),true,(695157/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 147, 31],⟨areaIndex (0,1,3),true,(354433/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 143, 132],⟨areaIndex (0,1,8),true,(6249/20000)⟩⟩, .regular ⟨.polynomial 27,[148, 15, 117],⟨areaIndex (0,3,5),true,(371967/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(371967/1000000)⟩, ⟨areaIndex (0,1,8),true,(6249/20000)⟩, ⟨areaIndex (0,1,3),true,(354433/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(695157/1000000)⟩, ⟨areaIndex (2,8,9),true,(16723/125000)⟩, ⟨areaIndex (1,4,8),false,(66759/100000)⟩,
   ⟨areaIndex (5,7,8),true,(6079/50000)⟩, ⟨areaIndex (1,3,8),true,(131449/1000000)⟩, ⟨areaIndex (4,7,8),true,(23177/200000)⟩,
   ⟨areaIndex (0,1,7),true,(2529/20000)⟩, ⟨areaIndex (2,4,8),false,(633657/1000000)⟩, ⟨areaIndex (3,5,7),false,(3733/6250)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[150, 144, 20],⟨areaIndex (0,3,9),true,(315309/1000000)⟩⟩, .regular ⟨.polynomial 29,[128, 30, 9],⟨areaIndex (2,4,8),true,(4753/15625)⟩⟩,
   .regular ⟨.polynomial 30,[123, 119, 10],⟨areaIndex (3,4,7),true,(60377/200000)⟩⟩, .regular ⟨.polynomial 31,[121, 120, 9],⟨areaIndex (3,5,7),true,(15379/50000)⟩⟩,
   .regular ⟨.polynomial 3,[164, 143, 163, 41, 113],⟨areaIndex (1,2,4),true,(106441/1000000)⟩⟩, .regular ⟨.polynomial 4,[165, 143, 163, 42, 114],⟨areaIndex (1,2,5),true,(103787/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 135, 146, 9, 104],⟨areaIndex (1,2,3),true,(94927/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 127, 146, 136, 107],⟨areaIndex (1,3,9),true,(105457/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 125, 23, 129, 20],⟨areaIndex (2,3,8),true,(138407/1000000)⟩⟩, .regular ⟨.polynomial 32,[28, 138, 119, 12, 123, 24, 79],⟨areaIndex (4,7,9),true,(99981/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[127, 5, 144, 13, 17, 137, 20],⟨areaIndex (1,3,7),true,(6847/50000)⟩⟩, .regular ⟨.polynomial 41,[13, 138, 38, 29, 170, 26, 113],⟨areaIndex (0,2,7),true,(2399/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(2399/25000)⟩, ⟨areaIndex (1,3,7),true,(6847/50000)⟩, ⟨areaIndex (4,7,9),true,(99981/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(138407/1000000)⟩, ⟨areaIndex (1,3,9),true,(105457/1000000)⟩, ⟨areaIndex (1,2,3),true,(94927/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(103787/1000000)⟩, ⟨areaIndex (1,2,4),true,(106441/1000000)⟩, ⟨areaIndex (3,5,7),true,(15379/50000)⟩,
   ⟨areaIndex (3,4,7),true,(60377/200000)⟩, ⟨areaIndex (2,4,8),true,(4753/15625)⟩, ⟨areaIndex (0,3,9),true,(315309/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[135, 30, 148, 27, 150, 139, 114],⟨areaIndex (2,5,7),true,(103981/1000000)⟩⟩, .regular ⟨.polynomial 16,[168, 131, 11, 13, 41, 136, 83],⟨areaIndex (0,4,8),true,(87401/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 10, 141, 152, 32, 137, 84],⟨areaIndex (1,4,7),true,(116937/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 23, 18, 149, 10, 132, 117],⟨areaIndex (2,7,8),true,(23927/250000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 161, 0],⟨areaIndex (0,2,8),true,(71167/250000)⟩⟩, .regular ⟨.polynomial 35,[166, 3, 138],⟨areaIndex (0,3,4),true,(180401/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 152, 26],⟨areaIndex (1,4,8),true,(162911/500000)⟩⟩, .regular ⟨.polynomial 23,[146, 3, 27],⟨areaIndex (2,4,8),true,(304593/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[147, 34, 10],⟨areaIndex (2,4,9),true,(322499/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 5, 27],⟨areaIndex (2,5,8),true,(321269/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 36, 132],⟨areaIndex (2,5,9),true,(326499/1000000)⟩⟩, .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 28] ⟨areaIndex (0,1,4),true,(108551/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(108551/1000000)⟩, ⟨areaIndex (2,5,9),true,(326499/1000000)⟩, ⟨areaIndex (2,5,8),true,(321269/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(322499/1000000)⟩, ⟨areaIndex (2,4,8),true,(304593/1000000)⟩, ⟨areaIndex (1,4,8),true,(162911/500000)⟩,
   ⟨areaIndex (0,3,4),true,(180401/500000)⟩, ⟨areaIndex (0,2,8),true,(71167/250000)⟩, ⟨areaIndex (2,7,8),true,(23927/250000)⟩,
   ⟨areaIndex (1,4,7),true,(116937/1000000)⟩, ⟨areaIndex (0,4,8),true,(87401/500000)⟩, ⟨areaIndex (2,5,7),true,(103981/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[41, 158, 169, 33, 0, 29],⟨areaIndex (1,4,7),false,(108487/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[42, 159, 170, 34, 24, 17, 141],⟨areaIndex (3,7,9),true,(8187/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[43, 160, 171, 35, 173, 162, 141],⟨areaIndex (4,5,7),true,(11891/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[129, 24, 12, 16, 185, 27, 174],⟨areaIndex (0,5,7),true,(25899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[130, 149, 9, 35, 137, 136],⟨areaIndex (0,1,8),false,(35833/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[131, 150, 10, 36, 187, 29, 176],⟨areaIndex (0,5,8),true,(194687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[35, 38, 164, 15, 23, 33, 21],⟨areaIndex (2,3,7),true,(186159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[36, 39, 165, 16, 171, 10, 35],⟨areaIndex (2,7,9),true,(66057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[132, 29, 159, 1, 26, 170, 168],⟨areaIndex (1,5,7),true,(20931/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[133, 30, 160, 2, 133],⟨areaIndex (3,4,7),false,(589967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[134, 31, 161, 3, 104, 157],⟨areaIndex (3,5,7),false,(148939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[105, 153, 13, 26, 135, 163],⟨areaIndex (2,4,8),false,(631183/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(631183/1000000)⟩, ⟨areaIndex (3,5,7),false,(148939/250000)⟩, ⟨areaIndex (3,4,7),false,(589967/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(20931/125000)⟩, ⟨areaIndex (2,7,9),true,(66057/500000)⟩, ⟨areaIndex (2,3,7),true,(186159/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(194687/1000000)⟩, ⟨areaIndex (0,1,8),false,(35833/62500)⟩, ⟨areaIndex (0,5,7),true,(25899/200000)⟩,
   ⟨areaIndex (4,5,7),true,(11891/125000)⟩, ⟨areaIndex (3,7,9),true,(8187/62500)⟩, ⟨areaIndex (1,4,7),false,(108487/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 44, 20, 163, 196, 12, 37],⟨areaIndex (0,1,7),true,(31923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[134, 147, 5, 24, 17, 152, 148],⟨areaIndex (4,7,8),true,(116201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 155, 159, 177, 27],⟨areaIndex (1,3,8),true,(33013/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[135, 150, 155, 160, 35, 12, 149],⟨areaIndex (5,7,8),true,(3051/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 0, 157, 158, 142, 176, 15],⟨areaIndex (1,4,8),false,(665953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 158, 159, 170, 18, 9],⟨areaIndex (2,8,9),true,(33889/250000)⟩⟩,
   .regular ⟨.polynomial 38,[26, 159],⟨areaIndex (2,3,4),true,(347779/500000)⟩⟩, .regular ⟨.polynomial 39,[6, 193, 32],⟨areaIndex (0,1,3),true,(5588/15625)⟩⟩,
   .regular ⟨.polynomial 26,[7, 189, 178],⟨areaIndex (0,1,8),true,(78423/250000)⟩⟩, .regular ⟨.polynomial 27,[194, 15, 163],⟨areaIndex (0,3,5),true,(380687/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[196, 190, 20],⟨areaIndex (0,3,9),true,(4953/15625)⟩⟩, .regular ⟨.polynomial 43,[14, 181, 7],⟨areaIndex (1,5,8),true,(47811/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(47811/125000)⟩, ⟨areaIndex (0,3,9),true,(4953/15625)⟩, ⟨areaIndex (0,3,5),true,(380687/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(78423/250000)⟩, ⟨areaIndex (0,1,3),true,(5588/15625)⟩, ⟨areaIndex (2,3,4),true,(347779/500000)⟩,
   ⟨areaIndex (2,8,9),true,(33889/250000)⟩, ⟨areaIndex (1,4,8),false,(665953/1000000)⟩, ⟨areaIndex (5,7,8),true,(3051/25000)⟩,
   ⟨areaIndex (1,3,8),true,(33013/250000)⟩, ⟨areaIndex (4,7,8),true,(116201/1000000)⟩, ⟨areaIndex (0,1,7),true,(31923/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[175, 32, 10],⟨areaIndex (2,4,8),true,(304909/1000000)⟩⟩, .regular ⟨.polynomial 30,[170, 166, 11],⟨areaIndex (3,4,7),true,(302201/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[168, 167, 10],⟨areaIndex (3,5,7),true,(7701/25000)⟩⟩, .regular ⟨.polynomial 3,[211, 190, 27, 44, 160],⟨areaIndex (1,2,4),true,(3337/31250)⟩⟩,
   .regular ⟨.polynomial 4,[212, 190, 210, 45, 161],⟨areaIndex (1,2,5),true,(20761/200000)⟩⟩, .regular ⟨.polynomial 6,[1, 182, 193, 10, 151],⟨areaIndex (1,2,3),true,(19003/200000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 174, 193, 183, 154],⟨areaIndex (1,3,9),true,(21097/200000)⟩⟩, .regular ⟨.polynomial 40,[12, 172, 24, 176, 21],⟨areaIndex (2,3,8),true,(13899/100000)⟩⟩,
   .regular ⟨.polynomial 44,[23, 205, 190, 10, 8, 206, 165],⟨areaIndex (5,7,8),true,(122449/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 29, 180, 45, 185, 207, 127],⟨areaIndex (0,4,7),true,(12003/100000)⟩⟩,
   .regular ⟨.polynomial 14,[175, 6, 192, 15, 19, 185, 22],⟨areaIndex (1,3,7),true,(5507/40000)⟩⟩, .regular ⟨.polynomial 41,[15, 186, 41, 77, 35, 28, 161],⟨areaIndex (0,2,7),true,(97931/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(97931/1000000)⟩, ⟨areaIndex (1,3,7),true,(5507/40000)⟩, ⟨areaIndex (0,4,7),true,(12003/100000)⟩,
   ⟨areaIndex (5,7,8),true,(122449/1000000)⟩, ⟨areaIndex (2,3,8),true,(13899/100000)⟩, ⟨areaIndex (1,3,9),true,(21097/200000)⟩,
   ⟨areaIndex (1,2,3),true,(19003/200000)⟩, ⟨areaIndex (1,2,5),true,(20761/200000)⟩, ⟨areaIndex (1,2,4),true,(3337/31250)⟩,
   ⟨areaIndex (3,5,7),true,(7701/25000)⟩, ⟨areaIndex (3,4,7),true,(302201/1000000)⟩, ⟨areaIndex (2,4,8),true,(304909/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[183, 78, 196, 29, 198, 187, 162],⟨areaIndex (2,5,7),true,(52069/500000)⟩⟩, .regular ⟨.polynomial 16,[216, 179, 12, 15, 44, 184, 131],⟨areaIndex (0,4,8),true,(44593/250000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 11, 189, 200, 80, 185, 132],⟨areaIndex (1,4,7),true,(29277/250000)⟩⟩, .regular ⟨.polynomial 17,[9, 25, 20, 197, 11, 180, 165],⟨areaIndex (2,7,8),true,(95831/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 174, 187, 32, 192, 38, 134],⟨areaIndex (4,7,9),true,(25049/250000)⟩⟩, .regular ⟨.polynomial 20,[5, 210, 1],⟨areaIndex (0,2,8),true,(143381/500000)⟩⟩,
   .regular ⟨.polynomial 35,[215, 4, 187],⟨areaIndex (0,3,4),true,(91093/250000)⟩⟩, .regular ⟨.polynomial 22,[4, 201, 29],⟨areaIndex (1,4,8),true,(326309/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[195, 4, 30],⟨areaIndex (2,4,8),true,(38129/125000)⟩⟩, .regular ⟨.polynomial 36,[196, 37, 4],⟨areaIndex (2,4,9),true,(32531/100000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 6, 13],⟨areaIndex (2,5,8),true,(161209/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 39, 181],⟨areaIndex (2,5,9),true,(82313/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(82313/250000)⟩, ⟨areaIndex (2,5,8),true,(161209/500000)⟩, ⟨areaIndex (2,4,9),true,(32531/100000)⟩,
   ⟨areaIndex (2,4,8),true,(38129/125000)⟩, ⟨areaIndex (1,4,8),true,(326309/1000000)⟩, ⟨areaIndex (0,3,4),true,(91093/250000)⟩,
   ⟨areaIndex (0,2,8),true,(143381/500000)⟩, ⟨areaIndex (4,7,9),true,(25049/250000)⟩, ⟨areaIndex (2,7,8),true,(95831/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(29277/250000)⟩, ⟨areaIndex (0,4,8),true,(44593/250000)⟩, ⟨areaIndex (2,5,7),true,(52069/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[190, 189, 15],⟨areaIndex (3,5,7),true,(308449/1000000)⟩⟩, .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 32] ⟨areaIndex (0,1,4),true,(27371/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[45, 208, 219, 37, 0, 33],⟨areaIndex (1,4,7),false,(27009/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[46, 209, 220, 38, 28, 20, 191],⟨areaIndex (3,7,9),true,(131359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[180, 11, 220, 18, 236, 24, 216],⟨areaIndex (1,2,7),true,(94461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[179, 27, 14, 18, 235, 31, 224],⟨areaIndex (0,5,7),true,(130691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[180, 199, 10, 39, 187, 186],⟨areaIndex (0,1,8),false,(573053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[181, 200, 11, 40, 237, 33, 226],⟨areaIndex (0,5,8),true,(198023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[39, 42, 214, 17, 26, 37, 24],⟨areaIndex (2,3,7),true,(186613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[40, 43, 215, 18, 221, 11, 39],⟨areaIndex (2,7,9),true,(5317/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[182, 32, 209, 1, 29, 220, 218],⟨areaIndex (1,5,7),true,(83731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[183, 33, 210, 2, 183],⟨areaIndex (3,4,7),false,(589513/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(589513/1000000)⟩, ⟨areaIndex (1,5,7),true,(83731/500000)⟩, ⟨areaIndex (2,7,9),true,(5317/40000)⟩,
   ⟨areaIndex (2,3,7),true,(186613/1000000)⟩, ⟨areaIndex (0,5,8),true,(198023/1000000)⟩, ⟨areaIndex (0,1,8),false,(573053/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(130691/1000000)⟩, ⟨areaIndex (1,2,7),true,(94461/1000000)⟩, ⟨areaIndex (3,7,9),true,(131359/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(27009/62500)⟩, ⟨areaIndex (0,1,4),true,(27371/250000)⟩, ⟨areaIndex (3,5,7),true,(308449/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[184, 34, 211, 3, 154, 207],⟨areaIndex (3,5,7),false,(297617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[155, 203, 14, 29, 185, 213],⟨areaIndex (2,4,8),false,(157639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 48, 22, 213, 246, 12, 41],⟨areaIndex (0,1,7),true,(64027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[184, 197, 5, 26, 18, 202, 198],⟨areaIndex (4,7,8),true,(116249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 205, 209, 227, 29],⟨areaIndex (1,3,8),true,(13227/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 32, 206, 207, 191, 225, 14],⟨areaIndex (1,4,8),false,(665471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 33, 207, 208, 219, 18, 8],⟨areaIndex (2,8,9),true,(2723/20000)⟩⟩, .regular ⟨.polynomial 38,[27, 208],⟨areaIndex (2,3,4),true,(695681/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 242, 33],⟨areaIndex (0,1,3),true,(358729/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 238, 227],⟨areaIndex (0,1,8),true,(157027/500000)⟩⟩,
   .regular ⟨.polynomial 27,[243, 14, 212],⟨areaIndex (0,3,5),true,(384023/1000000)⟩⟩, .regular ⟨.polynomial 28,[245, 239, 19],⟨areaIndex (0,3,9),true,(317359/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(317359/1000000)⟩, ⟨areaIndex (0,3,5),true,(384023/1000000)⟩, ⟨areaIndex (0,1,8),true,(157027/500000)⟩,
   ⟨areaIndex (0,1,3),true,(358729/1000000)⟩, ⟨areaIndex (2,3,4),true,(695681/1000000)⟩, ⟨areaIndex (2,8,9),true,(2723/20000)⟩,
   ⟨areaIndex (1,4,8),false,(665471/1000000)⟩, ⟨areaIndex (1,3,8),true,(13227/100000)⟩, ⟨areaIndex (4,7,8),true,(116249/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(64027/500000)⟩, ⟨areaIndex (2,4,8),false,(157639/250000)⟩, ⟨areaIndex (3,5,7),false,(297617/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[13, 230, 39],⟨areaIndex (1,5,8),true,(382911/1000000)⟩⟩, .regular ⟨.polynomial 29,[224, 33, 9],⟨areaIndex (2,4,8),true,(7627/25000)⟩⟩,
   .regular ⟨.polynomial 30,[219, 215, 10],⟨areaIndex (3,4,7),true,(302249/1000000)⟩⟩, .regular ⟨.polynomial 3,[259, 238, 25, 45, 208],⟨areaIndex (1,2,4),true,(106923/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[260, 238, 258, 46, 209],⟨areaIndex (1,2,5),true,(103817/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 230, 241, 9, 199],⟨areaIndex (1,2,3),true,(47523/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 222, 241, 231, 202],⟨areaIndex (1,3,9),true,(21099/200000)⟩⟩, .regular ⟨.polynomial 40,[11, 220, 22, 224, 19],⟨areaIndex (2,3,8),true,(34797/250000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 253, 238, 9, 7, 254, 213],⟨areaIndex (5,7,8),true,(61473/500000)⟩⟩, .regular ⟨.polynomial 45,[13, 27, 228, 45, 233, 255, 175],⟨areaIndex (0,4,7),true,(121167/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[223, 6, 240, 14, 17, 233, 20],⟨areaIndex (1,3,7),true,(137883/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 234, 40, 30, 33, 26, 209],⟨areaIndex (0,2,7),true,(98687/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(98687/1000000)⟩, ⟨areaIndex (1,3,7),true,(137883/1000000)⟩, ⟨areaIndex (0,4,7),true,(121167/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(61473/500000)⟩, ⟨areaIndex (2,3,8),true,(34797/250000)⟩, ⟨areaIndex (1,3,9),true,(21099/200000)⟩,
   ⟨areaIndex (1,2,3),true,(47523/500000)⟩, ⟨areaIndex (1,2,5),true,(103817/1000000)⟩, ⟨areaIndex (1,2,4),true,(106923/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(302249/1000000)⟩, ⟨areaIndex (2,4,8),true,(7627/25000)⟩, ⟨areaIndex (1,5,8),true,(382911/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[231, 31, 244, 27, 246, 235, 210],⟨areaIndex (2,5,7),true,(26049/250000)⟩⟩, .regular ⟨.polynomial 16,[264, 227, 11, 14, 43, 232, 179],⟨areaIndex (0,4,8),true,(8989/50000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 37, 237, 248, 33, 233, 180],⟨areaIndex (1,4,7),true,(117207/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 23, 19, 245, 11, 228, 213],⟨areaIndex (2,7,8),true,(95867/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 222, 235, 30, 240, 36, 182],⟨areaIndex (4,7,9),true,(20067/200000)⟩⟩, .regular ⟨.polynomial 20,[5, 258, 1],⟨areaIndex (0,2,8),true,(143777/500000)⟩⟩,
   .regular ⟨.polynomial 35,[263, 4, 235],⟨areaIndex (0,3,4),true,(18289/50000)⟩⟩, .regular ⟨.polynomial 22,[4, 249, 27],⟨areaIndex (1,4,8),true,(40807/125000)⟩⟩,
   .regular ⟨.polynomial 23,[243, 4, 28],⟨areaIndex (2,4,8),true,(76279/250000)⟩⟩, .regular ⟨.polynomial 36,[244, 35, 4],⟨areaIndex (2,4,9),true,(16313/50000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 6, 13],⟨areaIndex (2,5,8),true,(323009/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 37, 229],⟨areaIndex (2,5,9),true,(330121/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(330121/1000000)⟩, ⟨areaIndex (2,5,8),true,(323009/1000000)⟩, ⟨areaIndex (2,4,9),true,(16313/50000)⟩,
   ⟨areaIndex (2,4,8),true,(76279/250000)⟩, ⟨areaIndex (1,4,8),true,(40807/125000)⟩, ⟨areaIndex (0,3,4),true,(18289/50000)⟩,
   ⟨areaIndex (0,2,8),true,(143777/500000)⟩, ⟨areaIndex (4,7,9),true,(20067/200000)⟩, ⟨areaIndex (2,7,8),true,(95867/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(117207/1000000)⟩, ⟨areaIndex (0,4,8),true,(8989/50000)⟩, ⟨areaIndex (2,5,7),true,(26049/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[238, 237, 15],⟨areaIndex (3,5,7),true,(154473/500000)⟩⟩, .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [27, 31] ⟨areaIndex (0,1,4),true,(54879/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[43, 256, 267, 35, 0, 32],⟨areaIndex (1,4,7),false,(215831/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[44, 257, 268, 36, 27, 20, 239],⟨areaIndex (3,7,9),true,(65719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[228, 11, 268, 18, 284, 24, 264],⟨areaIndex (1,2,7),true,(3779/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[227, 26, 14, 18, 283, 30, 272],⟨areaIndex (0,5,7),true,(3279/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[228, 247, 10, 37, 235, 234],⟨areaIndex (0,1,8),false,(286477/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[229, 248, 11, 38, 285, 32, 274],⟨areaIndex (0,5,8),true,(24911/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[38, 40, 262, 17, 26, 36, 24],⟨areaIndex (2,3,7),true,(186759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[39, 41, 263, 18, 269, 11, 38],⟨areaIndex (2,7,9),true,(66599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[230, 31, 257, 1, 29, 268, 266],⟨areaIndex (1,5,7),true,(16747/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[231, 32, 258, 2, 231],⟨areaIndex (3,4,7),false,(589367/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(589367/1000000)⟩, ⟨areaIndex (1,5,7),true,(16747/100000)⟩, ⟨areaIndex (2,7,9),true,(66599/500000)⟩,
   ⟨areaIndex (2,3,7),true,(186759/1000000)⟩, ⟨areaIndex (0,5,8),true,(24911/125000)⟩, ⟨areaIndex (0,1,8),false,(286477/500000)⟩,
   ⟨areaIndex (0,5,7),true,(3279/25000)⟩, ⟨areaIndex (1,2,7),true,(3779/40000)⟩, ⟨areaIndex (3,7,9),true,(65719/500000)⟩,
   ⟨areaIndex (1,4,7),false,(215831/500000)⟩, ⟨areaIndex (0,1,4),true,(54879/500000)⟩, ⟨areaIndex (3,5,7),true,(154473/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[232, 33, 259, 3, 202, 255],⟨areaIndex (3,5,7),false,(297533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[203, 251, 14, 29, 233, 261],⟨areaIndex (2,4,8),false,(630343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 46, 22, 261, 294, 12, 40],⟨areaIndex (0,1,7),true,(64081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[232, 245, 5, 26, 18, 250, 246],⟨areaIndex (4,7,8),true,(58129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 253, 257, 275, 29],⟨areaIndex (1,3,8),true,(26467/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 32, 254, 255, 239, 273, 14],⟨areaIndex (1,4,8),false,(665331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 33, 255, 256, 267, 18, 8],⟨areaIndex (2,8,9),true,(6817/50000)⟩⟩, .regular ⟨.polynomial 38,[27, 256],⟨areaIndex (2,3,4),true,(695717/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 290, 33],⟨areaIndex (0,1,3),true,(71809/200000)⟩⟩, .regular ⟨.polynomial 26,[6, 286, 275],⟨areaIndex (0,1,8),true,(157081/500000)⟩⟩,
   .regular ⟨.polynomial 27,[291, 14, 260],⟨areaIndex (0,3,5),true,(48161/125000)⟩⟩, .regular ⟨.polynomial 28,[293, 287, 19],⟨areaIndex (0,3,9),true,(158719/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(158719/500000)⟩, ⟨areaIndex (0,3,5),true,(48161/125000)⟩, ⟨areaIndex (0,1,8),true,(157081/500000)⟩,
   ⟨areaIndex (0,1,3),true,(71809/200000)⟩, ⟨areaIndex (2,3,4),true,(695717/1000000)⟩, ⟨areaIndex (2,8,9),true,(6817/50000)⟩,
   ⟨areaIndex (1,4,8),false,(665331/1000000)⟩, ⟨areaIndex (1,3,8),true,(26467/200000)⟩, ⟨areaIndex (4,7,8),true,(58129/500000)⟩,
   ⟨areaIndex (0,1,7),true,(64081/500000)⟩, ⟨areaIndex (2,4,8),false,(630343/1000000)⟩, ⟨areaIndex (3,5,7),false,(297533/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[13, 278, 39],⟨areaIndex (1,5,8),true,(47927/125000)⟩⟩, .regular ⟨.polynomial 29,[272, 33, 9],⟨areaIndex (2,4,8),true,(2441/8000)⟩⟩,
   .regular ⟨.polynomial 30,[267, 263, 10],⟨areaIndex (3,4,7),true,(151129/500000)⟩⟩, .regular ⟨.polynomial 3,[307, 286, 25, 45, 256],⟨areaIndex (1,2,4),true,(21393/200000)⟩⟩,
   .regular ⟨.polynomial 4,[308, 286, 306, 46, 257],⟨areaIndex (1,2,5),true,(103821/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 278, 289, 9, 247],⟨areaIndex (1,2,3),true,(5941/62500)⟩⟩,
   .regular ⟨.polynomial 7,[0, 270, 289, 279, 250],⟨areaIndex (1,3,9),true,(105499/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 268, 22, 272, 19],⟨areaIndex (2,3,8),true,(139251/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 301, 286, 9, 7, 302, 261],⟨areaIndex (5,7,8),true,(6159/50000)⟩⟩, .regular ⟨.polynomial 45,[13, 27, 276, 45, 281, 303, 223],⟨areaIndex (0,4,7),true,(121609/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[271, 6, 288, 14, 17, 281, 20],⟨areaIndex (1,3,7),true,(137951/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 282, 40, 30, 33, 26, 257],⟨areaIndex (0,2,7),true,(1979/20000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(1979/20000)⟩, ⟨areaIndex (1,3,7),true,(137951/1000000)⟩, ⟨areaIndex (0,4,7),true,(121609/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(6159/50000)⟩, ⟨areaIndex (2,3,8),true,(139251/1000000)⟩, ⟨areaIndex (1,3,9),true,(105499/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(5941/62500)⟩, ⟨areaIndex (1,2,5),true,(103821/1000000)⟩, ⟨areaIndex (1,2,4),true,(21393/200000)⟩,
   ⟨areaIndex (3,4,7),true,(151129/500000)⟩, ⟨areaIndex (2,4,8),true,(2441/8000)⟩, ⟨areaIndex (1,5,8),true,(47927/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 15,[279, 31, 292, 27, 294, 283, 258],⟨areaIndex (2,5,7),true,(20843/200000)⟩⟩, .regular ⟨.polynomial 16,[312, 275, 11, 14, 43, 280, 227],⟨areaIndex (0,4,8),true,(90153/500000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 37, 285, 296, 33, 281, 228],⟨areaIndex (1,4,7),true,(117281/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 23, 19, 293, 11, 276, 261],⟨areaIndex (2,7,8),true,(95877/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 270, 283, 30, 288, 36, 230],⟨areaIndex (4,7,9),true,(12547/125000)⟩⟩, .regular ⟨.polynomial 35,[310, 3, 282],⟨areaIndex (0,3,4),true,(183153/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 296, 26],⟨areaIndex (1,4,8),true,(326539/1000000)⟩⟩, .regular ⟨.polynomial 23,[290, 3, 27],⟨areaIndex (2,4,8),true,(61027/200000)⟩⟩,
   .regular ⟨.polynomial 36,[291, 34, 3],⟨areaIndex (2,4,9),true,(163287/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 5, 12],⟨areaIndex (2,5,8),true,(40409/125000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 36, 276],⟨areaIndex (2,5,9),true,(330413/1000000)⟩⟩, .regular ⟨.polynomial 47,[285, 284, 14],⟨areaIndex (3,5,7),true,(15459/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(15459/50000)⟩, ⟨areaIndex (2,5,9),true,(330413/1000000)⟩, ⟨areaIndex (2,5,8),true,(40409/125000)⟩,
   ⟨areaIndex (2,4,9),true,(163287/500000)⟩, ⟨areaIndex (2,4,8),true,(61027/200000)⟩, ⟨areaIndex (1,4,8),true,(326539/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(183153/500000)⟩, ⟨areaIndex (4,7,9),true,(12547/125000)⟩, ⟨areaIndex (2,7,8),true,(95877/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(117281/1000000)⟩, ⟨areaIndex (0,4,8),true,(90153/500000)⟩, ⟨areaIndex (2,5,7),true,(20843/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [26, 30] ⟨areaIndex (0,1,4),true,(109839/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[42, 303, 314, 34, 0, 31],⟨areaIndex (1,4,7),false,(215757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[43, 304, 315, 35, 26, 19, 286],⟨areaIndex (3,7,9),true,(65729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[275, 10, 315, 17, 331, 23, 311],⟨areaIndex (1,2,7),true,(1181/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[274, 25, 13, 17, 330, 29, 319],⟨areaIndex (0,5,7),true,(2627/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[275, 294, 10, 36, 282, 281],⟨areaIndex (0,1,8),false,(143231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[276, 295, 11, 37, 332, 31, 321],⟨areaIndex (0,5,8),true,(99889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[37, 39, 309, 16, 25, 35, 23],⟨areaIndex (2,3,7),true,(93403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[38, 40, 310, 17, 316, 11, 37],⟨areaIndex (2,7,9),true,(16661/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[277, 30, 304, 1, 28, 315, 313],⟨areaIndex (1,5,7),true,(167473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[278, 31, 305, 2, 278],⟨areaIndex (3,4,7),false,(14733/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[279, 32, 306, 3, 249, 302],⟨areaIndex (3,5,7),false,(148753/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(148753/250000)⟩, ⟨areaIndex (3,4,7),false,(14733/25000)⟩, ⟨areaIndex (1,5,7),true,(167473/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(16661/125000)⟩, ⟨areaIndex (2,3,7),true,(93403/500000)⟩, ⟨areaIndex (0,5,8),true,(99889/500000)⟩,
   ⟨areaIndex (0,1,8),false,(143231/250000)⟩, ⟨areaIndex (0,5,7),true,(2627/20000)⟩, ⟨areaIndex (1,2,7),true,(1181/12500)⟩,
   ⟨areaIndex (3,7,9),true,(65729/500000)⟩, ⟨areaIndex (1,4,7),false,(215757/500000)⟩, ⟨areaIndex (0,1,4),true,(109839/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[250, 298, 14, 28, 280, 308],⟨areaIndex (2,4,8),false,(157569/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 45, 21, 308, 341, 12, 39],⟨areaIndex (0,1,7),true,(64097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[279, 292, 5, 25, 18, 297, 293],⟨areaIndex (4,7,8),true,(116261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 0, 300, 304, 322, 28],⟨areaIndex (1,3,8),true,(132357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 31, 301, 302, 286, 320, 14],⟨areaIndex (1,4,8),false,(665287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 32, 302, 303, 314, 18, 8],⟨areaIndex (2,8,9),true,(34101/250000)⟩⟩,
   .regular ⟨.polynomial 38,[26, 303],⟨areaIndex (2,3,4),true,(695727/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 337, 32],⟨areaIndex (0,1,3),true,(71829/200000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 333, 322],⟨areaIndex (0,1,8),true,(157097/500000)⟩⟩, .regular ⟨.polynomial 27,[338, 14, 307],⟨areaIndex (0,3,5),true,(192889/500000)⟩⟩,
   .regular ⟨.polynomial 28,[340, 334, 19],⟨areaIndex (0,3,9),true,(158729/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 325, 38],⟨areaIndex (1,5,8),true,(383653/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(383653/1000000)⟩, ⟨areaIndex (0,3,9),true,(158729/500000)⟩, ⟨areaIndex (0,3,5),true,(192889/500000)⟩,
   ⟨areaIndex (0,1,8),true,(157097/500000)⟩, ⟨areaIndex (0,1,3),true,(71829/200000)⟩, ⟨areaIndex (2,3,4),true,(695727/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(34101/250000)⟩, ⟨areaIndex (1,4,8),false,(665287/1000000)⟩, ⟨areaIndex (1,3,8),true,(132357/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(116261/1000000)⟩, ⟨areaIndex (0,1,7),true,(64097/500000)⟩, ⟨areaIndex (2,4,8),false,(157569/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[313, 309, 9],⟨areaIndex (3,4,7),true,(302261/1000000)⟩⟩, .regular ⟨.polynomial 3,[353, 332, 24, 43, 302],⟨areaIndex (1,2,4),true,(106977/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[354, 332, 352, 44, 303],⟨areaIndex (1,2,5),true,(51911/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 324, 335, 8, 293],⟨areaIndex (1,2,3),true,(47529/500000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 313, 20, 317, 17],⟨areaIndex (2,3,8),true,(139271/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 346, 331, 7, 5, 347, 306],⟨areaIndex (5,7,8),true,(30819/250000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 25, 321, 42, 326, 348, 268],⟨areaIndex (0,4,7),true,(15223/125000)⟩⟩, .regular ⟨.polynomial 14,[316, 5, 333, 12, 15, 326, 18],⟨areaIndex (1,3,7),true,(34493/250000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 327, 38, 28, 31, 24, 302],⟨areaIndex (0,2,7),true,(619/6250)⟩⟩, .regular ⟨.polynomial 15,[324, 29, 337, 25, 339, 328, 303],⟨areaIndex (2,5,7),true,(104221/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 34, 329, 340, 30, 325, 272],⟨areaIndex (1,4,7),true,(117313/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 20, 16, 337, 9, 320, 305],⟨areaIndex (2,7,8),true,(2397/25000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(2397/25000)⟩, ⟨areaIndex (1,4,7),true,(117313/1000000)⟩, ⟨areaIndex (2,5,7),true,(104221/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(619/6250)⟩, ⟨areaIndex (1,3,7),true,(34493/250000)⟩, ⟨areaIndex (0,4,7),true,(15223/125000)⟩,
   ⟨areaIndex (5,7,8),true,(30819/250000)⟩, ⟨areaIndex (2,3,8),true,(139271/1000000)⟩, ⟨areaIndex (1,2,3),true,(47529/500000)⟩,
   ⟨areaIndex (1,2,5),true,(51911/500000)⟩, ⟨areaIndex (1,2,4),true,(106977/1000000)⟩, ⟨areaIndex (3,4,7),true,(302261/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[17, 314, 327, 27, 332, 33, 274],⟨areaIndex (4,7,9),true,(25097/250000)⟩⟩, .regular ⟨.polynomial 22,[2, 339, 22],⟨areaIndex (1,4,8),true,(163287/500000)⟩⟩,
   .regular ⟨.polynomial 36,[333, 29, 1],⟨areaIndex (2,4,9),true,(81669/250000)⟩⟩, .regular ⟨.polynomial 37,[5, 3, 9],⟨areaIndex (2,5,8),true,(323377/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[326, 325, 10],⟨areaIndex (3,5,7),true,(77319/250000)⟩⟩, .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 24] ⟨areaIndex (0,1,4),true,(13733/125000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[36, 344, 355, 28, 0, 25],⟨areaIndex (1,4,7),false,(107867/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[37, 345, 356, 29, 20, 60, 327],⟨areaIndex (3,7,9),true,(16433/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[316, 7, 356, 13, 372, 18, 352],⟨areaIndex (1,2,7),true,(94481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[315, 20, 10, 13, 371, 23, 360],⟨areaIndex (0,5,7),true,(5257/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[316, 335, 8, 30, 323, 322],⟨areaIndex (0,1,8),false,(286457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[317, 336, 9, 31, 373, 25, 362],⟨areaIndex (0,5,8),true,(6249/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(6249/31250)⟩, ⟨areaIndex (0,1,8),false,(286457/500000)⟩, ⟨areaIndex (0,5,7),true,(5257/40000)⟩,
   ⟨areaIndex (1,2,7),true,(94481/1000000)⟩, ⟨areaIndex (3,7,9),true,(16433/125000)⟩, ⟨areaIndex (1,4,7),false,(107867/250000)⟩,
   ⟨areaIndex (0,1,4),true,(13733/125000)⟩, ⟨areaIndex (3,5,7),true,(77319/250000)⟩, ⟨areaIndex (2,5,8),true,(323377/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(81669/250000)⟩, ⟨areaIndex (1,4,8),true,(163287/500000)⟩, ⟨areaIndex (4,7,9),true,(25097/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[31, 33, 350, 13, 20, 29, 19],⟨areaIndex (2,3,7),true,(186821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[32, 34, 351, 14, 357, 10, 31],⟨areaIndex (2,7,9),true,(133319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[318, 25, 345, 1, 23, 356, 354],⟨areaIndex (1,5,7),true,(83737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[319, 26, 346, 2, 319],⟨areaIndex (3,4,7),false,(117861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[320, 27, 347, 3, 290, 343],⟨areaIndex (3,5,7),false,(118999/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[291, 339, 13, 24, 321, 349],⟨areaIndex (2,4,8),false,(315127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 39, 18, 349, 382, 12, 33],⟨areaIndex (0,1,7),true,(32051/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 40, 340, 344, 362, 23],⟨areaIndex (1,3,8),true,(132363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[3, 26, 341, 342, 326, 360, 13],⟨areaIndex (1,4,8),false,(332637/500000)⟩⟩, .regular ⟨.polynomial 38,[21, 342],⟨areaIndex (2,3,4),true,(69573/100000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 371, 360],⟨areaIndex (0,1,8),true,(78551/250000)⟩⟩, .regular ⟨.polynomial 27,[376, 11, 345],⟨areaIndex (0,3,5),true,(24123/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(24123/62500)⟩, ⟨areaIndex (0,1,8),true,(78551/250000)⟩, ⟨areaIndex (2,3,4),true,(69573/100000)⟩,
   ⟨areaIndex (1,4,8),false,(332637/500000)⟩, ⟨areaIndex (1,3,8),true,(132363/1000000)⟩, ⟨areaIndex (0,1,7),true,(32051/250000)⟩,
   ⟨areaIndex (2,4,8),false,(315127/500000)⟩, ⟨areaIndex (3,5,7),false,(118999/200000)⟩, ⟨areaIndex (3,4,7),false,(117861/200000)⟩,
   ⟨areaIndex (1,5,7),true,(83737/500000)⟩, ⟨areaIndex (2,7,9),true,(133319/1000000)⟩, ⟨areaIndex (2,3,7),true,(186821/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 28,[378, 372, 16],⟨areaIndex (0,3,9),true,(39683/125000)⟩⟩, .regular ⟨.polynomial 43,[10, 363, 31],⟨areaIndex (1,5,8),true,(307/800)⟩⟩,
   .regular ⟨.polynomial 3,[390, 369, 20, 34, 339],⟨areaIndex (1,2,4),true,(106981/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 360, 371, 5, 329],⟨areaIndex (1,2,3),true,(95059/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 352, 371, 361, 332],⟨areaIndex (1,3,9),true,(211/2000)⟩⟩, .regular ⟨.polynomial 40,[7, 350, 16, 354, 13],⟨areaIndex (2,3,8),true,(69639/500000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 383, 368, 6, 4, 384, 343],⟨areaIndex (5,7,8),true,(61657/500000)⟩⟩, .regular ⟨.polynomial 45,[9, 21, 358, 34, 363, 385, 305],⟨areaIndex (0,4,7),true,(121851/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[353, 5, 370, 10, 12, 363, 14],⟨areaIndex (1,3,7),true,(137979/1000000)⟩⟩, .regular ⟨.polynomial 15,[360, 24, 373, 20, 375, 364, 339],⟨areaIndex (2,5,7),true,(104223/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 29, 365, 376, 25, 361, 308],⟨areaIndex (1,4,7),true,(58663/500000)⟩⟩, .regular ⟨.polynomial 17,[7, 56, 13, 373, 8, 356, 341],⟨areaIndex (2,7,8),true,(95881/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(95881/1000000)⟩, ⟨areaIndex (1,4,7),true,(58663/500000)⟩, ⟨areaIndex (2,5,7),true,(104223/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(137979/1000000)⟩, ⟨areaIndex (0,4,7),true,(121851/1000000)⟩, ⟨areaIndex (5,7,8),true,(61657/500000)⟩,
   ⟨areaIndex (2,3,8),true,(69639/500000)⟩, ⟨areaIndex (1,3,9),true,(211/2000)⟩, ⟨areaIndex (1,2,3),true,(95059/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(106981/1000000)⟩, ⟨areaIndex (1,5,8),true,(307/800)⟩, ⟨areaIndex (0,3,9),true,(39683/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[14, 350, 363, 22, 368, 28, 310],⟨areaIndex (4,7,9),true,(100393/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 375, 58],⟨areaIndex (1,4,8),true,(326587/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 376, 7],⟨areaIndex (1,5,8),true,(95947/250000)⟩⟩, .regular ⟨.polynomial 23,[370, 3, 60],⟨areaIndex (2,4,8),true,(152571/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 4, 9],⟨areaIndex (2,5,8),true,(161709/500000)⟩⟩, .regular ⟨.polynomial 47,[363, 362, 10],⟨areaIndex (3,5,7),true,(154657/500000)⟩⟩,
   .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 21] ⟨areaIndex (0,1,4),true,(109871/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[32, 381, 392, 24, 0, 22],⟨areaIndex (1,4,7),false,(215727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[33, 382, 393, 25, 19, 15, 364],⟨areaIndex (3,7,9),true,(26293/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[353, 8, 393, 13, 409, 18, 389],⟨areaIndex (1,2,7),true,(47241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[352, 371, 8, 26, 359, 358],⟨areaIndex (0,1,8),false,(35807/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[353, 372, 9, 27, 409, 23, 398],⟨areaIndex (0,5,8),true,(100021/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(100021/500000)⟩, ⟨areaIndex (0,1,8),false,(35807/62500)⟩, ⟨areaIndex (1,2,7),true,(47241/500000)⟩,
   ⟨areaIndex (3,7,9),true,(26293/200000)⟩, ⟨areaIndex (1,4,7),false,(215727/500000)⟩, ⟨areaIndex (0,1,4),true,(109871/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(154657/500000)⟩, ⟨areaIndex (2,5,8),true,(161709/500000)⟩, ⟨areaIndex (2,4,8),true,(152571/500000)⟩,
   ⟨areaIndex (1,5,8),true,(95947/250000)⟩, ⟨areaIndex (1,4,8),true,(326587/1000000)⟩, ⟨areaIndex (4,7,9),true,(100393/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[27, 69, 386, 13, 20, 26, 18],⟨areaIndex (2,3,7),true,(93413/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[353, 60, 380, 0, 353],⟨areaIndex (3,4,7),false,(5893/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[354, 61, 381, 1, 324, 377],⟨areaIndex (3,5,7),false,(594989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[325, 373, 10, 21, 355, 383],⟨areaIndex (2,4,8),false,(630247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 73, 16, 383, 416, 9, 29],⟨areaIndex (0,1,7),true,(128207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 74, 374, 378, 396, 20],⟨areaIndex (1,3,8),true,(66183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 75, 375, 379, 32, 5],⟨areaIndex (2,3,8),true,(1741/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[4, 24, 376, 377, 361, 395, 11],⟨areaIndex (1,4,8),false,(665269/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 377],⟨areaIndex (2,3,4),true,(695731/1000000)⟩⟩, .regular ⟨.polynomial 49,[21, 378],⟨areaIndex (2,3,5),true,(695731/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 407, 396],⟨areaIndex (0,1,8),true,(314207/1000000)⟩⟩, .regular ⟨.polynomial 27,[412, 11, 381],⟨areaIndex (0,3,5),true,(193021/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(193021/500000)⟩, ⟨areaIndex (0,1,8),true,(314207/1000000)⟩, ⟨areaIndex (2,3,5),true,(695731/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(695731/1000000)⟩, ⟨areaIndex (1,4,8),false,(665269/1000000)⟩, ⟨areaIndex (2,3,8),true,(1741/12500)⟩,
   ⟨areaIndex (1,3,8),true,(66183/500000)⟩, ⟨areaIndex (0,1,7),true,(128207/1000000)⟩, ⟨areaIndex (2,4,8),false,(630247/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(594989/1000000)⟩, ⟨areaIndex (3,4,7),false,(5893/10000)⟩, ⟨areaIndex (2,3,7),true,(93413/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 28,[414, 408, 15],⟨areaIndex (0,3,9),true,(63493/200000)⟩⟩, .regular ⟨.polynomial 3,[425, 404, 18, 33, 374],⟨areaIndex (1,2,4),true,(53491/500000)⟩⟩,
   .regular ⟨.polynomial 44,[47, 415, 400, 2, 23, 416, 375],⟨areaIndex (5,7,8),true,(1927/15625)⟩⟩, .regular ⟨.polynomial 14,[384, 1, 401, 6, 9, 394, 11],⟨areaIndex (1,3,7),true,(137981/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[391, 18, 404, 15, 406, 395, 370],⟨areaIndex (2,5,7),true,(3257/31250)⟩⟩, .regular ⟨.polynomial 34,[3, 23, 396, 407, 19, 392, 339],⟨areaIndex (1,4,7),true,(117331/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[0, 404, 87],⟨areaIndex (1,4,8),true,(5103/15625)⟩⟩, .regular ⟨.polynomial 37,[2, 31, 4],⟨areaIndex (2,5,8),true,(323433/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[390, 389, 5],⟨areaIndex (3,5,7),true,(19333/62500)⟩⟩, .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [10, 13] ⟨areaIndex (0,1,4),true,(54937/500000)⟩,
   .regular ⟨.polynomial 25,[12],⟨areaIndex (3,4,5),false,(304269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[24, 409, 420, 18, 1, 15],⟨areaIndex (1,4,7),false,(431449/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(431449/1000000)⟩, ⟨areaIndex (3,4,5),false,(304269/1000000)⟩, ⟨areaIndex (0,1,4),true,(54937/500000)⟩,
   ⟨areaIndex (3,5,7),true,(19333/62500)⟩, ⟨areaIndex (2,5,8),true,(323433/1000000)⟩, ⟨areaIndex (1,4,8),true,(5103/15625)⟩,
   ⟨areaIndex (1,4,7),true,(117331/1000000)⟩, ⟨areaIndex (2,5,7),true,(3257/31250)⟩, ⟨areaIndex (1,3,7),true,(137981/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(1927/15625)⟩, ⟨areaIndex (1,2,4),true,(53491/500000)⟩, ⟨areaIndex (0,3,9),true,(63493/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[25, 410, 421, 19, 11, 43, 392],⟨areaIndex (3,7,9),true,(65733/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[379, 398, 6, 19, 386, 385],⟨areaIndex (0,1,8),false,(57291/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[380, 399, 7, 20, 436, 14, 425],⟨areaIndex (0,5,8),true,(20007/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[19, 96, 413, 9, 47, 18, 20],⟨areaIndex (2,3,7),true,(186827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[380, 87, 407, 0, 350, 403],⟨areaIndex (3,5,7),false,(148747/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[351, 399, 9, 22, 381, 409],⟨areaIndex (2,4,8),false,(126049/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[0, 99, 42, 409, 442, 8, 19],⟨areaIndex (0,1,7),true,(8013/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[2, 16, 400, 401, 385, 419, 7],⟨areaIndex (1,4,8),false,(166317/250000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 434, 16],⟨areaIndex (0,1,3),true,(359189/1000000)⟩⟩, .regular ⟨.polynomial 26,[2, 430, 419],⟨areaIndex (0,1,8),true,(9819/31250)⟩⟩,
   .regular ⟨.polynomial 27,[435, 7, 404],⟨areaIndex (0,3,5),true,(38607/100000)⟩⟩, .regular ⟨.polynomial 28,[437, 431, 10],⟨areaIndex (0,3,9),true,(158733/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(158733/500000)⟩, ⟨areaIndex (0,3,5),true,(38607/100000)⟩, ⟨areaIndex (0,1,8),true,(9819/31250)⟩,
   ⟨areaIndex (0,1,3),true,(359189/1000000)⟩, ⟨areaIndex (1,4,8),false,(166317/250000)⟩, ⟨areaIndex (0,1,7),true,(8013/62500)⟩,
   ⟨areaIndex (2,4,8),false,(126049/200000)⟩, ⟨areaIndex (3,5,7),false,(148747/250000)⟩, ⟨areaIndex (2,3,7),true,(186827/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(20007/100000)⟩, ⟨areaIndex (0,1,8),false,(57291/100000)⟩, ⟨areaIndex (3,7,9),true,(65733/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 34,[22, 15, 415, 426, 38, 411, 358],⟨areaIndex (1,4,7),true,(117333/1000000)⟩⟩, .regular ⟨.polynomial 22,[0, 423, 106],⟨areaIndex (1,4,8),true,(163297/500000)⟩⟩,
   .support 42 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [4, 6] ⟨areaIndex (0,1,4),true,(879/8000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[13, 425, 436, 8, 0, 7],⟨areaIndex (1,4,7),false,(53931/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(53931/125000)⟩, ⟨areaIndex (0,1,4),true,(879/8000)⟩, ⟨areaIndex (1,4,8),true,(163297/500000)⟩,
   ⟨areaIndex (1,4,7),true,(117333/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(359189/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(38607/100000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(158733/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(137981/1000000)⟩, ⟨areaIndex (1,4,7),false,(53931/125000)⟩,
   ⟨areaIndex (1,4,8),true,(163297/500000)⟩, ⟨areaIndex (2,3,4),true,(695731/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(152571/500000)⟩, ⟨areaIndex (3,4,5),false,(304269/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(302261/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmpmpmpStage0
