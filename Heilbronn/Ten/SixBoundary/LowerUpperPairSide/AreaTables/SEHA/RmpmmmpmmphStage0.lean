module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmmpH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(127047/200000)), ((21139/200000),(201211/500000)), ((124639/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((448403/1000000),(881851/1000000)), ((8781/40000),(683183/1000000)), ((39739/200000),(636423/1000000)), ((77367/250000),(162641/200000)), ((71/100),(1)), ((119863/1000000),(26397/50000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(126147362757/200000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(100991001513/200000000000)⟩,
   ⟨areaIndex (2,5,9),false,(9558145683/12500000000)⟩, ⟨areaIndex (2,3,5),false,(238408573/250000000)⟩, ⟨areaIndex (2,3,4),false,(597405507/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(9501056183/10000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(124214736987/1000000000000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(13983543533/50000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(86269500353/200000000000)⟩, ⟨areaIndex (0,2,3),true,(45282491261/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (126147362757/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (100991001513/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (9558145683/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (238408573/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (597405507/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (9501056183/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (42994856361/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36016456467/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (68918030451/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (124214736987/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13983543533/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (86269500353/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (45282491261/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7005143639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨9,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 3 1 2 4 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 1 4 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 5 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 0 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 0 3 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 3 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 3 4 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 7 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 9 1 2 3 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 9 2 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 0 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 1 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 8 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,5,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,4,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,8,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 3 1 4 7 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 1 3 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 9 0 1 3 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,3,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,5,8,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 28, 32, 31, 4],⟨areaIndex (2,4,9),true,(119927/1000000)⟩⟩, .regular ⟨.polynomial 1,[43, 35, 42, 36, 12],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 26, 34, 28, 7],⟨areaIndex (3,5,9),true,(338589/1000000)⟩⟩, .regular ⟨.polynomial 3,[34, 27, 2, 29, 8],⟨areaIndex (4,5,9),true,(202093/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 20, 33, 1, 7],⟨areaIndex (3,5,8),true,(125587/1000000)⟩⟩, .regular ⟨.polynomial 5,[29, 21, 26, 1, 6],⟨areaIndex (4,8,9),true,(10113/100000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 56, 36, 67, 44, 62, 21],⟨areaIndex (1,2,8),true,(54821/500000)⟩⟩, .regular ⟨.polynomial 7,[45, 56, 1, 68, 44, 57, 22],⟨areaIndex (1,8,9),true,(100427/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 57, 24, 64, 36, 58, 22],⟨areaIndex (2,8,9),true,(97239/1000000)⟩⟩, .regular ⟨.polynomial 9,[61, 47, 4, 69, 59, 49, 18],⟨areaIndex (0,5,8),true,(19311/200000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 47, 31, 70, 59, 48, 19],⟨areaIndex (0,8,9),true,(126307/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 54, 32, 51, 8, 49, 18],⟨areaIndex (3,5,8),true,(164779/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(164779/1000000)⟩, ⟨areaIndex (0,8,9),true,(126307/1000000)⟩, ⟨areaIndex (0,5,8),true,(19311/200000)⟩,
   ⟨areaIndex (2,8,9),true,(97239/1000000)⟩, ⟨areaIndex (1,8,9),true,(100427/1000000)⟩, ⟨areaIndex (1,2,8),true,(54821/500000)⟩,
   ⟨areaIndex (4,8,9),true,(10113/100000)⟩, ⟨areaIndex (3,5,8),true,(125587/1000000)⟩, ⟨areaIndex (4,5,9),true,(202093/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(338589/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (2,4,9),true,(119927/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 44, 30, 47, 8, 46, 17],⟨areaIndex (5,7,9),true,(79417/500000)⟩⟩, .regular ⟨.polynomial 13,[48, 31, 41, 38, 45, 33, 14],⟨areaIndex (2,4,7),true,(6267/50000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 32, 48, 51, 55, 13, 16],⟨areaIndex (1,2,7),true,(124857/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 31, 38, 43, 48, 2, 16],⟨areaIndex (2,7,8),true,(96929/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 34, 69, 43, 71, 38, 21],⟨areaIndex (0,7,9),true,(2609/15625)⟩⟩, .regular ⟨.polynomial 17,[63, 35, 60, 44, 62, 39, 22],⟨areaIndex (1,7,9),true,(5629/40000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 45, 49, 40, 53, 36, 23],⟨areaIndex (5,7,9),true,(22957/125000)⟩⟩, .regular ⟨.polynomial 19,[55, 35, 45, 10, 50, 40, 23],⟨areaIndex (4,8,9),true,(151597/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 10, 8],⟨areaIndex (0,3,5),true,(177167/500000)⟩⟩, .regular ⟨.polynomial 21,[72, 4, 43],⟨areaIndex (0,3,9),true,(22061/62500)⟩⟩,
   .regular ⟨.polynomial 22,[7, 63, 56],⟨areaIndex (1,2,3),true,(310857/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 61, 53],⟨areaIndex (1,2,4),true,(147821/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(147821/500000)⟩, ⟨areaIndex (1,2,3),true,(310857/1000000)⟩, ⟨areaIndex (0,3,9),true,(22061/62500)⟩,
   ⟨areaIndex (0,3,5),true,(177167/500000)⟩, ⟨areaIndex (4,8,9),true,(151597/1000000)⟩, ⟨areaIndex (5,7,9),true,(22957/125000)⟩,
   ⟨areaIndex (1,7,9),true,(5629/40000)⟩, ⟨areaIndex (0,7,9),true,(2609/15625)⟩, ⟨areaIndex (2,7,8),true,(96929/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(124857/1000000)⟩, ⟨areaIndex (2,4,7),true,(6267/50000)⟩, ⟨areaIndex (5,7,9),true,(79417/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[65, 6, 46],⟨areaIndex (1,3,9),true,(13069/40000)⟩⟩, .regular ⟨.polynomial 25,[63, 17, 5],⟨areaIndex (1,4,9),true,(5391/15625)⟩⟩,
   .regular ⟨.polynomial 26,[60, 12, 51],⟨areaIndex (2,3,4),true,(15567/50000)⟩⟩, .regular ⟨.polynomial 27,[61, 11, 50],⟨areaIndex (2,3,8),true,(282929/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[57, 12, 45],⟨areaIndex (2,5,7),true,(282929/1000000)⟩⟩, .regular ⟨.polynomial 29,[58, 20, 45],⟨areaIndex (2,5,9),true,(283239/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 52, 11],⟨areaIndex (3,5,9),true,(450871/1000000)⟩⟩, .regular ⟨.polynomial 31,[57],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 32 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [56, 32] ⟨areaIndex (3,4,8),true,(5349/50000)⟩, .regular ⟨.polynomial 33,[10],⟨areaIndex (1,2,5),true,(310857/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[8],⟨areaIndex (2,4,5),false,(34433/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(34433/50000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(310857/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(5349/50000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(450871/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(283239/1000000)⟩, ⟨areaIndex (2,5,7),true,(282929/1000000)⟩, ⟨areaIndex (2,3,8),true,(282929/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(15567/50000)⟩, ⟨areaIndex (1,4,9),true,(5391/15625)⟩, ⟨areaIndex (1,3,9),true,(13069/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[51, 3, 83, 86, 94, 77, 75],⟨areaIndex (1,7,8),true,(118099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[52, 4, 84, 87, 94, 12, 11],⟨areaIndex (1,8,9),true,(39637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[52, 26, 28, 88, 99, 80],⟨areaIndex (1,3,8),true,(96101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[52, 61, 22, 90, 101, 16, 83],⟨areaIndex (1,2,7),true,(69607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[52, 56, 29, 30, 93, 66, 64],⟨areaIndex (3,4,8),true,(66529/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[52, 75, 82, 1, 51, 49],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[53, 76, 83, 2, 82, 73, 68],⟨areaIndex (4,5,7),true,(158183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[52, 2, 81, 4, 102, 22, 91],⟨areaIndex (0,5,8),true,(6337/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[53, 3, 82, 5, 86, 84],⟨areaIndex (1,5,8),true,(57779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[3, 62, 8, 0, 89, 15, 72],⟨areaIndex (2,8,9),true,(120109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[52, 62, 8, 1, 85, 3, 64],⟨areaIndex (4,7,8),true,(122083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 45, 18, 81, 109, 108, 106],⟨areaIndex (0,1,7),true,(117409/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(117409/1000000)⟩, ⟨areaIndex (4,7,8),true,(122083/1000000)⟩, ⟨areaIndex (2,8,9),true,(120109/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(57779/500000)⟩, ⟨areaIndex (0,5,8),true,(6337/50000)⟩, ⟨areaIndex (4,5,7),true,(158183/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (3,4,8),true,(66529/500000)⟩, ⟨areaIndex (1,2,7),true,(69607/500000)⟩,
   ⟨areaIndex (1,3,8),true,(96101/1000000)⟩, ⟨areaIndex (1,8,9),true,(39637/250000)⟩, ⟨areaIndex (1,7,8),true,(118099/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 36, 77, 20, 110, 109, 107],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 37, 78, 21, 15, 91],⟨areaIndex (1,5,8),true,(118617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[14, 69, 79, 80, 77, 68, 31],⟨areaIndex (7,8,9),true,(52621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[54, 67, 5, 80, 24, 77, 75],⟨areaIndex (3,4,8),true,(142177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[54, 70, 74, 77, 108, 107, 106],⟨areaIndex (0,2,7),true,(40981/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[55, 71, 75, 78, 30, 29, 97],⟨areaIndex (1,2,7),true,(34089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[56, 72, 76, 79, 89, 85, 24],⟨areaIndex (2,5,7),true,(18953/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[57, 73, 77, 80, 27, 85, 9],⟨areaIndex (2,7,8),true,(33243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[58, 74, 78, 81, 44, 75, 72],⟨areaIndex (5,7,8),true,(106219/1000000)⟩⟩, .regular ⟨.polynomial 36,[80, 0],⟨areaIndex (2,3,5),true,(706069/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 109, 92],⟨areaIndex (0,2,3),true,(78181/200000)⟩⟩, .regular ⟨.polynomial 38,[109, 106, 7],⟨areaIndex (0,3,4),true,(328177/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(328177/1000000)⟩, ⟨areaIndex (0,2,3),true,(78181/200000)⟩, ⟨areaIndex (2,3,5),true,(706069/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(106219/1000000)⟩, ⟨areaIndex (2,7,8),true,(33243/250000)⟩, ⟨areaIndex (2,5,7),true,(18953/50000)⟩,
   ⟨areaIndex (1,2,7),true,(34089/200000)⟩, ⟨areaIndex (0,2,7),true,(40981/200000)⟩, ⟨areaIndex (3,4,8),true,(142177/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(52621/500000)⟩, ⟨areaIndex (1,5,8),true,(118617/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[6, 101, 94],⟨areaIndex (1,2,3),true,(71289/200000)⟩⟩, .regular ⟨.polynomial 40,[99, 24, 14],⟨areaIndex (1,4,7),true,(166591/500000)⟩⟩,
   .regular ⟨.polynomial 41,[100, 24, 42],⟨areaIndex (1,4,9),true,(80629/200000)⟩⟩, .regular ⟨.polynomial 42,[13, 25, 79],⟨areaIndex (1,5,9),true,(74033/200000)⟩⟩,
   .regular ⟨.polynomial 43,[98, 8, 87],⟨areaIndex (2,3,8),true,(79743/250000)⟩⟩, .regular ⟨.polynomial 44,[94, 19, 81],⟨areaIndex (2,5,9),true,(306109/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[89, 88, 15],⟨areaIndex (3,8,9),true,(145621/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 12, 33, 101, 32],⟨areaIndex (1,2,7),true,(90421/500000)⟩⟩,
   .regular ⟨.polynomial 47,[129, 1, 118, 43, 81],⟨areaIndex (1,3,8),true,(20393/200000)⟩⟩, .regular ⟨.polynomial 1,[111, 103, 110, 11, 80],⟨areaIndex (3,5,7),true,(21979/125000)⟩⟩,
   .regular ⟨.polynomial 10,[120, 7, 3, 130, 48, 108, 79],⟨areaIndex (0,8,9),true,(154267/1000000)⟩⟩, .regular ⟨.polynomial 11,[87, 114, 4, 111, 40, 109, 78],⟨areaIndex (3,5,8),true,(22613/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(22613/125000)⟩, ⟨areaIndex (0,8,9),true,(154267/1000000)⟩, ⟨areaIndex (3,5,7),true,(21979/125000)⟩,
   ⟨areaIndex (1,3,8),true,(20393/200000)⟩, ⟨areaIndex (1,2,7),true,(90421/500000)⟩, ⟨areaIndex (3,8,9),true,(145621/500000)⟩,
   ⟨areaIndex (2,5,9),true,(306109/1000000)⟩, ⟨areaIndex (2,3,8),true,(79743/250000)⟩, ⟨areaIndex (1,5,9),true,(74033/200000)⟩,
   ⟨areaIndex (1,4,9),true,(80629/200000)⟩, ⟨areaIndex (1,4,7),true,(166591/500000)⟩, ⟨areaIndex (1,2,3),true,(71289/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[10, 104, 90, 11, 9, 106, 77],⟨areaIndex (1,7,9),true,(34023/200000)⟩⟩, .regular ⟨.polynomial 49,[4, 7, 6, 39, 48, 102, 38],⟨areaIndex (1,8,9),true,(167731/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 92, 8, 99, 106, 31, 42],⟨areaIndex (2,4,7),true,(138277/1000000)⟩⟩, .regular ⟨.polynomial 50,[136, 91, 125, 11, 26, 44, 87],⟨areaIndex (1,3,8),true,(681/6250)⟩⟩,
   .regular ⟨.polynomial 16,[17, 94, 16, 103, 131, 98, 81],⟨areaIndex (0,7,9),true,(17909/100000)⟩⟩, .regular ⟨.polynomial 18,[103, 104, 108, 99, 19, 95, 82],⟨areaIndex (5,7,9),true,(37107/200000)⟩⟩,
   .regular ⟨.polynomial 19,[51, 94, 104, 32, 109, 11, 43],⟨areaIndex (4,8,9),true,(85177/500000)⟩⟩, .regular ⟨.polynomial 20,[129, 35, 7],⟨areaIndex (0,3,5),true,(100161/250000)⟩⟩,
   .regular ⟨.polynomial 21,[131, 3, 102],⟨areaIndex (0,3,9),true,(36509/100000)⟩⟩, .regular ⟨.polynomial 22,[13, 122, 115],⟨areaIndex (1,2,3),true,(183421/500000)⟩⟩,
   .regular ⟨.polynomial 24,[123, 9, 104],⟨areaIndex (1,3,9),true,(71223/200000)⟩⟩, .regular ⟨.polynomial 25,[121, 9, 4],⟨areaIndex (1,4,9),true,(86217/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(86217/200000)⟩, ⟨areaIndex (1,3,9),true,(71223/200000)⟩, ⟨areaIndex (1,2,3),true,(183421/500000)⟩,
   ⟨areaIndex (0,3,9),true,(36509/100000)⟩, ⟨areaIndex (0,3,5),true,(100161/250000)⟩, ⟨areaIndex (4,8,9),true,(85177/500000)⟩,
   ⟨areaIndex (5,7,9),true,(37107/200000)⟩, ⟨areaIndex (0,7,9),true,(17909/100000)⟩, ⟨areaIndex (1,3,8),true,(681/6250)⟩,
   ⟨areaIndex (2,4,7),true,(138277/1000000)⟩, ⟨areaIndex (1,8,9),true,(167731/1000000)⟩, ⟨areaIndex (1,7,9),true,(34023/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[118, 9, 109],⟨areaIndex (2,3,4),true,(324277/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 107, 7],⟨areaIndex (3,5,9),true,(454367/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (1,2,5),true,(183421/500000)⟩⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(675723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[103, 36, 135, 138, 40, 129, 26],⟨areaIndex (1,7,8),true,(65223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[104, 37, 136, 139, 146, 6, 5],⟨areaIndex (1,8,9),true,(174127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[102, 106, 19, 46, 30, 116, 114],⟨areaIndex (3,4,8),true,(72317/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[102, 125, 132, 23, 4, 56],⟨areaIndex (2,5,7),false,(122951/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[101, 1, 130, 16, 151, 12, 140],⟨areaIndex (0,5,8),true,(132719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[102, 2, 131, 17, 135, 133],⟨areaIndex (1,5,8),true,(120551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[52, 37, 5, 0, 138, 28, 121],⟨areaIndex (2,8,9),true,(63271/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[101, 111, 5, 1, 33, 52, 113],⟨areaIndex (4,7,8),true,(16057/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(16057/125000)⟩, ⟨areaIndex (2,8,9),true,(63271/500000)⟩, ⟨areaIndex (1,5,8),true,(120551/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(132719/1000000)⟩, ⟨areaIndex (2,5,7),false,(122951/200000)⟩, ⟨areaIndex (3,4,8),true,(72317/500000)⟩,
   ⟨areaIndex (1,8,9),true,(174127/1000000)⟩, ⟨areaIndex (1,7,8),true,(65223/500000)⟩, ⟨areaIndex (2,4,5),false,(675723/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(183421/500000)⟩, ⟨areaIndex (3,5,9),true,(454367/1000000)⟩, ⟨areaIndex (2,3,4),true,(324277/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[61, 26, 41, 130, 158, 157, 155],⟨areaIndex (0,1,7),true,(125703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[62, 27, 42, 131, 15, 10],⟨areaIndex (1,2,7),true,(190927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[63, 26, 127, 33, 11, 140],⟨areaIndex (1,5,8),true,(13531/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[11, 118, 128, 129, 126, 117, 21],⟨areaIndex (7,8,9),true,(21147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[102, 118, 122, 125, 41, 155, 154],⟨areaIndex (0,2,7),true,(210181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[103, 119, 123, 126, 43, 132, 35],⟨areaIndex (2,5,7),true,(395729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[104, 120, 124, 127, 37, 132, 7],⟨areaIndex (2,7,8),true,(28159/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[105, 121, 125, 128, 31, 122, 119],⟨areaIndex (5,7,8),true,(109189/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[127, 0],⟨areaIndex (2,3,5),true,(709039/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 156, 139],⟨areaIndex (0,2,3),true,(396181/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[156, 153, 15],⟨areaIndex (0,3,4),true,(165317/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 148, 141],⟨areaIndex (1,2,3),true,(376927/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(376927/1000000)⟩, ⟨areaIndex (0,3,4),true,(165317/500000)⟩, ⟨areaIndex (0,2,3),true,(396181/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(709039/1000000)⟩, ⟨areaIndex (5,7,8),true,(109189/1000000)⟩, ⟨areaIndex (2,7,8),true,(28159/200000)⟩,
   ⟨areaIndex (2,5,7),true,(395729/1000000)⟩, ⟨areaIndex (0,2,7),true,(210181/1000000)⟩, ⟨areaIndex (7,8,9),true,(21147/200000)⟩,
   ⟨areaIndex (1,5,8),true,(13531/100000)⟩, ⟨areaIndex (1,2,7),true,(190927/1000000)⟩, ⟨areaIndex (0,1,7),true,(125703/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 51,[32, 146, 17],⟨areaIndex (1,3,4),true,(173297/500000)⟩⟩, .regular ⟨.polynomial 40,[147, 20, 13],⟨areaIndex (1,4,7),true,(175951/500000)⟩⟩,
   .regular ⟨.polynomial 41,[148, 20, 31],⟨areaIndex (1,4,9),true,(437481/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 21, 127],⟨areaIndex (1,5,9),true,(402437/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[146, 9, 135],⟨areaIndex (2,3,8),true,(65359/200000)⟩⟩, .regular ⟨.polynomial 44,[142, 18, 129],⟨areaIndex (2,5,9),true,(156271/500000)⟩⟩,
   .regular ⟨.polynomial 45,[137, 136, 14],⟨areaIndex (3,8,9),true,(58347/200000)⟩⟩, .regular ⟨.polynomial 46,[7, 13, 28, 149, 80],⟨areaIndex (1,2,7),true,(202069/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[158, 150, 157, 11, 127],⟨areaIndex (3,5,7),true,(17623/100000)⟩⟩, .regular ⟨.polynomial 52,[148, 13, 146, 74, 25],⟨areaIndex (4,5,8),true,(11711/125000)⟩⟩,
   .regular ⟨.polynomial 10,[168, 7, 3, 178, 37, 156, 127],⟨areaIndex (0,8,9),true,(4009/25000)⟩⟩, .regular ⟨.polynomial 11,[135, 10, 4, 159, 33, 157, 126],⟨areaIndex (3,5,8),true,(181509/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(181509/1000000)⟩, ⟨areaIndex (0,8,9),true,(4009/25000)⟩, ⟨areaIndex (4,5,8),true,(11711/125000)⟩,
   ⟨areaIndex (3,5,7),true,(17623/100000)⟩, ⟨areaIndex (1,2,7),true,(202069/1000000)⟩, ⟨areaIndex (3,8,9),true,(58347/200000)⟩,
   ⟨areaIndex (2,5,9),true,(156271/500000)⟩, ⟨areaIndex (2,3,8),true,(65359/200000)⟩, ⟨areaIndex (1,5,9),true,(402437/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(437481/1000000)⟩, ⟨areaIndex (1,4,7),true,(175951/500000)⟩, ⟨areaIndex (1,3,4),true,(173297/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[10, 152, 138, 12, 9, 154, 125],⟨areaIndex (1,7,9),true,(181563/1000000)⟩⟩, .regular ⟨.polynomial 49,[45, 7, 6, 34, 38, 150, 86],⟨areaIndex (1,8,9),true,(38411/200000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 140, 8, 147, 154, 79, 90],⟨areaIndex (2,4,7),true,(34847/250000)⟩⟩, .regular ⟨.polynomial 50,[184, 139, 173, 11, 74, 37, 135],⟨areaIndex (1,3,8),true,(112771/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 142, 17, 151, 179, 146, 129],⟨areaIndex (0,7,9),true,(90147/500000)⟩⟩, .regular ⟨.polynomial 18,[151, 152, 156, 147, 20, 143, 130],⟨areaIndex (5,7,9),true,(185997/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[41, 142, 152, 31, 157, 11, 91],⟨areaIndex (4,8,9),true,(86277/500000)⟩⟩, .regular ⟨.polynomial 20,[177, 34, 7],⟨areaIndex (0,3,5),true,(101807/250000)⟩⟩,
   .regular ⟨.polynomial 21,[179, 3, 150],⟨areaIndex (0,3,9),true,(183147/500000)⟩⟩, .regular ⟨.polynomial 22,[13, 170, 163],⟨areaIndex (1,2,3),true,(388069/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[171, 9, 152],⟨areaIndex (1,3,9),true,(367563/1000000)⟩⟩, .regular ⟨.polynomial 25,[169, 9, 4],⟨areaIndex (1,4,9),true,(457609/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(457609/1000000)⟩, ⟨areaIndex (1,3,9),true,(367563/1000000)⟩, ⟨areaIndex (1,2,3),true,(388069/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(183147/500000)⟩, ⟨areaIndex (0,3,5),true,(101807/250000)⟩, ⟨areaIndex (4,8,9),true,(86277/500000)⟩,
   ⟨areaIndex (5,7,9),true,(185997/1000000)⟩, ⟨areaIndex (0,7,9),true,(90147/500000)⟩, ⟨areaIndex (1,3,8),true,(112771/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(34847/250000)⟩, ⟨areaIndex (1,8,9),true,(38411/200000)⟩, ⟨areaIndex (1,7,9),true,(181563/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[166, 9, 157],⟨areaIndex (2,3,4),true,(81347/250000)⟩⟩, .regular ⟨.polynomial 30,[16, 155, 7],⟨areaIndex (3,5,9),true,(455227/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (1,2,5),true,(388069/1000000)⟩⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(168653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[151, 45, 183, 186, 39, 177, 26],⟨areaIndex (1,7,8),true,(337/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[149, 153, 18, 44, 30, 163, 161],⟨areaIndex (3,4,8),true,(146157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[149, 172, 179, 22, 3, 103],⟨areaIndex (2,5,7),false,(611911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[148, 1, 177, 15, 198, 11, 187],⟨areaIndex (0,5,8),true,(133569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[98, 36, 3, 41, 184, 26, 167],⟨areaIndex (2,8,9),true,(32177/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[147, 157, 19, 42, 31, 98, 159],⟨areaIndex (4,7,8),true,(65759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[107, 25, 40, 176, 204, 203, 201],⟨areaIndex (0,1,7),true,(127141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[108, 26, 41, 177, 13, 8],⟨areaIndex (1,2,7),true,(209107/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(209107/1000000)⟩, ⟨areaIndex (0,1,7),true,(127141/1000000)⟩, ⟨areaIndex (4,7,8),true,(65759/500000)⟩,
   ⟨areaIndex (2,8,9),true,(32177/250000)⟩, ⟨areaIndex (0,5,8),true,(133569/1000000)⟩, ⟨areaIndex (2,5,7),false,(611911/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(146157/1000000)⟩, ⟨areaIndex (1,7,8),true,(337/2500)⟩, ⟨areaIndex (2,4,5),false,(168653/250000)⟩,
   ⟨areaIndex (1,2,5),true,(388069/1000000)⟩, ⟨areaIndex (3,5,9),true,(455227/1000000)⟩, ⟨areaIndex (2,3,4),true,(81347/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[109, 24, 173, 31, 9, 186],⟨areaIndex (1,5,8),true,(139803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 27, 174, 175, 172, 163, 19],⟨areaIndex (7,8,9),true,(5291/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 42, 43, 175, 177, 103],⟨areaIndex (4,5,8),true,(23531/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[149, 165, 169, 172, 41, 202, 201],⟨areaIndex (0,2,7),true,(211153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[150, 166, 170, 173, 43, 179, 34],⟨areaIndex (2,5,7),true,(400339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[151, 167, 171, 174, 36, 179, 8],⟨areaIndex (2,7,8),true,(28527/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[152, 168, 172, 175, 30, 3, 166],⟨areaIndex (5,7,8),true,(27377/250000)⟩⟩, .regular ⟨.polynomial 36,[174, 0],⟨areaIndex (2,3,5),true,(354679/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 203, 186],⟨areaIndex (0,2,3),true,(397153/1000000)⟩⟩, .regular ⟨.polynomial 38,[203, 200, 15],⟨areaIndex (0,3,4),true,(332157/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 195, 188],⟨areaIndex (1,2,3),true,(395107/1000000)⟩⟩, .regular ⟨.polynomial 51,[31, 193, 17],⟨areaIndex (1,3,4),true,(43991/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(43991/125000)⟩, ⟨areaIndex (1,2,3),true,(395107/1000000)⟩, ⟨areaIndex (0,3,4),true,(332157/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(397153/1000000)⟩, ⟨areaIndex (2,3,5),true,(354679/500000)⟩, ⟨areaIndex (5,7,8),true,(27377/250000)⟩,
   ⟨areaIndex (2,7,8),true,(28527/200000)⟩, ⟨areaIndex (2,5,7),true,(400339/1000000)⟩, ⟨areaIndex (0,2,7),true,(211153/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(23531/250000)⟩, ⟨areaIndex (7,8,9),true,(5291/50000)⟩, ⟨areaIndex (1,5,8),true,(139803/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[194, 19, 14],⟨areaIndex (1,4,7),true,(179659/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 35, 173],⟨areaIndex (1,5,9),true,(212429/500000)⟩⟩,
   .regular ⟨.polynomial 43,[192, 8, 181],⟨areaIndex (2,3,8),true,(65727/200000)⟩⟩, .regular ⟨.polynomial 44,[188, 18, 175],⟨areaIndex (2,5,9),true,(78677/250000)⟩⟩,
   .regular ⟨.polynomial 45,[183, 182, 14],⟨areaIndex (3,8,9),true,(14591/50000)⟩⟩, .regular ⟨.polynomial 46,[6, 12, 26, 195, 126],⟨areaIndex (1,2,7),true,(107093/500000)⟩⟩,
   .regular ⟨.polynomial 1,[204, 196, 203, 10, 173],⟨areaIndex (3,5,7),true,(176273/1000000)⟩⟩, .regular ⟨.polynomial 52,[194, 12, 192, 120, 24],⟨areaIndex (4,5,8),true,(11791/125000)⟩⟩,
   .regular ⟨.polynomial 10,[214, 32, 3, 224, 35, 202, 173],⟨areaIndex (0,8,9),true,(16313/100000)⟩⟩, .regular ⟨.polynomial 11,[181, 9, 4, 205, 31, 203, 172],⟨areaIndex (3,5,8),true,(91103/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 198, 184, 11, 34, 200, 171],⟨areaIndex (1,7,9),true,(188681/1000000)⟩⟩, .regular ⟨.polynomial 49,[43, 7, 6, 32, 36, 196, 132],⟨areaIndex (1,8,9),true,(8067/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(8067/40000)⟩, ⟨areaIndex (1,7,9),true,(188681/1000000)⟩, ⟨areaIndex (3,5,8),true,(91103/500000)⟩,
   ⟨areaIndex (0,8,9),true,(16313/100000)⟩, ⟨areaIndex (4,5,8),true,(11791/125000)⟩, ⟨areaIndex (3,5,7),true,(176273/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(107093/500000)⟩, ⟨areaIndex (3,8,9),true,(14591/50000)⟩, ⟨areaIndex (2,5,9),true,(78677/250000)⟩,
   ⟨areaIndex (2,3,8),true,(65727/200000)⟩, ⟨areaIndex (1,5,9),true,(212429/500000)⟩, ⟨areaIndex (1,4,7),true,(179659/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[16, 186, 8, 193, 200, 125, 136],⟨areaIndex (2,4,7),true,(69841/500000)⟩⟩, .regular ⟨.polynomial 50,[230, 185, 219, 11, 120, 35, 181],⟨areaIndex (1,3,8),true,(115239/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 188, 16, 197, 225, 192, 175],⟨areaIndex (0,7,9),true,(180683/1000000)⟩⟩, .regular ⟨.polynomial 18,[197, 198, 202, 193, 19, 189, 176],⟨areaIndex (5,7,9),true,(186047/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[39, 188, 198, 31, 203, 11, 137],⟨areaIndex (4,8,9),true,(86463/500000)⟩⟩, .regular ⟨.polynomial 20,[223, 33, 7],⟨areaIndex (0,3,5),true,(16351/40000)⟩⟩,
   .regular ⟨.polynomial 21,[225, 3, 196],⟨areaIndex (0,3,9),true,(366683/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 216, 209],⟨areaIndex (1,2,3),true,(200093/500000)⟩⟩,
   .regular ⟨.polynomial 24,[217, 9, 198],⟨areaIndex (1,3,9),true,(374681/1000000)⟩⟩, .regular ⟨.polynomial 25,[215, 9, 4],⟨areaIndex (1,4,9),true,(467601/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[212, 9, 203],⟨areaIndex (2,3,4),true,(162841/500000)⟩⟩, .regular ⟨.polynomial 30,[16, 201, 7],⟨areaIndex (3,5,9),true,(11383/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(11383/25000)⟩, ⟨areaIndex (2,3,4),true,(162841/500000)⟩, ⟨areaIndex (1,4,9),true,(467601/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(374681/1000000)⟩, ⟨areaIndex (1,2,3),true,(200093/500000)⟩, ⟨areaIndex (0,3,9),true,(366683/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(16351/40000)⟩, ⟨areaIndex (4,8,9),true,(86463/500000)⟩, ⟨areaIndex (5,7,9),true,(186047/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(180683/1000000)⟩, ⟨areaIndex (1,3,8),true,(115239/1000000)⟩, ⟨areaIndex (2,4,7),true,(69841/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[4],⟨areaIndex (1,2,5),true,(200093/500000)⟩⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(337159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[197, 44, 229, 232, 39, 223, 25],⟨areaIndex (1,7,8),true,(68089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[195, 199, 18, 43, 29, 209, 207],⟨areaIndex (3,4,8),true,(146497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[195, 218, 225, 22, 3, 149],⟨areaIndex (2,5,7),false,(610287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[194, 1, 223, 15, 244, 11, 233],⟨areaIndex (0,5,8),true,(16721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[144, 35, 3, 41, 230, 26, 213],⟨areaIndex (2,8,9),true,(129429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[193, 203, 19, 42, 30, 144, 205],⟨areaIndex (4,7,8),true,(16613/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[153, 25, 39, 222, 250, 249, 247],⟨areaIndex (0,1,7),true,(127539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[154, 26, 40, 223, 13, 8],⟨areaIndex (1,2,7),true,(21767/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[155, 24, 219, 31, 9, 232],⟨areaIndex (1,5,8),true,(28507/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 27, 220, 221, 218, 209, 19],⟨areaIndex (7,8,9),true,(13229/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(13229/125000)⟩, ⟨areaIndex (1,5,8),true,(28507/200000)⟩, ⟨areaIndex (1,2,7),true,(21767/100000)⟩,
   ⟨areaIndex (0,1,7),true,(127539/1000000)⟩, ⟨areaIndex (4,7,8),true,(16613/125000)⟩, ⟨areaIndex (2,8,9),true,(129429/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(16721/125000)⟩, ⟨areaIndex (2,5,7),false,(610287/1000000)⟩, ⟨areaIndex (3,4,8),true,(146497/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(68089/500000)⟩, ⟨areaIndex (2,4,5),false,(337159/500000)⟩, ⟨areaIndex (1,2,5),true,(200093/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 41, 42, 221, 223, 149],⟨areaIndex (4,5,8),true,(94579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[195, 211, 215, 218, 40, 248, 247],⟨areaIndex (0,2,7),true,(52833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[196, 212, 216, 219, 42, 225, 34],⟨areaIndex (2,5,7),true,(200883/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[197, 213, 217, 220, 36, 225, 8],⟨areaIndex (2,7,8),true,(143107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[198, 214, 218, 221, 30, 3, 212],⟨areaIndex (5,7,8),true,(2743/25000)⟩⟩, .regular ⟨.polynomial 36,[220, 0],⟨areaIndex (2,3,5),true,(70957/100000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 249, 232],⟨areaIndex (0,2,3),true,(99333/250000)⟩⟩, .regular ⟨.polynomial 38,[249, 246, 15],⟨areaIndex (0,3,4),true,(332497/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 241, 234],⟨areaIndex (1,2,3),true,(40367/100000)⟩⟩, .regular ⟨.polynomial 51,[31, 239, 17],⟨areaIndex (1,3,4),true,(22171/62500)⟩⟩,
   .regular ⟨.polynomial 40,[240, 19, 14],⟨areaIndex (1,4,7),true,(181041/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 35, 219],⟨areaIndex (1,5,9),true,(43721/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(43721/100000)⟩, ⟨areaIndex (1,4,7),true,(181041/500000)⟩, ⟨areaIndex (1,3,4),true,(22171/62500)⟩,
   ⟨areaIndex (1,2,3),true,(40367/100000)⟩, ⟨areaIndex (0,3,4),true,(332497/1000000)⟩, ⟨areaIndex (0,2,3),true,(99333/250000)⟩,
   ⟨areaIndex (2,3,5),true,(70957/100000)⟩, ⟨areaIndex (5,7,8),true,(2743/25000)⟩, ⟨areaIndex (2,7,8),true,(143107/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(200883/500000)⟩, ⟨areaIndex (0,2,7),true,(52833/250000)⟩, ⟨areaIndex (4,5,8),true,(94579/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 43,[238, 8, 227],⟨areaIndex (2,3,8),true,(329107/1000000)⟩⟩, .regular ⟨.polynomial 44,[234, 18, 221],⟨areaIndex (2,5,9),true,(315429/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[229, 228, 14],⟨areaIndex (3,8,9),true,(36479/125000)⟩⟩, .regular ⟨.polynomial 46,[6, 12, 26, 241, 172],⟨areaIndex (1,2,7),true,(219843/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[250, 242, 249, 10, 219],⟨areaIndex (3,5,7),true,(88151/500000)⟩⟩, .regular ⟨.polynomial 52,[240, 12, 238, 166, 24],⟨areaIndex (4,5,8),true,(23679/250000)⟩⟩,
   .regular ⟨.polynomial 10,[260, 32, 3, 270, 35, 248, 219],⟨areaIndex (0,8,9),true,(164473/1000000)⟩⟩, .regular ⟨.polynomial 11,[227, 9, 4, 251, 31, 249, 218],⟨areaIndex (3,5,8),true,(45631/250000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 244, 230, 11, 34, 246, 217],⟨areaIndex (1,7,9),true,(191999/1000000)⟩⟩, .regular ⟨.polynomial 49,[43, 7, 6, 32, 36, 242, 178],⟨areaIndex (1,8,9),true,(207257/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 232, 8, 239, 246, 171, 182],⟨areaIndex (2,4,7),true,(8737/62500)⟩⟩, .regular ⟨.polynomial 50,[276, 231, 265, 11, 166, 35, 227],⟨areaIndex (1,3,8),true,(23311/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(23311/200000)⟩, ⟨areaIndex (2,4,7),true,(8737/62500)⟩, ⟨areaIndex (1,8,9),true,(207257/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(191999/1000000)⟩, ⟨areaIndex (3,5,8),true,(45631/250000)⟩, ⟨areaIndex (0,8,9),true,(164473/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(23679/250000)⟩, ⟨areaIndex (3,5,7),true,(88151/500000)⟩, ⟨areaIndex (1,2,7),true,(219843/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(36479/125000)⟩, ⟨areaIndex (2,5,9),true,(315429/1000000)⟩, ⟨areaIndex (2,3,8),true,(329107/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 18,[242, 243, 247, 238, 18, 234, 221],⟨areaIndex (5,7,9),true,(1163/6250)⟩⟩, .regular ⟨.polynomial 19,[38, 233, 243, 30, 248, 10, 182],⟨areaIndex (4,8,9),true,(43259/250000)⟩⟩,
   .regular ⟨.polynomial 20,[268, 32, 6],⟨areaIndex (0,3,5),true,(102323/250000)⟩⟩, .regular ⟨.polynomial 22,[11, 260, 253],⟨areaIndex (1,2,3),true,(405843/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 258, 36],⟨areaIndex (1,3,4),true,(89013/250000)⟩⟩, .regular ⟨.polynomial 24,[262, 8, 243],⟨areaIndex (1,3,9),true,(377999/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[260, 8, 4],⟨areaIndex (1,4,9),true,(473293/1000000)⟩⟩, .regular ⟨.polynomial 26,[257, 8, 248],⟨areaIndex (2,3,4),true,(10181/31250)⟩⟩,
   .regular ⟨.polynomial 30,[15, 246, 7],⟨areaIndex (3,5,9),true,(227691/500000)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (1,2,5),true,(405843/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(21069/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[242, 43, 274, 277, 38, 268, 24],⟨areaIndex (1,7,8),true,(34163/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(34163/250000)⟩, ⟨areaIndex (2,4,5),false,(21069/31250)⟩, ⟨areaIndex (1,2,5),true,(405843/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(227691/500000)⟩, ⟨areaIndex (2,3,4),true,(10181/31250)⟩, ⟨areaIndex (1,4,9),true,(473293/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(377999/1000000)⟩, ⟨areaIndex (1,3,4),true,(89013/250000)⟩, ⟨areaIndex (1,2,3),true,(405843/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(102323/250000)⟩, ⟨areaIndex (4,8,9),true,(43259/250000)⟩, ⟨areaIndex (5,7,9),true,(1163/6250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[240, 244, 17, 42, 28, 254, 252],⟨areaIndex (3,4,8),true,(5863/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[240, 263, 270, 21, 3, 194],⟨areaIndex (2,5,7),false,(609529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[239, 1, 268, 14, 289, 11, 278],⟨areaIndex (0,5,8),true,(26767/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[189, 34, 3, 40, 275, 25, 258],⟨areaIndex (2,8,9),true,(5187/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[238, 248, 18, 41, 11, 258, 256],⟨areaIndex (3,4,8),true,(36663/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[239, 249, 19, 42, 30, 190, 251],⟨areaIndex (4,7,8),true,(133557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[199, 25, 39, 268, 296, 295, 293],⟨areaIndex (0,1,7),true,(63831/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[200, 26, 40, 269, 15, 9],⟨areaIndex (1,2,7),true,(110693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[201, 24, 265, 31, 10, 278],⟨areaIndex (1,5,8),true,(71907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 27, 266, 267, 264, 255, 20],⟨areaIndex (7,8,9),true,(105839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[8, 41, 42, 267, 269, 195],⟨areaIndex (4,5,8),true,(47417/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[241, 257, 261, 264, 40, 294, 293],⟨areaIndex (0,2,7),true,(42273/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(42273/200000)⟩, ⟨areaIndex (4,5,8),true,(47417/500000)⟩, ⟨areaIndex (7,8,9),true,(105839/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(71907/500000)⟩, ⟨areaIndex (1,2,7),true,(110693/500000)⟩, ⟨areaIndex (0,1,7),true,(63831/500000)⟩,
   ⟨areaIndex (4,7,8),true,(133557/1000000)⟩, ⟨areaIndex (3,4,8),true,(36663/250000)⟩, ⟨areaIndex (2,8,9),true,(5187/40000)⟩,
   ⟨areaIndex (0,5,8),true,(26767/200000)⟩, ⟨areaIndex (2,5,7),false,(609529/1000000)⟩, ⟨areaIndex (3,4,8),true,(5863/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[242, 258, 262, 265, 42, 271, 34],⟨areaIndex (2,5,7),true,(402261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[243, 259, 263, 266, 36, 271, 9],⟨areaIndex (2,7,8),true,(143239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[244, 260, 264, 267, 30, 3, 258],⟨areaIndex (5,7,8),true,(4393/40000)⟩⟩, .regular ⟨.polynomial 36,[266, 0],⟨areaIndex (2,3,5),true,(28387/40000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 295, 278],⟨areaIndex (0,2,3),true,(79473/200000)⟩⟩, .regular ⟨.polynomial 39,[9, 286, 279],⟨areaIndex (1,2,3),true,(203693/500000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 284, 13],⟨areaIndex (1,3,4),true,(356207/1000000)⟩⟩, .regular ⟨.polynomial 40,[285, 19, 13],⟨areaIndex (1,4,7),true,(363209/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 34, 264],⟨areaIndex (1,5,9),true,(444071/1000000)⟩⟩, .regular ⟨.polynomial 43,[283, 7, 272],⟨areaIndex (2,3,8),true,(329239/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[279, 18, 266],⟨areaIndex (2,5,9),true,(12627/40000)⟩⟩, .regular ⟨.polynomial 45,[274, 273, 13],⟨areaIndex (3,8,9),true,(291839/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(291839/1000000)⟩, ⟨areaIndex (2,5,9),true,(12627/40000)⟩, ⟨areaIndex (2,3,8),true,(329239/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(444071/1000000)⟩, ⟨areaIndex (1,4,7),true,(363209/1000000)⟩, ⟨areaIndex (1,3,4),true,(356207/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(203693/500000)⟩, ⟨areaIndex (0,2,3),true,(79473/200000)⟩, ⟨areaIndex (2,3,5),true,(28387/40000)⟩,
   ⟨areaIndex (5,7,8),true,(4393/40000)⟩, ⟨areaIndex (2,7,8),true,(143239/1000000)⟩, ⟨areaIndex (2,5,7),true,(402261/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 46,[6, 11, 26, 286, 217],⟨areaIndex (1,2,7),true,(55573/250000)⟩⟩, .regular ⟨.polynomial 1,[295, 287, 294, 9, 264],⟨areaIndex (3,5,7),true,(44079/250000)⟩⟩,
   .regular ⟨.polynomial 52,[285, 11, 283, 211, 24],⟨areaIndex (4,5,8),true,(94901/1000000)⟩⟩, .regular ⟨.polynomial 11,[271, 8, 3, 295, 30, 293, 262],⟨areaIndex (3,5,8),true,(45673/250000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 288, 274, 10, 33, 290, 261],⟨areaIndex (1,7,9),true,(193639/1000000)⟩⟩, .regular ⟨.polynomial 49,[41, 6, 5, 31, 35, 286, 222],⟨areaIndex (1,8,9),true,(209909/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 276, 7, 283, 290, 215, 226],⟨areaIndex (2,4,7),true,(69917/500000)⟩⟩, .regular ⟨.polynomial 50,[320, 275, 309, 10, 210, 34, 271],⟨areaIndex (1,3,8),true,(117287/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[286, 287, 291, 282, 16, 278, 265],⟨areaIndex (5,7,9),true,(11631/62500)⟩⟩, .regular ⟨.polynomial 19,[37, 277, 287, 29, 292, 9, 226],⟨areaIndex (4,8,9),true,(6923/40000)⟩⟩,
   .regular ⟨.polynomial 20,[312, 31, 6],⟨areaIndex (0,3,5),true,(409527/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 304, 297],⟨areaIndex (1,2,3),true,(102073/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(102073/250000)⟩, ⟨areaIndex (0,3,5),true,(409527/1000000)⟩, ⟨areaIndex (4,8,9),true,(6923/40000)⟩,
   ⟨areaIndex (5,7,9),true,(11631/62500)⟩, ⟨areaIndex (1,3,8),true,(117287/1000000)⟩, ⟨areaIndex (2,4,7),true,(69917/500000)⟩,
   ⟨areaIndex (1,8,9),true,(209909/1000000)⟩, ⟨areaIndex (1,7,9),true,(193639/1000000)⟩, ⟨areaIndex (3,5,8),true,(45673/250000)⟩,
   ⟨areaIndex (4,5,8),true,(94901/1000000)⟩, ⟨areaIndex (3,5,7),true,(44079/250000)⟩, ⟨areaIndex (1,2,7),true,(55573/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 53,[4, 302, 31],⟨areaIndex (1,3,4),true,(356939/1000000)⟩⟩, .regular ⟨.polynomial 24,[306, 8, 287],⟨areaIndex (1,3,9),true,(379639/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[304, 8, 4],⟨areaIndex (1,4,9),true,(29749/62500)⟩⟩, .regular ⟨.polynomial 26,[301, 8, 292],⟨areaIndex (2,3,4),true,(162917/500000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 290, 7],⟨areaIndex (3,5,9),true,(113853/250000)⟩⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (1,2,5),true,(102073/250000)⟩⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(337083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[286, 38, 318, 321, 36, 312, 23],⟨areaIndex (1,7,8),true,(68419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[283, 306, 313, 19, 2, 237],⟨areaIndex (2,5,7),false,(609201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[282, 40, 311, 13, 332, 10, 321],⟨areaIndex (0,5,8),true,(66933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[232, 31, 2, 37, 318, 23, 301],⟨areaIndex (2,8,9),true,(25953/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[281, 291, 17, 38, 10, 301, 299],⟨areaIndex (3,4,8),true,(146989/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(146989/1000000)⟩, ⟨areaIndex (2,8,9),true,(25953/200000)⟩, ⟨areaIndex (0,5,8),true,(66933/500000)⟩,
   ⟨areaIndex (2,5,7),false,(609201/1000000)⟩, ⟨areaIndex (1,7,8),true,(68419/500000)⟩, ⟨areaIndex (2,4,5),false,(337083/500000)⟩,
   ⟨areaIndex (1,2,5),true,(102073/250000)⟩, ⟨areaIndex (3,5,9),true,(113853/250000)⟩, ⟨areaIndex (2,3,4),true,(162917/500000)⟩,
   ⟨areaIndex (1,4,9),true,(29749/62500)⟩, ⟨areaIndex (1,3,9),true,(379639/1000000)⟩, ⟨areaIndex (1,3,4),true,(356939/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[282, 292, 18, 39, 28, 233, 294],⟨areaIndex (4,7,8),true,(2677/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[242, 23, 36, 311, 339, 338, 336],⟨areaIndex (0,1,7),true,(25541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[243, 24, 37, 312, 14, 8],⟨areaIndex (1,2,7),true,(6967/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[244, 23, 308, 29, 9, 321],⟨areaIndex (1,5,8),true,(72191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 25, 309, 310, 307, 298, 19],⟨areaIndex (7,8,9),true,(52921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[8, 38, 39, 310, 312, 238],⟨areaIndex (4,5,8),true,(11869/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[284, 300, 304, 307, 37, 337, 336],⟨areaIndex (0,2,7),true,(211371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[285, 301, 305, 308, 39, 314, 32],⟨areaIndex (2,5,7),true,(100609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[286, 302, 306, 309, 34, 314, 9],⟨areaIndex (2,7,8),true,(1791/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[287, 303, 307, 310, 29, 3, 301],⟨areaIndex (5,7,8),true,(54939/500000)⟩⟩,
   .regular ⟨.polynomial 36,[309, 0],⟨areaIndex (2,3,5),true,(22179/31250)⟩⟩, .regular ⟨.polynomial 37,[4, 338, 321],⟨areaIndex (0,2,3),true,(397371/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(397371/1000000)⟩, ⟨areaIndex (2,3,5),true,(22179/31250)⟩, ⟨areaIndex (5,7,8),true,(54939/500000)⟩,
   ⟨areaIndex (2,7,8),true,(1791/12500)⟩, ⟨areaIndex (2,5,7),true,(100609/250000)⟩, ⟨areaIndex (0,2,7),true,(211371/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11869/125000)⟩, ⟨areaIndex (7,8,9),true,(52921/500000)⟩, ⟨areaIndex (1,5,8),true,(72191/500000)⟩,
   ⟨areaIndex (1,2,7),true,(6967/31250)⟩, ⟨areaIndex (0,1,7),true,(25541/200000)⟩, ⟨areaIndex (4,7,8),true,(2677/20000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[9, 329, 322],⟨areaIndex (1,2,3),true,(25559/62500)⟩⟩, .regular ⟨.polynomial 51,[29, 327, 13],⟨areaIndex (1,3,4),true,(89319/250000)⟩⟩,
   .regular ⟨.polynomial 40,[328, 18, 13],⟨areaIndex (1,4,7),true,(45461/125000)⟩⟩, .regular ⟨.polynomial 42,[11, 33, 307],⟨areaIndex (1,5,9),true,(447291/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[326, 7, 315],⟨areaIndex (2,3,8),true,(1029/3125)⟩⟩, .regular ⟨.polynomial 44,[322, 18, 309],⟨areaIndex (2,5,9),true,(63153/200000)⟩⟩,
   .regular ⟨.polynomial 45,[317, 316, 13],⟨areaIndex (3,8,9),true,(145921/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 11, 25, 329, 260],⟨areaIndex (1,2,7),true,(223313/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[338, 330, 337, 9, 307],⟨areaIndex (3,5,7),true,(176323/1000000)⟩⟩, .regular ⟨.polynomial 52,[328, 11, 326, 254, 24],⟨areaIndex (4,5,8),true,(47493/500000)⟩⟩,
   .regular ⟨.polynomial 11,[314, 8, 3, 338, 29, 336, 305],⟨areaIndex (3,5,8),true,(45703/250000)⟩⟩, .regular ⟨.polynomial 48,[8, 331, 317, 10, 32, 333, 304],⟨areaIndex (1,7,9),true,(311/1600)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(311/1600)⟩, ⟨areaIndex (3,5,8),true,(45703/250000)⟩, ⟨areaIndex (4,5,8),true,(47493/500000)⟩,
   ⟨areaIndex (3,5,7),true,(176323/1000000)⟩, ⟨areaIndex (1,2,7),true,(223313/1000000)⟩, ⟨areaIndex (3,8,9),true,(145921/500000)⟩,
   ⟨areaIndex (2,5,9),true,(63153/200000)⟩, ⟨areaIndex (2,3,8),true,(1029/3125)⟩, ⟨areaIndex (1,5,9),true,(447291/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(45461/125000)⟩, ⟨areaIndex (1,3,4),true,(89319/250000)⟩, ⟨areaIndex (1,2,3),true,(25559/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[40, 6, 5, 30, 34, 329, 265],⟨areaIndex (1,8,9),true,(211133/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 319, 7, 326, 333, 258, 269],⟨areaIndex (2,4,7),true,(2797/20000)⟩⟩,
   .regular ⟨.polynomial 50,[363, 318, 352, 10, 253, 33, 314],⟨areaIndex (1,3,8),true,(117631/1000000)⟩⟩, .regular ⟨.polynomial 18,[329, 330, 334, 325, 16, 321, 308],⟨areaIndex (5,7,9),true,(23263/125000)⟩⟩,
   .regular ⟨.polynomial 19,[36, 320, 330, 29, 335, 9, 269],⟨areaIndex (4,8,9),true,(17309/100000)⟩⟩, .regular ⟨.polynomial 20,[355, 31, 6],⟨areaIndex (0,3,5),true,(204839/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 347, 340],⟨areaIndex (1,2,3),true,(409313/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 345, 31],⟨areaIndex (1,3,4),true,(17881/50000)⟩⟩,
   .regular ⟨.polynomial 24,[349, 8, 330],⟨areaIndex (1,3,9),true,(3043/8000)⟩⟩, .regular ⟨.polynomial 25,[347, 8, 4],⟨areaIndex (1,4,9),true,(477223/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[344, 8, 335],⟨areaIndex (2,3,4),true,(6517/20000)⟩⟩, .regular ⟨.polynomial 30,[14, 333, 7],⟨areaIndex (3,5,9),true,(455427/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(455427/1000000)⟩, ⟨areaIndex (2,3,4),true,(6517/20000)⟩, ⟨areaIndex (1,4,9),true,(477223/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(3043/8000)⟩, ⟨areaIndex (1,3,4),true,(17881/50000)⟩, ⟨areaIndex (1,2,3),true,(409313/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(204839/500000)⟩, ⟨areaIndex (4,8,9),true,(17309/100000)⟩, ⟨areaIndex (5,7,9),true,(23263/125000)⟩,
   ⟨areaIndex (1,3,8),true,(117631/1000000)⟩, ⟨areaIndex (2,4,7),true,(2797/20000)⟩, ⟨areaIndex (1,8,9),true,(211133/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 33,[5],⟨areaIndex (1,2,5),true,(409313/1000000)⟩⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(13483/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[329, 38, 361, 364, 36, 355, 23],⟨areaIndex (1,7,8),true,(136929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[326, 349, 356, 19, 2, 280],⟨areaIndex (2,5,7),false,(76133/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[325, 40, 354, 13, 375, 10, 364],⟨areaIndex (0,5,8),true,(26777/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[275, 31, 2, 37, 361, 23, 344],⟨areaIndex (2,8,9),true,(25961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[324, 334, 17, 38, 10, 344, 342],⟨areaIndex (3,4,8),true,(147167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[325, 335, 18, 39, 28, 276, 337],⟨areaIndex (4,7,8),true,(6699/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[285, 23, 36, 354, 382, 381, 379],⟨areaIndex (0,1,7),true,(3193/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[286, 24, 37, 355, 14, 8],⟨areaIndex (1,2,7),true,(223581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[287, 23, 351, 29, 9, 364],⟨areaIndex (1,5,8),true,(72321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 25, 352, 353, 350, 341, 19],⟨areaIndex (7,8,9),true,(105843/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(105843/1000000)⟩, ⟨areaIndex (1,5,8),true,(72321/500000)⟩, ⟨areaIndex (1,2,7),true,(223581/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(3193/25000)⟩, ⟨areaIndex (4,7,8),true,(6699/50000)⟩, ⟨areaIndex (3,4,8),true,(147167/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(25961/200000)⟩, ⟨areaIndex (0,5,8),true,(26777/200000)⟩, ⟨areaIndex (2,5,7),false,(76133/125000)⟩,
   ⟨areaIndex (1,7,8),true,(136929/1000000)⟩, ⟨areaIndex (2,4,5),false,(13483/20000)⟩, ⟨areaIndex (1,2,5),true,(409313/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[8, 38, 39, 353, 355, 281],⟨areaIndex (4,5,8),true,(2969/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[327, 343, 347, 350, 37, 380, 379],⟨areaIndex (0,2,7),true,(52843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[328, 344, 348, 351, 39, 357, 32],⟨areaIndex (2,5,7),true,(201251/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[329, 345, 349, 352, 34, 357, 9],⟨areaIndex (2,7,8),true,(28659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[330, 346, 350, 353, 29, 3, 344],⟨areaIndex (5,7,8),true,(10991/100000)⟩⟩, .regular ⟨.polynomial 36,[352, 0],⟨areaIndex (2,3,5),true,(2218/3125)⟩⟩,
   .regular ⟨.polynomial 37,[4, 381, 364],⟨areaIndex (0,2,3),true,(99343/250000)⟩⟩, .regular ⟨.polynomial 39,[9, 372, 365],⟨areaIndex (1,2,3),true,(409581/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[29, 370, 13],⟨areaIndex (1,3,4),true,(178899/500000)⟩⟩, .regular ⟨.polynomial 40,[371, 18, 13],⟨areaIndex (1,4,7),true,(363909/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 33, 350],⟨areaIndex (1,5,9),true,(17951/40000)⟩⟩, .regular ⟨.polynomial 43,[369, 7, 358],⟨areaIndex (2,3,8),true,(65859/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(65859/200000)⟩, ⟨areaIndex (1,5,9),true,(17951/40000)⟩, ⟨areaIndex (1,4,7),true,(363909/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(178899/500000)⟩, ⟨areaIndex (1,2,3),true,(409581/1000000)⟩, ⟨areaIndex (0,2,3),true,(99343/250000)⟩,
   ⟨areaIndex (2,3,5),true,(2218/3125)⟩, ⟨areaIndex (5,7,8),true,(10991/100000)⟩, ⟨areaIndex (2,7,8),true,(28659/200000)⟩,
   ⟨areaIndex (2,5,7),true,(201251/500000)⟩, ⟨areaIndex (0,2,7),true,(52843/250000)⟩, ⟨areaIndex (4,5,8),true,(2969/31250)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 44,[365, 18, 352],⟨areaIndex (2,5,9),true,(63161/200000)⟩⟩, .regular ⟨.polynomial 45,[360, 359, 13],⟨areaIndex (3,8,9),true,(291843/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 11, 25, 372, 303],⟨areaIndex (1,2,7),true,(22373/100000)⟩⟩, .regular ⟨.polynomial 1,[381, 373, 380, 9, 350],⟨areaIndex (3,5,7),true,(176327/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[371, 11, 369, 297, 24],⟨areaIndex (4,5,8),true,(23757/250000)⟩⟩, .regular ⟨.polynomial 11,[357, 8, 3, 381, 29, 379, 348],⟨areaIndex (3,5,8),true,(18287/100000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 374, 360, 10, 32, 376, 347],⟨areaIndex (1,7,9),true,(97351/500000)⟩⟩, .regular ⟨.polynomial 49,[40, 6, 5, 30, 34, 372, 308],⟨areaIndex (1,8,9),true,(211663/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 362, 7, 369, 376, 301, 312],⟨areaIndex (2,4,7),true,(139859/1000000)⟩⟩, .regular ⟨.polynomial 50,[406, 361, 395, 10, 296, 33, 357],⟨areaIndex (1,3,8),true,(117789/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[372, 373, 377, 368, 16, 364, 351],⟨areaIndex (5,7,9),true,(186109/1000000)⟩⟩, .regular ⟨.polynomial 20,[397, 30, 5],⟨areaIndex (0,3,5),true,(81951/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(81951/200000)⟩, ⟨areaIndex (5,7,9),true,(186109/1000000)⟩, ⟨areaIndex (1,3,8),true,(117789/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(139859/1000000)⟩, ⟨areaIndex (1,8,9),true,(211663/1000000)⟩, ⟨areaIndex (1,7,9),true,(97351/500000)⟩,
   ⟨areaIndex (3,5,8),true,(18287/100000)⟩, ⟨areaIndex (4,5,8),true,(23757/250000)⟩, ⟨areaIndex (3,5,7),true,(176327/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(22373/100000)⟩, ⟨areaIndex (3,8,9),true,(291843/1000000)⟩, ⟨areaIndex (2,5,9),true,(63161/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[9, 389, 382],⟨areaIndex (1,2,3),true,(40973/100000)⟩⟩, .regular ⟨.polynomial 53,[3, 387, 30],⟨areaIndex (1,3,4),true,(89489/250000)⟩⟩,
   .regular ⟨.polynomial 24,[391, 7, 372],⟨areaIndex (1,3,9),true,(190351/500000)⟩⟩, .regular ⟨.polynomial 26,[385, 6, 376],⟨areaIndex (2,3,4),true,(325859/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 374, 5],⟨areaIndex (3,5,9),true,(113859/250000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (1,2,5),true,(40973/100000)⟩⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(674141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[370, 36, 402, 405, 34, 396, 21],⟨areaIndex (1,7,8),true,(136971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[367, 390, 397, 17, 2, 321],⟨areaIndex (2,5,7),false,(38063/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[366, 38, 395, 11, 416, 9, 405],⟨areaIndex (0,5,8),true,(26779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[316, 29, 2, 35, 402, 21, 385],⟨areaIndex (2,8,9),true,(129823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[365, 375, 15, 36, 9, 385, 383],⟨areaIndex (3,4,8),true,(147251/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(147251/1000000)⟩, ⟨areaIndex (2,8,9),true,(129823/1000000)⟩, ⟨areaIndex (0,5,8),true,(26779/200000)⟩,
   ⟨areaIndex (2,5,7),false,(38063/62500)⟩, ⟨areaIndex (1,7,8),true,(136971/1000000)⟩, ⟨areaIndex (2,4,5),false,(674141/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(40973/100000)⟩, ⟨areaIndex (3,5,9),true,(113859/250000)⟩, ⟨areaIndex (2,3,4),true,(325859/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(190351/500000)⟩, ⟨areaIndex (1,3,4),true,(89489/250000)⟩, ⟨areaIndex (1,2,3),true,(40973/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[366, 376, 16, 37, 26, 317, 378],⟨areaIndex (4,7,8),true,(67019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[326, 21, 34, 395, 423, 422, 420],⟨areaIndex (0,1,7),true,(5109/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[327, 22, 35, 396, 13, 8],⟨areaIndex (1,2,7),true,(223839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[328, 21, 392, 27, 9, 405],⟨areaIndex (1,5,8),true,(144753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 23, 393, 394, 391, 382, 17],⟨areaIndex (7,8,9),true,(26461/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[8, 36, 37, 394, 396, 322],⟨areaIndex (4,5,8),true,(95037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[368, 384, 388, 391, 36, 397, 29],⟨areaIndex (2,5,7),true,(402533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[369, 385, 389, 392, 31, 397, 8],⟨areaIndex (2,7,8),true,(143301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[370, 386, 390, 393, 26, 2, 384],⟨areaIndex (5,7,8),true,(54963/500000)⟩⟩, .regular ⟨.polynomial 36,[392, 0],⟨areaIndex (2,3,5),true,(44361/62500)⟩⟩,
   .regular ⟨.polynomial 38,[420, 417, 10],⟨areaIndex (0,3,4),true,(333251/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 412, 405],⟨areaIndex (1,2,3),true,(409839/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(409839/1000000)⟩, ⟨areaIndex (0,3,4),true,(333251/1000000)⟩, ⟨areaIndex (2,3,5),true,(44361/62500)⟩,
   ⟨areaIndex (5,7,8),true,(54963/500000)⟩, ⟨areaIndex (2,7,8),true,(143301/1000000)⟩, ⟨areaIndex (2,5,7),true,(402533/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(95037/1000000)⟩, ⟨areaIndex (7,8,9),true,(26461/250000)⟩, ⟨areaIndex (1,5,8),true,(144753/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(223839/1000000)⟩, ⟨areaIndex (0,1,7),true,(5109/40000)⟩, ⟨areaIndex (4,7,8),true,(67019/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 51,[26, 410, 12],⟨areaIndex (1,3,4),true,(8951/25000)⟩⟩, .regular ⟨.polynomial 40,[411, 17, 12],⟨areaIndex (1,4,7),true,(364009/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 30, 390],⟨areaIndex (1,5,9),true,(56177/125000)⟩⟩, .regular ⟨.polynomial 43,[409, 7, 398],⟨areaIndex (2,3,8),true,(329301/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[405, 17, 392],⟨areaIndex (2,5,9),true,(315823/1000000)⟩⟩, .regular ⟨.polynomial 45,[400, 399, 12],⟨areaIndex (3,8,9),true,(72961/250000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 11, 24, 412, 343],⟨areaIndex (1,2,7),true,(223901/1000000)⟩⟩, .regular ⟨.polynomial 1,[421, 413, 420, 9, 390],⟨areaIndex (3,5,7),true,(176329/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[411, 11, 409, 337, 23],⟨areaIndex (4,5,8),true,(11881/125000)⟩⟩, .regular ⟨.polynomial 11,[397, 8, 3, 421, 28, 419, 388],⟨areaIndex (3,5,8),true,(91449/500000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 5, 4, 28, 31, 411, 347],⟨areaIndex (1,8,9),true,(13243/62500)⟩⟩, .regular ⟨.polynomial 13,[13, 401, 6, 408, 415, 340, 351],⟨areaIndex (2,4,7),true,(139863/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(139863/1000000)⟩, ⟨areaIndex (1,8,9),true,(13243/62500)⟩, ⟨areaIndex (3,5,8),true,(91449/500000)⟩,
   ⟨areaIndex (4,5,8),true,(11881/125000)⟩, ⟨areaIndex (3,5,7),true,(176329/1000000)⟩, ⟨areaIndex (1,2,7),true,(223901/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(72961/250000)⟩, ⟨areaIndex (2,5,9),true,(315823/1000000)⟩, ⟨areaIndex (2,3,8),true,(329301/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(56177/125000)⟩, ⟨areaIndex (1,4,7),true,(364009/1000000)⟩, ⟨areaIndex (1,3,4),true,(8951/25000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 50,[445, 400, 434, 9, 335, 31, 396],⟨areaIndex (1,3,8),true,(58929/500000)⟩⟩, .regular ⟨.polynomial 16,[54, 403, 14, 412, 440, 407, 390],⟨areaIndex (0,7,9),true,(180887/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[412, 413, 417, 408, 16, 404, 391],⟨areaIndex (5,7,9),true,(2908/15625)⟩⟩, .regular ⟨.polynomial 19,[35, 403, 413, 28, 418, 9, 352],⟨areaIndex (4,8,9),true,(173099/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[438, 30, 6],⟨areaIndex (0,3,5),true,(409793/1000000)⟩⟩, .regular ⟨.polynomial 21,[440, 3, 411],⟨areaIndex (0,3,9),true,(366887/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 431, 424],⟨areaIndex (1,2,3),true,(409901/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 429, 31],⟨areaIndex (1,3,4),true,(358109/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[430, 9, 4],⟨areaIndex (1,4,9),true,(477987/1000000)⟩⟩, .regular ⟨.polynomial 26,[427, 9, 418],⟨areaIndex (2,3,4),true,(325863/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 416, 7],⟨areaIndex (3,5,9),true,(455441/1000000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (1,2,5),true,(409901/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(409901/1000000)⟩, ⟨areaIndex (3,5,9),true,(455441/1000000)⟩, ⟨areaIndex (2,3,4),true,(325863/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(477987/1000000)⟩, ⟨areaIndex (1,3,4),true,(358109/1000000)⟩, ⟨areaIndex (1,2,3),true,(409901/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(366887/1000000)⟩, ⟨areaIndex (0,3,5),true,(409793/1000000)⟩, ⟨areaIndex (4,8,9),true,(173099/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(2908/15625)⟩, ⟨areaIndex (0,7,9),true,(180887/1000000)⟩, ⟨areaIndex (1,3,8),true,(58929/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(674137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[412, 37, 444, 447, 35, 438, 23],⟨areaIndex (1,7,8),true,(13699/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[409, 432, 439, 19, 2, 363],⟨areaIndex (2,5,7),false,(121797/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[408, 39, 437, 14, 458, 10, 447],⟨areaIndex (0,5,8),true,(1339/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[358, 31, 2, 36, 444, 23, 427],⟨areaIndex (2,8,9),true,(129831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[407, 417, 18, 37, 9, 427, 425],⟨areaIndex (3,4,8),true,(147287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[408, 418, 19, 38, 28, 359, 420],⟨areaIndex (4,7,8),true,(8379/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[368, 23, 36, 437, 12, 7],⟨areaIndex (1,2,7),true,(111973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 23, 433, 434, 431, 422, 17],⟨areaIndex (7,8,9),true,(21169/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 36, 37, 434, 436, 362],⟨areaIndex (4,5,8),true,(95051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[408, 424, 428, 431, 36, 437, 29],⟨areaIndex (2,5,7),true,(100637/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[409, 425, 429, 432, 31, 437, 6],⟨areaIndex (2,7,8),true,(17913/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(17913/125000)⟩, ⟨areaIndex (2,5,7),true,(100637/250000)⟩, ⟨areaIndex (4,5,8),true,(95051/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(21169/200000)⟩, ⟨areaIndex (1,2,7),true,(111973/500000)⟩, ⟨areaIndex (4,7,8),true,(8379/62500)⟩,
   ⟨areaIndex (3,4,8),true,(147287/1000000)⟩, ⟨areaIndex (2,8,9),true,(129831/1000000)⟩, ⟨areaIndex (0,5,8),true,(1339/10000)⟩,
   ⟨areaIndex (2,5,7),false,(121797/200000)⟩, ⟨areaIndex (1,7,8),true,(13699/100000)⟩, ⟨areaIndex (2,4,5),false,(674137/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[410, 426, 430, 433, 26, 2, 424],⟨areaIndex (5,7,8),true,(54967/500000)⟩⟩, .regular ⟨.polynomial 36,[432, 0],⟨areaIndex (2,3,5),true,(88723/125000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 451, 444],⟨areaIndex (1,2,3),true,(204973/500000)⟩⟩, .regular ⟨.polynomial 51,[26, 449, 9],⟨areaIndex (1,3,4),true,(71629/200000)⟩⟩,
   .regular ⟨.polynomial 40,[450, 14, 9],⟨areaIndex (1,4,7),true,(182027/500000)⟩⟩, .regular ⟨.polynomial 43,[447, 5, 436],⟨areaIndex (2,3,8),true,(41163/125000)⟩⟩,
   .regular ⟨.polynomial 44,[443, 13, 430],⟨areaIndex (2,5,9),true,(315831/1000000)⟩⟩, .regular ⟨.polynomial 45,[438, 437, 10],⟨areaIndex (3,8,9),true,(58369/200000)⟩⟩,
   .regular ⟨.polynomial 46,[5, 9, 20, 450, 381],⟨areaIndex (1,2,7),true,(223973/1000000)⟩⟩, .regular ⟨.polynomial 1,[459, 451, 458, 7, 428],⟨areaIndex (3,5,7),true,(17633/100000)⟩⟩,
   .regular ⟨.polynomial 10,[468, 25, 2, 478, 28, 456, 427],⟨areaIndex (0,8,9),true,(165843/1000000)⟩⟩, .regular ⟨.polynomial 11,[435, 7, 3, 459, 24, 457, 426],⟨areaIndex (3,5,8),true,(18291/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(18291/100000)⟩, ⟨areaIndex (0,8,9),true,(165843/1000000)⟩, ⟨areaIndex (3,5,7),true,(17633/100000)⟩,
   ⟨areaIndex (1,2,7),true,(223973/1000000)⟩, ⟨areaIndex (3,8,9),true,(58369/200000)⟩, ⟨areaIndex (2,5,9),true,(315831/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(41163/125000)⟩, ⟨areaIndex (1,4,7),true,(182027/500000)⟩, ⟨areaIndex (1,3,4),true,(71629/200000)⟩,
   ⟨areaIndex (1,2,3),true,(204973/500000)⟩, ⟨areaIndex (2,3,5),true,(88723/125000)⟩, ⟨areaIndex (5,7,8),true,(54967/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 48,[7, 452, 438, 9, 27, 454, 425],⟨areaIndex (1,7,9),true,(1949/10000)⟩⟩, .regular ⟨.polynomial 13,[11, 439, 6, 446, 453, 378, 389],⟨areaIndex (2,4,7),true,(27973/200000)⟩⟩,
   .regular ⟨.polynomial 18,[448, 449, 453, 444, 12, 440, 427],⟨areaIndex (5,7,9),true,(186113/1000000)⟩⟩, .regular ⟨.polynomial 20,[473, 23, 3],⟨areaIndex (0,3,5),true,(40981/100000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 5, 440],⟨areaIndex (0,5,9),true,(392743/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 466, 459],⟨areaIndex (1,2,3),true,(409973/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[467, 5, 448],⟨areaIndex (1,3,9),true,(3809/10000)⟩⟩, .regular ⟨.polynomial 30,[9, 449, 4],⟨areaIndex (3,5,9),true,(455443/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2],⟨areaIndex (1,2,5),true,(409973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[440, 463, 470, 12, 0, 394],⟨areaIndex (2,5,7),false,(24359/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[395, 12, 23, 464, 4, 1],⟨areaIndex (1,2,7),true,(27999/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[1, 22, 23, 460, 462, 388],⟨areaIndex (4,5,8),true,(47529/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(47529/500000)⟩, ⟨areaIndex (1,2,7),true,(27999/125000)⟩, ⟨areaIndex (2,5,7),false,(24359/40000)⟩,
   ⟨areaIndex (1,2,5),true,(409973/1000000)⟩, ⟨areaIndex (3,5,9),true,(455443/1000000)⟩, ⟨areaIndex (1,3,9),true,(3809/10000)⟩,
   ⟨areaIndex (1,2,3),true,(409973/1000000)⟩, ⟨areaIndex (0,5,9),true,(392743/1000000)⟩, ⟨areaIndex (0,3,5),true,(40981/100000)⟩,
   ⟨areaIndex (5,7,9),true,(186113/1000000)⟩, ⟨areaIndex (2,4,7),true,(27973/200000)⟩, ⟨areaIndex (1,7,9),true,(1949/10000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[434, 450, 454, 457, 22, 463, 17],⟨areaIndex (2,5,7),true,(201277/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[435, 451, 455, 458, 13, 1, 449],⟨areaIndex (5,7,8),true,(54969/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(54969/500000)⟩, ⟨areaIndex (2,5,7),true,(201277/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(40981/100000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(392743/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(409973/1000000)⟩, ⟨areaIndex (1,2,7),true,(27999/125000)⟩, ⟨areaIndex (1,3,9),true,(3809/10000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(41163/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(27973/200000)⟩, ⟨areaIndex (2,5,7),true,(201277/500000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(18291/100000)⟩, ⟨areaIndex (3,5,9),true,(455443/1000000)⟩, ⟨areaIndex (3,8,9),true,(58369/200000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(54969/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphStage0
