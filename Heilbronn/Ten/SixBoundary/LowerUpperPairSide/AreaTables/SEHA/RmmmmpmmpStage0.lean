module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(10019/15625)), ((21139/200000),(201211/500000)), ((283301/500000),(881577/1000000)), ((825087/1000000),(907/1000)), ((89023/500000),(295829/500000)), ((825087/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((109519/200000),(427431/500000)), ((81109/250000),(145157/250000)), ((55701/250000),(150709/250000)), ((333233/1000000),(708441/1000000)), ((181603/250000),(1)), ((119863/1000000),(12611/62500))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(203145171/250000000)⟩, ⟨areaIndex (3,4,9),false,(336217044849/500000000000)⟩, ⟨areaIndex (2,5,9),false,(17116396411/31250000000)⟩,
   ⟨areaIndex (2,3,5),false,(473653007/500000000)⟩, ⟨areaIndex (2,3,4),false,(196454573/250000000)⟩, ⟨areaIndex (1,4,9),false,(885632792087/1000000000000)⟩,
   ⟨areaIndex (1,3,4),false,(834609130463/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(846826438903/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(109440632671/125000000000)⟩,
   ⟨areaIndex (0,1,3),false,(46760833053/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(623311/1000000)⟩, ⟨areaIndex (3,4,7),true,(31302349993/250000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(825087/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(825087/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(10589548039/31250000000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(183871/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(12595673133/62500000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(114367207913/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (203145171/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (336217044849/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (17116396411/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (473653007/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (196454573/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (885632792087/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (834609130463/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846826438903/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (109440632671/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (46760833053/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (623311/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (31302349993/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (825087/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (825087/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (10589548039/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (183871/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (12595673133/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (114367207913/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 8 3 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 3 0 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 3 4 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 5 0 2 3 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 2 3 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 2 3 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 9 0 3 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 9 1 2 3 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 2 3 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 9 2 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,4,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,1,3) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,5,9) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,8,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 8 2 3 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 5 8 0 2 3 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 7 9 1 2 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 8 9 2 3 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,3,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,4,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,3,5,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,4,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,3,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,5,8,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,4,7) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (0,5,7) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,5,7) 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 3 0 5 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 3 0 5 7 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (0,2,5,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,3,7) 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (0,2,3) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 3 2 4 7 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,2,5,7)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (2,4,5,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (0,2,3,7)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (3,7,8,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 31, 27],⟨areaIndex (3,5,7),false,(575307/1000000)⟩⟩, .regular ⟨.polynomial 1,[23, 21, 20],⟨areaIndex (3,4,9),true,(311209/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 52, 55, 54, 17],⟨areaIndex (0,2,5),true,(109121/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 40, 56, 42, 18],⟨areaIndex (1,2,5),true,(137241/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 34, 56, 42, 12],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[57, 32, 2, 36, 8],⟨areaIndex (0,2,7),true,(215109/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 37, 55, 38, 20],⟨areaIndex (3,5,7),true,(141229/500000)⟩⟩, .regular ⟨.polynomial 7,[56, 37, 54, 38, 21],⟨areaIndex (3,7,9),true,(103353/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 0, 57, 6, 18],⟨areaIndex (3,4,7),true,(136769/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 30, 46, 34, 12],⟨areaIndex (1,5,9),true,(166653/500000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 3, 37, 33, 13],⟨areaIndex (4,5,7),true,(110579/1000000)⟩⟩, .regular ⟨.polynomial 11,[40, 32, 36, 34, 14],⟨areaIndex (4,5,9),true,(210967/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(210967/1000000)⟩, ⟨areaIndex (4,5,7),true,(110579/1000000)⟩, ⟨areaIndex (1,5,9),true,(166653/500000)⟩,
   ⟨areaIndex (3,4,7),true,(136769/1000000)⟩, ⟨areaIndex (3,7,9),true,(103353/1000000)⟩, ⟨areaIndex (3,5,7),true,(141229/500000)⟩,
   ⟨areaIndex (0,2,7),true,(215109/1000000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (1,2,5),true,(137241/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(109121/1000000)⟩, ⟨areaIndex (3,4,9),true,(311209/1000000)⟩, ⟨areaIndex (3,5,7),false,(575307/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 29, 38, 33, 14],⟨areaIndex (3,5,8),true,(30741/125000)⟩⟩, .regular ⟨.polynomial 13,[34, 32, 5, 1, 14],⟨areaIndex (5,7,9),true,(118631/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 54, 41, 62, 45, 56, 13],⟨areaIndex (0,2,8),true,(24189/125000)⟩⟩, .regular ⟨.polynomial 15,[1, 63, 7, 57, 36, 55, 14],⟨areaIndex (0,8,9),true,(34161/250000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 46, 35, 68, 60, 47, 20],⟨areaIndex (0,7,9),true,(19407/125000)⟩⟩, .regular ⟨.polynomial 17,[6, 47, 36, 49, 5, 48, 21],⟨areaIndex (5,7,9),true,(135701/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 64, 67, 47, 12, 41, 32],⟨areaIndex (4,5,7),true,(24327/200000)⟩⟩, .regular ⟨.polynomial 19,[51, 38, 44, 10, 49, 0, 19],⟨areaIndex (2,4,7),true,(9707/62500)⟩⟩,
   .regular ⟨.polynomial 20,[72, 2, 51, 61, 69, 45, 20],⟨areaIndex (0,2,7),true,(30453/125000)⟩⟩, .regular ⟨.polynomial 21,[70, 38, 61, 42, 69, 3, 30],⟨areaIndex (3,7,8),true,(109681/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 4, 53, 12, 58, 47, 22],⟨areaIndex (1,2,7),true,(116671/1000000)⟩⟩, .regular ⟨.polynomial 23,[75, 39, 53, 63, 18, 1, 33],⟨areaIndex (2,7,8),true,(107679/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(107679/1000000)⟩, ⟨areaIndex (1,2,7),true,(116671/1000000)⟩, ⟨areaIndex (3,7,8),true,(109681/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(30453/125000)⟩, ⟨areaIndex (2,4,7),true,(9707/62500)⟩, ⟨areaIndex (4,5,7),true,(24327/200000)⟩,
   ⟨areaIndex (5,7,9),true,(135701/1000000)⟩, ⟨areaIndex (0,7,9),true,(19407/125000)⟩, ⟨areaIndex (0,8,9),true,(34161/250000)⟩,
   ⟨areaIndex (0,2,8),true,(24189/125000)⟩, ⟨areaIndex (5,7,9),true,(118631/1000000)⟩, ⟨areaIndex (3,5,8),true,(30741/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47, 48, 53, 16, 56, 43, 28],⟨areaIndex (5,7,9),true,(36337/250000)⟩⟩, .regular ⟨.polynomial 25,[73, 65, 3],⟨areaIndex (0,3,7),true,(295681/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[36, 9, 18],⟨areaIndex (0,3,7),false,(33033/62500)⟩⟩, .regular ⟨.polynomial 27,[69, 11, 44],⟨areaIndex (0,5,9),true,(80661/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 64, 59],⟨areaIndex (1,2,3),true,(302671/1000000)⟩⟩, .regular ⟨.polynomial 29,[60, 9, 20],⟨areaIndex (2,3,4),true,(385081/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 6, 8],⟨areaIndex (2,3,8),true,(7759/25000)⟩⟩, .regular ⟨.polynomial 31,[22, 23, 50],⟨areaIndex (3,4,9),true,(166561/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (3,4,9),false,(66917/100000)⟩⟩, .regular ⟨.polynomial 33,[56],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 36] ⟨areaIndex (0,2,5),true,(149897/1000000)⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (1,2,5),true,(302671/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(302671/1000000)⟩, ⟨areaIndex (0,2,5),true,(149897/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(66917/100000)⟩, ⟨areaIndex (3,4,9),true,(166561/500000)⟩, ⟨areaIndex (2,3,8),true,(7759/25000)⟩,
   ⟨areaIndex (2,3,4),true,(385081/1000000)⟩, ⟨areaIndex (1,2,3),true,(302671/1000000)⟩, ⟨areaIndex (0,5,9),true,(80661/250000)⟩,
   ⟨areaIndex (0,3,7),false,(33033/62500)⟩, ⟨areaIndex (0,3,7),true,(295681/1000000)⟩, ⟨areaIndex (5,7,9),true,(36337/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[7],⟨areaIndex (2,4,5),false,(614919/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[67],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[53, 70, 13, 18, 53],⟨areaIndex (0,2,7),false,(97369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[54, 71, 14, 19, 52, 51],⟨areaIndex (0,5,7),false,(93931/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[55, 72, 15, 20, 95, 48, 47],⟨areaIndex (1,4,7),false,(356987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[56, 73, 16, 21, 7, 5],⟨areaIndex (2,5,7),false,(61053/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[57, 74, 17, 22, 93, 75],⟨areaIndex (3,5,7),true,(149089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[58, 75, 18, 23, 91, 74],⟨areaIndex (3,7,9),true,(841/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[59, 76, 19, 24, 91, 74, 68],⟨areaIndex (4,5,7),true,(31163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[60, 15, 94, 31, 92, 75, 69],⟨areaIndex (4,5,8),true,(112757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[20, 25, 87, 95, 94, 30],⟨areaIndex (0,8,9),true,(29887/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(29887/200000)⟩, ⟨areaIndex (4,5,8),true,(112757/1000000)⟩, ⟨areaIndex (4,5,7),true,(31163/200000)⟩,
   ⟨areaIndex (3,7,9),true,(841/8000)⟩, ⟨areaIndex (3,5,7),true,(149089/500000)⟩, ⟨areaIndex (2,5,7),false,(61053/125000)⟩,
   ⟨areaIndex (1,4,7),false,(356987/500000)⟩, ⟨areaIndex (0,5,7),false,(93931/125000)⟩, ⟨areaIndex (0,2,7),false,(97369/200000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(614919/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[58, 3, 31, 22, 99, 16],⟨areaIndex (3,4,7),true,(152049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[8, 67, 89, 91, 44, 74, 73],⟨areaIndex (2,8,9),true,(117561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[59, 67, 2, 92, 95, 4, 69],⟨areaIndex (4,7,8),true,(61659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[9, 0, 84, 85, 104, 97, 94],⟨areaIndex (0,5,8),true,(117227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 39, 78, 21, 108, 107, 105],⟨areaIndex (0,1,8),true,(112071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[15, 6, 79, 81, 77, 72, 28],⟨areaIndex (7,8,9),true,(100917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[21, 73, 9, 5, 86, 83, 79],⟨areaIndex (2,5,7),true,(177447/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[22, 74, 10, 6, 24, 83, 5],⟨areaIndex (2,7,8),true,(128789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[23, 75, 11, 7, 43, 9, 73],⟨areaIndex (5,7,8),true,(117357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[23, 32, 12, 13, 28, 21, 95],⟨areaIndex (1,2,7),true,(79859/500000)⟩⟩,
   .regular ⟨.polynomial 38,[98, 2],⟨areaIndex (0,2,3),true,(728639/1000000)⟩⟩, .regular ⟨.polynomial 39,[99, 5],⟨areaIndex (0,3,9),true,(700767/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(700767/1000000)⟩, ⟨areaIndex (0,2,3),true,(728639/1000000)⟩, ⟨areaIndex (1,2,7),true,(79859/500000)⟩,
   ⟨areaIndex (5,7,8),true,(117357/1000000)⟩, ⟨areaIndex (2,7,8),true,(128789/1000000)⟩, ⟨areaIndex (2,5,7),true,(177447/500000)⟩,
   ⟨areaIndex (7,8,9),true,(100917/1000000)⟩, ⟨areaIndex (0,1,8),true,(112071/1000000)⟩, ⟨areaIndex (0,5,8),true,(117227/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(61659/500000)⟩, ⟨areaIndex (2,8,9),true,(117561/1000000)⟩, ⟨areaIndex (3,4,7),true,(152049/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[23, 3],⟨areaIndex (3,7,8),false,(282793/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 109, 96],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 14, 79],⟨areaIndex (0,5,9),true,(179831/500000)⟩⟩, .regular ⟨.polynomial 43,[5, 99, 94],⟨areaIndex (1,2,3),true,(172859/500000)⟩⟩,
   .regular ⟨.polynomial 44,[95, 44, 15],⟨areaIndex (2,3,4),true,(400361/1000000)⟩⟩, .regular ⟨.polynomial 0,[28, 96, 10],⟨areaIndex (3,5,7),false,(229553/500000)⟩⟩,
   .regular ⟨.polynomial 45,[97, 10, 44],⟨areaIndex (2,3,8),true,(33147/100000)⟩⟩, .regular ⟨.polynomial 46,[95, 93, 20],⟨areaIndex (2,4,5),true,(298757/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[94, 18, 85],⟨areaIndex (2,5,9),true,(303561/1000000)⟩⟩, .regular ⟨.polynomial 1,[20, 24, 88],⟨areaIndex (3,4,9),true,(175087/500000)⟩⟩,
   .regular ⟨.polynomial 48,[48, 25, 16],⟨areaIndex (3,8,9),true,(315723/1000000)⟩⟩, .regular ⟨.polynomial 49,[127, 11, 9, 66, 85],⟨areaIndex (0,1,9),true,(110341/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(110341/1000000)⟩, ⟨areaIndex (3,8,9),true,(315723/1000000)⟩, ⟨areaIndex (3,4,9),true,(175087/500000)⟩,
   ⟨areaIndex (2,5,9),true,(303561/1000000)⟩, ⟨areaIndex (2,4,5),true,(298757/1000000)⟩, ⟨areaIndex (2,3,8),true,(33147/100000)⟩,
   ⟨areaIndex (3,5,7),false,(229553/500000)⟩, ⟨areaIndex (2,3,4),true,(400361/1000000)⟩, ⟨areaIndex (1,2,3),true,(172859/500000)⟩,
   ⟨areaIndex (0,5,9),true,(179831/500000)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩, ⟨areaIndex (3,7,8),false,(282793/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[8, 17, 36, 103, 35],⟨areaIndex (1,2,7),true,(41577/250000)⟩⟩, .regular ⟨.polynomial 51,[6, 4, 103, 99, 36],⟨areaIndex (2,8,9),true,(60237/500000)⟩⟩,
   .regular ⟨.polynomial 6,[88, 8, 124, 105, 106],⟨areaIndex (0,3,7),false,(466447/1000000)⟩⟩, .regular ⟨.polynomial 7,[49, 105, 15, 106, 89],⟨areaIndex (3,7,9),true,(26461/250000)⟩⟩,
   .regular ⟨.polynomial 8,[127, 0, 50, 6, 86],⟨areaIndex (3,4,7),true,(79319/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 98, 8, 100, 40],⟨areaIndex (4,5,9),true,(118219/500000)⟩⟩,
   .regular ⟨.polynomial 52,[110, 21, 104, 34, 35],⟨areaIndex (3,5,8),true,(15939/62500)⟩⟩, .regular ⟨.polynomial 53,[127, 22, 119, 0, 18],⟨areaIndex (0,5,8),true,(61231/500000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 0, 103, 65, 12, 128, 43],⟨areaIndex (0,4,8),true,(104531/1000000)⟩⟩, .regular ⟨.polynomial 14,[113, 121, 26, 129, 112, 1, 15],⟨areaIndex (0,2,8),true,(32979/125000)⟩⟩,
   .regular ⟨.polynomial 15,[57, 130, 6, 2, 103, 122, 16],⟨areaIndex (0,8,9),true,(91969/500000)⟩⟩, .regular ⟨.polynomial 17,[37, 113, 102, 115, 5, 114, 44],⟨areaIndex (5,7,9),true,(157021/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(157021/1000000)⟩, ⟨areaIndex (0,8,9),true,(91969/500000)⟩, ⟨areaIndex (0,2,8),true,(32979/125000)⟩,
   ⟨areaIndex (0,4,8),true,(104531/1000000)⟩, ⟨areaIndex (0,5,8),true,(61231/500000)⟩, ⟨areaIndex (3,5,8),true,(15939/62500)⟩,
   ⟨areaIndex (4,5,9),true,(118219/500000)⟩, ⟨areaIndex (3,4,7),true,(79319/500000)⟩, ⟨areaIndex (3,7,9),true,(26461/250000)⟩,
   ⟨areaIndex (0,3,7),false,(466447/1000000)⟩, ⟨areaIndex (2,8,9),true,(60237/500000)⟩, ⟨areaIndex (1,2,7),true,(41577/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[116, 103, 15, 7, 114, 38, 50],⟨areaIndex (2,4,7),true,(11067/62500)⟩⟩, .regular ⟨.polynomial 55,[26, 28, 116, 5, 59, 111, 45],⟨areaIndex (3,5,8),true,(255519/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 2, 117, 23, 60, 17, 52],⟨areaIndex (0,2,7),true,(483/1600)⟩⟩, .regular ⟨.polynomial 21,[61, 104, 127, 108, 135, 3, 96],⟨areaIndex (3,7,8),true,(113697/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[24, 4, 125, 112, 52, 12, 51],⟨areaIndex (1,7,9),true,(44943/250000)⟩⟩, .regular ⟨.polynomial 24,[112, 113, 21, 13, 121, 108, 50],⟨areaIndex (5,7,9),true,(162279/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[25, 107, 113, 16, 22, 19, 53],⟨areaIndex (4,8,9),true,(787/5000)⟩⟩, .regular ⟨.polynomial 58,[105, 9, 139],⟨areaIndex (2,3,8),false,(259347/500000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 11, 120],⟨areaIndex (0,2,4),true,(461363/1000000)⟩⟩, .regular ⟨.polynomial 60,[103, 30, 114],⟨areaIndex (0,3,5),true,(48959/250000)⟩⟩,
   .regular ⟨.polynomial 25,[142, 134, 6],⟨areaIndex (0,3,7),true,(299697/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 135, 44],⟨areaIndex (0,4,7),true,(320849/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(320849/1000000)⟩, ⟨areaIndex (0,3,7),true,(299697/1000000)⟩, ⟨areaIndex (0,3,5),true,(48959/250000)⟩,
   ⟨areaIndex (0,2,4),true,(461363/1000000)⟩, ⟨areaIndex (2,3,8),false,(259347/500000)⟩, ⟨areaIndex (4,8,9),true,(787/5000)⟩,
   ⟨areaIndex (5,7,9),true,(162279/1000000)⟩, ⟨areaIndex (1,7,9),true,(44943/250000)⟩, ⟨areaIndex (3,7,8),true,(113697/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(483/1600)⟩, ⟨areaIndex (3,5,8),true,(255519/1000000)⟩, ⟨areaIndex (2,4,7),true,(11067/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[16, 13, 113],⟨areaIndex (0,5,9),true,(1997/5000)⟩⟩, .regular ⟨.polynomial 28,[24, 133, 128],⟨areaIndex (1,2,3),true,(88077/250000)⟩⟩,
   .regular ⟨.polynomial 62,[134, 9, 22],⟨areaIndex (1,3,9),true,(47327/125000)⟩⟩, .regular ⟨.polynomial 29,[130, 14, 22],⟨areaIndex (2,3,4),true,(42871/100000)⟩⟩,
   .regular ⟨.polynomial 30,[131, 44, 12],⟨areaIndex (2,3,8),true,(167743/500000)⟩⟩, .regular ⟨.polynomial 63,[127, 27, 118],⟨areaIndex (2,5,9),true,(153237/500000)⟩⟩,
   .regular ⟨.polynomial 32,[24],⟨areaIndex (3,4,9),false,(643699/1000000)⟩⟩, .support 34 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [6, 105] ⟨areaIndex (0,2,5),true,(185557/1000000)⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (1,2,5),true,(88077/250000)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,5),false,(57129/100000)⟩⟩,
   .regular ⟨.polynomial 37,[38],⟨areaIndex (2,3,4),false,(701243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[121, 138, 12, 20, 121],⟨areaIndex (0,2,7),false,(482829/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(482829/1000000)⟩, ⟨areaIndex (2,3,4),false,(701243/1000000)⟩, ⟨areaIndex (2,4,5),false,(57129/100000)⟩,
   ⟨areaIndex (1,2,5),true,(88077/250000)⟩, ⟨areaIndex (0,2,5),true,(185557/1000000)⟩, ⟨areaIndex (3,4,9),false,(643699/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(153237/500000)⟩, ⟨areaIndex (2,3,8),true,(167743/500000)⟩, ⟨areaIndex (2,3,4),true,(42871/100000)⟩,
   ⟨areaIndex (1,3,9),true,(47327/125000)⟩, ⟨areaIndex (1,2,3),true,(88077/250000)⟩, ⟨areaIndex (0,5,9),true,(1997/5000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[122, 139, 13, 21, 4, 71],⟨areaIndex (2,5,7),false,(120119/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,8, false⟩,[123, 140, 14, 22, 27, 17],⟨areaIndex (2,7,8),false,(258021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[124, 141, 15, 23, 161, 10],⟨areaIndex (3,4,7),true,(42039/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[125, 142, 16, 24, 17, 143],⟨areaIndex (3,5,7),true,(303233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[126, 143, 17, 25, 52, 142],⟨areaIndex (3,7,9),true,(106271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[127, 144, 18, 26, 159, 45, 136],⟨areaIndex (4,5,7),true,(163431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,4, true⟩,[128, 13, 162, 32, 21, 165],⟨areaIndex (0,4,8),true,(13717/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[129, 14, 163, 33, 161, 47, 138],⟨areaIndex (4,5,8),true,(22971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,9, false⟩,[41, 28, 156, 164, 44, 17, 27],⟨areaIndex (1,8,9),true,(22209/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[126, 134, 34, 37, 21, 3, 136],⟨areaIndex (4,7,8),true,(65897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[123, 27, 1, 152, 171, 164, 21],⟨areaIndex (0,5,8),true,(62587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[82, 33, 145, 18, 149, 17],⟨areaIndex (2,8,9),true,(7681/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(7681/62500)⟩, ⟨areaIndex (0,5,8),true,(62587/500000)⟩, ⟨areaIndex (4,7,8),true,(65897/500000)⟩,
   ⟨areaIndex (1,8,9),true,(22209/125000)⟩, ⟨areaIndex (4,5,8),true,(22971/200000)⟩, ⟨areaIndex (0,4,8),true,(13717/125000)⟩,
   ⟨areaIndex (4,5,7),true,(163431/1000000)⟩, ⟨areaIndex (3,7,9),true,(106271/1000000)⟩, ⟨areaIndex (3,5,7),true,(303233/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(42039/250000)⟩, ⟨areaIndex (2,7,8),false,(258021/1000000)⟩, ⟨areaIndex (2,5,7),false,(120119/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[83, 34, 146, 19, 83],⟨areaIndex (3,5,8),false,(239257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[15, 5, 147, 149, 145, 140, 31],⟨areaIndex (7,8,9),true,(104277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 65, 66, 148, 154, 10],⟨areaIndex (3,5,8),true,(260221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[14, 66, 67, 149, 154, 57],⟨areaIndex (3,7,8),false,(23539/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[21, 143, 11, 13, 156, 56, 22],⟨areaIndex (2,5,7),true,(75363/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[22, 144, 12, 14, 24, 153, 5],⟨areaIndex (2,7,8),true,(135843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[23, 145, 13, 15, 3, 10, 143],⟨areaIndex (5,7,8),true,(120767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[93, 37, 14, 15, 29, 22, 165],⟨areaIndex (1,2,7),true,(45367/250000)⟩⟩,
   .regular ⟨.polynomial 38,[168, 2],⟨areaIndex (0,2,3),true,(735693/1000000)⟩⟩, .regular ⟨.polynomial 39,[169, 7],⟨areaIndex (0,3,9),true,(704127/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[15, 170, 12],⟨areaIndex (0,4,7),true,(33453/100000)⟩⟩, .regular ⟨.polynomial 65,[12, 171, 4],⟨areaIndex (0,5,7),true,(338941/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(338941/1000000)⟩, ⟨areaIndex (0,4,7),true,(33453/100000)⟩, ⟨areaIndex (0,3,9),true,(704127/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(735693/1000000)⟩, ⟨areaIndex (1,2,7),true,(45367/250000)⟩, ⟨areaIndex (5,7,8),true,(120767/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(135843/1000000)⟩, ⟨areaIndex (2,5,7),true,(75363/200000)⟩, ⟨areaIndex (3,7,8),false,(23539/100000)⟩,
   ⟨areaIndex (3,5,8),true,(260221/1000000)⟩, ⟨areaIndex (7,8,9),true,(104277/1000000)⟩, ⟨areaIndex (3,5,8),false,(239257/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[13, 49, 149],⟨areaIndex (0,5,9),true,(6283/15625)⟩⟩, .regular ⟨.polynomial 43,[5, 169, 164],⟨areaIndex (1,2,3),true,(91867/250000)⟩⟩,
   .regular ⟨.polynomial 44,[165, 49, 23],⟨areaIndex (2,3,4),true,(109557/250000)⟩⟩, .regular ⟨.polynomial 0,[98, 166, 10],⟨areaIndex (3,5,7),false,(87437/200000)⟩⟩,
   .regular ⟨.polynomial 45,[167, 10, 48],⟨areaIndex (2,3,8),true,(17127/50000)⟩⟩, .regular ⟨.polynomial 46,[165, 163, 21],⟨areaIndex (2,4,5),true,(60171/200000)⟩⟩,
   .regular ⟨.polynomial 66,[29, 12, 11],⟨areaIndex (2,5,8),false,(111933/500000)⟩⟩, .regular ⟨.polynomial 47,[165, 19, 156],⟨areaIndex (2,5,9),true,(9653/31250)⟩⟩,
   .regular ⟨.polynomial 48,[52, 27, 18],⟨areaIndex (3,8,9),true,(64849/200000)⟩⟩, .regular ⟨.polynomial 50,[7, 16, 36, 172, 104],⟨areaIndex (1,2,7),true,(188789/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 172, 12, 173, 156],⟨areaIndex (3,7,9),true,(26657/250000)⟩⟩, .regular ⟨.polynomial 11,[5, 164, 3, 166, 106],⟨areaIndex (4,5,9),true,(238427/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(238427/1000000)⟩, ⟨areaIndex (3,7,9),true,(26657/250000)⟩, ⟨areaIndex (1,2,7),true,(188789/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(64849/200000)⟩, ⟨areaIndex (2,5,9),true,(9653/31250)⟩, ⟨areaIndex (2,5,8),false,(111933/500000)⟩,
   ⟨areaIndex (2,4,5),true,(60171/200000)⟩, ⟨areaIndex (2,3,8),true,(17127/50000)⟩, ⟨areaIndex (3,5,7),false,(87437/200000)⟩,
   ⟨areaIndex (2,3,4),true,(109557/250000)⟩, ⟨areaIndex (1,2,3),true,(91867/250000)⟩, ⟨areaIndex (0,5,9),true,(6283/15625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 67,[49, 59, 13, 175, 36],⟨areaIndex (3,4,7),true,(34869/200000)⟩⟩, .regular ⟨.polynomial 68,[50, 20, 13, 176, 9],⟨areaIndex (0,2,7),true,(330413/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[64, 19, 186, 172, 36],⟨areaIndex (0,5,8),true,(157007/1000000)⟩⟩, .regular ⟨.polynomial 70,[10, 164, 173, 6, 26],⟨areaIndex (2,8,9),true,(12959/100000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 1, 171, 66, 10, 196, 111],⟨areaIndex (0,4,8),true,(418/3125)⟩⟩, .regular ⟨.polynomial 14,[181, 189, 24, 197, 180, 2, 13],⟨areaIndex (0,2,8),true,(289073/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 198, 7, 3, 171, 190, 14],⟨areaIndex (0,8,9),true,(205407/1000000)⟩⟩, .regular ⟨.polynomial 71,[24, 22, 191, 183, 4, 182, 59],⟨areaIndex (0,5,7),true,(21711/62500)⟩⟩,
   .regular ⟨.polynomial 72,[0, 182, 62, 23, 19, 183, 115],⟨areaIndex (0,7,9),true,(104239/500000)⟩⟩, .regular ⟨.polynomial 17,[39, 183, 172, 185, 9, 184, 46],⟨areaIndex (5,7,9),true,(162719/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[186, 173, 14, 9, 184, 40, 120],⟨areaIndex (2,4,7),true,(185211/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 28, 186, 8, 60, 181, 47],⟨areaIndex (3,5,8),true,(135991/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(135991/500000)⟩, ⟨areaIndex (2,4,7),true,(185211/1000000)⟩, ⟨areaIndex (5,7,9),true,(162719/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(104239/500000)⟩, ⟨areaIndex (0,5,7),true,(21711/62500)⟩, ⟨areaIndex (0,8,9),true,(205407/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(289073/1000000)⟩, ⟨areaIndex (0,4,8),true,(418/3125)⟩, ⟨areaIndex (2,8,9),true,(12959/100000)⟩,
   ⟨areaIndex (0,5,8),true,(157007/1000000)⟩, ⟨areaIndex (0,2,7),true,(330413/1000000)⟩, ⟨areaIndex (3,4,7),true,(34869/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[61, 173, 196, 177, 204, 2, 165],⟨areaIndex (3,7,8),true,(114723/1000000)⟩⟩, .regular ⟨.polynomial 21,[62, 174, 197, 178, 205, 3, 33],⟨areaIndex (0,5,9),true,(214479/500000)⟩⟩,
   .regular ⟨.polynomial 24,[181, 182, 20, 15, 190, 177, 51],⟨areaIndex (5,7,9),true,(10469/62500)⟩⟩, .regular ⟨.polynomial 58,[173, 9, 207],⟨areaIndex (2,3,8),false,(493453/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[10, 13, 21],⟨areaIndex (0,2,5),true,(111107/500000)⟩⟩, .regular ⟨.polynomial 60,[171, 3, 182],⟨areaIndex (0,3,5),true,(66283/250000)⟩⟩,
   .regular ⟨.polynomial 25,[210, 202, 5],⟨areaIndex (0,3,7),true,(300723/1000000)⟩⟩, .regular ⟨.polynomial 61,[14, 203, 45],⟨areaIndex (0,4,7),true,(179277/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 13, 181],⟨areaIndex (0,5,9),true,(227707/500000)⟩⟩, .regular ⟨.polynomial 28,[23, 201, 196],⟨areaIndex (1,2,3),true,(374789/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[197, 11, 21],⟨areaIndex (2,3,4),true,(113139/250000)⟩⟩, .regular ⟨.polynomial 30,[198, 41, 10],⟨areaIndex (2,3,8),true,(171783/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(171783/500000)⟩, ⟨areaIndex (2,3,4),true,(113139/250000)⟩, ⟨areaIndex (1,2,3),true,(374789/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(227707/500000)⟩, ⟨areaIndex (0,4,7),true,(179277/500000)⟩, ⟨areaIndex (0,3,7),true,(300723/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(66283/250000)⟩, ⟨areaIndex (0,2,5),true,(111107/500000)⟩, ⟨areaIndex (2,3,8),false,(493453/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(10469/62500)⟩, ⟨areaIndex (0,5,9),true,(214479/500000)⟩, ⟨areaIndex (3,7,8),true,(114723/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 63,[194, 20, 185],⟨areaIndex (2,5,9),true,(31559/100000)⟩⟩, .regular ⟨.polynomial 32,[25],⟨areaIndex (3,4,9),false,(64171/100000)⟩⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (1,2,5),true,(374789/1000000)⟩⟩, .regular ⟨.polynomial 37,[33],⟨areaIndex (2,3,4),false,(139829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[186, 203, 9, 26, 186],⟨areaIndex (0,2,7),false,(481803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[187, 204, 10, 27, 12, 136],⟨areaIndex (2,5,7),false,(475519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,8, false⟩,[188, 205, 11, 28, 24, 14],⟨areaIndex (2,7,8),false,(120421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[189, 206, 12, 29, 226, 8],⟨areaIndex (3,4,7),true,(176849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[190, 207, 13, 30, 14, 208],⟨areaIndex (3,5,7),true,(311561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[191, 208, 14, 31, 47, 207],⟨areaIndex (3,7,9),true,(106737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[192, 209, 15, 32, 224, 40, 201],⟨areaIndex (4,5,7),true,(164393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[193, 11, 227, 29, 225, 41, 202],⟨areaIndex (4,5,8),true,(57539/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(57539/500000)⟩, ⟨areaIndex (4,5,7),true,(164393/1000000)⟩, ⟨areaIndex (3,7,9),true,(106737/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(311561/1000000)⟩, ⟨areaIndex (3,4,7),true,(176849/1000000)⟩, ⟨areaIndex (2,7,8),false,(120421/500000)⟩,
   ⟨areaIndex (2,5,7),false,(475519/1000000)⟩, ⟨areaIndex (0,2,7),false,(481803/1000000)⟩, ⟨areaIndex (2,3,4),false,(139829/200000)⟩,
   ⟨areaIndex (1,2,5),true,(374789/1000000)⟩, ⟨areaIndex (3,4,9),false,(64171/100000)⟩, ⟨areaIndex (2,5,9),true,(31559/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[193, 208, 31, 30, 27, 204, 199],⟨areaIndex (7,8,9),true,(52841/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[190, 198, 30, 34, 17, 2, 200],⟨areaIndex (4,7,8),true,(137721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[145, 5, 57, 213, 196, 20],⟨areaIndex (0,3,7),false,(394829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[146, 6, 58, 214, 17, 12],⟨areaIndex (1,2,7),true,(24267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[147, 28, 210, 16, 147],⟨areaIndex (3,5,8),false,(235217/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[15, 204, 7, 9, 217, 47, 16],⟨areaIndex (2,5,7),true,(38089/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[16, 205, 8, 10, 18, 214, 38],⟨areaIndex (2,7,8),true,(139397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[17, 206, 9, 11, 31, 7, 204],⟨areaIndex (5,7,8),true,(122611/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[228, 1],⟨areaIndex (0,2,3),true,(739247/1000000)⟩⟩, .regular ⟨.polynomial 39,[229, 8],⟨areaIndex (0,3,9),true,(176383/250000)⟩⟩,
   .regular ⟨.polynomial 74,[7, 238, 230],⟨areaIndex (3,7,8),false,(208829/1000000)⟩⟩, .regular ⟨.polynomial 64,[42, 231, 9],⟨areaIndex (0,4,7),true,(364481/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(364481/1000000)⟩, ⟨areaIndex (3,7,8),false,(208829/1000000)⟩, ⟨areaIndex (0,3,9),true,(176383/250000)⟩,
   ⟨areaIndex (0,2,3),true,(739247/1000000)⟩, ⟨areaIndex (5,7,8),true,(122611/1000000)⟩, ⟨areaIndex (2,7,8),true,(139397/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(38089/100000)⟩, ⟨areaIndex (3,5,8),false,(235217/500000)⟩, ⟨areaIndex (1,2,7),true,(24267/125000)⟩,
   ⟨areaIndex (0,3,7),false,(394829/1000000)⟩, ⟨areaIndex (4,7,8),true,(137721/1000000)⟩, ⟨areaIndex (7,8,9),true,(52841/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 65,[45, 232, 4],⟨areaIndex (0,5,7),true,(186309/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 229, 224],⟨areaIndex (1,2,3),true,(47517/125000)⟩⟩,
   .regular ⟨.polynomial 44,[225, 39, 18],⟨areaIndex (2,3,4),true,(22753/50000)⟩⟩, .regular ⟨.polynomial 0,[158, 226, 9],⟨areaIndex (3,5,7),false,(43311/100000)⟩⟩,
   .regular ⟨.polynomial 45,[227, 9, 39],⟨areaIndex (2,3,8),true,(4339/12500)⟩⟩, .regular ⟨.polynomial 46,[225, 223, 17],⟨areaIndex (2,4,5),true,(150539/500000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 11, 10],⟨areaIndex (2,5,8),false,(213511/1000000)⟩⟩, .regular ⟨.polynomial 48,[42, 21, 18],⟨areaIndex (3,8,9),true,(163571/500000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 14, 29, 231, 163],⟨areaIndex (1,2,7),true,(39613/200000)⟩⟩, .regular ⟨.polynomial 7,[38, 231, 11, 232, 215],⟨areaIndex (3,7,9),true,(53443/500000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 223, 33, 225, 165],⟨areaIndex (4,5,9),true,(119633/500000)⟩⟩, .regular ⟨.polynomial 67,[40, 48, 11, 234, 30],⟨areaIndex (3,4,7),true,(37191/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(37191/200000)⟩, ⟨areaIndex (4,5,9),true,(119633/500000)⟩, ⟨areaIndex (3,7,9),true,(53443/500000)⟩,
   ⟨areaIndex (1,2,7),true,(39613/200000)⟩, ⟨areaIndex (3,8,9),true,(163571/500000)⟩, ⟨areaIndex (2,5,8),false,(213511/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(150539/500000)⟩, ⟨areaIndex (2,3,8),true,(4339/12500)⟩, ⟨areaIndex (3,5,7),false,(43311/100000)⟩,
   ⟨areaIndex (2,3,4),true,(22753/50000)⟩, ⟨areaIndex (1,2,3),true,(47517/125000)⟩, ⟨areaIndex (0,5,7),true,(186309/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 68,[41, 18, 11, 235, 8],⟨areaIndex (0,2,7),true,(13779/40000)⟩⟩, .regular ⟨.polynomial 69,[55, 17, 245, 231, 30],⟨areaIndex (0,5,8),true,(45769/250000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 223, 232, 6, 21],⟨areaIndex (2,8,9),true,(66647/500000)⟩⟩, .regular ⟨.polynomial 54,[12, 1, 230, 57, 9, 255, 170],⟨areaIndex (0,4,8),true,(38091/250000)⟩⟩,
   .regular ⟨.polynomial 14,[240, 248, 22, 256, 239, 2, 12],⟨areaIndex (0,2,8),true,(59653/200000)⟩⟩, .regular ⟨.polynomial 71,[21, 20, 249, 241, 3, 240, 49],⟨areaIndex (0,5,7),true,(373691/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[0, 240, 51, 21, 45, 241, 173],⟨areaIndex (0,7,9),true,(6923/31250)⟩⟩, .regular ⟨.polynomial 19,[243, 230, 42, 7, 241, 32, 177],⟨areaIndex (2,4,7),true,(95731/500000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 24, 243, 6, 49, 238, 39],⟨areaIndex (3,5,8),true,(281511/1000000)⟩⟩, .regular ⟨.polynomial 21,[50, 230, 253, 234, 261, 54, 222],⟨areaIndex (3,7,8),true,(115337/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[51, 231, 254, 235, 262, 55, 23],⟨areaIndex (0,5,9),true,(243053/500000)⟩⟩, .regular ⟨.polynomial 24,[238, 239, 17, 13, 247, 234, 43],⟨areaIndex (5,7,9),true,(21019/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(21019/125000)⟩, ⟨areaIndex (0,5,9),true,(243053/500000)⟩, ⟨areaIndex (3,7,8),true,(115337/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(281511/1000000)⟩, ⟨areaIndex (2,4,7),true,(95731/500000)⟩, ⟨areaIndex (0,7,9),true,(6923/31250)⟩,
   ⟨areaIndex (0,5,7),true,(373691/1000000)⟩, ⟨areaIndex (0,2,8),true,(59653/200000)⟩, ⟨areaIndex (0,4,8),true,(38091/250000)⟩,
   ⟨areaIndex (2,8,9),true,(66647/500000)⟩, ⟨areaIndex (0,5,8),true,(45769/250000)⟩, ⟨areaIndex (0,2,7),true,(13779/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 73,[7, 10, 17],⟨areaIndex (0,2,5),true,(26783/100000)⟩⟩, .regular ⟨.polynomial 60,[227, 2, 238],⟨areaIndex (0,3,5),true,(8057/25000)⟩⟩,
   .regular ⟨.polynomial 25,[266, 258, 4],⟨areaIndex (0,3,7),true,(301337/1000000)⟩⟩, .regular ⟨.polynomial 61,[11, 259, 37],⟨areaIndex (0,4,7),true,(76617/200000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 256, 251],⟨areaIndex (1,2,3),true,(76813/200000)⟩⟩, .regular ⟨.polynomial 29,[252, 9, 17],⟨areaIndex (2,3,4),true,(470417/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[253, 35, 8],⟨areaIndex (2,3,8),true,(173867/500000)⟩⟩, .regular ⟨.polynomial 63,[249, 16, 240],⟨areaIndex (2,5,9),true,(159647/500000)⟩⟩,
   .regular ⟨.polynomial 32,[21],⟨areaIndex (3,4,9),false,(640871/1000000)⟩⟩, .regular ⟨.polynomial 35,[4],⟨areaIndex (1,2,5),true,(76813/200000)⟩⟩,
   .regular ⟨.polynomial 37,[28],⟨areaIndex (2,3,4),false,(349461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[241, 258, 8, 22, 241],⟨areaIndex (0,2,7),false,(481189/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(481189/1000000)⟩, ⟨areaIndex (2,3,4),false,(349461/500000)⟩, ⟨areaIndex (1,2,5),true,(76813/200000)⟩,
   ⟨areaIndex (3,4,9),false,(640871/1000000)⟩, ⟨areaIndex (2,5,9),true,(159647/500000)⟩, ⟨areaIndex (2,3,8),true,(173867/500000)⟩,
   ⟨areaIndex (2,3,4),true,(470417/1000000)⟩, ⟨areaIndex (1,2,3),true,(76813/200000)⟩, ⟨areaIndex (0,4,7),true,(76617/200000)⟩,
   ⟨areaIndex (0,3,7),true,(301337/1000000)⟩, ⟨areaIndex (0,3,5),true,(8057/25000)⟩, ⟨areaIndex (0,2,5),true,(26783/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[242, 259, 9, 23, 11, 191],⟨areaIndex (2,5,7),false,(235019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[243, 260, 10, 24, 11, 261],⟨areaIndex (3,5,7),true,(31821/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[244, 261, 11, 25, 40, 260],⟨areaIndex (3,7,9),true,(106951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[245, 262, 12, 26, 277, 33, 254],⟨areaIndex (4,5,7),true,(32923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[246, 9, 280, 23, 278, 34, 255],⟨areaIndex (4,5,8),true,(57551/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[246, 261, 25, 24, 22, 257, 252],⟨areaIndex (7,8,9),true,(26779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[51, 20, 274, 282, 44, 23],⟨areaIndex (0,8,9),true,(109183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[52, 21, 275, 283, 7, 266],⟨areaIndex (2,7,8),false,(1163/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[245, 253, 1, 30, 16, 4, 255],⟨areaIndex (4,7,8),true,(141419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[200, 7, 51, 268, 251, 19],⟨areaIndex (0,3,7),false,(77007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[201, 8, 52, 269, 17, 12],⟨areaIndex (1,2,7),true,(100333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[202, 26, 265, 16, 202],⟨areaIndex (3,5,8),false,(233133/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(233133/500000)⟩, ⟨areaIndex (1,2,7),true,(100333/500000)⟩, ⟨areaIndex (0,3,7),false,(77007/200000)⟩,
   ⟨areaIndex (4,7,8),true,(141419/1000000)⟩, ⟨areaIndex (2,7,8),false,(1163/5000)⟩, ⟨areaIndex (0,8,9),true,(109183/500000)⟩,
   ⟨areaIndex (7,8,9),true,(26779/250000)⟩, ⟨areaIndex (4,5,8),true,(57551/500000)⟩, ⟨areaIndex (4,5,7),true,(32923/200000)⟩,
   ⟨areaIndex (3,7,9),true,(106951/1000000)⟩, ⟨areaIndex (3,5,7),true,(31821/100000)⟩, ⟨areaIndex (2,5,7),false,(235019/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 52, 53, 266, 18, 263, 36],⟨areaIndex (3,4,8),true,(104921/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[16, 260, 10, 37, 273, 43, 17],⟨areaIndex (2,5,7),true,(76481/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[17, 261, 11, 38, 19, 270, 35],⟨areaIndex (2,7,8),true,(141657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[18, 262, 12, 39, 30, 10, 260],⟨areaIndex (5,7,8),true,(31011/250000)⟩⟩,
   .regular ⟨.polynomial 38,[284, 1],⟨areaIndex (0,2,3),true,(741507/1000000)⟩⟩, .regular ⟨.polynomial 39,[285, 11],⟨areaIndex (0,3,9),true,(353483/500000)⟩⟩,
   .regular ⟨.polynomial 74,[8, 294, 286],⟨areaIndex (3,7,8),false,(39807/200000)⟩⟩, .regular ⟨.polynomial 64,[39, 287, 10],⟨areaIndex (0,4,7),true,(386783/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[42, 288, 4],⟨areaIndex (0,5,7),true,(10003/25000)⟩⟩, .regular ⟨.polynomial 42,[43, 14, 266],⟨areaIndex (0,5,9),true,(247221/500000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 286, 281],⟨areaIndex (1,2,3),true,(193333/500000)⟩⟩, .regular ⟨.polynomial 0,[214, 282, 9],⟨areaIndex (3,5,7),false,(86319/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(86319/200000)⟩, ⟨areaIndex (1,2,3),true,(193333/500000)⟩, ⟨areaIndex (0,5,9),true,(247221/500000)⟩,
   ⟨areaIndex (0,5,7),true,(10003/25000)⟩, ⟨areaIndex (0,4,7),true,(386783/1000000)⟩, ⟨areaIndex (3,7,8),false,(39807/200000)⟩,
   ⟨areaIndex (0,3,9),true,(353483/500000)⟩, ⟨areaIndex (0,2,3),true,(741507/1000000)⟩, ⟨areaIndex (5,7,8),true,(31011/250000)⟩,
   ⟨areaIndex (2,7,8),true,(141657/1000000)⟩, ⟨areaIndex (2,5,7),true,(76481/200000)⟩, ⟨areaIndex (3,4,8),true,(104921/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[283, 9, 38],⟨areaIndex (2,3,8),true,(174997/500000)⟩⟩, .regular ⟨.polynomial 46,[281, 279, 20],⟨areaIndex (2,4,5),true,(150551/500000)⟩⟩,
   .regular ⟨.polynomial 66,[25, 11, 10],⟨areaIndex (2,5,8),false,(204337/1000000)⟩⟩, .regular ⟨.polynomial 48,[41, 24, 21],⟨areaIndex (3,8,9),true,(82351/250000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 14, 30, 287, 219],⟨areaIndex (1,2,7),true,(50601/250000)⟩⟩, .regular ⟨.polynomial 7,[38, 287, 11, 288, 271],⟨areaIndex (3,7,9),true,(107103/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 279, 34, 281, 221],⟨areaIndex (4,5,9),true,(239663/1000000)⟩⟩, .regular ⟨.polynomial 67,[40, 47, 11, 290, 31],⟨areaIndex (3,4,7),true,(97327/500000)⟩⟩,
   .regular ⟨.polynomial 68,[41, 18, 11, 291, 8],⟨areaIndex (0,2,7),true,(35321/100000)⟩⟩, .regular ⟨.polynomial 69,[52, 17, 301, 287, 25],⟨areaIndex (0,5,8),true,(98123/500000)⟩⟩,
   .regular ⟨.polynomial 75,[310, 25, 302, 21, 15],⟨areaIndex (0,4,8),true,(5129/31250)⟩⟩, .regular ⟨.polynomial 70,[10, 280, 289, 7, 23],⟨areaIndex (2,8,9),true,(13551/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(13551/100000)⟩, ⟨areaIndex (0,4,8),true,(5129/31250)⟩, ⟨areaIndex (0,5,8),true,(98123/500000)⟩,
   ⟨areaIndex (0,2,7),true,(35321/100000)⟩, ⟨areaIndex (3,4,7),true,(97327/500000)⟩, ⟨areaIndex (4,5,9),true,(239663/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(107103/1000000)⟩, ⟨areaIndex (1,2,7),true,(50601/250000)⟩, ⟨areaIndex (3,8,9),true,(82351/250000)⟩,
   ⟨areaIndex (2,5,8),false,(204337/1000000)⟩, ⟨areaIndex (2,4,5),true,(150551/500000)⟩, ⟨areaIndex (2,3,8),true,(174997/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 14,[296, 304, 22, 312, 295, 2, 12],⟨areaIndex (0,2,8),true,(302477/1000000)⟩⟩, .regular ⟨.polynomial 72,[16, 295, 49, 20, 15, 296, 228],⟨areaIndex (0,7,9),true,(45839/200000)⟩⟩,
   .regular ⟨.polynomial 19,[298, 285, 42, 6, 296, 34, 232],⟨areaIndex (2,4,7),true,(48973/250000)⟩⟩, .regular ⟨.polynomial 55,[22, 23, 298, 5, 48, 293, 39],⟨areaIndex (3,5,8),true,(143659/500000)⟩⟩,
   .regular ⟨.polynomial 21,[49, 285, 308, 289, 316, 52, 277],⟨areaIndex (3,7,8),true,(115471/1000000)⟩⟩, .regular ⟨.polynomial 21,[50, 286, 309, 290, 317, 53, 22],⟨areaIndex (0,5,9),true,(102123/200000)⟩⟩,
   .regular ⟨.polynomial 24,[293, 294, 16, 12, 302, 289, 43],⟨areaIndex (5,7,9),true,(168303/1000000)⟩⟩, .regular ⟨.polynomial 73,[6, 9, 16],⟨areaIndex (0,2,5),true,(147193/500000)⟩⟩,
   .regular ⟨.polynomial 60,[282, 2, 293],⟨areaIndex (0,3,5),true,(346789/1000000)⟩⟩, .regular ⟨.polynomial 25,[321, 313, 4],⟨areaIndex (0,3,7),true,(301471/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 314, 37],⟨areaIndex (0,4,7),true,(398547/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 311, 306],⟨areaIndex (1,2,3),true,(97101/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(97101/250000)⟩, ⟨areaIndex (0,4,7),true,(398547/1000000)⟩, ⟨areaIndex (0,3,7),true,(301471/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(346789/1000000)⟩, ⟨areaIndex (0,2,5),true,(147193/500000)⟩, ⟨areaIndex (5,7,9),true,(168303/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(102123/200000)⟩, ⟨areaIndex (3,7,8),true,(115471/1000000)⟩, ⟨areaIndex (3,5,8),true,(143659/500000)⟩,
   ⟨areaIndex (2,4,7),true,(48973/250000)⟩, ⟨areaIndex (0,7,9),true,(45839/200000)⟩, ⟨areaIndex (0,2,8),true,(302477/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 29,[307, 9, 16],⟨areaIndex (2,3,4),true,(241773/500000)⟩⟩, .regular ⟨.polynomial 30,[308, 34, 8],⟨areaIndex (2,3,8),true,(21883/62500)⟩⟩,
   .regular ⟨.polynomial 63,[304, 14, 295],⟨areaIndex (2,5,9),true,(32151/100000)⟩⟩, .regular ⟨.polynomial 32,[20],⟨areaIndex (3,4,9),false,(320237/500000)⟩⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (1,2,5),true,(97101/250000)⟩⟩, .regular ⟨.polynomial 37,[27],⟨areaIndex (2,3,4),false,(349449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[296, 313, 8, 21, 296],⟨areaIndex (0,2,7),false,(96211/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[297, 314, 9, 22, 11, 246],⟨areaIndex (2,5,7),false,(233539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[298, 315, 10, 23, 11, 316],⟨areaIndex (3,5,7),true,(16047/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[299, 316, 11, 24, 39, 315],⟨areaIndex (3,7,9),true,(53559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[300, 317, 12, 25, 332, 32, 309],⟨areaIndex (4,5,7),true,(10291/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[301, 9, 335, 22, 333, 33, 310],⟨areaIndex (4,5,8),true,(23021/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(23021/200000)⟩, ⟨areaIndex (4,5,7),true,(10291/62500)⟩, ⟨areaIndex (3,7,9),true,(53559/500000)⟩,
   ⟨areaIndex (3,5,7),true,(16047/50000)⟩, ⟨areaIndex (2,5,7),false,(233539/500000)⟩, ⟨areaIndex (0,2,7),false,(96211/200000)⟩,
   ⟨areaIndex (2,3,4),false,(349449/500000)⟩, ⟨areaIndex (1,2,5),true,(97101/250000)⟩, ⟨areaIndex (3,4,9),false,(320237/500000)⟩,
   ⟨areaIndex (2,5,9),true,(32151/100000)⟩, ⟨areaIndex (2,3,8),true,(21883/62500)⟩, ⟨areaIndex (2,3,4),true,(241773/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[301, 316, 25, 23, 22, 312, 307],⟨areaIndex (7,8,9),true,(107957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[51, 20, 329, 337, 43, 23],⟨areaIndex (0,8,9),true,(226117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[52, 21, 330, 338, 7, 321],⟨areaIndex (2,7,8),false,(7069/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[300, 308, 1, 29, 16, 4, 310],⟨areaIndex (4,7,8),true,(71847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[255, 7, 50, 323, 306, 19],⟨areaIndex (0,3,7),false,(19053/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[256, 8, 51, 324, 17, 12],⟨areaIndex (1,2,7),true,(101791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[257, 26, 320, 16, 257],⟨areaIndex (3,5,8),false,(7248/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 51, 52, 321, 18, 318, 35],⟨areaIndex (3,4,8),true,(216959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[16, 315, 10, 36, 328, 42, 17],⟨areaIndex (2,5,7),true,(383389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[17, 316, 11, 37, 19, 325, 33],⟨areaIndex (2,7,8),true,(28651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[18, 317, 12, 38, 30, 10, 315],⟨areaIndex (5,7,8),true,(7807/62500)⟩⟩, .regular ⟨.polynomial 39,[339, 10],⟨areaIndex (0,3,9),true,(707807/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(707807/1000000)⟩, ⟨areaIndex (5,7,8),true,(7807/62500)⟩, ⟨areaIndex (2,7,8),true,(28651/200000)⟩,
   ⟨areaIndex (2,5,7),true,(383389/1000000)⟩, ⟨areaIndex (3,4,8),true,(216959/1000000)⟩, ⟨areaIndex (3,5,8),false,(7248/15625)⟩,
   ⟨areaIndex (1,2,7),true,(101791/500000)⟩, ⟨areaIndex (0,3,7),false,(19053/50000)⟩, ⟨areaIndex (4,7,8),true,(71847/500000)⟩,
   ⟨areaIndex (2,7,8),false,(7069/31250)⟩, ⟨areaIndex (0,8,9),true,(226117/1000000)⟩, ⟨areaIndex (7,8,9),true,(107957/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 76,[39, 26, 331],⟨areaIndex (0,2,3),true,(747681/1000000)⟩⟩, .regular ⟨.polynomial 74,[8, 349, 341],⟨areaIndex (3,7,8),false,(9753/50000)⟩⟩,
   .regular ⟨.polynomial 64,[39, 342, 10],⟨areaIndex (0,4,7),true,(200411/500000)⟩⟩, .regular ⟨.polynomial 65,[41, 343, 4],⟨areaIndex (0,5,7),true,(207079/500000)⟩⟩,
   .regular ⟨.polynomial 42,[42, 14, 321],⟨areaIndex (0,5,9),true,(515363/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 341, 336],⟨areaIndex (1,2,3),true,(194791/500000)⟩⟩,
   .regular ⟨.polynomial 0,[269, 337, 9],⟨areaIndex (3,5,7),false,(430611/1000000)⟩⟩, .regular ⟨.polynomial 45,[338, 9, 38],⟨areaIndex (2,3,8),true,(175863/500000)⟩⟩,
   .regular ⟨.polynomial 46,[336, 334, 20],⟨areaIndex (2,4,5),true,(60221/200000)⟩⟩, .regular ⟨.polynomial 66,[25, 11, 10],⟨areaIndex (2,5,8),false,(198911/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[41, 24, 21],⟨areaIndex (3,8,9),true,(165273/500000)⟩⟩, .regular ⟨.polynomial 50,[5, 14, 30, 342, 274],⟨areaIndex (1,2,7),true,(204501/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(204501/1000000)⟩, ⟨areaIndex (3,8,9),true,(165273/500000)⟩, ⟨areaIndex (2,5,8),false,(198911/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(60221/200000)⟩, ⟨areaIndex (2,3,8),true,(175863/500000)⟩, ⟨areaIndex (3,5,7),false,(430611/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(194791/500000)⟩, ⟨areaIndex (0,5,9),true,(515363/1000000)⟩, ⟨areaIndex (0,5,7),true,(207079/500000)⟩,
   ⟨areaIndex (0,4,7),true,(200411/500000)⟩, ⟨areaIndex (3,7,8),false,(9753/50000)⟩, ⟨areaIndex (0,2,3),true,(747681/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 7,[38, 342, 12, 343, 326],⟨areaIndex (3,7,9),true,(107207/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 334, 34, 336, 276],⟨areaIndex (4,5,9),true,(59973/250000)⟩⟩,
   .regular ⟨.polynomial 67,[40, 47, 11, 345, 31],⟨areaIndex (3,4,7),true,(200251/1000000)⟩⟩, .regular ⟨.polynomial 68,[41, 18, 11, 346, 8],⟨areaIndex (0,2,7),true,(357857/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[51, 17, 356, 342, 25],⟨areaIndex (0,5,8),true,(102631/500000)⟩⟩, .regular ⟨.polynomial 75,[365, 25, 357, 21, 15],⟨areaIndex (0,4,8),true,(3439/20000)⟩⟩,
   .regular ⟨.polynomial 70,[10, 335, 344, 7, 23],⟨areaIndex (2,8,9),true,(68393/500000)⟩⟩, .regular ⟨.polynomial 14,[351, 359, 22, 367, 350, 2, 12],⟨areaIndex (0,2,8),true,(19083/62500)⟩⟩,
   .regular ⟨.polynomial 72,[16, 350, 49, 19, 15, 351, 283],⟨areaIndex (0,7,9),true,(3657/15625)⟩⟩, .regular ⟨.polynomial 19,[353, 340, 42, 6, 351, 34, 287],⟨areaIndex (2,4,7),true,(198731/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 23, 353, 5, 48, 348, 39],⟨areaIndex (3,5,8),true,(292109/1000000)⟩⟩, .regular ⟨.polynomial 21,[49, 340, 363, 344, 371, 52, 332],⟨areaIndex (3,7,8),true,(115501/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(115501/1000000)⟩, ⟨areaIndex (3,5,8),true,(292109/1000000)⟩, ⟨areaIndex (2,4,7),true,(198731/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(3657/15625)⟩, ⟨areaIndex (0,2,8),true,(19083/62500)⟩, ⟨areaIndex (2,8,9),true,(68393/500000)⟩,
   ⟨areaIndex (0,4,8),true,(3439/20000)⟩, ⟨areaIndex (0,5,8),true,(102631/500000)⟩, ⟨areaIndex (0,2,7),true,(357857/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(200251/1000000)⟩, ⟨areaIndex (4,5,9),true,(59973/250000)⟩, ⟨areaIndex (3,7,9),true,(107207/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 21,[50, 341, 364, 345, 372, 53, 22],⟨areaIndex (0,5,9),true,(521157/1000000)⟩⟩, .regular ⟨.polynomial 24,[348, 349, 16, 12, 357, 344, 43],⟨areaIndex (5,7,9),true,(84177/500000)⟩⟩,
   .regular ⟨.polynomial 73,[6, 9, 16],⟨areaIndex (0,2,5),true,(311679/1000000)⟩⟩, .regular ⟨.polynomial 60,[337, 2, 348],⟨areaIndex (0,3,5),true,(357331/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[376, 368, 4],⟨areaIndex (0,3,7),true,(301501/1000000)⟩⟩, .regular ⟨.polynomial 61,[11, 369, 37],⟨areaIndex (0,4,7),true,(102161/250000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 366, 361],⟨areaIndex (1,2,3),true,(390501/1000000)⟩⟩, .regular ⟨.polynomial 29,[362, 9, 16],⟨areaIndex (2,3,4),true,(245991/500000)⟩⟩,
   .regular ⟨.polynomial 30,[363, 34, 8],⟨areaIndex (2,3,8),true,(87939/250000)⟩⟩, .regular ⟨.polynomial 63,[359, 14, 350],⟨areaIndex (2,5,9),true,(161393/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (3,4,9),false,(128049/200000)⟩⟩, .regular ⟨.polynomial 35,[4],⟨areaIndex (1,2,5),true,(390501/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(390501/1000000)⟩, ⟨areaIndex (3,4,9),false,(128049/200000)⟩, ⟨areaIndex (2,5,9),true,(161393/500000)⟩,
   ⟨areaIndex (2,3,8),true,(87939/250000)⟩, ⟨areaIndex (2,3,4),true,(245991/500000)⟩, ⟨areaIndex (1,2,3),true,(390501/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(102161/250000)⟩, ⟨areaIndex (0,3,7),true,(301501/1000000)⟩, ⟨areaIndex (0,3,5),true,(357331/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(311679/1000000)⟩, ⟨areaIndex (5,7,9),true,(84177/500000)⟩, ⟨areaIndex (0,5,9),true,(521157/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[27],⟨areaIndex (2,3,4),false,(139779/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[351, 368, 8, 21, 351],⟨areaIndex (0,2,7),false,(19241/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[352, 369, 9, 22, 11, 301],⟨areaIndex (2,5,7),false,(46521/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[353, 370, 10, 23, 11, 371],⟨areaIndex (3,5,7),true,(40261/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[354, 371, 11, 24, 40, 370],⟨areaIndex (3,7,9),true,(10721/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[355, 372, 12, 25, 387, 32, 364],⟨areaIndex (4,5,7),true,(20583/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[355, 370, 24, 22, 21, 366, 361],⟨areaIndex (7,8,9),true,(10849/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[50, 19, 383, 391, 43, 22],⟨areaIndex (0,8,9),true,(45973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[51, 20, 384, 392, 6, 375],⟨areaIndex (2,7,8),false,(111767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[354, 362, 1, 28, 15, 3, 364],⟨areaIndex (4,7,8),true,(145069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[309, 6, 49, 377, 360, 18],⟨areaIndex (0,3,7),false,(379029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[310, 7, 50, 378, 16, 11],⟨areaIndex (1,2,7),true,(41021/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(41021/200000)⟩, ⟨areaIndex (0,3,7),false,(379029/1000000)⟩, ⟨areaIndex (4,7,8),true,(145069/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(111767/500000)⟩, ⟨areaIndex (0,8,9),true,(45973/200000)⟩, ⟨areaIndex (7,8,9),true,(10849/100000)⟩,
   ⟨areaIndex (4,5,7),true,(20583/125000)⟩, ⟨areaIndex (3,7,9),true,(10721/100000)⟩, ⟨areaIndex (3,5,7),true,(40261/125000)⟩,
   ⟨areaIndex (2,5,7),false,(46521/100000)⟩, ⟨areaIndex (0,2,7),false,(19241/40000)⟩, ⟨areaIndex (2,3,4),false,(139779/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[311, 25, 374, 15, 311],⟨areaIndex (3,5,8),false,(115561/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 50, 51, 375, 17, 372, 34],⟨areaIndex (3,4,8),true,(221569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[15, 369, 9, 35, 382, 41, 16],⟨areaIndex (2,5,7),true,(191999/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[16, 370, 10, 36, 18, 379, 32],⟨areaIndex (2,7,8),true,(144281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[17, 371, 11, 37, 29, 64, 369],⟨areaIndex (5,7,8),true,(125623/1000000)⟩⟩, .regular ⟨.polynomial 39,[393, 10],⟨areaIndex (0,3,9),true,(35417/50000)⟩⟩,
   .regular ⟨.polynomial 76,[38, 25, 385],⟨areaIndex (0,2,3),true,(376179/500000)⟩⟩, .regular ⟨.polynomial 74,[8, 403, 395],⟨areaIndex (3,7,8),false,(193029/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[38, 396, 10],⟨areaIndex (0,4,7),true,(410019/1000000)⟩⟩, .regular ⟨.polynomial 65,[40, 397, 4],⟨areaIndex (0,5,7),true,(84777/200000)⟩⟩,
   .regular ⟨.polynomial 42,[41, 14, 375],⟨areaIndex (0,5,9),true,(528127/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 395, 390],⟨areaIndex (1,2,3),true,(78221/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(78221/200000)⟩, ⟨areaIndex (0,5,9),true,(528127/1000000)⟩, ⟨areaIndex (0,5,7),true,(84777/200000)⟩,
   ⟨areaIndex (0,4,7),true,(410019/1000000)⟩, ⟨areaIndex (3,7,8),false,(193029/1000000)⟩, ⟨areaIndex (0,2,3),true,(376179/500000)⟩,
   ⟨areaIndex (0,3,9),true,(35417/50000)⟩, ⟨areaIndex (5,7,8),true,(125623/1000000)⟩, ⟨areaIndex (2,7,8),true,(144281/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(191999/500000)⟩, ⟨areaIndex (3,4,8),true,(221569/1000000)⟩, ⟨areaIndex (3,5,8),false,(115561/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 0,[323, 391, 9],⟨areaIndex (3,5,7),false,(215001/500000)⟩⟩, .regular ⟨.polynomial 45,[392, 9, 37],⟨areaIndex (2,3,8),true,(176391/500000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 10, 9],⟨areaIndex (2,5,8),false,(97653/500000)⟩⟩, .regular ⟨.polynomial 48,[39, 22, 20],⟨areaIndex (3,8,9),true,(331201/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 13, 28, 395, 327],⟨areaIndex (1,2,7),true,(205623/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 395, 11, 396, 379],⟨areaIndex (3,7,9),true,(107267/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[57, 387, 32, 389, 329],⟨areaIndex (4,5,9),true,(240023/1000000)⟩⟩, .regular ⟨.polynomial 67,[38, 45, 10, 398, 29],⟨areaIndex (3,4,7),true,(101917/500000)⟩⟩,
   .regular ⟨.polynomial 68,[39, 17, 10, 399, 7],⟨areaIndex (0,2,7),true,(360921/1000000)⟩⟩, .regular ⟨.polynomial 68,[40, 18, 11, 400, 31],⟨areaIndex (3,5,7),true,(161319/500000)⟩⟩,
   .regular ⟨.polynomial 69,[50, 17, 410, 396, 25],⟨areaIndex (0,5,8),true,(105141/500000)⟩⟩, .regular ⟨.polynomial 75,[419, 25, 411, 21, 15],⟨areaIndex (0,4,8),true,(176643/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(176643/1000000)⟩, ⟨areaIndex (0,5,8),true,(105141/500000)⟩, ⟨areaIndex (3,5,7),true,(161319/500000)⟩,
   ⟨areaIndex (0,2,7),true,(360921/1000000)⟩, ⟨areaIndex (3,4,7),true,(101917/500000)⟩, ⟨areaIndex (4,5,9),true,(240023/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(107267/1000000)⟩, ⟨areaIndex (1,2,7),true,(205623/1000000)⟩, ⟨areaIndex (3,8,9),true,(331201/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(97653/500000)⟩, ⟨areaIndex (2,3,8),true,(176391/500000)⟩, ⟨areaIndex (3,5,7),false,(215001/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 70,[10, 389, 398, 8, 23],⟨areaIndex (2,8,9),true,(34403/250000)⟩⟩, .regular ⟨.polynomial 14,[405, 413, 22, 421, 404, 2, 12],⟨areaIndex (0,2,8),true,(306977/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[16, 404, 48, 19, 15, 405, 337],⟨areaIndex (0,7,9),true,(47453/200000)⟩⟩, .regular ⟨.polynomial 19,[407, 394, 41, 7, 405, 33, 341],⟨areaIndex (2,4,7),true,(100263/500000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 23, 407, 5, 47, 402, 38],⟨areaIndex (3,5,8),true,(29543/100000)⟩⟩, .regular ⟨.polynomial 21,[48, 394, 417, 398, 425, 51, 386],⟨areaIndex (3,7,8),true,(115509/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[401, 402, 69, 12, 410, 397, 41],⟨areaIndex (5,7,9),true,(168381/1000000)⟩⟩, .regular ⟨.polynomial 73,[5, 8, 16],⟨areaIndex (0,2,5),true,(321953/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[33, 22, 10],⟨areaIndex (0,3,5),true,(183747/500000)⟩⟩, .regular ⟨.polynomial 25,[429, 421, 3],⟨areaIndex (0,3,7),true,(301509/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 422, 36],⟨areaIndex (0,4,7),true,(51839/125000)⟩⟩, .regular ⟨.polynomial 28,[18, 419, 414],⟨areaIndex (1,2,3),true,(391623/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(391623/1000000)⟩, ⟨areaIndex (0,4,7),true,(51839/125000)⟩, ⟨areaIndex (0,3,7),true,(301509/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(183747/500000)⟩, ⟨areaIndex (0,2,5),true,(321953/1000000)⟩, ⟨areaIndex (5,7,9),true,(168381/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(115509/1000000)⟩, ⟨areaIndex (3,5,8),true,(29543/100000)⟩, ⟨areaIndex (2,4,7),true,(100263/500000)⟩,
   ⟨areaIndex (0,7,9),true,(47453/200000)⟩, ⟨areaIndex (0,2,8),true,(306977/1000000)⟩, ⟨areaIndex (2,8,9),true,(34403/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 29,[415, 8, 16],⟨areaIndex (2,3,4),true,(6217/12500)⟩⟩, .regular ⟨.polynomial 30,[416, 33, 7],⟨areaIndex (2,3,8),true,(35279/100000)⟩⟩,
   .regular ⟨.polynomial 63,[412, 13, 403],⟨areaIndex (2,5,9),true,(80903/250000)⟩⟩, .regular ⟨.polynomial 32,[20],⟨areaIndex (3,4,9),false,(320057/500000)⟩⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (1,2,5),true,(391623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[403, 420, 7, 20, 403],⟨areaIndex (0,2,7),false,(481017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[404, 421, 8, 21, 10, 353],⟨areaIndex (2,5,7),false,(464111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[405, 422, 9, 22, 10, 423],⟨areaIndex (3,5,7),true,(12927/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[406, 423, 10, 23, 38, 422],⟨areaIndex (3,7,9),true,(26817/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[407, 424, 11, 24, 439, 84, 416],⟨areaIndex (4,5,7),true,(82333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[407, 422, 22, 20, 19, 418, 413],⟨areaIndex (7,8,9),true,(108843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[48, 17, 435, 443, 41, 20],⟨areaIndex (0,8,9),true,(232017/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(232017/1000000)⟩, ⟨areaIndex (7,8,9),true,(108843/1000000)⟩, ⟨areaIndex (4,5,7),true,(82333/500000)⟩,
   ⟨areaIndex (3,7,9),true,(26817/250000)⟩, ⟨areaIndex (3,5,7),true,(12927/40000)⟩, ⟨areaIndex (2,5,7),false,(464111/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(481017/1000000)⟩, ⟨areaIndex (1,2,5),true,(391623/1000000)⟩, ⟨areaIndex (3,4,9),false,(320057/500000)⟩,
   ⟨areaIndex (2,5,9),true,(80903/250000)⟩, ⟨areaIndex (2,3,8),true,(35279/100000)⟩, ⟨areaIndex (2,3,4),true,(6217/12500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[49, 18, 436, 444, 6, 427],⟨areaIndex (2,7,8),false,(4443/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[406, 414, 1, 26, 14, 3, 416],⟨areaIndex (4,7,8),true,(72943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[361, 6, 47, 429, 412, 17],⟨areaIndex (0,3,7),false,(377399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[362, 7, 48, 430, 15, 10],⟨areaIndex (1,2,7),true,(205957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[363, 23, 426, 14, 363],⟨areaIndex (3,5,8),false,(46121/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 48, 49, 427, 16, 424, 33],⟨areaIndex (3,4,8),true,(224659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[14, 421, 9, 34, 434, 93, 15],⟨areaIndex (2,5,7),true,(384399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[15, 422, 10, 35, 17, 431, 30],⟨areaIndex (2,7,8),true,(144949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[16, 423, 11, 36, 27, 116, 421],⟨areaIndex (5,7,8),true,(63057/500000)⟩⟩, .regular ⟨.polynomial 39,[445, 10],⟨areaIndex (0,3,9),true,(708693/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[37, 24, 437],⟨areaIndex (0,2,3),true,(75543/100000)⟩⟩, .regular ⟨.polynomial 74,[8, 455, 447],⟨areaIndex (3,7,8),false,(191399/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(191399/1000000)⟩, ⟨areaIndex (0,2,3),true,(75543/100000)⟩, ⟨areaIndex (0,3,9),true,(708693/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(63057/500000)⟩, ⟨areaIndex (2,7,8),true,(144949/1000000)⟩, ⟨areaIndex (2,5,7),true,(384399/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(224659/1000000)⟩, ⟨areaIndex (3,5,8),false,(46121/100000)⟩, ⟨areaIndex (1,2,7),true,(205957/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(377399/1000000)⟩, ⟨areaIndex (4,7,8),true,(72943/500000)⟩, ⟨areaIndex (2,7,8),false,(4443/20000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 64,[36, 448, 10],⟨areaIndex (0,4,7),true,(415529/1000000)⟩⟩, .regular ⟨.polynomial 65,[38, 449, 4],⟨areaIndex (0,5,7),true,(107349/250000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 14, 427],⟨areaIndex (0,5,9),true,(535299/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 447, 442],⟨areaIndex (1,2,3),true,(391957/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[375, 443, 9],⟨areaIndex (3,5,7),false,(429601/1000000)⟩⟩, .regular ⟨.polynomial 45,[444, 9, 35],⟨areaIndex (2,3,8),true,(176729/500000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 10, 9],⟨areaIndex (2,5,8),false,(24131/125000)⟩⟩, .regular ⟨.polynomial 48,[37, 22, 20],⟨areaIndex (3,8,9),true,(16581/50000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 13, 27, 447, 379],⟨areaIndex (1,2,7),true,(3223/15625)⟩⟩, .regular ⟨.polynomial 78,[32, 30, 447, 108, 380],⟨areaIndex (2,4,9),true,(208329/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 441, 37, 33, 381],⟨areaIndex (0,3,4),true,(4359/15625)⟩⟩, .regular ⟨.polynomial 7,[37, 449, 13, 450, 433],⟨areaIndex (3,7,9),true,(21461/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(21461/200000)⟩, ⟨areaIndex (0,3,4),true,(4359/15625)⟩, ⟨areaIndex (2,4,9),true,(208329/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3223/15625)⟩, ⟨areaIndex (3,8,9),true,(16581/50000)⟩, ⟨areaIndex (2,5,8),false,(24131/125000)⟩,
   ⟨areaIndex (2,3,8),true,(176729/500000)⟩, ⟨areaIndex (3,5,7),false,(429601/1000000)⟩, ⟨areaIndex (1,2,3),true,(391957/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(535299/1000000)⟩, ⟨areaIndex (0,5,7),true,(107349/250000)⟩, ⟨areaIndex (0,4,7),true,(415529/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 11,[111, 441, 33, 443, 383],⟨areaIndex (4,5,9),true,(60027/250000)⟩⟩, .regular ⟨.polynomial 67,[39, 45, 12, 452, 31],⟨areaIndex (3,4,7),true,(206031/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[40, 19, 12, 453, 9],⟨areaIndex (0,2,7),true,(18137/50000)⟩⟩, .regular ⟨.polynomial 68,[41, 20, 13, 454, 33],⟨areaIndex (3,5,7),true,(161983/500000)⟩⟩,
   .regular ⟨.polynomial 69,[50, 19, 464, 450, 27],⟨areaIndex (0,5,8),true,(213203/1000000)⟩⟩, .regular ⟨.polynomial 75,[473, 27, 465, 23, 17],⟨areaIndex (0,4,8),true,(90023/500000)⟩⟩,
   .regular ⟨.polynomial 70,[12, 443, 452, 10, 25],⟨areaIndex (2,8,9),true,(138141/1000000)⟩⟩, .regular ⟨.polynomial 80,[446, 20, 451, 8, 9, 45, 437],⟨areaIndex (2,4,7),true,(101007/500000)⟩⟩,
   .regular ⟨.polynomial 14,[460, 468, 25, 476, 459, 3, 15],⟨areaIndex (0,2,8),true,(307983/1000000)⟩⟩, .regular ⟨.polynomial 72,[19, 459, 50, 22, 18, 460, 392],⟨areaIndex (0,7,9),true,(119579/500000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 25, 461, 5, 48, 456, 40],⟨areaIndex (3,5,8),true,(148787/500000)⟩⟩, .regular ⟨.polynomial 21,[49, 448, 471, 452, 479, 52, 440],⟨areaIndex (3,7,8),true,(115513/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(115513/1000000)⟩, ⟨areaIndex (3,5,8),true,(148787/500000)⟩, ⟨areaIndex (0,7,9),true,(119579/500000)⟩,
   ⟨areaIndex (0,2,8),true,(307983/1000000)⟩, ⟨areaIndex (2,4,7),true,(101007/500000)⟩, ⟨areaIndex (2,8,9),true,(138141/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(90023/500000)⟩, ⟨areaIndex (0,5,8),true,(213203/1000000)⟩, ⟨areaIndex (3,5,7),true,(161983/500000)⟩,
   ⟨areaIndex (0,2,7),true,(18137/50000)⟩, ⟨areaIndex (3,4,7),true,(206031/1000000)⟩, ⟨areaIndex (4,5,9),true,(60027/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 24,[455, 456, 123, 12, 464, 451, 95],⟨areaIndex (5,7,9),true,(168397/1000000)⟩⟩, .regular ⟨.polynomial 73,[4, 8, 18],⟨areaIndex (0,2,5),true,(164069/500000)⟩⟩,
   .regular ⟨.polynomial 77,[35, 24, 10],⟨areaIndex (0,3,5),true,(375963/1000000)⟩⟩, .regular ⟨.polynomial 25,[483, 475, 3],⟨areaIndex (0,3,7),true,(301513/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 476, 38],⟨areaIndex (0,4,7),true,(104733/250000)⟩⟩, .regular ⟨.polynomial 28,[20, 473, 468],⟨areaIndex (1,2,3),true,(24517/62500)⟩⟩,
   .regular ⟨.polynomial 29,[469, 10, 16],⟨areaIndex (2,3,4),true,(100209/200000)⟩⟩, .regular ⟨.polynomial 30,[470, 35, 7],⟨areaIndex (2,3,8),true,(176731/500000)⟩⟩,
   .regular ⟨.polynomial 63,[466, 13, 457],⟨areaIndex (2,5,9),true,(324141/1000000)⟩⟩, .regular ⟨.polynomial 32,[20],⟨areaIndex (3,4,9),false,(640029/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (1,2,5),true,(24517/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[457, 474, 7, 20, 457],⟨areaIndex (0,2,7),false,(481013/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(481013/1000000)⟩, ⟨areaIndex (1,2,5),true,(24517/62500)⟩, ⟨areaIndex (3,4,9),false,(640029/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(324141/1000000)⟩, ⟨areaIndex (2,3,8),true,(176731/500000)⟩, ⟨areaIndex (2,3,4),true,(100209/200000)⟩,
   ⟨areaIndex (1,2,3),true,(24517/62500)⟩, ⟨areaIndex (0,4,7),true,(104733/250000)⟩, ⟨areaIndex (0,3,7),true,(301513/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(375963/1000000)⟩, ⟨areaIndex (0,2,5),true,(164069/500000)⟩, ⟨areaIndex (5,7,9),true,(168397/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[458, 475, 8, 21, 10, 407],⟨areaIndex (2,5,7),false,(463449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[459, 476, 9, 22, 10, 477],⟨areaIndex (3,5,7),true,(162039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[460, 477, 10, 23, 40, 476],⟨areaIndex (3,7,9),true,(53653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[461, 478, 11, 24, 493, 138, 470],⟨areaIndex (4,5,7),true,(164667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[461, 476, 22, 19, 18, 472, 467],⟨areaIndex (7,8,9),true,(109051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[50, 17, 489, 497, 43, 19],⟨areaIndex (0,8,9),true,(58393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[51, 18, 490, 498, 6, 481],⟨areaIndex (2,7,8),false,(22103/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[460, 468, 1, 26, 14, 3, 470],⟨areaIndex (4,7,8),true,(73229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[415, 6, 49, 483, 466, 17],⟨areaIndex (0,3,7),false,(23509/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[416, 7, 50, 484, 15, 10],⟨areaIndex (1,2,7),true,(25809/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[417, 23, 480, 14, 417],⟨areaIndex (3,5,8),false,(230269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 50, 51, 481, 16, 478, 33],⟨areaIndex (3,4,8),true,(226719/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(226719/1000000)⟩, ⟨areaIndex (3,5,8),false,(230269/500000)⟩, ⟨areaIndex (1,2,7),true,(25809/125000)⟩,
   ⟨areaIndex (0,3,7),false,(23509/62500)⟩, ⟨areaIndex (4,7,8),true,(73229/500000)⟩, ⟨areaIndex (2,7,8),false,(22103/100000)⟩,
   ⟨areaIndex (0,8,9),true,(58393/250000)⟩, ⟨areaIndex (7,8,9),true,(109051/1000000)⟩, ⟨areaIndex (4,5,7),true,(164667/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(53653/500000)⟩, ⟨areaIndex (3,5,7),true,(162039/500000)⟩, ⟨areaIndex (2,5,7),false,(463449/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[14, 475, 9, 34, 488, 147, 15],⟨areaIndex (2,5,7),true,(192329/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[15, 476, 10, 35, 17, 485, 30],⟨areaIndex (2,7,8),true,(145377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[16, 477, 11, 36, 27, 170, 475],⟨areaIndex (5,7,8),true,(126431/1000000)⟩⟩, .regular ⟨.polynomial 39,[499, 10],⟨areaIndex (0,3,9),true,(708901/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[37, 24, 491],⟨areaIndex (0,2,3),true,(757253/1000000)⟩⟩, .regular ⟨.polynomial 74,[8, 509, 501],⟨areaIndex (3,7,8),false,(2971/15625)⟩⟩,
   .regular ⟨.polynomial 64,[36, 502, 10],⟨areaIndex (0,4,7),true,(26219/62500)⟩⟩, .regular ⟨.polynomial 65,[38, 503, 4],⟨areaIndex (0,5,7),true,(216317/500000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 14, 481],⟨areaIndex (0,5,9),true,(21591/40000)⟩⟩, .regular ⟨.polynomial 43,[11, 501, 496],⟨areaIndex (1,2,3),true,(49059/125000)⟩⟩,
   .regular ⟨.polynomial 0,[429, 497, 9],⟨areaIndex (3,5,7),false,(214671/500000)⟩⟩, .regular ⟨.polynomial 45,[498, 9, 35],⟨areaIndex (2,3,8),true,(35389/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(35389/100000)⟩, ⟨areaIndex (3,5,7),false,(214671/500000)⟩, ⟨areaIndex (1,2,3),true,(49059/125000)⟩,
   ⟨areaIndex (0,5,9),true,(21591/40000)⟩, ⟨areaIndex (0,5,7),true,(216317/500000)⟩, ⟨areaIndex (0,4,7),true,(26219/62500)⟩,
   ⟨areaIndex (3,7,8),false,(2971/15625)⟩, ⟨areaIndex (0,2,3),true,(757253/1000000)⟩, ⟨areaIndex (0,3,9),true,(708901/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(126431/1000000)⟩, ⟨areaIndex (2,7,8),true,(145377/1000000)⟩, ⟨areaIndex (2,5,7),true,(192329/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 48,[36, 21, 19],⟨areaIndex (3,8,9),true,(33187/100000)⟩⟩, .regular ⟨.polynomial 50,[3, 12, 26, 500, 432],⟨areaIndex (1,2,7),true,(206669/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[31, 29, 500, 161, 433],⟨areaIndex (2,4,9),true,(13121/62500)⟩⟩, .regular ⟨.polynomial 79,[10, 494, 36, 32, 434],⟨areaIndex (0,3,4),true,(57067/200000)⟩⟩,
   .regular ⟨.polynomial 7,[36, 502, 12, 503, 486],⟨areaIndex (3,7,9),true,(1677/15625)⟩⟩, .regular ⟨.polynomial 11,[164, 494, 32, 496, 436],⟨areaIndex (4,5,9),true,(120081/500000)⟩⟩,
   .regular ⟨.polynomial 81,[165, 15, 500, 26, 29],⟨areaIndex (4,5,8),true,(57593/500000)⟩⟩, .regular ⟨.polynomial 67,[39, 47, 12, 506, 31],⟨areaIndex (3,4,7),true,(25967/125000)⟩⟩,
   .regular ⟨.polynomial 68,[40, 19, 12, 507, 9],⟨areaIndex (0,2,7),true,(72769/200000)⟩⟩, .regular ⟨.polynomial 68,[41, 20, 13, 508, 33],⟨areaIndex (3,5,7),true,(324761/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[49, 19, 518, 504, 27],⟨areaIndex (0,5,8),true,(215299/1000000)⟩⟩, .regular ⟨.polynomial 75,[527, 27, 519, 23, 17],⟨areaIndex (0,4,8),true,(182521/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(182521/1000000)⟩, ⟨areaIndex (0,5,8),true,(215299/1000000)⟩, ⟨areaIndex (3,5,7),true,(324761/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(72769/200000)⟩, ⟨areaIndex (3,4,7),true,(25967/125000)⟩, ⟨areaIndex (4,5,8),true,(57593/500000)⟩,
   ⟨areaIndex (4,5,9),true,(120081/500000)⟩, ⟨areaIndex (3,7,9),true,(1677/15625)⟩, ⟨areaIndex (0,3,4),true,(57067/200000)⟩,
   ⟨areaIndex (2,4,9),true,(13121/62500)⟩, ⟨areaIndex (1,2,7),true,(206669/1000000)⟩, ⟨areaIndex (3,8,9),true,(33187/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 70,[12, 497, 506, 11, 25],⟨areaIndex (2,8,9),true,(1731/12500)⟩⟩, .regular ⟨.polynomial 80,[500, 20, 505, 9, 10, 45, 491],⟨areaIndex (2,4,7),true,(203597/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[514, 522, 25, 530, 513, 3, 15],⟨areaIndex (0,2,8),true,(308679/1000000)⟩⟩, .regular ⟨.polynomial 72,[19, 513, 50, 22, 18, 514, 446],⟨areaIndex (0,7,9),true,(240301/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 25, 515, 5, 48, 510, 40],⟨areaIndex (3,5,8),true,(3737/12500)⟩⟩, .regular ⟨.polynomial 21,[49, 502, 525, 506, 533, 52, 494],⟨areaIndex (3,7,8),true,(23103/200000)⟩⟩,
   .regular ⟨.polynomial 24,[509, 510, 177, 13, 518, 505, 149],⟨areaIndex (5,7,9),true,(168407/1000000)⟩⟩, .regular ⟨.polynomial 82,[10, 23, 42],⟨areaIndex (0,2,5),true,(33303/100000)⟩⟩,
   .regular ⟨.polynomial 77,[35, 24, 10],⟨areaIndex (0,3,5),true,(381251/1000000)⟩⟩, .regular ⟨.polynomial 25,[537, 529, 3],⟨areaIndex (0,3,7),true,(60303/200000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 530, 38],⟨areaIndex (0,4,7),true,(421979/1000000)⟩⟩, .regular ⟨.polynomial 28,[21, 527, 522],⟨areaIndex (1,2,3),true,(392669/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(392669/1000000)⟩, ⟨areaIndex (0,4,7),true,(421979/1000000)⟩, ⟨areaIndex (0,3,7),true,(60303/200000)⟩,
   ⟨areaIndex (0,3,5),true,(381251/1000000)⟩, ⟨areaIndex (0,2,5),true,(33303/100000)⟩, ⟨areaIndex (5,7,9),true,(168407/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(23103/200000)⟩, ⟨areaIndex (3,5,8),true,(3737/12500)⟩, ⟨areaIndex (0,7,9),true,(240301/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(308679/1000000)⟩, ⟨areaIndex (2,4,7),true,(203597/1000000)⟩, ⟨areaIndex (2,8,9),true,(1731/12500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 29,[523, 10, 16],⟨areaIndex (2,3,4),true,(504333/1000000)⟩⟩, .regular ⟨.polynomial 30,[524, 35, 7],⟨areaIndex (2,3,8),true,(88473/250000)⟩⟩,
   .regular ⟨.polynomial 83,[522, 520, 19],⟨areaIndex (2,4,5),true,(150593/500000)⟩⟩, .regular ⟨.polynomial 63,[521, 14, 512],⟨areaIndex (2,5,9),true,(1014/3125)⟩⟩,
   .regular ⟨.polynomial 32,[22],⟨areaIndex (3,4,9),false,(25599/40000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (1,2,5),true,(392669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[512, 529, 8, 21, 512],⟨areaIndex (0,2,7),false,(481011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[513, 530, 9, 22, 11, 462],⟨areaIndex (2,5,7),false,(28933/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[514, 531, 10, 23, 546, 5, 523],⟨areaIndex (4,5,7),true,(32939/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[514, 529, 21, 18, 17, 525, 520],⟨areaIndex (7,8,9),true,(13647/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[49, 16, 542, 550, 42, 18],⟨areaIndex (0,8,9),true,(117343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[50, 17, 543, 551, 4, 534],⟨areaIndex (2,7,8),false,(110081/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(110081/500000)⟩, ⟨areaIndex (0,8,9),true,(117343/500000)⟩, ⟨areaIndex (7,8,9),true,(13647/125000)⟩,
   ⟨areaIndex (4,5,7),true,(32939/200000)⟩, ⟨areaIndex (2,5,7),false,(28933/62500)⟩, ⟨areaIndex (0,2,7),false,(481011/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(392669/1000000)⟩, ⟨areaIndex (3,4,9),false,(25599/40000)⟩, ⟨areaIndex (2,5,9),true,(1014/3125)⟩,
   ⟨areaIndex (2,4,5),true,(150593/500000)⟩, ⟨areaIndex (2,3,8),true,(88473/250000)⟩, ⟨areaIndex (2,3,4),true,(504333/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[513, 521, 1, 25, 13, 3, 523],⟨areaIndex (4,7,8),true,(73439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[468, 27, 48, 536, 519, 16],⟨areaIndex (0,3,7),false,(375351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[469, 28, 49, 537, 14, 8],⟨areaIndex (1,2,7),true,(206793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[470, 22, 533, 13, 470],⟨areaIndex (3,5,8),false,(115027/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 49, 50, 534, 15, 531, 32],⟨areaIndex (3,4,8),true,(228389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[9, 50, 51, 535, 14, 8],⟨areaIndex (4,5,8),true,(115343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[13, 529, 37, 34, 542, 15, 14],⟨areaIndex (2,5,7),true,(384879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 530, 38, 35, 17, 539, 30],⟨areaIndex (2,7,8),true,(5827/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[15, 531, 39, 36, 27, 2, 529],⟨areaIndex (5,7,8),true,(31669/250000)⟩⟩, .regular ⟨.polynomial 39,[553, 11],⟨areaIndex (0,3,9),true,(354513/500000)⟩⟩,
   .regular ⟨.polynomial 76,[37, 24, 545],⟨areaIndex (0,2,3),true,(18959/25000)⟩⟩, .regular ⟨.polynomial 74,[9, 563, 555],⟨areaIndex (3,7,8),false,(189351/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(189351/1000000)⟩, ⟨areaIndex (0,2,3),true,(18959/25000)⟩, ⟨areaIndex (0,3,9),true,(354513/500000)⟩,
   ⟨areaIndex (5,7,8),true,(31669/250000)⟩, ⟨areaIndex (2,7,8),true,(5827/40000)⟩, ⟨areaIndex (2,5,7),true,(384879/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(115343/1000000)⟩, ⟨areaIndex (3,4,8),true,(228389/1000000)⟩, ⟨areaIndex (3,5,8),false,(115027/250000)⟩,
   ⟨areaIndex (1,2,7),true,(206793/1000000)⟩, ⟨areaIndex (0,3,7),false,(375351/1000000)⟩, ⟨areaIndex (4,7,8),true,(73439/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 64,[36, 556, 11],⟨areaIndex (0,4,7),true,(422399/1000000)⟩⟩, .regular ⟨.polynomial 65,[38, 557, 4],⟨areaIndex (0,5,7),true,(17399/40000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 554, 549],⟨areaIndex (1,2,3),true,(392793/1000000)⟩⟩, .regular ⟨.polynomial 0,[482, 550, 8],⟨areaIndex (3,5,7),false,(429121/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[551, 8, 34],⟨areaIndex (2,3,8),true,(35419/100000)⟩⟩, .regular ⟨.polynomial 46,[549, 547, 11],⟨areaIndex (2,4,5),true,(301343/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[36, 49, 20],⟨areaIndex (3,8,9),true,(332019/1000000)⟩⟩, .regular ⟨.polynomial 84,[571, 39, 9, 563, 17],⟨areaIndex (0,8,9),true,(58803/250000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 13, 26, 555, 487],⟨areaIndex (1,2,7),true,(206941/1000000)⟩⟩, .regular ⟨.polynomial 78,[32, 29, 555, 3, 488],⟨areaIndex (2,4,9),true,(52831/250000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 549, 37, 33, 489],⟨areaIndex (0,3,4),true,(289751/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 557, 13, 558, 541],⟨areaIndex (3,7,9),true,(107341/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(107341/1000000)⟩, ⟨areaIndex (0,3,4),true,(289751/1000000)⟩, ⟨areaIndex (2,4,9),true,(52831/250000)⟩,
   ⟨areaIndex (1,2,7),true,(206941/1000000)⟩, ⟨areaIndex (0,8,9),true,(58803/250000)⟩, ⟨areaIndex (3,8,9),true,(332019/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(301343/1000000)⟩, ⟨areaIndex (2,3,8),true,(35419/100000)⟩, ⟨areaIndex (3,5,7),false,(429121/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(392793/1000000)⟩, ⟨areaIndex (0,5,7),true,(17399/40000)⟩, ⟨areaIndex (0,4,7),true,(422399/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 85,[9, 551, 565, 35, 491],⟨areaIndex (1,3,4),true,(499061/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 550, 33, 552, 492],⟨areaIndex (4,5,9),true,(6009/25000)⟩⟩,
   .regular ⟨.polynomial 67,[40, 48, 13, 561, 31],⟨areaIndex (3,4,7),true,(209289/1000000)⟩⟩, .regular ⟨.polynomial 68,[41, 20, 13, 562, 11],⟨areaIndex (0,2,7),true,(364697/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[49, 19, 572, 558, 28],⟨areaIndex (0,5,8),true,(216891/1000000)⟩⟩, .regular ⟨.polynomial 75,[581, 28, 573, 24, 17],⟨areaIndex (0,4,8),true,(23039/125000)⟩⟩,
   .regular ⟨.polynomial 70,[13, 551, 560, 11, 26],⟨areaIndex (2,8,9),true,(1387/10000)⟩⟩, .regular ⟨.polynomial 86,[563, 22, 561, 30, 31],⟨areaIndex (4,5,8),true,(115553/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[555, 21, 560, 9, 10, 46, 546],⟨areaIndex (2,4,7),true,(102391/500000)⟩⟩, .regular ⟨.polynomial 14,[569, 577, 26, 585, 568, 4, 17],⟨areaIndex (0,2,8),true,(309231/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 25, 569, 5, 48, 564, 39],⟨areaIndex (3,5,8),true,(149973/500000)⟩⟩, .regular ⟨.polynomial 21,[49, 556, 579, 560, 587, 52, 548],⟨areaIndex (3,7,8),true,(28879/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(28879/250000)⟩, ⟨areaIndex (3,5,8),true,(149973/500000)⟩, ⟨areaIndex (0,2,8),true,(309231/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(102391/500000)⟩, ⟨areaIndex (4,5,8),true,(115553/1000000)⟩, ⟨areaIndex (2,8,9),true,(1387/10000)⟩,
   ⟨areaIndex (0,4,8),true,(23039/125000)⟩, ⟨areaIndex (0,5,8),true,(216891/1000000)⟩, ⟨areaIndex (0,2,7),true,(364697/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(209289/1000000)⟩, ⟨areaIndex (4,5,9),true,(6009/25000)⟩, ⟨areaIndex (1,3,4),true,(499061/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 87,[8, 50, 571],⟨areaIndex (0,2,3),true,(189803/250000)⟩⟩, .regular ⟨.polynomial 59,[3, 7, 569],⟨areaIndex (0,2,4),true,(586543/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 24, 42],⟨areaIndex (0,2,5),true,(42093/125000)⟩⟩, .regular ⟨.polynomial 25,[591, 583, 3],⟨areaIndex (0,3,7),true,(75379/250000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 20, 561],⟨areaIndex (0,5,9),true,(545103/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 581, 576],⟨areaIndex (1,2,3),true,(392941/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[577, 9, 15],⟨areaIndex (2,3,4),true,(507071/1000000)⟩⟩, .regular ⟨.polynomial 30,[578, 35, 7],⟨areaIndex (2,3,8),true,(354191/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[576, 574, 12],⟨areaIndex (2,4,5),true,(301553/1000000)⟩⟩, .regular ⟨.polynomial 63,[575, 14, 566],⟨areaIndex (2,5,9),true,(3247/10000)⟩⟩,
   .regular ⟨.polynomial 88,[10, 22, 48],⟨areaIndex (3,8,9),true,(332033/1000000)⟩⟩, .regular ⟨.polynomial 32,[21],⟨areaIndex (3,4,9),false,(639777/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(639777/1000000)⟩, ⟨areaIndex (3,8,9),true,(332033/1000000)⟩, ⟨areaIndex (2,5,9),true,(3247/10000)⟩,
   ⟨areaIndex (2,4,5),true,(301553/1000000)⟩, ⟨areaIndex (2,3,8),true,(354191/1000000)⟩, ⟨areaIndex (2,3,4),true,(507071/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(392941/1000000)⟩, ⟨areaIndex (0,5,9),true,(545103/1000000)⟩, ⟨areaIndex (0,3,7),true,(75379/250000)⟩,
   ⟨areaIndex (0,2,5),true,(42093/125000)⟩, ⟨areaIndex (0,2,4),true,(586543/1000000)⟩, ⟨areaIndex (0,2,3),true,(189803/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 35,[6],⟨areaIndex (1,2,5),true,(392941/1000000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (2,3,4),false,(698447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[517, 15, 580, 6, 1, 591],⟨areaIndex (1,5,8),true,(214547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[518, 16, 581, 7, 518],⟨areaIndex (3,5,8),false,(459809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[4, 575, 28, 25, 588, 7, 6],⟨areaIndex (2,5,7),true,(385227/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(385227/1000000)⟩, ⟨areaIndex (3,5,8),false,(459809/1000000)⟩, ⟨areaIndex (1,5,8),true,(214547/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(698447/1000000)⟩, ⟨areaIndex (1,2,5),true,(392941/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(189803/250000)⟩,
   ⟨areaIndex (0,2,4),true,(586543/1000000)⟩, ⟨areaIndex (0,2,5),true,(42093/125000)⟩, ⟨areaIndex (0,2,7),true,(364697/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(309231/1000000)⟩, ⟨areaIndex (0,3,7),true,(75379/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(354513/500000)⟩, ⟨areaIndex (0,4,8),true,(23039/125000)⟩, ⟨areaIndex (0,5,8),true,(216891/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(545103/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(499061/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(214547/1000000)⟩, ⟨areaIndex (2,3,4),true,(507071/1000000)⟩, ⟨areaIndex (2,3,4),false,(698447/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(354191/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(385227/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(3247/10000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(429121/1000000)⟩, ⟨areaIndex (3,5,8),true,(149973/500000)⟩,
   ⟨areaIndex (3,5,8),false,(459809/1000000)⟩, ⟨areaIndex (3,8,9),true,(332033/1000000)⟩]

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
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hsub : exported.all (state46.contains) = true := by decide +kernel
  intro e he
  exact hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpmmpStage0
