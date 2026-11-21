module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(671087/1000000)), ((21139/200000),(201211/500000)), ((472767/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((244223/1000000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((409629/1000000),(881851/1000000)), ((9469/50000),(683183/1000000)), ((21133/200000),(634533/1000000)), ((264237/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(576903/1000000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(799973700601/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(5149068119/7812500000)⟩, ⟨areaIndex (2,3,9),false,(415004601921/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(956032669/1000000000)⟩, ⟨areaIndex (1,5,9),false,(191056152517/200000000000)⟩, ⟨areaIndex (1,4,9),false,(27428144323/31250000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(25323393181/31250000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(78319989109/125000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(879062474801/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(16528305553/25000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(103330018631/1000000000000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(2495266349/7812500000)⟩, ⟨areaIndex (0,2,3),true,(174860684933/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (799973700601/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (5149068119/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (415004601921/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956032669/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191056152517/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (27428144323/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (25323393181/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (78319989109/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (879062474801/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (16528305553/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (103330018631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2495266349/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (174860684933/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,5,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,1,5,7,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 3 2 5 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 5 7 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 7 0 3 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 5 0 7 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 4 2 5 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 7 0 1 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 3 7 2 5 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 8 1 2 3 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 0 1 3 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 1 2 4 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 8 0 1 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 8 0 2 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 9 1 3 5 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 2 3 5 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,5,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,3,5,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,5,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,5,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (5,7,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((1),[(3,8,9),(5,8,9)]), ((-1023/1000),[(3,8,9)]), ((1023/1000),[(3,5,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (0,1,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,3,4) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,5,7) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (1,2,3) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,3,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (1,4,5) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,4,9) 7

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,5,7) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (1,5,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (2,3,4) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,3,8) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (2,5,7) 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (4,8,9) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,1,3,4,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 0 8 1 2 3 5

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 1 3 2 5 8 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 1 3 2 7 8 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 1 7 3 4 5 9

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 1 8 0 4 5 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 1 8 2 3 4 5

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 1 9 2 3 4 5

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 2 3 1 4 5 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 5 0 1 4 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 2 5 1 3 4 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 2 5 1 3 8 9

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 2 5 1 4 7 8

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 2 5 1 4 8 9

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 2 7 0 1 4 9

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 3 4 0 5 8 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 4 5 0 2 3 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 4 5 1 2 3 7

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 4 8 0 1 2 3

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 4 8 1 2 3 5

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 5 7 0 1 3 8

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 5 9 0 1 2 3

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 7 8 0 1 2 5

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 7 8 1 2 5 9

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 7 9 0 2 3 8

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 7 9 0 2 5 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 7 9 1 2 3 8

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 7 9 1 2 5 8

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 7 9 2 3 4 5

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 7 9 2 4 5 8

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .six 8 9 1 2 3 7

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .affine (0,4,5,9)

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .affine (1,2,3,8)

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .affine (2,5,7,9)

def clause115 : Clause := [(relation115.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hbox hs,
   clause50_holds S hbox hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 18],⟨areaIndex (2,7,8),false,(50031/250000)⟩⟩, .regular ⟨.polynomial 1,[4, 38, 34],⟨areaIndex (3,5,8),false,(584033/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 33, 22],⟨areaIndex (2,5,7),false,(306987/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 36, 22],⟨areaIndex (2,8,9),false,(213987/500000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 37, 34],⟨areaIndex (5,8,9),false,(306987/500000)⟩⟩, .regular ⟨.polynomial 4,[70, 56, 68, 61, 20],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 5,[71, 56, 68, 62, 23],⟨areaIndex (0,2,5),true,(22141/200000)⟩⟩, .regular ⟨.polynomial 6,[72, 47, 65, 55, 23],⟨areaIndex (1,2,4),true,(130887/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[73, 40, 1, 54, 22],⟨areaIndex (1,2,5),true,(119441/1000000)⟩⟩, .regular ⟨.polynomial 8,[46, 41, 45, 42, 12],⟨areaIndex (2,8,9),true,(211577/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[74, 34, 64, 53, 22],⟨areaIndex (1,3,8),true,(93663/1000000)⟩⟩, .regular ⟨.polynomial 10,[56, 38, 54, 40, 20],⟨areaIndex (3,5,9),true,(50787/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(50787/500000)⟩, ⟨areaIndex (1,3,8),true,(93663/1000000)⟩, ⟨areaIndex (2,8,9),true,(211577/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(119441/1000000)⟩, ⟨areaIndex (1,2,4),true,(130887/1000000)⟩, ⟨areaIndex (0,2,5),true,(22141/200000)⟩,
   ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (5,8,9),false,(306987/500000)⟩, ⟨areaIndex (2,8,9),false,(213987/500000)⟩,
   ⟨areaIndex (2,5,7),false,(306987/500000)⟩, ⟨areaIndex (3,5,8),false,(584033/1000000)⟩, ⟨areaIndex (2,7,8),false,(50031/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[74, 44, 62, 3, 16],⟨areaIndex (0,2,5),true,(30867/200000)⟩⟩, .regular ⟨.polynomial 12,[0, 32, 63, 46, 13],⟨areaIndex (0,5,8),true,(67253/500000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 33, 55, 47, 14],⟨areaIndex (1,5,8),true,(3823/31250)⟩⟩, .regular ⟨.polynomial 14,[54, 34, 48, 3, 15],⟨areaIndex (3,5,8),true,(31731/125000)⟩⟩,
   .regular ⟨.polynomial 15,[73, 34, 65, 6, 15],⟨areaIndex (0,8,9),true,(7077/50000)⟩⟩, .regular ⟨.polynomial 16,[51, 36, 50, 38, 13],⟨areaIndex (4,5,8),true,(24251/200000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 50, 68, 64, 22],⟨areaIndex (0,2,9),true,(142133/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 38, 2, 60, 29],⟨areaIndex (1,8,9),true,(144143/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[70, 38, 3, 40, 15],⟨areaIndex (0,7,9),true,(126561/1000000)⟩⟩, .regular ⟨.polynomial 20,[62, 39, 1, 41, 16],⟨areaIndex (1,7,9),true,(25391/200000)⟩⟩,
   .regular ⟨.polynomial 21,[58, 45, 54, 49, 23],⟨areaIndex (3,5,9),true,(112507/1000000)⟩⟩, .regular ⟨.polynomial 22,[56, 76, 42, 82, 55, 77, 36],⟨areaIndex (2,8,9),true,(26709/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(26709/125000)⟩, ⟨areaIndex (3,5,9),true,(112507/1000000)⟩, ⟨areaIndex (1,7,9),true,(25391/200000)⟩,
   ⟨areaIndex (0,7,9),true,(126561/1000000)⟩, ⟨areaIndex (1,8,9),true,(144143/1000000)⟩, ⟨areaIndex (0,2,9),true,(142133/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(24251/200000)⟩, ⟨areaIndex (0,8,9),true,(7077/50000)⟩, ⟨areaIndex (3,5,8),true,(31731/125000)⟩,
   ⟨areaIndex (1,5,8),true,(3823/31250)⟩, ⟨areaIndex (0,5,8),true,(67253/500000)⟩, ⟨areaIndex (0,2,5),true,(30867/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[42, 69, 43, 68, 44, 13, 31],⟨areaIndex (5,7,8),true,(64651/500000)⟩⟩, .regular ⟨.polynomial 24,[80, 3, 52, 86, 76, 69, 37],⟨areaIndex (1,4,7),true,(68991/500000)⟩⟩,
   .regular ⟨.polynomial 25,[75, 58, 44, 13, 5, 59, 23],⟨areaIndex (0,8,9),true,(147669/1000000)⟩⟩, .regular ⟨.polynomial 26,[60, 54, 46, 67, 3, 56, 27],⟨areaIndex (3,4,8),true,(33239/250000)⟩⟩,
   .regular ⟨.polynomial 27,[91, 53, 79, 72, 22, 56, 33],⟨areaIndex (0,3,7),true,(113973/1000000)⟩⟩, .regular ⟨.polynomial 28,[62, 54, 48, 67, 61, 55, 25],⟨areaIndex (3,5,7),true,(57911/250000)⟩⟩,
   .regular ⟨.polynomial 29,[78, 5, 68, 15, 74, 63, 28],⟨areaIndex (1,2,7),true,(48029/500000)⟩⟩, .regular ⟨.polynomial 30,[95, 50, 85, 72, 91, 8, 41],⟨areaIndex (1,3,8),true,(27901/200000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 51, 74, 64, 79, 55, 36],⟨areaIndex (2,4,8),true,(115849/1000000)⟩⟩, .regular ⟨.polynomial 32,[95, 51, 74, 82, 27, 8, 43],⟨areaIndex (1,7,8),true,(49119/500000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 52, 66, 83, 15, 9, 44],⟨areaIndex (2,7,8),true,(2763/25000)⟩⟩, .regular ⟨.polynomial 34,[80, 53, 20, 60, 3, 55, 33],⟨areaIndex (1,7,9),true,(69101/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(69101/500000)⟩, ⟨areaIndex (2,7,8),true,(2763/25000)⟩, ⟨areaIndex (1,7,8),true,(49119/500000)⟩,
   ⟨areaIndex (2,4,8),true,(115849/1000000)⟩, ⟨areaIndex (1,3,8),true,(27901/200000)⟩, ⟨areaIndex (1,2,7),true,(48029/500000)⟩,
   ⟨areaIndex (3,5,7),true,(57911/250000)⟩, ⟨areaIndex (0,3,7),true,(113973/1000000)⟩, ⟨areaIndex (3,4,8),true,(33239/250000)⟩,
   ⟨areaIndex (0,8,9),true,(147669/1000000)⟩, ⟨areaIndex (1,4,7),true,(68991/500000)⟩, ⟨areaIndex (5,7,8),true,(64651/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[75, 54, 69, 61, 73, 56, 34],⟨areaIndex (2,7,9),true,(169747/1000000)⟩⟩, .regular ⟨.polynomial 36,[91, 89, 9],⟨areaIndex (0,3,4),true,(79739/250000)⟩⟩,
   .regular ⟨.polynomial 37,[49, 17, 60],⟨areaIndex (0,4,7),false,(20643/31250)⟩⟩, .regular ⟨.polynomial 38,[25, 88, 14],⟨areaIndex (0,5,7),true,(44601/125000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 84, 78],⟨areaIndex (1,2,3),true,(141029/500000)⟩⟩, .regular ⟨.polynomial 40,[85, 5, 66],⟨areaIndex (1,3,9),true,(162101/500000)⟩⟩,
   .regular ⟨.polynomial 41,[84, 27, 24],⟨areaIndex (1,4,5),true,(336591/1000000)⟩⟩, .regular ⟨.polynomial 42,[28, 9, 18],⟨areaIndex (1,5,7),true,(87469/250000)⟩⟩,
   .regular ⟨.polynomial 43,[47, 46, 76],⟨areaIndex (3,5,9),false,(338519/500000)⟩⟩, .regular ⟨.polynomial 44,[12, 78, 27],⟨areaIndex (2,4,5),true,(41263/125000)⟩⟩,
   .regular ⟨.polynomial 45,[81, 9, 68],⟨areaIndex (2,4,9),true,(355747/1000000)⟩⟩, .regular ⟨.polynomial 46,[80, 12, 22],⟨areaIndex (2,5,7),true,(166411/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(166411/500000)⟩, ⟨areaIndex (2,4,9),true,(355747/1000000)⟩, ⟨areaIndex (2,4,5),true,(41263/125000)⟩,
   ⟨areaIndex (3,5,9),false,(338519/500000)⟩, ⟨areaIndex (1,5,7),true,(87469/250000)⟩, ⟨areaIndex (1,4,5),true,(336591/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(162101/500000)⟩, ⟨areaIndex (1,2,3),true,(141029/500000)⟩, ⟨areaIndex (0,5,7),true,(44601/125000)⟩,
   ⟨areaIndex (0,4,7),false,(20643/31250)⟩, ⟨areaIndex (0,3,4),true,(79739/250000)⟩, ⟨areaIndex (2,7,9),true,(169747/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[81, 48, 24],⟨areaIndex (5,8,9),false,(246651/500000)⟩⟩, .regular ⟨.polynomial 48,[24, 69, 67],⟨areaIndex (5,8,9),true,(157651/500000)⟩⟩,
   .regular ⟨.polynomial 49,[3],⟨areaIndex (2,4,5),false,(644253/1000000)⟩⟩, .regular ⟨.polynomial 50,[83],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 51 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [115, 13] ⟨areaIndex (0,1,7),true,(49421/500000)⟩, .support 52 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [77, 4] ⟨areaIndex (3,5,9),true,(144463/1000000)⟩,
   .regular ⟨.polynomial 53,[13],⟨areaIndex (1,2,5),true,(141029/500000)⟩⟩, .regular ⟨.polynomial 54,[84],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 54,[95],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[70, 41, 43, 111, 122, 16, 2],⟨areaIndex (1,2,8),true,(141869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[71, 42, 44, 112, 5, 102, 14],⟨areaIndex (1,7,8),true,(121827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[72, 43, 45, 113, 53, 17, 100],⟨areaIndex (1,8,9),true,(198989/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(198989/1000000)⟩, ⟨areaIndex (1,7,8),true,(121827/1000000)⟩, ⟨areaIndex (1,2,8),true,(141869/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(141029/500000)⟩,
   ⟨areaIndex (3,5,9),true,(144463/1000000)⟩, ⟨areaIndex (0,1,7),true,(49421/500000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(644253/1000000)⟩, ⟨areaIndex (5,8,9),true,(157651/500000)⟩, ⟨areaIndex (5,8,9),false,(246651/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[72, 85, 39, 31, 125, 19, 106],⟨areaIndex (1,2,7),true,(123397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[71, 81, 40, 21, 23, 90, 88],⟨areaIndex (3,4,7),true,(187/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[72, 12, 35, 48, 72],⟨areaIndex (0,5,8),false,(208583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[73, 13, 36, 49, 25, 92, 90],⟨areaIndex (3,4,8),true,(86973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[71, 89, 28, 108, 124, 118, 37],⟨areaIndex (0,7,8),true,(50111/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[72, 90, 29, 109, 107, 1, 86],⟨areaIndex (4,7,8),true,(16683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[72, 48, 51, 108, 25, 106, 105],⟨areaIndex (2,3,8),true,(202/625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[73, 49, 52, 109, 6, 102, 19],⟨areaIndex (2,7,8),true,(1531/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[74, 50, 53, 110, 112, 6, 38],⟨areaIndex (3,7,8),true,(110939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,5, false⟩,[73, 19, 9, 54, 26, 92],⟨areaIndex (4,5,8),true,(15541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[14, 54, 103, 3, 106, 102],⟨areaIndex (2,8,9),true,(51367/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[15, 55, 104, 4, 15],⟨areaIndex (3,5,8),false,(1227/2500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(1227/2500)⟩, ⟨areaIndex (2,8,9),true,(51367/200000)⟩, ⟨areaIndex (4,5,8),true,(15541/125000)⟩,
   ⟨areaIndex (3,7,8),true,(110939/1000000)⟩, ⟨areaIndex (2,7,8),true,(1531/12500)⟩, ⟨areaIndex (2,3,8),true,(202/625)⟩,
   ⟨areaIndex (4,7,8),true,(16683/125000)⟩, ⟨areaIndex (0,7,8),true,(50111/500000)⟩, ⟨areaIndex (3,4,8),true,(86973/500000)⟩,
   ⟨areaIndex (0,5,8),false,(208583/500000)⟩, ⟨areaIndex (3,4,7),true,(187/1600)⟩, ⟨areaIndex (1,2,7),true,(123397/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[16, 56, 105, 5, 21, 15],⟨areaIndex (4,5,8),false,(189999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[17, 57, 106, 6, 73, 19],⟨areaIndex (5,8,9),false,(418073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[23, 4, 107, 41, 139, 137, 136],⟨areaIndex (0,1,8),true,(119849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[76, 97, 38, 110, 140, 138, 69],⟨areaIndex (0,1,7),true,(28453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[76, 26, 5, 109, 35, 84, 34],⟨areaIndex (1,3,8),false,(335933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[77, 27, 6, 110, 22, 118],⟨areaIndex (1,5,8),true,(3837/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[78, 28, 7, 111, 124, 82],⟨areaIndex (1,8,9),false,(26941/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[79, 29, 8, 112, 23, 115],⟨areaIndex (2,3,8),false,(433261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[80, 30, 9, 113, 29, 33],⟨areaIndex (2,4,8),false,(137037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,5, false⟩,[81, 31, 10, 114, 81],⟨areaIndex (2,5,8),false,(227837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[82, 32, 11, 115, 82],⟨areaIndex (2,8,9),false,(48959/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[83, 33, 12, 116, 85, 38],⟨areaIndex (3,8,9),false,(123763/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(123763/250000)⟩, ⟨areaIndex (2,8,9),false,(48959/125000)⟩, ⟨areaIndex (2,5,8),false,(227837/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(137037/500000)⟩, ⟨areaIndex (2,3,8),false,(433261/1000000)⟩, ⟨areaIndex (1,8,9),false,(26941/62500)⟩,
   ⟨areaIndex (1,5,8),true,(3837/20000)⟩, ⟨areaIndex (1,3,8),false,(335933/1000000)⟩, ⟨areaIndex (0,1,7),true,(28453/200000)⟩,
   ⟨areaIndex (0,1,8),true,(119849/1000000)⟩, ⟨areaIndex (5,8,9),false,(418073/1000000)⟩, ⟨areaIndex (4,5,8),false,(189999/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[84, 34, 13, 117, 38, 107],⟨areaIndex (4,5,8),true,(142119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[1, 103, 110, 16, 87, 2],⟨areaIndex (2,7,9),false,(317621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[12, 104, 106, 61, 23, 96],⟨areaIndex (0,5,7),false,(145341/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[13, 105, 107, 62, 32, 29, 133],⟨areaIndex (1,2,7),true,(72963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,1,4, false⟩,[14, 106, 108, 63, 45, 130, 93],⟨areaIndex (1,4,7),false,(391651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,1,8, false⟩,[15, 107, 109, 64, 11, 10],⟨areaIndex (1,7,8),false,(49151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,1,9, false⟩,[16, 108, 110, 65, 131, 30],⟨areaIndex (1,7,9),true,(49661/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,5, false⟩,[17, 109, 111, 66, 9, 91],⟨areaIndex (2,5,7),false,(494749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,2,8, false⟩,[18, 110, 112, 67, 125, 9],⟨areaIndex (2,7,8),false,(19673/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[19, 111, 113, 68, 125, 22],⟨areaIndex (2,7,9),true,(26439/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,3,9, true⟩,[20, 112, 114, 69, 40, 118],⟨areaIndex (3,7,9),true,(94199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,4,5, true⟩,[21, 113, 115, 70, 22, 43],⟨areaIndex (4,5,7),false,(136291/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(136291/500000)⟩, ⟨areaIndex (3,7,9),true,(94199/1000000)⟩, ⟨areaIndex (2,7,9),true,(26439/125000)⟩,
   ⟨areaIndex (2,7,8),false,(19673/100000)⟩, ⟨areaIndex (2,5,7),false,(494749/1000000)⟩, ⟨areaIndex (1,7,9),true,(49661/250000)⟩,
   ⟨areaIndex (1,7,8),false,(49151/250000)⟩, ⟨areaIndex (1,4,7),false,(391651/1000000)⟩, ⟨areaIndex (1,2,7),true,(72963/500000)⟩,
   ⟨areaIndex (0,5,7),false,(145341/250000)⟩, ⟨areaIndex (2,7,9),false,(317621/1000000)⟩, ⟨areaIndex (4,5,8),true,(142119/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(5,8,9), 7,5,8, true⟩,[22, 114, 116, 71, 22],⟨areaIndex (5,7,8),false,(232073/1000000)⟩⟩, .regular ⟨.polynomial 55,[32, 115],⟨areaIndex (0,4,9),true,(87509/125000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 116],⟨areaIndex (0,5,9),true,(87509/125000)⟩⟩, .regular ⟨.polynomial 57,[30, 74],⟨areaIndex (2,3,5),true,(747091/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[32, 118],⟨areaIndex (2,5,9),true,(72233/100000)⟩⟩, .regular ⟨.polynomial 58,[26, 153, 143],⟨areaIndex (0,1,4),true,(305849/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[156, 154, 38],⟨areaIndex (0,3,4),true,(179973/500000)⟩⟩, .regular ⟨.polynomial 60,[16, 38, 78],⟨areaIndex (0,5,8),false,(2199/6250)⟩⟩,
   .regular ⟨.polynomial 61,[16, 148, 142],⟨areaIndex (1,2,3),true,(165963/500000)⟩⟩, .regular ⟨.polynomial 62,[149, 14, 10],⟨areaIndex (1,3,9),true,(385843/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[148, 28, 21],⟨areaIndex (1,4,5),true,(426969/1000000)⟩⟩, .regular ⟨.polynomial 64,[81, 16, 129],⟨areaIndex (1,4,9),true,(214813/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(214813/500000)⟩, ⟨areaIndex (1,4,5),true,(426969/1000000)⟩, ⟨areaIndex (1,3,9),true,(385843/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(165963/500000)⟩, ⟨areaIndex (0,5,8),false,(2199/6250)⟩, ⟨areaIndex (0,3,4),true,(179973/500000)⟩,
   ⟨areaIndex (0,1,4),true,(305849/1000000)⟩, ⟨areaIndex (2,5,9),true,(72233/100000)⟩, ⟨areaIndex (2,3,5),true,(747091/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(87509/125000)⟩, ⟨areaIndex (0,4,9),true,(87509/125000)⟩, ⟨areaIndex (5,7,8),false,(232073/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 65,[30, 49, 83],⟨areaIndex (1,5,7),true,(442979/1000000)⟩⟩, .regular ⟨.polynomial 66,[0, 18, 129],⟨areaIndex (1,5,9),true,(734623/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[148, 145, 48],⟨areaIndex (2,3,4),true,(2423/8000)⟩⟩, .regular ⟨.polynomial 68,[149, 43, 42],⟨areaIndex (2,3,8),true,(326419/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[145, 44, 87],⟨areaIndex (2,5,7),true,(172391/500000)⟩⟩, .regular ⟨.polynomial 70,[47, 135, 131],⟨areaIndex (4,8,9),true,(39933/125000)⟩⟩,
   .regular ⟨.polynomial 4,[179, 16, 12, 95, 129],⟨areaIndex (0,1,9),true,(123163/1000000)⟩⟩, .regular ⟨.polynomial 71,[10, 2, 60, 153, 59],⟨areaIndex (1,2,7),true,(155097/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 15, 152, 149, 60],⟨areaIndex (2,8,9),true,(134747/500000)⟩⟩, .regular ⟨.polynomial 72,[10, 144, 9, 146, 65],⟨areaIndex (1,3,4),true,(260337/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[180, 17, 19, 63, 122],⟨areaIndex (0,2,5),true,(11081/40000)⟩⟩, .regular ⟨.polynomial 12,[0, 69, 20, 152, 119],⟨areaIndex (0,5,8),true,(47643/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(47643/250000)⟩, ⟨areaIndex (0,2,5),true,(11081/40000)⟩, ⟨areaIndex (1,3,4),true,(260337/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(134747/500000)⟩, ⟨areaIndex (1,2,7),true,(155097/1000000)⟩, ⟨areaIndex (0,1,9),true,(123163/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(39933/125000)⟩, ⟨areaIndex (2,5,7),true,(172391/500000)⟩, ⟨areaIndex (2,3,8),true,(326419/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(2423/8000)⟩, ⟨areaIndex (1,5,9),true,(734623/1000000)⟩, ⟨areaIndex (1,5,7),true,(442979/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 13,[65, 70, 10, 153, 120],⟨areaIndex (1,5,8),true,(196573/1000000)⟩⟩, .regular ⟨.polynomial 73,[14, 67, 11, 150, 129],⟨areaIndex (4,5,9),true,(131291/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 72, 155, 68, 122],⟨areaIndex (3,5,8),true,(311253/1000000)⟩⟩, .regular ⟨.polynomial 74,[14, 141, 64, 143, 26],⟨areaIndex (1,7,9),true,(113169/500000)⟩⟩,
   .regular ⟨.polynomial 75,[162, 142, 30, 55, 31],⟨areaIndex (3,7,9),true,(81619/500000)⟩⟩, .regular ⟨.polynomial 76,[21, 48, 179, 4, 2],⟨areaIndex (0,1,8),false,(80251/250000)⟩⟩,
   .regular ⟨.polynomial 77,[6, 144, 61, 76, 29],⟨areaIndex (0,8,9),true,(212533/1000000)⟩⟩, .regular ⟨.polynomial 78,[69, 63, 169, 15, 46],⟨areaIndex (1,3,8),true,(200801/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[49, 47, 170, 11, 14],⟨areaIndex (1,2,8),false,(145679/500000)⟩⟩, .regular ⟨.polynomial 80,[171, 79, 8, 15, 50],⟨areaIndex (4,5,8),true,(21371/100000)⟩⟩,
   .regular ⟨.polynomial 81,[18, 148, 13, 61, 37],⟨areaIndex (3,8,9),true,(306279/1000000)⟩⟩, .regular ⟨.polynomial 19,[32, 149, 4, 151, 57],⟨areaIndex (0,7,9),true,(3172/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(3172/15625)⟩, ⟨areaIndex (3,8,9),true,(306279/1000000)⟩, ⟨areaIndex (4,5,8),true,(21371/100000)⟩,
   ⟨areaIndex (1,2,8),false,(145679/500000)⟩, ⟨areaIndex (1,3,8),true,(200801/1000000)⟩, ⟨areaIndex (0,8,9),true,(212533/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(80251/250000)⟩, ⟨areaIndex (3,7,9),true,(81619/500000)⟩, ⟨areaIndex (1,7,9),true,(113169/500000)⟩,
   ⟨areaIndex (3,5,8),true,(311253/1000000)⟩, ⟨areaIndex (4,5,9),true,(131291/1000000)⟩, ⟨areaIndex (1,5,8),true,(196573/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 82,[31, 150, 15, 152, 58],⟨areaIndex (2,7,9),true,(22063/100000)⟩⟩, .regular ⟨.polynomial 83,[28, 13, 33, 58, 78, 187, 141],⟨areaIndex (0,2,8),true,(90401/500000)⟩⟩,
   .regular ⟨.polynomial 84,[167, 28, 84, 29, 33, 6, 142],⟨areaIndex (2,8,9),true,(288419/1000000)⟩⟩, .regular ⟨.polynomial 84,[168, 29, 85, 30, 34, 7, 52],⟨areaIndex (1,3,5),true,(729143/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[154, 31, 1, 180, 3, 8, 143],⟨areaIndex (2,7,8),true,(144891/1000000)⟩⟩, .regular ⟨.polynomial 85,[155, 32, 2, 181, 4, 9, 44],⟨areaIndex (1,3,9),true,(10369/20000)⟩⟩,
   .regular ⟨.polynomial 23,[156, 2, 88, 182, 158, 10, 145],⟨areaIndex (5,7,8),true,(164513/1000000)⟩⟩, .regular ⟨.polynomial 24,[36, 15, 166, 63, 41, 183, 151],⟨areaIndex (1,4,7),true,(101511/500000)⟩⟩,
   .regular ⟨.polynomial 86,[169, 16, 18, 184, 167, 31, 51],⟨areaIndex (3,5,9),true,(190109/1000000)⟩⟩, .regular ⟨.polynomial 87,[42, 183, 43, 20, 89, 15, 62],⟨areaIndex (0,4,5),true,(48483/200000)⟩⟩,
   .regular ⟨.polynomial 88,[31, 21, 171, 84, 42, 184, 65],⟨areaIndex (2,4,5),true,(423329/1000000)⟩⟩, .regular ⟨.polynomial 89,[32, 33, 172, 189, 0, 5, 87],⟨areaIndex (1,4,9),true,(496827/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(496827/1000000)⟩, ⟨areaIndex (2,4,5),true,(423329/1000000)⟩, ⟨areaIndex (0,4,5),true,(48483/200000)⟩,
   ⟨areaIndex (3,5,9),true,(190109/1000000)⟩, ⟨areaIndex (1,4,7),true,(101511/500000)⟩, ⟨areaIndex (5,7,8),true,(164513/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(10369/20000)⟩, ⟨areaIndex (2,7,8),true,(144891/1000000)⟩, ⟨areaIndex (1,3,5),true,(729143/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(288419/1000000)⟩, ⟨areaIndex (0,2,8),true,(90401/500000)⟩, ⟨areaIndex (2,7,9),true,(22063/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 90,[14, 39, 23, 33, 186, 44, 64],⟨areaIndex (1,4,5),true,(92301/200000)⟩⟩, .regular ⟨.polynomial 91,[43, 178, 187, 26, 197, 90, 94],⟨areaIndex (0,1,8),true,(24971/200000)⟩⟩,
   .regular ⟨.polynomial 25,[81, 45, 164, 27, 14, 179, 54],⟨areaIndex (0,8,9),true,(236557/1000000)⟩⟩, .regular ⟨.polynomial 92,[29, 180, 83, 92, 189, 47, 96],⟨areaIndex (1,3,8),true,(11079/50000)⟩⟩,
   .regular ⟨.polynomial 93,[0, 47, 17, 93, 10, 181, 92],⟨areaIndex (1,8,9),true,(324871/1000000)⟩⟩, .regular ⟨.polynomial 94,[9, 182, 83, 94, 191, 36, 98],⟨areaIndex (1,7,8),true,(34377/250000)⟩⟩,
   .regular ⟨.polynomial 95,[192, 49, 36, 95, 6, 183, 71],⟨areaIndex (2,4,5),true,(47207/100000)⟩⟩, .regular ⟨.polynomial 96,[49, 18, 53, 35, 36, 186, 156],⟨areaIndex (0,2,7),true,(5341/25000)⟩⟩,
   .regular ⟨.polynomial 97,[32, 179, 102, 49, 5, 181, 162],⟨areaIndex (3,4,8),true,(544/3125)⟩⟩, .regular ⟨.polynomial 27,[51, 28, 55, 197, 38, 91, 158],⟨areaIndex (0,3,7),true,(73731/500000)⟩⟩,
   .regular ⟨.polynomial 28,[187, 29, 104, 192, 53, 85, 71],⟨areaIndex (3,5,7),true,(159111/500000)⟩⟩, .regular ⟨.polynomial 98,[193, 13, 1, 4, 3, 184, 59],⟨areaIndex (0,2,3),true,(410979/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(410979/1000000)⟩, ⟨areaIndex (3,5,7),true,(159111/500000)⟩, ⟨areaIndex (0,3,7),true,(73731/500000)⟩,
   ⟨areaIndex (3,4,8),true,(544/3125)⟩, ⟨areaIndex (0,2,7),true,(5341/25000)⟩, ⟨areaIndex (2,4,5),true,(47207/100000)⟩,
   ⟨areaIndex (1,7,8),true,(34377/250000)⟩, ⟨areaIndex (1,8,9),true,(324871/1000000)⟩, ⟨areaIndex (1,3,8),true,(11079/50000)⟩,
   ⟨areaIndex (0,8,9),true,(236557/1000000)⟩, ⟨areaIndex (0,1,8),true,(24971/200000)⟩, ⟨areaIndex (1,4,5),true,(92301/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 99,[194, 11, 200, 5, 40, 185, 60],⟨areaIndex (1,2,3),true,(74287/200000)⟩⟩, .regular ⟨.polynomial 100,[222, 4, 0, 209, 1, 199, 76],⟨areaIndex (0,1,3),true,(324561/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[1, 28, 58, 200, 103, 5, 166],⟨areaIndex (2,4,8),true,(49981/250000)⟩⟩, .regular ⟨.polynomial 102,[1, 20, 213, 50, 13, 4, 72],⟨areaIndex (1,3,8),true,(28881/125000)⟩⟩,
   .regular ⟨.polynomial 103,[225, 19, 3, 61, 2, 59, 164],⟨areaIndex (0,2,3),true,(268063/500000)⟩⟩, .regular ⟨.polynomial 104,[226, 22, 106, 96, 223, 24, 71],⟨areaIndex (0,2,5),true,(290141/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[107, 180, 61, 12, 208, 23, 166],⟨areaIndex (2,7,8),true,(147451/1000000)⟩⟩, .regular ⟨.polynomial 106,[2, 181, 217, 30, 29, 38, 83],⟨areaIndex (0,7,9),true,(115279/500000)⟩⟩,
   .regular ⟨.polynomial 107,[2, 182, 197, 0, 30, 184, 78],⟨areaIndex (0,5,8),true,(1027/5000)⟩⟩, .regular ⟨.polynomial 108,[8, 183, 5, 32, 107, 40, 85],⟨areaIndex (1,7,9),true,(250837/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[111, 184, 199, 0, 108, 186, 80],⟨areaIndex (1,5,8),true,(49393/250000)⟩⟩, .regular ⟨.polynomial 110,[56, 187, 196, 34, 16, 42, 111],⟨areaIndex (4,7,9),true,(138639/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(138639/1000000)⟩, ⟨areaIndex (1,5,8),true,(49393/250000)⟩, ⟨areaIndex (1,7,9),true,(250837/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1027/5000)⟩, ⟨areaIndex (0,7,9),true,(115279/500000)⟩, ⟨areaIndex (2,7,8),true,(147451/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(290141/1000000)⟩, ⟨areaIndex (0,2,3),true,(268063/500000)⟩, ⟨areaIndex (1,3,8),true,(28881/125000)⟩,
   ⟨areaIndex (2,4,8),true,(49981/250000)⟩, ⟨areaIndex (0,1,3),true,(324561/1000000)⟩, ⟨areaIndex (1,2,3),true,(74287/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[68, 186, 201, 43, 56, 188, 96],⟨areaIndex (2,7,9),true,(234347/1000000)⟩⟩, .regular ⟨.polynomial 111,[18, 187, 202, 1, 10, 189, 83],⟨areaIndex (4,5,8),true,(118677/500000)⟩⟩,
   .regular ⟨.polynomial 112,[13, 188, 208, 21, 214, 35, 86],⟨areaIndex (1,2,7),true,(184989/1000000)⟩⟩, .regular ⟨.polynomial 113,[73, 181, 119],⟨areaIndex (0,4,5),false,(97213/200000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 107, 33],⟨areaIndex (0,5,7),true,(94027/200000)⟩⟩, .regular ⟨.polynomial 114,[44, 13, 93],⟨areaIndex (1,2,3),false,(493571/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[216, 7, 4],⟨areaIndex (1,4,5),true,(263963/500000)⟩⟩, .regular ⟨.polynomial 44,[16, 208, 5],⟨areaIndex (2,4,5),true,(265139/500000)⟩⟩,
   .regular ⟨.polynomial 46,[209, 13, 37],⟨areaIndex (2,5,7),true,(101241/250000)⟩⟩, .regular ⟨.polynomial 115,[0, 8, 197],⟨areaIndex (2,5,9),true,(732311/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0],⟨areaIndex (4,5,9),false,(267689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[189, 199, 15, 6, 7, 0],⟨areaIndex (4,5,7),false,(242089/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(242089/1000000)⟩, ⟨areaIndex (4,5,9),false,(267689/1000000)⟩, ⟨areaIndex (2,5,9),true,(732311/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(101241/250000)⟩, ⟨areaIndex (2,4,5),true,(265139/500000)⟩, ⟨areaIndex (1,4,5),true,(263963/500000)⟩,
   ⟨areaIndex (1,2,3),false,(493571/1000000)⟩, ⟨areaIndex (0,5,7),true,(94027/200000)⟩, ⟨areaIndex (0,4,5),false,(97213/200000)⟩,
   ⟨areaIndex (1,2,7),true,(184989/1000000)⟩, ⟨areaIndex (4,5,8),true,(118677/500000)⟩, ⟨areaIndex (2,7,9),true,(234347/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[6, 218, 224, 9, 5, 4, 209],⟨areaIndex (4,5,7),true,(257343/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(257343/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (4,5,7)) (low := (257343/1000000))
    (high := (242089/1000000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmppppStage0
