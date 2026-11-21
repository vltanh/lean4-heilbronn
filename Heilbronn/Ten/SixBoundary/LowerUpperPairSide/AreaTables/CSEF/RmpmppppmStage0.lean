module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(33361/50000)), ((105659/1000000),(147501/500000)), ((206633/500000),(881867/1000000)), ((606037/1000000),(907/1000)), ((105659/1000000),(147501/500000)), ((24549/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35631/100000),(107493/125000)), ((119811/1000000),(618927/1000000)), ((68421/250000),(93181/125000)), ((345877/1000000),(216919/250000)), ((308151/500000),(1)), ((119813/1000000),(46781/62500))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(33248751739/62500000000)⟩, ⟨areaIndex (3,5,9),false,(411435457/500000000)⟩, ⟨areaIndex (2,8,9),false,(76696447357/125000000000)⟩,
   ⟨areaIndex (2,4,9),false,(51061038067/62500000000)⟩, ⟨areaIndex (2,3,9),false,(230934688629/500000000000)⟩, ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,4,5),false,(147501/500000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,9),false,(2269486653/3906250000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,4),false,(414407423533/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(18448889489/25000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(38216064039/62500000000)⟩, ⟨areaIndex (1,3,4),true,(352499/500000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(10401222873/50000000000)⟩, ⟨areaIndex (0,2,3),true,(80187918529/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(85592576467/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (33248751739/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (411435457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (76696447357/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (51061038067/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (230934688629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (147501/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (2269486653/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (414407423533/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (18448889489/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38216064039/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (352499/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (10401222873/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (80187918529/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (85592576467/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 5 2 3 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 1 3 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 7 2 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,5,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,2,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,3,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,9) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (3,5,9) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (4,7,9) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 5 0 2 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 3 5 2 4 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 8 1 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 8 1 2 4 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,5,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,4,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,7,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 7 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 8 9 0 2 4 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,2,7,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,3,4,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation52 : Relation := .fan (0,2,9) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 8 1 2 4 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 9 1 2 3 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,3,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,2,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (3,5,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (4,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 8 0 1 2 4

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 7 9 0 1 2 4

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (2,5,9) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 4 8 1 5 7 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 8 9 1 2 4 5

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 1 7 2 4 5 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 7 8 1 2 3 4

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (2,7,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 37, 34],⟨areaIndex (3,4,7),false,(339867/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 35, 31],⟨areaIndex (4,7,9),false,(630977/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 44, 58, 48, 18],⟨areaIndex (1,2,5),true,(56109/500000)⟩⟩, .regular ⟨.polynomial 3,[62, 35, 57, 47, 18],⟨areaIndex (1,2,4),true,(176629/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 34, 36, 35, 6],⟨areaIndex (2,4,7),true,(59643/500000)⟩⟩, .regular ⟨.polynomial 5,[60, 31, 56, 40, 10],⟨areaIndex (0,3,9),true,(2401/20000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 32, 48, 41, 11],⟨areaIndex (1,3,9),true,(14009/100000)⟩⟩, .regular ⟨.polynomial 7,[46, 34, 43, 36, 12],⟨areaIndex (3,4,8),true,(18821/200000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 29, 57, 40, 21],⟨areaIndex (2,4,5),true,(69633/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 27, 41, 29, 7],⟨areaIndex (2,4,8),true,(11987/100000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 48, 61, 7, 19],⟨areaIndex (0,2,5),true,(48401/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 8, 1, 53, 47, 52, 17],⟨areaIndex (1,5,8),true,(130911/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(130911/1000000)⟩, ⟨areaIndex (0,2,5),true,(48401/500000)⟩, ⟨areaIndex (2,4,8),true,(11987/100000)⟩,
   ⟨areaIndex (2,4,5),true,(69633/500000)⟩, ⟨areaIndex (3,4,8),true,(18821/200000)⟩, ⟨areaIndex (1,3,9),true,(14009/100000)⟩,
   ⟨areaIndex (0,3,9),true,(2401/20000)⟩, ⟨areaIndex (2,4,7),true,(59643/500000)⟩, ⟨areaIndex (1,2,4),true,(176629/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(56109/500000)⟩, ⟨areaIndex (4,7,9),false,(630977/1000000)⟩, ⟨areaIndex (3,4,7),false,(339867/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37, 8, 52, 51, 5, 7, 15],⟨areaIndex (1,3,7),true,(119561/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 33, 40, 8, 49, 36, 12],⟨areaIndex (2,5,8),true,(37361/250000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 1, 51],⟨areaIndex (1,2,3),true,(305561/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 22, 36],⟨areaIndex (1,5,9),false,(910343/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 19, 34],⟨areaIndex (2,8,9),false,(604107/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(305561/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[58],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[11],⟨areaIndex (2,3,4),false,(430367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[35, 13, 69, 71, 79, 64],⟨areaIndex (1,3,8),true,(98543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[36, 14, 70, 72, 69, 47, 41],⟨areaIndex (7,8,9),true,(11387/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[34, 53, 63, 68, 81, 78, 17],⟨areaIndex (0,3,7),true,(80181/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(80181/500000)⟩, ⟨areaIndex (7,8,9),true,(11387/100000)⟩, ⟨areaIndex (1,3,8),true,(98543/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(430367/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(305561/1000000)⟩, ⟨areaIndex (2,8,9),false,(604107/1000000)⟩, ⟨areaIndex (1,5,9),false,(910343/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(305561/1000000)⟩, ⟨areaIndex (2,5,8),true,(37361/250000)⟩, ⟨areaIndex (1,3,7),true,(119561/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[35, 54, 64, 69, 67, 63, 52],⟨areaIndex (3,4,7),true,(287167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[36, 55, 65, 70, 3, 61, 49],⟨areaIndex (3,7,8),true,(6183/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[37, 56, 66, 71, 14, 12, 43],⟨areaIndex (5,7,8),true,(108103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[6, 2, 22, 64, 6],⟨areaIndex (3,4,7),false,(10132/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 3, 23, 65, 9, 57],⟨areaIndex (3,5,7),false,(134651/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[8, 4, 24, 66, 32, 57],⟨areaIndex (4,7,9),false,(120519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[9, 22, 20, 66, 89, 88, 87],⟨areaIndex (0,1,8),true,(107991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[10, 23, 21, 67, 20, 82, 80],⟨areaIndex (0,5,8),true,(59659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[11, 24, 22, 68, 14, 74, 73],⟨areaIndex (1,5,8),true,(98977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 25, 23, 69, 12],⟨areaIndex (2,3,8),false,(646759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[15, 61, 20, 70, 15],⟨areaIndex (2,5,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[16, 62, 21, 71, 74, 64],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(99767/1000000)⟩, ⟨areaIndex (2,5,8),false,(107/200)⟩, ⟨areaIndex (2,3,8),false,(646759/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(98977/500000)⟩, ⟨areaIndex (0,5,8),true,(59659/500000)⟩, ⟨areaIndex (0,1,8),true,(107991/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(120519/200000)⟩, ⟨areaIndex (3,5,7),false,(134651/200000)⟩, ⟨areaIndex (3,4,7),false,(10132/15625)⟩,
   ⟨areaIndex (5,7,8),true,(108103/1000000)⟩, ⟨areaIndex (3,7,8),true,(6183/50000)⟩, ⟨areaIndex (3,4,7),true,(287167/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[17, 63, 22, 72, 71, 62],⟨areaIndex (3,8,9),true,(47679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[3, 11, 68, 74, 96, 95, 6],⟨areaIndex (0,1,7),true,(53199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 12, 69, 75, 27, 89, 6],⟨areaIndex (0,5,7),true,(63119/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 13, 70, 76, 21, 81, 6],⟨areaIndex (1,5,7),true,(277987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[23, 17, 70, 71, 30, 72],⟨areaIndex (2,4,7),true,(31323/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[13, 61, 15, 5, 99, 98, 3],⟨areaIndex (0,1,8),true,(11517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[14, 62, 16, 6, 93, 91, 3],⟨areaIndex (0,5,8),true,(124789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[15, 63, 17, 7, 85, 84, 3],⟨areaIndex (1,5,8),true,(204713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[45, 61, 7, 71, 29, 26, 88],⟨areaIndex (1,2,8),true,(285079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[15, 22, 63, 65, 4, 77],⟨areaIndex (2,4,8),true,(126443/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[77, 19],⟨areaIndex (2,3,5),true,(707953/1000000)⟩⟩, .regular ⟨.polynomial 21,[100, 23, 84],⟨areaIndex (0,2,3),true,(173181/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(173181/500000)⟩, ⟨areaIndex (2,3,5),true,(707953/1000000)⟩, ⟨areaIndex (2,4,8),true,(126443/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(285079/1000000)⟩, ⟨areaIndex (1,5,8),true,(204713/1000000)⟩, ⟨areaIndex (0,5,8),true,(124789/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(11517/100000)⟩, ⟨areaIndex (2,4,7),true,(31323/250000)⟩, ⟨areaIndex (1,5,7),true,(277987/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(63119/500000)⟩, ⟨areaIndex (0,1,7),true,(53199/500000)⟩, ⟨areaIndex (3,8,9),true,(47679/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 22,[98, 5, 75],⟨areaIndex (0,3,5),true,(310789/1000000)⟩⟩, .regular ⟨.polynomial 23,[86, 80, 23],⟨areaIndex (2,3,8),true,(15483/50000)⟩⟩,
   .regular ⟨.polynomial 24,[53, 4, 68],⟨areaIndex (2,8,9),false,(298767/500000)⟩⟩, .regular ⟨.polynomial 25,[82, 81, 28],⟨areaIndex (2,8,9),true,(29987/100000)⟩⟩,
   .regular ⟨.polynomial 26,[79, 15, 69],⟨areaIndex (3,5,9),true,(140679/500000)⟩⟩, .regular ⟨.polynomial 27,[73, 71, 30],⟨areaIndex (4,7,9),true,(29987/100000)⟩⟩,
   .regular ⟨.polynomial 28,[39, 45, 36, 93, 35],⟨areaIndex (1,2,4),true,(3509/12500)⟩⟩, .regular ⟨.polynomial 4,[9, 85, 87, 86, 4],⟨areaIndex (2,4,7),true,(127693/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 3, 7, 91, 37],⟨areaIndex (0,3,9),true,(139311/1000000)⟩⟩, .regular ⟨.polynomial 6,[42, 4, 99, 92, 38],⟨areaIndex (1,3,9),true,(157483/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[97, 85, 8, 87, 39],⟨areaIndex (3,4,8),true,(102911/1000000)⟩⟩, .regular ⟨.polynomial 29,[113, 81, 108, 13, 39],⟨areaIndex (0,4,8),true,(101651/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(101651/1000000)⟩, ⟨areaIndex (3,4,8),true,(102911/1000000)⟩, ⟨areaIndex (1,3,9),true,(157483/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(139311/1000000)⟩, ⟨areaIndex (2,4,7),true,(127693/1000000)⟩, ⟨areaIndex (1,2,4),true,(3509/12500)⟩,
   ⟨areaIndex (4,7,9),true,(29987/100000)⟩, ⟨areaIndex (3,5,9),true,(140679/500000)⟩, ⟨areaIndex (2,8,9),true,(29987/100000)⟩,
   ⟨areaIndex (2,8,9),false,(298767/500000)⟩, ⟨areaIndex (2,3,8),true,(15483/50000)⟩, ⟨areaIndex (0,3,5),true,(310789/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[114, 81, 109, 92, 40],⟨areaIndex (0,4,9),true,(40059/100000)⟩⟩, .regular ⟨.polynomial 8,[74, 41, 110, 93, 82],⟨areaIndex (0,2,4),false,(183509/250000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 83, 103, 94, 69],⟨areaIndex (2,4,5),true,(42391/250000)⟩⟩, .regular ⟨.polynomial 30,[70, 43, 104, 95, 84],⟨areaIndex (1,2,4),false,(718069/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[71, 44, 9, 85, 96],⟨areaIndex (1,4,5),false,(281481/1000000)⟩⟩, .regular ⟨.polynomial 10,[121, 18, 16, 47, 74],⟨areaIndex (0,2,5),true,(203/1250)⟩⟩,
   .regular ⟨.polynomial 31,[16, 83, 14, 93, 31],⟨areaIndex (3,8,9),true,(21191/200000)⟩⟩, .regular ⟨.polynomial 32,[99, 123, 6, 49, 119, 108, 51],⟨areaIndex (0,2,4),true,(11887/50000)⟩⟩,
   .regular ⟨.polynomial 12,[93, 13, 108, 107, 10, 12, 71],⟨areaIndex (1,3,7),true,(135571/1000000)⟩⟩, .regular ⟨.polynomial 33,[13, 96, 89, 22, 100, 98, 40],⟨areaIndex (2,4,8),true,(64139/500000)⟩⟩,
   .regular ⟨.polynomial 34,[55, 92, 112, 0, 52, 11, 51],⟨areaIndex (1,4,8),true,(152479/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 88, 103, 27, 115, 93, 78],⟨areaIndex (2,5,8),true,(217059/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(217059/1000000)⟩, ⟨areaIndex (1,4,8),true,(152479/1000000)⟩, ⟨areaIndex (2,4,8),true,(64139/500000)⟩,
   ⟨areaIndex (1,3,7),true,(135571/1000000)⟩, ⟨areaIndex (0,2,4),true,(11887/50000)⟩, ⟨areaIndex (3,8,9),true,(21191/200000)⟩,
   ⟨areaIndex (0,2,5),true,(203/1250)⟩, ⟨areaIndex (1,4,5),false,(281481/1000000)⟩, ⟨areaIndex (1,2,4),false,(718069/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(42391/250000)⟩, ⟨areaIndex (0,2,4),false,(183509/250000)⟩, ⟨areaIndex (0,4,9),true,(40059/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[117, 3, 109],⟨areaIndex (1,2,3),true,(321571/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 80, 94],⟨areaIndex (1,5,9),false,(448411/500000)⟩⟩,
   .regular ⟨.polynomial 36,[55, 24, 101],⟨areaIndex (2,5,8),false,(25217/50000)⟩⟩, .regular ⟨.polynomial 36,[56, 3, 102],⟨areaIndex (2,3,8),false,(596941/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[56, 79, 97],⟨areaIndex (2,5,9),false,(843977/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 80, 95],⟨areaIndex (2,8,9),false,(595699/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 52, 98],⟨areaIndex (3,4,7),true,(319571/1000000)⟩⟩, .regular ⟨.polynomial 39,[106, 12, 96],⟨areaIndex (3,5,9),true,(58391/200000)⟩⟩,
   .regular ⟨.polynomial 17,[7],⟨areaIndex (1,2,5),true,(321571/1000000)⟩⟩, .regular ⟨.polynomial 19,[18],⟨areaIndex (2,3,4),false,(207609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[96, 23, 22, 132, 140, 125],⟨areaIndex (1,3,8),true,(50181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[94, 113, 123, 128, 141, 35, 26],⟨areaIndex (0,3,7),true,(44389/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(44389/250000)⟩, ⟨areaIndex (1,3,8),true,(50181/500000)⟩, ⟨areaIndex (2,3,4),false,(207609/250000)⟩,
   ⟨areaIndex (1,2,5),true,(321571/1000000)⟩, ⟨areaIndex (3,5,9),true,(58391/200000)⟩, ⟨areaIndex (3,4,7),true,(319571/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(595699/1000000)⟩, ⟨areaIndex (2,5,9),false,(843977/1000000)⟩, ⟨areaIndex (2,3,8),false,(596941/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(25217/50000)⟩, ⟨areaIndex (1,5,9),false,(448411/500000)⟩, ⟨areaIndex (1,2,3),true,(321571/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[95, 114, 124, 129, 1, 34, 17],⟨areaIndex (3,7,8),true,(3369/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[96, 115, 125, 130, 41, 13, 102],⟨areaIndex (5,7,8),true,(6537/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[96, 27, 15, 3, 126, 111, 32],⟨areaIndex (7,8,9),true,(58107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[5, 8, 31, 124, 5],⟨areaIndex (3,4,7),false,(609743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 9, 32, 125, 69, 117],⟨areaIndex (3,5,7),false,(131109/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[7, 10, 33, 126, 92, 117],⟨areaIndex (4,7,9),false,(585561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[8, 31, 20, 40, 24, 41, 139],⟨areaIndex (0,5,8),true,(67621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[9, 32, 21, 41, 10, 133, 132],⟨areaIndex (1,5,8),true,(105273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[73, 119, 20, 42, 127, 12],⟨areaIndex (3,8,9),true,(27303/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[17, 8, 124, 130, 152, 151, 51],⟨areaIndex (0,1,7),true,(54317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[18, 9, 125, 131, 28, 45, 3],⟨areaIndex (0,5,7),true,(84361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[19, 10, 126, 132, 22, 50],⟨areaIndex (1,2,7),true,(5907/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(5907/62500)⟩, ⟨areaIndex (0,5,7),true,(84361/500000)⟩, ⟨areaIndex (0,1,7),true,(54317/500000)⟩,
   ⟨areaIndex (3,8,9),true,(27303/250000)⟩, ⟨areaIndex (1,5,8),true,(105273/500000)⟩, ⟨areaIndex (0,5,8),true,(67621/500000)⟩,
   ⟨areaIndex (4,7,9),false,(585561/1000000)⟩, ⟨areaIndex (3,5,7),false,(131109/200000)⟩, ⟨areaIndex (3,4,7),false,(609743/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(58107/500000)⟩, ⟨areaIndex (5,7,8),true,(6537/50000)⟩, ⟨areaIndex (3,7,8),true,(3369/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[20, 11, 127, 133, 15, 138, 4],⟨areaIndex (1,5,7),true,(298069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[21, 12, 128, 134, 50, 25],⟨areaIndex (2,5,7),true,(144111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[20, 11, 128, 129, 28, 130],⟨areaIndex (2,4,7),true,(128373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[11, 119, 14, 40, 157, 156, 5],⟨areaIndex (0,1,8),true,(23231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[12, 120, 15, 41, 51, 149, 5],⟨areaIndex (0,5,8),true,(69499/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[13, 121, 16, 42, 143, 142, 4],⟨areaIndex (1,5,8),true,(215279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[14, 122, 17, 43, 55, 39, 4],⟨areaIndex (2,5,8),true,(47147/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[104, 120, 10, 130, 30, 22, 147],⟨areaIndex (1,2,8),true,(289461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[14, 17, 122, 124, 5, 136],⟨areaIndex (2,4,8),true,(13061/100000)⟩⟩, .regular ⟨.polynomial 20,[136, 19],⟨areaIndex (2,3,5),true,(73059/100000)⟩⟩,
   .regular ⟨.polynomial 21,[159, 22, 143],⟨areaIndex (0,2,3),true,(90889/250000)⟩⟩, .regular ⟨.polynomial 22,[157, 6, 134],⟨areaIndex (0,3,5),true,(162499/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(162499/500000)⟩, ⟨areaIndex (0,2,3),true,(90889/250000)⟩, ⟨areaIndex (2,3,5),true,(73059/100000)⟩,
   ⟨areaIndex (2,4,8),true,(13061/100000)⟩, ⟨areaIndex (1,2,8),true,(289461/1000000)⟩, ⟨areaIndex (2,5,8),true,(47147/200000)⟩,
   ⟨areaIndex (1,5,8),true,(215279/1000000)⟩, ⟨areaIndex (0,5,8),true,(69499/500000)⟩, ⟨areaIndex (0,1,8),true,(23231/200000)⟩,
   ⟨areaIndex (2,4,7),true,(128373/1000000)⟩, ⟨areaIndex (2,5,7),true,(144111/1000000)⟩, ⟨areaIndex (1,5,7),true,(298069/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[12, 39, 145],⟨areaIndex (1,2,3),true,(323083/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 149, 139],⟨areaIndex (1,2,9),true,(4383/15625)⟩⟩,
   .regular ⟨.polynomial 42,[91, 7, 137],⟨areaIndex (2,3,8),false,(115653/200000)⟩⟩, .regular ⟨.polynomial 23,[148, 142, 26],⟨areaIndex (2,3,8),true,(8019/25000)⟩⟩,
   .regular ⟨.polynomial 25,[143, 142, 25],⟨areaIndex (2,8,9),true,(151107/500000)⟩⟩, .regular ⟨.polynomial 26,[140, 20, 130],⟨areaIndex (3,5,9),true,(73803/250000)⟩⟩,
   .regular ⟨.polynomial 27,[134, 132, 27],⟨areaIndex (4,7,9),true,(151107/500000)⟩⟩, .regular ⟨.polynomial 43,[6, 146, 11, 152, 4],⟨areaIndex (1,2,7),true,(6157/62500)⟩⟩,
   .regular ⟨.polynomial 44,[35, 148, 6, 53, 39],⟨areaIndex (1,2,4),true,(20049/62500)⟩⟩, .regular ⟨.polynomial 45,[156, 148, 154, 12, 6],⟨areaIndex (2,4,7),true,(66309/500000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 4, 10, 153, 99],⟨areaIndex (0,3,9),true,(75827/500000)⟩⟩, .regular ⟨.polynomial 7,[158, 146, 7, 148, 100],⟨areaIndex (3,4,8),true,(104049/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(104049/1000000)⟩, ⟨areaIndex (0,3,9),true,(75827/500000)⟩, ⟨areaIndex (2,4,7),true,(66309/500000)⟩,
   ⟨areaIndex (1,2,4),true,(20049/62500)⟩, ⟨areaIndex (1,2,7),true,(6157/62500)⟩, ⟨areaIndex (4,7,9),true,(151107/500000)⟩,
   ⟨areaIndex (3,5,9),true,(73803/250000)⟩, ⟨areaIndex (2,8,9),true,(151107/500000)⟩, ⟨areaIndex (2,3,8),true,(8019/25000)⟩,
   ⟨areaIndex (2,3,8),false,(115653/200000)⟩, ⟨areaIndex (1,2,9),true,(4383/15625)⟩, ⟨areaIndex (1,2,3),true,(323083/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[52, 141, 169, 152, 100],⟨areaIndex (0,4,9),true,(106921/250000)⟩⟩, .regular ⟨.polynomial 30,[4, 142, 162, 153, 128],⟨areaIndex (2,4,5),true,(91031/500000)⟩⟩,
   .regular ⟨.polynomial 30,[129, 102, 5, 143, 154],⟨areaIndex (1,4,5),false,(2123/8000)⟩⟩, .regular ⟨.polynomial 46,[179, 1, 172, 42, 0],⟨areaIndex (0,2,5),true,(11031/62500)⟩⟩,
   .regular ⟨.polynomial 31,[12, 141, 11, 151, 49],⟨areaIndex (3,8,9),true,(28719/250000)⟩⟩, .regular ⟨.polynomial 32,[157, 181, 4, 44, 177, 166, 51],⟨areaIndex (0,2,4),true,(258191/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 166, 12, 10, 161, 29, 49],⟨areaIndex (1,3,7),true,(4619/31250)⟩⟩, .regular ⟨.polynomial 33,[9, 154, 147, 21, 158, 156, 38],⟨areaIndex (2,4,8),true,(67827/500000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 150, 170, 0, 47, 8, 109],⟨areaIndex (1,4,8),true,(161469/1000000)⟩⟩, .regular ⟨.polynomial 48,[3, 146, 178, 16, 5, 147, 109],⟨areaIndex (0,8,9),true,(5599/25000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 3, 167],⟨areaIndex (1,2,3),true,(8483/25000)⟩⟩, .regular ⟨.polynomial 49,[15, 171, 161],⟨areaIndex (1,2,9),true,(8891/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(8891/31250)⟩, ⟨areaIndex (1,2,3),true,(8483/25000)⟩, ⟨areaIndex (0,8,9),true,(5599/25000)⟩,
   ⟨areaIndex (1,4,8),true,(161469/1000000)⟩, ⟨areaIndex (2,4,8),true,(67827/500000)⟩, ⟨areaIndex (1,3,7),true,(4619/31250)⟩,
   ⟨areaIndex (0,2,4),true,(258191/1000000)⟩, ⟨areaIndex (3,8,9),true,(28719/250000)⟩, ⟨areaIndex (0,2,5),true,(11031/62500)⟩,
   ⟨areaIndex (1,4,5),false,(2123/8000)⟩, ⟨areaIndex (2,4,5),true,(91031/500000)⟩, ⟨areaIndex (0,4,9),true,(106921/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[9, 139, 153],⟨areaIndex (1,5,9),false,(220179/250000)⟩⟩, .regular ⟨.polynomial 50,[51, 137, 165],⟨areaIndex (3,4,9),false,(299153/500000)⟩⟩,
   .regular ⟨.polynomial 36,[115, 22, 161],⟨areaIndex (2,5,8),false,(12331/25000)⟩⟩, .regular ⟨.polynomial 38,[15, 50, 155],⟨areaIndex (3,4,7),true,(331809/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[163, 11, 153],⟨areaIndex (3,5,9),true,(75219/250000)⟩⟩, .support 51 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [25, 149] ⟨areaIndex (1,3,8),true,(103157/1000000)⟩,
   .regular ⟨.polynomial 17,[7],⟨areaIndex (1,2,5),true,(8483/25000)⟩⟩, .regular ⟨.polynomial 18,[33],⟨areaIndex (3,4,5),false,(26941/100000)⟩⟩,
   .regular ⟨.polynomial 19,[18],⟨areaIndex (2,3,4),false,(408969/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[152, 171, 181, 25, 199, 34, 22],⟨areaIndex (0,3,7),true,(188699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[153, 172, 182, 26, 4, 30, 17],⟨areaIndex (3,7,8),true,(17497/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[154, 173, 183, 27, 41, 40, 160],⟨areaIndex (5,7,8),true,(135421/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(135421/1000000)⟩, ⟨areaIndex (3,7,8),true,(17497/125000)⟩, ⟨areaIndex (0,3,7),true,(188699/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(408969/500000)⟩, ⟨areaIndex (3,4,5),false,(26941/100000)⟩, ⟨areaIndex (1,2,5),true,(8483/25000)⟩,
   ⟨areaIndex (1,3,8),true,(103157/1000000)⟩, ⟨areaIndex (3,5,9),true,(75219/250000)⟩, ⟨areaIndex (3,4,7),true,(331809/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(12331/25000)⟩, ⟨areaIndex (3,4,9),false,(299153/500000)⟩, ⟨areaIndex (1,5,9),false,(220179/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[154, 24, 15, 6, 184, 169, 29],⟨areaIndex (7,8,9),true,(117131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[4, 9, 27, 182, 180, 177],⟨areaIndex (2,7,9),true,(46993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[5, 10, 28, 183, 5],⟨areaIndex (3,4,7),false,(1851/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 11, 29, 184, 128, 176],⟨areaIndex (3,5,7),false,(323121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[7, 28, 20, 36, 24, 40, 197],⟨areaIndex (0,5,8),true,(71049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[8, 29, 21, 37, 10, 191, 190],⟨areaIndex (1,5,8),true,(54817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 30, 22, 38, 9],⟨areaIndex (2,3,8),false,(115647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[10, 31, 23, 39, 155, 17],⟨areaIndex (3,8,9),false,(240861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[11, 32, 24, 40, 132, 12],⟨areaIndex (4,5,8),false,(44983/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[134, 180, 50, 41, 188, 16],⟨areaIndex (3,8,9),true,(5797/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[3, 11, 185, 191, 213, 212, 54],⟨areaIndex (0,1,7),true,(54649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 12, 186, 192, 31, 47, 6],⟨areaIndex (0,5,7),true,(179841/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(179841/1000000)⟩, ⟨areaIndex (0,1,7),true,(54649/500000)⟩, ⟨areaIndex (3,8,9),true,(5797/50000)⟩,
   ⟨areaIndex (4,5,8),false,(44983/250000)⟩, ⟨areaIndex (3,8,9),false,(240861/500000)⟩, ⟨areaIndex (2,3,8),false,(115647/200000)⟩,
   ⟨areaIndex (1,5,8),true,(54817/250000)⟩, ⟨areaIndex (0,5,8),true,(71049/500000)⟩, ⟨areaIndex (3,5,7),false,(323121/500000)⟩,
   ⟨areaIndex (3,4,7),false,(1851/3125)⟩, ⟨areaIndex (2,7,9),true,(46993/500000)⟩, ⟨areaIndex (7,8,9),true,(117131/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[5, 13, 187, 193, 25, 52],⟨areaIndex (1,2,7),true,(101129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[6, 14, 188, 194, 18, 199, 7],⟨areaIndex (1,5,7),true,(155703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[7, 15, 189, 195, 52, 55],⟨areaIndex (2,5,7),true,(77709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[8, 16, 190, 196, 163, 7],⟨areaIndex (3,7,9),false,(399439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[13, 180, 17, 40, 218, 217, 5],⟨areaIndex (0,1,8),true,(58293/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[14, 181, 18, 41, 53, 210, 5],⟨areaIndex (0,5,8),true,(3617/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[15, 182, 19, 42, 204, 203, 4],⟨areaIndex (1,5,8),true,(6913/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[16, 183, 20, 43, 57, 41, 4],⟨areaIndex (2,5,8),true,(126011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, false⟩,[17, 184, 21, 44, 30, 4],⟨areaIndex (3,8,9),false,(469433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[166, 182, 11, 192, 58, 41, 217],⟨areaIndex (0,2,8),true,(104611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[166, 183, 184, 188, 49, 27, 34],⟨areaIndex (1,2,8),true,(150217/500000)⟩⟩, .regular ⟨.polynomial 20,[198, 23],⟨areaIndex (2,3,5),true,(735271/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(735271/1000000)⟩, ⟨areaIndex (1,2,8),true,(150217/500000)⟩, ⟨areaIndex (0,2,8),true,(104611/500000)⟩,
   ⟨areaIndex (3,8,9),false,(469433/1000000)⟩, ⟨areaIndex (2,5,8),true,(126011/500000)⟩, ⟨areaIndex (1,5,8),true,(6913/31250)⟩,
   ⟨areaIndex (0,5,8),true,(3617/25000)⟩, ⟨areaIndex (0,1,8),true,(58293/500000)⟩, ⟨areaIndex (3,7,9),false,(399439/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(77709/500000)⟩, ⟨areaIndex (1,5,7),true,(155703/500000)⟩, ⟨areaIndex (1,2,7),true,(101129/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 21,[221, 26, 205],⟨areaIndex (0,2,3),true,(374699/1000000)⟩⟩, .regular ⟨.polynomial 52,[222, 216, 23],⟨areaIndex (0,2,9),true,(139993/500000)⟩⟩,
   .regular ⟨.polynomial 22,[220, 8, 197],⟨areaIndex (0,3,5),true,(8267/25000)⟩⟩, .regular ⟨.polynomial 40,[14, 44, 208],⟨areaIndex (1,2,3),true,(341937/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 212, 26],⟨areaIndex (1,2,9),true,(57623/200000)⟩⟩, .regular ⟨.polynomial 42,[154, 9, 200],⟨areaIndex (2,3,8),false,(280989/500000)⟩⟩,
   .regular ⟨.polynomial 23,[211, 205, 31],⟨areaIndex (2,3,8),true,(40747/125000)⟩⟩, .regular ⟨.polynomial 25,[206, 29, 30],⟨areaIndex (2,8,9),true,(304117/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[203, 22, 193],⟨areaIndex (3,5,9),true,(15097/50000)⟩⟩, .regular ⟨.polynomial 53,[8, 208, 11, 214, 3],⟨areaIndex (0,2,7),true,(96631/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 209, 11, 215, 4],⟨areaIndex (1,2,7),true,(106303/1000000)⟩⟩, .regular ⟨.polynomial 44,[40, 211, 6, 57, 102],⟨areaIndex (1,2,4),true,(341173/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(341173/1000000)⟩, ⟨areaIndex (1,2,7),true,(106303/1000000)⟩, ⟨areaIndex (0,2,7),true,(96631/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(15097/50000)⟩, ⟨areaIndex (2,8,9),true,(304117/1000000)⟩, ⟨areaIndex (2,3,8),true,(40747/125000)⟩,
   ⟨areaIndex (2,3,8),false,(280989/500000)⟩, ⟨areaIndex (1,2,9),true,(57623/200000)⟩, ⟨areaIndex (1,2,3),true,(341937/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(8267/25000)⟩, ⟨areaIndex (0,2,9),true,(139993/500000)⟩, ⟨areaIndex (0,2,3),true,(374699/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 45,[219, 211, 217, 52, 6],⟨areaIndex (2,4,7),true,(8581/62500)⟩⟩, .regular ⟨.polynomial 54,[218, 213, 216, 0, 40],⟨areaIndex (2,7,9),true,(47259/500000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 213, 219, 18, 8],⟨areaIndex (2,5,7),true,(20423/125000)⟩⟩, .regular ⟨.polynomial 5,[14, 6, 12, 218, 164],⟨areaIndex (0,3,9),true,(158643/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[223, 211, 9, 213, 165],⟨areaIndex (3,4,8),true,(13073/125000)⟩⟩, .regular ⟨.polynomial 29,[59, 207, 234, 57, 165],⟨areaIndex (0,4,8),true,(119697/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 207, 235, 218, 166],⟨areaIndex (0,4,9),true,(446331/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 208, 228, 219, 194],⟨areaIndex (2,4,5),true,(188423/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[195, 168, 8, 209, 220],⟨areaIndex (1,4,5),false,(128589/500000)⟩⟩, .regular ⟨.polynomial 46,[245, 1, 238, 50, 0],⟨areaIndex (0,2,5),true,(4771/25000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 207, 14, 217, 55],⟨areaIndex (3,8,9),true,(118803/1000000)⟩⟩, .regular ⟨.polynomial 56,[211, 208, 209, 47, 38],⟨areaIndex (7,8,9),true,(59031/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(59031/500000)⟩, ⟨areaIndex (3,8,9),true,(118803/1000000)⟩, ⟨areaIndex (0,2,5),true,(4771/25000)⟩,
   ⟨areaIndex (1,4,5),false,(128589/500000)⟩, ⟨areaIndex (2,4,5),true,(188423/1000000)⟩, ⟨areaIndex (0,4,9),true,(446331/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(119697/1000000)⟩, ⟨areaIndex (3,4,8),true,(13073/125000)⟩, ⟨areaIndex (0,3,9),true,(158643/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(20423/125000)⟩, ⟨areaIndex (2,7,9),true,(47259/500000)⟩, ⟨areaIndex (2,4,7),true,(8581/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 57,[12, 62, 224, 31, 19, 6, 199],⟨areaIndex (0,2,8),true,(107233/500000)⟩⟩, .regular ⟨.polynomial 32,[225, 249, 6, 54, 23, 234, 60],⟨areaIndex (0,2,4),true,(139417/500000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 234, 17, 15, 229, 36, 117],⟨areaIndex (1,3,7),true,(76683/500000)⟩⟩, .regular ⟨.polynomial 33,[14, 222, 215, 27, 226, 224, 47],⟨areaIndex (2,4,8),true,(138953/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[28, 236, 238, 14, 57, 221, 208],⟨areaIndex (5,7,9),true,(227277/1000000)⟩⟩, .regular ⟨.polynomial 48,[3, 214, 246, 21, 7, 215, 177],⟨areaIndex (0,8,9),true,(235171/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 56, 235],⟨areaIndex (0,2,3),true,(37833/100000)⟩⟩, .regular ⟨.polynomial 60,[21, 246, 17],⟨areaIndex (0,2,9),true,(284149/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 5, 237],⟨areaIndex (1,2,3),true,(352669/1000000)⟩⟩, .regular ⟨.polynomial 49,[22, 241, 19],⟨areaIndex (1,2,9),true,(293821/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 209, 223],⟨areaIndex (1,5,9),false,(872519/1000000)⟩⟩, .regular ⟨.polynomial 50,[62, 207, 235],⟨areaIndex (3,4,9),false,(36613/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(36613/62500)⟩, ⟨areaIndex (1,5,9),false,(872519/1000000)⟩, ⟨areaIndex (1,2,9),true,(293821/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(352669/1000000)⟩, ⟨areaIndex (0,2,9),true,(284149/1000000)⟩, ⟨areaIndex (0,2,3),true,(37833/100000)⟩,
   ⟨areaIndex (0,8,9),true,(235171/1000000)⟩, ⟨areaIndex (5,7,9),true,(227277/1000000)⟩, ⟨areaIndex (2,4,8),true,(138953/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(76683/500000)⟩, ⟨areaIndex (0,2,4),true,(139417/500000)⟩, ⟨areaIndex (0,2,8),true,(107233/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[185, 29, 231],⟨areaIndex (2,5,8),false,(61003/125000)⟩⟩, .regular ⟨.polynomial 38,[20, 62, 225],⟨areaIndex (3,4,7),true,(8439/25000)⟩⟩,
   .regular ⟨.polynomial 61,[58, 46, 9],⟨areaIndex (3,5,9),false,(204601/250000)⟩⟩, .regular ⟨.polynomial 39,[234, 16, 224],⟨areaIndex (3,5,9),true,(304803/1000000)⟩⟩,
   .support 51 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [33, 220] ⟨areaIndex (1,3,8),true,(52417/500000)⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (1,2,5),true,(352669/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[42],⟨areaIndex (3,4,5),false,(264729/1000000)⟩⟩, .regular ⟨.polynomial 19,[23],⟨areaIndex (2,3,4),false,(811577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[223, 30, 252, 33, 270, 13, 28],⟨areaIndex (0,3,7),true,(195849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[224, 31, 253, 34, 4, 38, 22],⟨areaIndex (3,7,8),true,(35697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[225, 32, 254, 35, 51, 50, 231],⟨areaIndex (5,7,8),true,(139313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[3, 9, 34, 252, 250, 247],⟨areaIndex (2,7,9),true,(95259/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(95259/1000000)⟩, ⟨areaIndex (5,7,8),true,(139313/1000000)⟩, ⟨areaIndex (3,7,8),true,(35697/250000)⟩,
   ⟨areaIndex (0,3,7),true,(195849/1000000)⟩, ⟨areaIndex (2,3,4),false,(811577/1000000)⟩, ⟨areaIndex (3,4,5),false,(264729/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(352669/1000000)⟩, ⟨areaIndex (1,3,8),true,(52417/500000)⟩, ⟨areaIndex (3,5,9),true,(304803/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(204601/250000)⟩, ⟨areaIndex (3,4,7),true,(8439/25000)⟩, ⟨areaIndex (2,5,8),false,(61003/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[4, 10, 35, 253, 4],⟨areaIndex (3,4,7),false,(581281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 11, 36, 254, 198, 246],⟨areaIndex (3,5,7),false,(63897/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[6, 33, 22, 43, 28, 47, 267],⟨areaIndex (0,5,8),true,(73151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[7, 34, 23, 44, 9, 261, 260],⟨areaIndex (1,5,8),true,(224089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[8, 35, 24, 45, 200, 9],⟨areaIndex (4,5,8),false,(176027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[202, 248, 57, 46, 256, 13],⟨areaIndex (3,8,9),true,(59541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[48, 8, 253, 259, 281, 280, 61],⟨areaIndex (0,1,7),true,(109841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[49, 9, 254, 260, 24, 30],⟨areaIndex (0,2,7),true,(98099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[50, 10, 255, 261, 34, 53, 5],⟨areaIndex (0,5,7),true,(18813/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[51, 11, 256, 262, 24, 58],⟨areaIndex (1,2,7),true,(108079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[52, 12, 257, 263, 16, 268, 6],⟨areaIndex (1,5,7),true,(320863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[53, 13, 258, 264, 231, 62],⟨areaIndex (3,7,9),false,(389827/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(389827/1000000)⟩, ⟨areaIndex (1,5,7),true,(320863/1000000)⟩, ⟨areaIndex (1,2,7),true,(108079/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(18813/100000)⟩, ⟨areaIndex (0,2,7),true,(98099/1000000)⟩, ⟨areaIndex (0,1,7),true,(109841/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(59541/500000)⟩, ⟨areaIndex (4,5,8),false,(176027/1000000)⟩, ⟨areaIndex (1,5,8),true,(224089/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(73151/500000)⟩, ⟨areaIndex (3,5,7),false,(63897/100000)⟩, ⟨areaIndex (3,4,7),false,(581281/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[11, 248, 14, 43, 286, 285, 5],⟨areaIndex (0,1,8),true,(23379/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[12, 249, 15, 44, 58, 278, 4],⟨areaIndex (0,5,8),true,(74071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[13, 250, 16, 45, 272, 271, 3],⟨areaIndex (1,5,8),true,(225301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[14, 251, 17, 46, 63, 43, 48],⟨areaIndex (2,5,8),true,(261031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, false⟩,[15, 252, 18, 47, 28, 4],⟨areaIndex (3,8,9),false,(456823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[26, 250, 11, 260, 34, 43, 33],⟨areaIndex (0,2,8),true,(55687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[234, 251, 252, 256, 54, 24, 32],⟨areaIndex (1,2,8),true,(156193/500000)⟩⟩, .regular ⟨.polynomial 20,[266, 20],⟨areaIndex (2,3,5),true,(739163/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 23, 273],⟨areaIndex (0,2,3),true,(96737/250000)⟩⟩, .regular ⟨.polynomial 52,[13, 284, 21],⟨areaIndex (0,2,9),true,(143179/500000)⟩⟩,
   .regular ⟨.polynomial 22,[288, 8, 265],⟨areaIndex (0,3,5),true,(167071/500000)⟩⟩, .regular ⟨.polynomial 40,[13, 44, 276],⟨areaIndex (1,2,3),true,(70889/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(70889/200000)⟩, ⟨areaIndex (0,3,5),true,(167071/500000)⟩, ⟨areaIndex (0,2,9),true,(143179/500000)⟩,
   ⟨areaIndex (0,2,3),true,(96737/250000)⟩, ⟨areaIndex (2,3,5),true,(739163/1000000)⟩, ⟨areaIndex (1,2,8),true,(156193/500000)⟩,
   ⟨areaIndex (0,2,8),true,(55687/250000)⟩, ⟨areaIndex (3,8,9),false,(456823/1000000)⟩, ⟨areaIndex (2,5,8),true,(261031/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(225301/1000000)⟩, ⟨areaIndex (0,5,8),true,(74071/500000)⟩, ⟨areaIndex (0,1,8),true,(23379/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[14, 280, 24],⟨areaIndex (1,2,9),true,(148169/500000)⟩⟩, .regular ⟨.polynomial 42,[222, 9, 268],⟨areaIndex (2,3,8),false,(552969/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[279, 273, 28],⟨areaIndex (2,3,8),true,(82197/250000)⟩⟩, .regular ⟨.polynomial 25,[274, 27, 51],⟨areaIndex (2,8,9),true,(306321/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[271, 22, 261],⟨areaIndex (3,5,9),true,(152541/500000)⟩⟩, .regular ⟨.polynomial 53,[8, 276, 11, 282, 3],⟨areaIndex (0,2,7),true,(5127/50000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 277, 11, 283, 4],⟨areaIndex (1,2,7),true,(112149/1000000)⟩⟩, .regular ⟨.polynomial 44,[37, 279, 6, 59, 170],⟨areaIndex (1,2,4),true,(178079/500000)⟩⟩,
   .regular ⟨.polynomial 45,[287, 279, 285, 52, 6],⟨areaIndex (2,4,7),true,(17511/125000)⟩⟩, .regular ⟨.polynomial 54,[286, 281, 284, 0, 37],⟨areaIndex (2,7,9),true,(95579/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 281, 287, 18, 8],⟨areaIndex (2,5,7),true,(33643/200000)⟩⟩, .regular ⟨.polynomial 5,[14, 6, 12, 286, 232],⟨areaIndex (0,3,9),true,(2569/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(2569/15625)⟩, ⟨areaIndex (2,5,7),true,(33643/200000)⟩, ⟨areaIndex (2,7,9),true,(95579/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(17511/125000)⟩, ⟨areaIndex (1,2,4),true,(178079/500000)⟩, ⟨areaIndex (1,2,7),true,(112149/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5127/50000)⟩, ⟨areaIndex (3,5,9),true,(152541/500000)⟩, ⟨areaIndex (2,8,9),true,(306321/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(82197/250000)⟩, ⟨areaIndex (2,3,8),false,(552969/1000000)⟩, ⟨areaIndex (1,2,9),true,(148169/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[291, 279, 9, 281, 233],⟨areaIndex (3,4,8),true,(13109/125000)⟩⟩, .regular ⟨.polynomial 29,[59, 275, 302, 57, 233],⟨areaIndex (0,4,8),true,(63487/500000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 275, 303, 286, 234],⟨areaIndex (0,4,9),true,(7268/15625)⟩⟩, .regular ⟨.polynomial 30,[7, 276, 296, 287, 262],⟨areaIndex (2,4,5),true,(193097/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[263, 236, 8, 277, 288],⟨areaIndex (1,4,5),false,(125577/500000)⟩⟩, .regular ⟨.polynomial 46,[313, 1, 306, 47, 0],⟨areaIndex (0,2,5),true,(50523/250000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 275, 14, 285, 53],⟨areaIndex (3,8,9),true,(121029/1000000)⟩⟩, .regular ⟨.polynomial 56,[279, 276, 277, 44, 38],⟨areaIndex (7,8,9),true,(122737/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 62, 292, 31, 19, 6, 267],⟨areaIndex (0,2,8),true,(45287/200000)⟩⟩, .regular ⟨.polynomial 32,[293, 317, 6, 51, 23, 302, 58],⟨areaIndex (0,2,4),true,(296661/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 302, 17, 15, 297, 35, 185],⟨areaIndex (1,3,7),true,(78673/500000)⟩⟩, .regular ⟨.polynomial 33,[14, 290, 283, 27, 294, 292, 45],⟨areaIndex (2,4,8),true,(141507/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(141507/1000000)⟩, ⟨areaIndex (1,3,7),true,(78673/500000)⟩, ⟨areaIndex (0,2,4),true,(296661/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(45287/200000)⟩, ⟨areaIndex (7,8,9),true,(122737/1000000)⟩, ⟨areaIndex (3,8,9),true,(121029/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(50523/250000)⟩, ⟨areaIndex (1,4,5),false,(125577/500000)⟩, ⟨areaIndex (2,4,5),true,(193097/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(7268/15625)⟩, ⟨areaIndex (0,4,8),true,(63487/500000)⟩, ⟨areaIndex (3,4,8),true,(13109/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 58,[28, 304, 306, 14, 54, 289, 276],⟨areaIndex (5,7,9),true,(115261/500000)⟩⟩, .regular ⟨.polynomial 48,[3, 282, 314, 21, 7, 283, 245],⟨areaIndex (0,8,9),true,(244679/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 53, 303],⟨areaIndex (0,2,3),true,(391389/1000000)⟩⟩, .regular ⟨.polynomial 60,[21, 314, 17],⟨areaIndex (0,2,9),true,(291119/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 5, 305],⟨areaIndex (1,2,3),true,(72499/200000)⟩⟩, .regular ⟨.polynomial 49,[22, 309, 19],⟨areaIndex (1,2,9),true,(37591/125000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 277, 291],⟨areaIndex (1,5,9),false,(173299/200000)⟩⟩, .regular ⟨.polynomial 36,[252, 28, 298],⟨areaIndex (2,5,8),false,(121303/250000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 58, 292],⟨areaIndex (3,4,7),true,(17033/50000)⟩⟩, .regular ⟨.polynomial 61,[55, 45, 8],⟨areaIndex (3,5,9),false,(31931/40000)⟩⟩,
   .regular ⟨.polynomial 39,[301, 15, 291],⟨areaIndex (3,5,9),true,(307029/1000000)⟩⟩, .regular ⟨.polynomial 62,[295, 293, 15],⟨areaIndex (4,7,9),true,(308737/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(308737/1000000)⟩, ⟨areaIndex (3,5,9),true,(307029/1000000)⟩, ⟨areaIndex (3,5,9),false,(31931/40000)⟩,
   ⟨areaIndex (3,4,7),true,(17033/50000)⟩, ⟨areaIndex (2,5,8),false,(121303/250000)⟩, ⟨areaIndex (1,5,9),false,(173299/200000)⟩,
   ⟨areaIndex (1,2,9),true,(37591/125000)⟩, ⟨areaIndex (1,2,3),true,(72499/200000)⟩, ⟨areaIndex (0,2,9),true,(291119/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(391389/1000000)⟩, ⟨areaIndex (0,8,9),true,(244679/1000000)⟩, ⟨areaIndex (5,7,9),true,(115261/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 51 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [33, 288] ⟨areaIndex (1,3,8),true,(105739/1000000)⟩, .regular ⟨.polynomial 17,[8],⟨areaIndex (1,2,5),true,(72499/200000)⟩⟩,
   .regular ⟨.polynomial 18,[42],⟨areaIndex (3,4,5),false,(260837/1000000)⟩⟩, .regular ⟨.polynomial 19,[23],⟨areaIndex (2,3,4),false,(806903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[291, 30, 320, 33, 338, 13, 28],⟨areaIndex (0,3,7),true,(201861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[292, 31, 321, 34, 4, 38, 22],⟨areaIndex (3,7,8),true,(72197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[293, 32, 322, 35, 51, 50, 299],⟨areaIndex (5,7,8),true,(70831/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[3, 10, 34, 320, 318, 315],⟨areaIndex (2,7,9),true,(96133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[4, 11, 35, 321, 4],⟨areaIndex (3,4,7),false,(114763/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 12, 36, 322, 266, 314],⟨areaIndex (3,5,7),false,(634279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[6, 33, 22, 43, 28, 47, 335],⟨areaIndex (0,5,8),true,(149467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[7, 34, 23, 44, 9, 329, 328],⟨areaIndex (1,5,8),true,(227741/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(227741/1000000)⟩, ⟨areaIndex (0,5,8),true,(149467/1000000)⟩, ⟨areaIndex (3,5,7),false,(634279/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(114763/200000)⟩, ⟨areaIndex (2,7,9),true,(96133/1000000)⟩, ⟨areaIndex (5,7,8),true,(70831/500000)⟩,
   ⟨areaIndex (3,7,8),true,(72197/500000)⟩, ⟨areaIndex (0,3,7),true,(201861/1000000)⟩, ⟨areaIndex (2,3,4),false,(806903/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(260837/1000000)⟩, ⟨areaIndex (1,2,5),true,(72499/200000)⟩, ⟨areaIndex (1,3,8),true,(105739/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[8, 35, 24, 45, 268, 9],⟨areaIndex (4,5,8),false,(34679/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[47, 7, 320, 326, 348, 347, 60],⟨areaIndex (0,1,7),true,(13771/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[48, 8, 321, 327, 23, 29],⟨areaIndex (0,2,7),true,(103907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[49, 9, 322, 328, 33, 52, 4],⟨areaIndex (0,5,7),true,(194267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[50, 10, 323, 329, 23, 57],⟨areaIndex (1,2,7),true,(113503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[51, 11, 324, 330, 15, 335, 5],⟨areaIndex (1,5,7),true,(327463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[52, 12, 325, 331, 298, 61],⟨areaIndex (3,7,9),false,(383343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[10, 315, 13, 42, 353, 352, 5],⟨areaIndex (0,1,8),true,(117103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[11, 316, 14, 43, 57, 345, 4],⟨areaIndex (0,5,8),true,(15059/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[12, 317, 15, 44, 339, 338, 3],⟨areaIndex (1,5,8),true,(57043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[13, 318, 16, 45, 62, 42, 47],⟨areaIndex (2,5,8),true,(267011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[25, 316, 40, 326, 32, 41, 31],⟨areaIndex (0,2,8),true,(234517/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(234517/1000000)⟩, ⟨areaIndex (2,5,8),true,(267011/1000000)⟩, ⟨areaIndex (1,5,8),true,(57043/250000)⟩,
   ⟨areaIndex (0,5,8),true,(15059/100000)⟩, ⟨areaIndex (0,1,8),true,(117103/1000000)⟩, ⟨areaIndex (3,7,9),false,(383343/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(327463/1000000)⟩, ⟨areaIndex (1,2,7),true,(113503/1000000)⟩, ⟨areaIndex (0,5,7),true,(194267/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(103907/1000000)⟩, ⟨areaIndex (0,1,7),true,(13771/125000)⟩, ⟨areaIndex (4,5,8),false,(34679/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[300, 317, 318, 322, 52, 22, 30],⟨areaIndex (1,2,8),true,(5019/15625)⟩⟩, .regular ⟨.polynomial 20,[332, 18],⟨areaIndex (2,3,5),true,(92689/125000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 21, 339],⟨areaIndex (0,2,3),true,(24923/62500)⟩⟩, .regular ⟨.polynomial 52,[12, 350, 19],⟨areaIndex (0,2,9),true,(3663/12500)⟩⟩,
   .regular ⟨.polynomial 22,[354, 7, 331],⟨areaIndex (0,3,5),true,(33659/100000)⟩⟩, .regular ⟨.polynomial 40,[12, 42, 342],⟨areaIndex (1,2,3),true,(363849/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 346, 22],⟨areaIndex (1,2,9),true,(75659/250000)⟩⟩, .regular ⟨.polynomial 42,[288, 8, 334],⟨areaIndex (2,3,8),false,(546989/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[345, 339, 26],⟨areaIndex (2,3,8),true,(165197/500000)⟩⟩, .regular ⟨.polynomial 25,[340, 25, 49],⟨areaIndex (2,8,9),true,(31187/100000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 341, 10, 347, 2],⟨areaIndex (0,2,7),true,(13459/125000)⟩⟩, .regular ⟨.polynomial 43,[5, 342, 10, 348, 3],⟨areaIndex (1,2,7),true,(4659/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(4659/40000)⟩, ⟨areaIndex (0,2,7),true,(13459/125000)⟩, ⟨areaIndex (2,8,9),true,(31187/100000)⟩,
   ⟨areaIndex (2,3,8),true,(165197/500000)⟩, ⟨areaIndex (2,3,8),false,(546989/1000000)⟩, ⟨areaIndex (1,2,9),true,(75659/250000)⟩,
   ⟨areaIndex (1,2,3),true,(363849/1000000)⟩, ⟨areaIndex (0,3,5),true,(33659/100000)⟩, ⟨areaIndex (0,2,9),true,(3663/12500)⟩,
   ⟨areaIndex (0,2,3),true,(24923/62500)⟩, ⟨areaIndex (2,3,5),true,(92689/125000)⟩, ⟨areaIndex (1,2,8),true,(5019/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[34, 344, 5, 56, 235],⟨areaIndex (1,2,4),true,(9183/25000)⟩⟩, .regular ⟨.polynomial 45,[352, 344, 350, 49, 5],⟨areaIndex (2,4,7),true,(71027/500000)⟩⟩,
   .regular ⟨.polynomial 54,[351, 346, 349, 0, 34],⟨areaIndex (2,7,9),true,(96359/1000000)⟩⟩, .regular ⟨.polynomial 55,[13, 346, 352, 16, 7],⟨areaIndex (2,5,7),true,(17147/100000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 41, 11, 351, 297],⟨areaIndex (0,3,9),true,(169499/1000000)⟩⟩, .regular ⟨.polynomial 7,[356, 344, 8, 346, 298],⟨areaIndex (3,4,8),true,(105037/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[357, 43, 322, 39, 299],⟨areaIndex (3,4,9),true,(1021/10000)⟩⟩, .regular ⟨.polynomial 29,[57, 341, 368, 55, 299],⟨areaIndex (0,4,8),true,(8323/62500)⟩⟩,
   .regular ⟨.polynomial 8,[58, 341, 369, 352, 300],⟨areaIndex (0,4,9),true,(240703/500000)⟩⟩, .regular ⟨.polynomial 64,[8, 2, 364, 353, 41],⟨areaIndex (1,4,9),true,(652831/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 343, 363, 354, 329],⟨areaIndex (2,4,5),true,(9829/50000)⟩⟩, .regular ⟨.polynomial 30,[330, 303, 10, 344, 355],⟨areaIndex (1,4,5),false,(123333/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(123333/500000)⟩, ⟨areaIndex (2,4,5),true,(9829/50000)⟩, ⟨areaIndex (1,4,9),true,(652831/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(240703/500000)⟩, ⟨areaIndex (0,4,8),true,(8323/62500)⟩, ⟨areaIndex (3,4,9),true,(1021/10000)⟩,
   ⟨areaIndex (3,4,8),true,(105037/1000000)⟩, ⟨areaIndex (0,3,9),true,(169499/1000000)⟩, ⟨areaIndex (2,5,7),true,(17147/100000)⟩,
   ⟨areaIndex (2,7,9),true,(96359/1000000)⟩, ⟨areaIndex (2,4,7),true,(71027/500000)⟩, ⟨areaIndex (1,2,4),true,(9183/25000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 46,[380, 1, 373, 46, 0],⟨areaIndex (0,2,5),true,(105393/500000)⟩⟩, .regular ⟨.polynomial 31,[16, 342, 15, 352, 53],⟨areaIndex (3,8,9),true,(123101/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[346, 343, 344, 43, 37],⟨areaIndex (7,8,9),true,(6293/50000)⟩⟩, .regular ⟨.polynomial 57,[14, 61, 359, 31, 20, 7, 334],⟨areaIndex (0,2,8),true,(236427/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[360, 384, 7, 50, 24, 369, 57],⟨areaIndex (0,2,4),true,(311613/1000000)⟩⟩, .regular ⟨.polynomial 47,[27, 369, 54, 17, 364, 35, 252],⟨areaIndex (1,3,7),true,(32033/200000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 357, 350, 28, 361, 359, 44],⟨areaIndex (2,4,8),true,(143187/1000000)⟩⟩, .regular ⟨.polynomial 65,[390, 13, 18, 381, 388, 22, 269],⟨areaIndex (1,3,8),true,(107403/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[391, 56, 3, 372, 389, 17, 268],⟨areaIndex (0,7,9),true,(47261/500000)⟩⟩, .regular ⟨.polynomial 58,[31, 373, 375, 18, 55, 358, 345],⟨areaIndex (5,7,9),true,(232841/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 351, 383, 24, 9, 352, 314],⟨areaIndex (0,8,9),true,(15847/62500)⟩⟩, .regular ⟨.polynomial 59,[24, 54, 372],⟨areaIndex (0,2,3),true,(402533/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(402533/1000000)⟩, ⟨areaIndex (0,8,9),true,(15847/62500)⟩, ⟨areaIndex (5,7,9),true,(232841/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(47261/500000)⟩, ⟨areaIndex (1,3,8),true,(107403/1000000)⟩, ⟨areaIndex (2,4,8),true,(143187/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(32033/200000)⟩, ⟨areaIndex (0,2,4),true,(311613/1000000)⟩, ⟨areaIndex (0,2,8),true,(236427/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(6293/50000)⟩, ⟨areaIndex (3,8,9),true,(123101/1000000)⟩, ⟨areaIndex (0,2,5),true,(105393/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 60,[25, 3, 21],⟨areaIndex (0,2,9),true,(298553/1000000)⟩⟩, .regular ⟨.polynomial 14,[25, 7, 374],⟨areaIndex (1,2,3),true,(9241/25000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 378, 23],⟨areaIndex (1,2,9),true,(152917/500000)⟩⟩, .regular ⟨.polynomial 15,[15, 346, 360],⟨areaIndex (1,5,9),false,(862007/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[60, 344, 372],⟨areaIndex (3,4,9),false,(574773/1000000)⟩⟩, .regular ⟨.polynomial 36,[322, 32, 368],⟨areaIndex (2,5,8),false,(241803/500000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 60, 362],⟨areaIndex (3,4,7),true,(342431/1000000)⟩⟩, .regular ⟨.polynomial 61,[57, 48, 9],⟨areaIndex (3,5,9),false,(784781/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[371, 18, 361],⟨areaIndex (3,5,9),true,(309101/1000000)⟩⟩, .regular ⟨.polynomial 62,[365, 363, 18],⟨areaIndex (4,7,9),true,(15593/50000)⟩⟩,
   .regular ⟨.polynomial 17,[8],⟨areaIndex (1,2,5),true,(9241/25000)⟩⟩, .regular ⟨.polynomial 18,[45],⟨areaIndex (3,4,5),false,(32311/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(32311/125000)⟩, ⟨areaIndex (1,2,5),true,(9241/25000)⟩, ⟨areaIndex (4,7,9),true,(15593/50000)⟩,
   ⟨areaIndex (3,5,9),true,(309101/1000000)⟩, ⟨areaIndex (3,5,9),false,(784781/1000000)⟩, ⟨areaIndex (3,4,7),true,(342431/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(241803/500000)⟩, ⟨areaIndex (3,4,9),false,(574773/1000000)⟩, ⟨areaIndex (1,5,9),false,(862007/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(152917/500000)⟩, ⟨areaIndex (1,2,3),true,(9241/25000)⟩, ⟨areaIndex (0,2,9),true,(298553/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[25],⟨areaIndex (2,3,4),false,(40171/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[360, 34, 389, 37, 407, 13, 32],⟨areaIndex (0,3,7),true,(5177/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[361, 35, 390, 38, 18, 41, 24],⟨areaIndex (3,7,8),true,(36561/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[362, 36, 391, 39, 53, 52, 368],⟨areaIndex (5,7,8),true,(143273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[3, 9, 38, 389, 387, 384],⟨areaIndex (2,7,9),true,(96777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[4, 10, 39, 390, 4],⟨areaIndex (3,4,7),false,(284183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 11, 40, 391, 335, 383],⟨areaIndex (3,5,7),false,(630877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[6, 37, 24, 46, 30, 50, 404],⟨areaIndex (0,5,8),true,(37953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[7, 38, 25, 47, 9, 398, 397],⟨areaIndex (1,5,8),true,(46063/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[8, 39, 26, 48, 337, 9],⟨areaIndex (4,5,8),false,(34339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[50, 7, 389, 395, 417, 416, 62],⟨areaIndex (0,1,7),true,(110391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[51, 8, 390, 396, 23, 31],⟨areaIndex (0,2,7),true,(108637/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(108637/1000000)⟩, ⟨areaIndex (0,1,7),true,(110391/1000000)⟩, ⟨areaIndex (4,5,8),false,(34339/200000)⟩,
   ⟨areaIndex (1,5,8),true,(46063/200000)⟩, ⟨areaIndex (0,5,8),true,(37953/250000)⟩, ⟨areaIndex (3,5,7),false,(630877/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(284183/500000)⟩, ⟨areaIndex (2,7,9),true,(96777/1000000)⟩, ⟨areaIndex (5,7,8),true,(143273/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(36561/250000)⟩, ⟨areaIndex (0,3,7),true,(5177/25000)⟩, ⟨areaIndex (2,3,4),false,(40171/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[52, 9, 391, 397, 35, 55, 4],⟨areaIndex (0,5,7),true,(39799/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[53, 10, 392, 398, 23, 60],⟨areaIndex (1,2,7),true,(5873/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[54, 11, 393, 399, 15, 404, 5],⟨areaIndex (1,5,7),true,(332367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[9, 383, 12, 45, 421, 420, 4],⟨areaIndex (0,1,8),true,(23451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[10, 384, 13, 46, 59, 413, 3],⟨areaIndex (0,5,8),true,(76223/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[11, 385, 14, 47, 407, 406, 2],⟨areaIndex (1,5,8),true,(115159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[12, 386, 15, 48, 64, 43, 50],⟨areaIndex (2,5,8),true,(54241/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[23, 384, 41, 394, 31, 42, 30],⟨areaIndex (0,2,8),true,(243909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[368, 385, 386, 390, 55, 21, 29],⟨areaIndex (1,2,8),true,(327737/1000000)⟩⟩, .regular ⟨.polynomial 20,[400, 17],⟨areaIndex (2,3,5),true,(743123/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 20, 407],⟨areaIndex (0,2,3),true,(408717/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 38, 18],⟨areaIndex (0,2,9),true,(9373/31250)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(9373/31250)⟩, ⟨areaIndex (0,2,3),true,(408717/1000000)⟩, ⟨areaIndex (2,3,5),true,(743123/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(327737/1000000)⟩, ⟨areaIndex (0,2,8),true,(243909/1000000)⟩, ⟨areaIndex (2,5,8),true,(54241/200000)⟩,
   ⟨areaIndex (1,5,8),true,(115159/500000)⟩, ⟨areaIndex (0,5,8),true,(76223/500000)⟩, ⟨areaIndex (0,1,8),true,(23451/200000)⟩,
   ⟨areaIndex (1,5,7),true,(332367/1000000)⟩, ⟨areaIndex (1,2,7),true,(5873/50000)⟩, ⟨areaIndex (0,5,7),true,(39799/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 22,[422, 7, 399],⟨areaIndex (0,3,5),true,(169223/500000)⟩⟩, .regular ⟨.polynomial 40,[11, 43, 410],⟨areaIndex (1,2,3),true,(593/1600)⟩⟩,
   .regular ⟨.polynomial 41,[12, 414, 21],⟨areaIndex (1,2,9),true,(307237/1000000)⟩⟩, .regular ⟨.polynomial 42,[356, 8, 402],⟨areaIndex (2,3,8),false,(108559/200000)⟩⟩,
   .regular ⟨.polynomial 23,[413, 407, 25],⟨areaIndex (2,3,8),true,(83061/250000)⟩⟩, .regular ⟨.polynomial 67,[61, 24, 43],⟨areaIndex (2,5,9),true,(15659/31250)⟩⟩,
   .regular ⟨.polynomial 25,[409, 25, 51],⟨areaIndex (2,8,9),true,(315637/1000000)⟩⟩, .regular ⟨.polynomial 68,[438, 57, 436, 4, 315],⟨areaIndex (0,1,9),true,(64879/500000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 411, 12, 417, 4],⟨areaIndex (0,2,7),true,(111817/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 412, 12, 418, 5],⟨areaIndex (1,2,7),true,(59827/500000)⟩⟩,
   .regular ⟨.polynomial 44,[35, 414, 7, 59, 305],⟨areaIndex (1,2,4),true,(75103/200000)⟩⟩, .regular ⟨.polynomial 45,[422, 414, 420, 52, 7],⟨areaIndex (2,4,7),true,(143439/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(143439/1000000)⟩, ⟨areaIndex (1,2,4),true,(75103/200000)⟩, ⟨areaIndex (1,2,7),true,(59827/500000)⟩,
   ⟨areaIndex (0,2,7),true,(111817/1000000)⟩, ⟨areaIndex (0,1,9),true,(64879/500000)⟩, ⟨areaIndex (2,8,9),true,(315637/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(15659/31250)⟩, ⟨areaIndex (2,3,8),true,(83061/250000)⟩, ⟨areaIndex (2,3,8),false,(108559/200000)⟩,
   ⟨areaIndex (1,2,9),true,(307237/1000000)⟩, ⟨areaIndex (1,2,3),true,(593/1600)⟩, ⟨areaIndex (0,3,5),true,(169223/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 54,[421, 416, 419, 0, 35],⟨areaIndex (2,7,9),true,(96937/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 416, 422, 18, 9],⟨areaIndex (2,5,7),true,(17379/100000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 41, 13, 421, 367],⟨areaIndex (0,3,9),true,(173991/1000000)⟩⟩, .regular ⟨.polynomial 7,[426, 414, 10, 416, 368],⟨areaIndex (3,4,8),true,(52613/500000)⟩⟩,
   .regular ⟨.polynomial 63,[427, 43, 392, 40, 369],⟨areaIndex (3,4,9),true,(52441/500000)⟩⟩, .regular ⟨.polynomial 29,[60, 411, 438, 58, 369],⟨areaIndex (0,4,8),true,(138223/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 411, 439, 422, 370],⟨areaIndex (0,4,9),true,(495039/1000000)⟩⟩, .regular ⟨.polynomial 64,[8, 2, 434, 423, 42],⟨areaIndex (1,4,9),true,(658003/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 413, 433, 424, 399],⟨areaIndex (2,4,5),true,(6223/31250)⟩⟩, .regular ⟨.polynomial 30,[400, 373, 10, 414, 425],⟨areaIndex (1,4,5),false,(60843/250000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 53, 401, 46, 437],⟨areaIndex (4,5,9),false,(65791/125000)⟩⟩, .regular ⟨.polynomial 46,[451, 2, 444, 48, 1],⟨areaIndex (0,2,5),true,(108673/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(108673/500000)⟩, ⟨areaIndex (4,5,9),false,(65791/125000)⟩, ⟨areaIndex (1,4,5),false,(60843/250000)⟩,
   ⟨areaIndex (2,4,5),true,(6223/31250)⟩, ⟨areaIndex (1,4,9),true,(658003/1000000)⟩, ⟨areaIndex (0,4,9),true,(495039/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(138223/1000000)⟩, ⟨areaIndex (3,4,9),true,(52441/500000)⟩, ⟨areaIndex (3,4,8),true,(52613/500000)⟩,
   ⟨areaIndex (0,3,9),true,(173991/1000000)⟩, ⟨areaIndex (2,5,7),true,(17379/100000)⟩, ⟨areaIndex (2,7,9),true,(96937/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 70,[0, 417, 445, 18, 376],⟨areaIndex (0,5,9),true,(350459/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 414, 18, 424, 55],⟨areaIndex (3,8,9),true,(12459/100000)⟩⟩,
   .regular ⟨.polynomial 56,[418, 415, 416, 46, 40],⟨areaIndex (7,8,9),true,(127979/1000000)⟩⟩, .regular ⟨.polynomial 71,[19, 53, 8, 439, 406],⟨areaIndex (0,7,9),true,(24181/250000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 65, 432, 36, 25, 10, 407],⟨areaIndex (0,2,8),true,(122467/500000)⟩⟩, .regular ⟨.polynomial 32,[433, 457, 10, 54, 29, 442, 61],⟨areaIndex (0,2,4),true,(323917/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[32, 442, 57, 20, 437, 39, 325],⟨areaIndex (1,3,7),true,(162333/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 430, 423, 33, 434, 432, 48],⟨areaIndex (2,4,8),true,(361/2500)⟩⟩,
   .regular ⟨.polynomial 65,[463, 16, 21, 454, 461, 27, 342],⟨areaIndex (1,3,8),true,(27183/250000)⟩⟩, .regular ⟨.polynomial 58,[35, 445, 447, 20, 58, 430, 417],⟨areaIndex (5,7,9),true,(58631/250000)⟩⟩,
   .regular ⟨.polynomial 59,[25, 56, 443],⟨areaIndex (0,2,3),true,(411897/1000000)⟩⟩, .regular ⟨.polynomial 60,[26, 7, 22],⟨areaIndex (0,2,9),true,(152739/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(152739/500000)⟩, ⟨areaIndex (0,2,3),true,(411897/1000000)⟩, ⟨areaIndex (5,7,9),true,(58631/250000)⟩,
   ⟨areaIndex (1,3,8),true,(27183/250000)⟩, ⟨areaIndex (2,4,8),true,(361/2500)⟩, ⟨areaIndex (1,3,7),true,(162333/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(323917/1000000)⟩, ⟨areaIndex (0,2,8),true,(122467/500000)⟩, ⟨areaIndex (0,7,9),true,(24181/250000)⟩,
   ⟨areaIndex (7,8,9),true,(127979/1000000)⟩, ⟨areaIndex (3,8,9),true,(12459/100000)⟩, ⟨areaIndex (0,5,9),true,(350459/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 14,[26, 5, 445],⟨areaIndex (1,2,3),true,(374987/1000000)⟩⟩, .regular ⟨.polynomial 49,[27, 449, 24],⟨areaIndex (1,2,9),true,(309591/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 417, 431],⟨areaIndex (1,5,9),false,(858713/1000000)⟩⟩, .regular ⟨.polynomial 50,[62, 415, 443],⟨areaIndex (3,4,9),false,(57129/100000)⟩⟩,
   .regular ⟨.polynomial 36,[393, 35, 439],⟨areaIndex (2,5,8),false,(120439/250000)⟩⟩, .regular ⟨.polynomial 38,[25, 62, 433],⟨areaIndex (3,4,7),true,(34447/100000)⟩⟩,
   .regular ⟨.polynomial 39,[441, 16, 431],⟨areaIndex (3,5,9),true,(31059/100000)⟩⟩, .regular ⟨.polynomial 62,[435, 433, 16],⟨areaIndex (4,7,9),true,(313979/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7],⟨areaIndex (1,2,5),true,(374987/1000000)⟩⟩, .regular ⟨.polynomial 18,[47],⟨areaIndex (3,4,5),false,(256877/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[25],⟨areaIndex (2,3,4),false,(25027/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[430, 34, 459, 37, 477, 12, 32],⟨areaIndex (0,3,7),true,(105147/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(105147/500000)⟩, ⟨areaIndex (2,3,4),false,(25027/31250)⟩, ⟨areaIndex (3,4,5),false,(256877/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(374987/1000000)⟩, ⟨areaIndex (4,7,9),true,(313979/1000000)⟩, ⟨areaIndex (3,5,9),true,(31059/100000)⟩,
   ⟨areaIndex (3,4,7),true,(34447/100000)⟩, ⟨areaIndex (2,5,8),false,(120439/250000)⟩, ⟨areaIndex (3,4,9),false,(57129/100000)⟩,
   ⟨areaIndex (1,5,9),false,(858713/1000000)⟩, ⟨areaIndex (1,2,9),true,(309591/1000000)⟩, ⟨areaIndex (1,2,3),true,(374987/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[431, 35, 460, 38, 15, 43, 22],⟨areaIndex (3,7,8),true,(5911/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[432, 36, 461, 39, 55, 54, 438],⟨areaIndex (5,7,8),true,(36109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[3, 8, 38, 459, 457, 454],⟨areaIndex (2,7,9),true,(97247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[4, 9, 39, 460, 4],⟨areaIndex (3,4,7),false,(22577/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 10, 40, 461, 405, 453],⟨areaIndex (3,5,7),false,(628427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[6, 11, 41, 462, 428, 36],⟨areaIndex (4,7,9),false,(139249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[7, 38, 22, 49, 30, 53, 475],⟨areaIndex (0,5,8),true,(153593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[8, 39, 23, 50, 10, 469, 468],⟨areaIndex (1,5,8),true,(58061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[9, 40, 24, 51, 408, 10],⟨areaIndex (4,5,8),false,(170197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[53, 8, 460, 466, 22, 28],⟨areaIndex (0,2,7),true,(56269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[54, 9, 461, 467, 34, 57, 3],⟨areaIndex (0,5,7),true,(202621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[55, 10, 462, 468, 22, 62],⟨areaIndex (1,2,7),true,(120401/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(120401/1000000)⟩, ⟨areaIndex (0,5,7),true,(202621/1000000)⟩, ⟨areaIndex (0,2,7),true,(56269/500000)⟩,
   ⟨areaIndex (4,5,8),false,(170197/1000000)⟩, ⟨areaIndex (1,5,8),true,(58061/250000)⟩, ⟨areaIndex (0,5,8),true,(153593/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(139249/250000)⟩, ⟨areaIndex (3,5,7),false,(628427/1000000)⟩, ⟨areaIndex (3,4,7),false,(22577/40000)⟩,
   ⟨areaIndex (2,7,9),true,(97247/1000000)⟩, ⟨areaIndex (5,7,8),true,(36109/250000)⟩, ⟨areaIndex (3,7,8),true,(5911/40000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[56, 11, 463, 469, 15, 474, 4],⟨areaIndex (1,5,7),true,(168039/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[9, 453, 12, 45, 63, 40, 47],⟨areaIndex (2,5,8),true,(137117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[39, 451, 452, 456, 32, 38, 26],⟨areaIndex (0,2,8),true,(251749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[40, 452, 453, 457, 52, 18, 25],⟨areaIndex (1,2,8),true,(166397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[10, 37, 454, 456, 485, 5, 39],⟨areaIndex (0,5,8),true,(15429/100000)⟩⟩, .regular ⟨.polynomial 20,[468, 15],⟨areaIndex (2,3,5),true,(372143/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 18, 475],⟨areaIndex (0,2,3),true,(51979/125000)⟩⟩, .regular ⟨.polynomial 52,[9, 39, 16],⟨areaIndex (0,2,9),true,(306509/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[490, 3, 467],⟨areaIndex (0,3,5),true,(34029/100000)⟩⟩, .regular ⟨.polynomial 40,[9, 38, 478],⟨areaIndex (1,2,3),true,(187867/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 482, 19],⟨areaIndex (1,2,9),true,(38831/125000)⟩⟩, .regular ⟨.polynomial 42,[424, 9, 470],⟨areaIndex (2,3,8),false,(269883/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(269883/500000)⟩, ⟨areaIndex (1,2,9),true,(38831/125000)⟩, ⟨areaIndex (1,2,3),true,(187867/500000)⟩,
   ⟨areaIndex (0,3,5),true,(34029/100000)⟩, ⟨areaIndex (0,2,9),true,(306509/1000000)⟩, ⟨areaIndex (0,2,3),true,(51979/125000)⟩,
   ⟨areaIndex (2,3,5),true,(372143/500000)⟩, ⟨areaIndex (0,5,8),true,(15429/100000)⟩, ⟨areaIndex (1,2,8),true,(166397/500000)⟩,
   ⟨areaIndex (0,2,8),true,(251749/1000000)⟩, ⟨areaIndex (2,5,8),true,(137117/500000)⟩, ⟨areaIndex (1,5,7),true,(168039/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 23,[481, 475, 23],⟨areaIndex (2,3,8),true,(13351/40000)⟩⟩, .regular ⟨.polynomial 67,[59, 22, 39],⟨areaIndex (2,5,9),true,(505561/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[477, 23, 47],⟨areaIndex (2,8,9),true,(159113/500000)⟩⟩, .regular ⟨.polynomial 68,[506, 55, 504, 4, 383],⟨areaIndex (0,1,9),true,(13093/100000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 479, 13, 485, 4],⟨areaIndex (0,2,7),true,(57511/500000)⟩⟩, .regular ⟨.polynomial 43,[7, 480, 13, 486, 5],⟨areaIndex (1,2,7),true,(122077/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[33, 482, 7, 57, 373],⟨areaIndex (1,2,4),true,(23853/62500)⟩⟩, .regular ⟨.polynomial 45,[490, 482, 488, 47, 7],⟨areaIndex (2,4,7),true,(144453/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[489, 484, 487, 0, 33],⟨areaIndex (2,7,9),true,(19473/200000)⟩⟩, .regular ⟨.polynomial 55,[15, 484, 490, 19, 9],⟨areaIndex (2,5,7),true,(175487/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 39, 13, 489, 435],⟨areaIndex (0,3,9),true,(22161/125000)⟩⟩, .regular ⟨.polynomial 7,[494, 482, 10, 484, 436],⟨areaIndex (3,4,8),true,(105383/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(105383/1000000)⟩, ⟨areaIndex (0,3,9),true,(22161/125000)⟩, ⟨areaIndex (2,5,7),true,(175487/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19473/200000)⟩, ⟨areaIndex (2,4,7),true,(144453/1000000)⟩, ⟨areaIndex (1,2,4),true,(23853/62500)⟩,
   ⟨areaIndex (1,2,7),true,(122077/1000000)⟩, ⟨areaIndex (0,2,7),true,(57511/500000)⟩, ⟨areaIndex (0,1,9),true,(13093/100000)⟩,
   ⟨areaIndex (2,8,9),true,(159113/500000)⟩, ⟨areaIndex (2,5,9),true,(505561/1000000)⟩, ⟨areaIndex (2,3,8),true,(13351/40000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 63,[495, 41, 460, 38, 437],⟨areaIndex (3,4,9),true,(53421/500000)⟩⟩, .regular ⟨.polynomial 8,[55, 478, 506, 489, 437],⟨areaIndex (0,4,9),true,(506257/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[7, 1, 501, 490, 39],⟨areaIndex (1,4,9),true,(661841/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 480, 500, 491, 466],⟨areaIndex (2,4,5),true,(201049/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[467, 440, 9, 481, 492],⟨areaIndex (1,4,5),false,(120453/500000)⟩⟩, .regular ⟨.polynomial 69,[0, 49, 468, 43, 504],⟨areaIndex (4,5,9),false,(130271/250000)⟩⟩,
   .regular ⟨.polynomial 46,[518, 2, 511, 45, 1],⟨areaIndex (0,2,5),true,(111187/500000)⟩⟩, .regular ⟨.polynomial 70,[0, 484, 512, 17, 443],⟨areaIndex (0,5,9),true,(356403/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 481, 17, 491, 51],⟨areaIndex (3,8,9),true,(15733/125000)⟩⟩, .regular ⟨.polynomial 56,[485, 482, 483, 43, 36],⟨areaIndex (7,8,9),true,(129741/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[18, 50, 8, 506, 473],⟨areaIndex (0,7,9),true,(9861/100000)⟩⟩, .regular ⟨.polynomial 32,[499, 523, 9, 50, 27, 508, 56],⟨areaIndex (0,2,4),true,(6679/20000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(6679/20000)⟩, ⟨areaIndex (0,7,9),true,(9861/100000)⟩, ⟨areaIndex (7,8,9),true,(129741/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15733/125000)⟩, ⟨areaIndex (0,5,9),true,(356403/1000000)⟩, ⟨areaIndex (0,2,5),true,(111187/500000)⟩,
   ⟨areaIndex (4,5,9),false,(130271/250000)⟩, ⟨areaIndex (1,4,5),false,(120453/500000)⟩, ⟨areaIndex (2,4,5),true,(201049/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(661841/1000000)⟩, ⟨areaIndex (0,4,9),true,(506257/1000000)⟩, ⟨areaIndex (3,4,9),true,(53421/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 47,[30, 508, 53, 18, 503, 35, 391],⟨areaIndex (1,3,7),true,(163973/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 496, 489, 31, 500, 498, 44],⟨areaIndex (2,4,8),true,(72643/500000)⟩⟩,
   .regular ⟨.polynomial 65,[529, 14, 19, 520, 527, 25, 408],⟨areaIndex (1,3,8),true,(109749/1000000)⟩⟩, .regular ⟨.polynomial 58,[33, 511, 513, 18, 54, 496, 483],⟨areaIndex (5,7,9),true,(235773/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 52, 509],⟨areaIndex (0,2,3),true,(104579/250000)⟩⟩, .regular ⟨.polynomial 60,[24, 6, 20],⟨areaIndex (0,2,9),true,(310997/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 5, 511],⟨areaIndex (1,2,3),true,(7581/20000)⟩⟩, .regular ⟨.polynomial 49,[25, 515, 22],⟨areaIndex (1,2,9),true,(156221/500000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 483, 497],⟨areaIndex (1,5,9),false,(856247/1000000)⟩⟩, .regular ⟨.polynomial 50,[58, 481, 509],⟨areaIndex (3,4,9),false,(284367/500000)⟩⟩,
   .regular ⟨.polynomial 36,[459, 33, 505],⟨areaIndex (2,5,8),false,(19209/40000)⟩⟩, .regular ⟨.polynomial 38,[23, 58, 499],⟨areaIndex (3,4,7),true,(173079/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(173079/500000)⟩, ⟨areaIndex (2,5,8),false,(19209/40000)⟩, ⟨areaIndex (3,4,9),false,(284367/500000)⟩,
   ⟨areaIndex (1,5,9),false,(856247/1000000)⟩, ⟨areaIndex (1,2,9),true,(156221/500000)⟩, ⟨areaIndex (1,2,3),true,(7581/20000)⟩,
   ⟨areaIndex (0,2,9),true,(310997/1000000)⟩, ⟨areaIndex (0,2,3),true,(104579/250000)⟩, ⟨areaIndex (5,7,9),true,(235773/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(109749/1000000)⟩, ⟨areaIndex (2,4,8),true,(72643/500000)⟩, ⟨areaIndex (1,3,7),true,(163973/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 39,[507, 15, 497],⟨areaIndex (3,5,9),true,(38983/125000)⟩⟩, .regular ⟨.polynomial 62,[501, 499, 15],⟨areaIndex (4,7,9),true,(315741/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[7],⟨areaIndex (1,2,5),true,(7581/20000)⟩⟩, .regular ⟨.polynomial 18,[45],⟨areaIndex (3,4,5),false,(127857/500000)⟩⟩,
   .regular ⟨.polynomial 19,[24],⟨areaIndex (2,3,4),false,(798951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[496, 32, 525, 35, 543, 12, 30],⟨areaIndex (0,3,7),true,(106013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[497, 33, 526, 36, 15, 41, 21],⟨areaIndex (3,7,8),true,(29799/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[498, 34, 527, 37, 59, 53, 504],⟨areaIndex (5,7,8),true,(29069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[3, 8, 36, 525, 523, 520],⟨areaIndex (2,7,9),true,(48799/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[4, 9, 37, 526, 4],⟨areaIndex (3,4,7),false,(280749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 10, 38, 527, 471, 519],⟨areaIndex (3,5,7),false,(626609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[6, 11, 39, 528, 494, 34],⟨areaIndex (4,7,9),false,(554849/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(554849/1000000)⟩, ⟨areaIndex (3,5,7),false,(626609/1000000)⟩, ⟨areaIndex (3,4,7),false,(280749/500000)⟩,
   ⟨areaIndex (2,7,9),true,(48799/500000)⟩, ⟨areaIndex (5,7,8),true,(29069/200000)⟩, ⟨areaIndex (3,7,8),true,(29799/200000)⟩,
   ⟨areaIndex (0,3,7),true,(106013/500000)⟩, ⟨areaIndex (2,3,4),false,(798951/1000000)⟩, ⟨areaIndex (3,4,5),false,(127857/500000)⟩,
   ⟨areaIndex (1,2,5),true,(7581/20000)⟩, ⟨areaIndex (4,7,9),true,(315741/1000000)⟩, ⟨areaIndex (3,5,9),true,(38983/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[7, 36, 22, 47, 29, 51, 541],⟨areaIndex (0,5,8),true,(155033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[8, 37, 23, 48, 10, 535, 534],⟨areaIndex (1,5,8),true,(233697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[9, 38, 24, 49, 474, 10],⟨areaIndex (4,5,8),false,(8451/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[51, 8, 526, 532, 22, 60],⟨areaIndex (0,2,7),true,(2309/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[52, 9, 527, 533, 33, 55, 3],⟨areaIndex (0,5,7),true,(10277/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[53, 10, 528, 534, 22, 61],⟨areaIndex (1,2,7),true,(15331/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[54, 11, 529, 535, 15, 540, 4],⟨areaIndex (1,5,7),true,(169453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,9, false⟩,[55, 12, 530, 536, 422, 18, 516],⟨areaIndex (5,7,9),false,(483391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[10, 520, 13, 44, 62, 40, 46],⟨areaIndex (2,5,8),true,(276479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[39, 518, 519, 523, 33, 38, 27],⟨areaIndex (0,2,8),true,(32263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[40, 519, 520, 524, 51, 19, 26],⟨areaIndex (1,2,8),true,(336681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[11, 37, 521, 523, 552, 6, 39],⟨areaIndex (0,5,8),true,(39003/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(39003/250000)⟩, ⟨areaIndex (1,2,8),true,(336681/1000000)⟩, ⟨areaIndex (0,2,8),true,(32263/125000)⟩,
   ⟨areaIndex (2,5,8),true,(276479/1000000)⟩, ⟨areaIndex (5,7,9),false,(483391/1000000)⟩, ⟨areaIndex (1,5,7),true,(169453/500000)⟩,
   ⟨areaIndex (1,2,7),true,(15331/125000)⟩, ⟨areaIndex (0,5,7),true,(10277/50000)⟩, ⟨areaIndex (0,2,7),true,(2309/20000)⟩,
   ⟨areaIndex (4,5,8),false,(8451/50000)⟩, ⟨areaIndex (1,5,8),true,(233697/1000000)⟩, ⟨areaIndex (0,5,8),true,(155033/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 20,[535, 16],⟨areaIndex (2,3,5),true,(149039/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 19, 542],⟨areaIndex (0,2,3),true,(105119/250000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 39, 17],⟨areaIndex (0,2,9),true,(155829/500000)⟩⟩, .regular ⟨.polynomial 22,[557, 3, 534],⟨areaIndex (0,3,5),true,(85503/250000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 39, 545],⟨areaIndex (1,2,3),true,(379621/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 549, 20],⟨areaIndex (1,2,9),true,(156623/500000)⟩⟩,
   .regular ⟨.polynomial 42,[491, 9, 537],⟨areaIndex (2,3,8),false,(537521/1000000)⟩⟩, .regular ⟨.polynomial 23,[548, 542, 24],⟨areaIndex (2,3,8),true,(66999/200000)⟩⟩,
   .regular ⟨.polynomial 67,[58, 23, 40],⟨areaIndex (2,5,9),true,(254429/500000)⟩⟩, .regular ⟨.polynomial 25,[544, 24, 47],⟨areaIndex (2,8,9),true,(320339/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[573, 55, 571, 4, 450],⟨areaIndex (0,1,9),true,(131809/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 546, 13, 552, 4],⟨areaIndex (0,2,7),true,(23481/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(23481/200000)⟩, ⟨areaIndex (0,1,9),true,(131809/1000000)⟩, ⟨areaIndex (2,8,9),true,(320339/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(254429/500000)⟩, ⟨areaIndex (2,3,8),true,(66999/200000)⟩, ⟨areaIndex (2,3,8),false,(537521/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(156623/500000)⟩, ⟨areaIndex (1,2,3),true,(379621/1000000)⟩, ⟨areaIndex (0,3,5),true,(85503/250000)⟩,
   ⟨areaIndex (0,2,9),true,(155829/500000)⟩, ⟨areaIndex (0,2,3),true,(105119/250000)⟩, ⟨areaIndex (2,3,5),true,(149039/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 43,[7, 547, 13, 553, 5],⟨areaIndex (1,2,7),true,(30983/250000)⟩⟩, .regular ⟨.polynomial 44,[34, 549, 7, 57, 440],⟨areaIndex (1,2,4),true,(48289/125000)⟩⟩,
   .regular ⟨.polynomial 45,[557, 549, 555, 48, 7],⟨areaIndex (2,4,7),true,(14521/100000)⟩⟩, .regular ⟨.polynomial 54,[556, 551, 554, 0, 34],⟨areaIndex (2,7,9),true,(48843/500000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 551, 557, 19, 9],⟨areaIndex (2,5,7),true,(88383/500000)⟩⟩, .regular ⟨.polynomial 5,[15, 40, 13, 556, 502],⟨areaIndex (0,3,9),true,(35929/200000)⟩⟩,
   .regular ⟨.polynomial 7,[561, 549, 10, 551, 503],⟨areaIndex (3,4,8),true,(26377/250000)⟩⟩, .regular ⟨.polynomial 63,[562, 42, 527, 39, 504],⟨areaIndex (3,4,9),true,(108409/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 545, 573, 556, 504],⟨areaIndex (0,4,9),true,(103081/200000)⟩⟩, .regular ⟨.polynomial 30,[7, 546, 566, 557, 532],⟨areaIndex (2,4,5),true,(25313/125000)⟩⟩,
   .regular ⟨.polynomial 30,[533, 506, 8, 547, 558],⟨areaIndex (1,4,5),false,(239031/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 49, 534, 43, 570],⟨areaIndex (4,5,9),false,(517223/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(517223/1000000)⟩, ⟨areaIndex (1,4,5),false,(239031/1000000)⟩, ⟨areaIndex (2,4,5),true,(25313/125000)⟩,
   ⟨areaIndex (0,4,9),true,(103081/200000)⟩, ⟨areaIndex (3,4,9),true,(108409/1000000)⟩, ⟨areaIndex (3,4,8),true,(26377/250000)⟩,
   ⟨areaIndex (0,3,9),true,(35929/200000)⟩, ⟨areaIndex (2,5,7),true,(88383/500000)⟩, ⟨areaIndex (2,7,9),true,(48843/500000)⟩,
   ⟨areaIndex (2,4,7),true,(14521/100000)⟩, ⟨areaIndex (1,2,4),true,(48289/125000)⟩, ⟨areaIndex (1,2,7),true,(30983/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 46,[584, 2, 577, 45, 1],⟨areaIndex (0,2,5),true,(45253/200000)⟩⟩, .regular ⟨.polynomial 70,[0, 550, 578, 16, 509],⟨areaIndex (0,5,9),true,(360953/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[47, 551, 571, 17, 510],⟨areaIndex (1,5,9),true,(130327/250000)⟩⟩, .regular ⟨.polynomial 31,[19, 548, 17, 558, 52],⟨areaIndex (3,8,9),true,(126911/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[552, 549, 550, 44, 37],⟨areaIndex (7,8,9),true,(16393/125000)⟩⟩, .regular ⟨.polynomial 71,[18, 51, 8, 573, 540],⟨areaIndex (0,7,9),true,(100129/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[566, 590, 9, 51, 27, 575, 57],⟨areaIndex (0,2,4),true,(341999/1000000)⟩⟩, .regular ⟨.polynomial 47,[30, 575, 54, 18, 570, 36, 458],⟨areaIndex (1,3,7),true,(82627/500000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 563, 556, 31, 567, 565, 45],⟨areaIndex (2,4,8),true,(72977/500000)⟩⟩, .regular ⟨.polynomial 65,[596, 14, 19, 587, 594, 25, 475],⟨areaIndex (1,3,8),true,(27633/250000)⟩⟩,
   .regular ⟨.polynomial 73,[39, 556, 578, 560, 7, 558, 38],⟨areaIndex (1,4,8),true,(183389/1000000)⟩⟩, .regular ⟨.polynomial 74,[21, 556, 580, 25, 56, 557, 519],⟨areaIndex (1,8,9),true,(17161/50000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(17161/50000)⟩, ⟨areaIndex (1,4,8),true,(183389/1000000)⟩, ⟨areaIndex (1,3,8),true,(27633/250000)⟩,
   ⟨areaIndex (2,4,8),true,(72977/500000)⟩, ⟨areaIndex (1,3,7),true,(82627/500000)⟩, ⟨areaIndex (0,2,4),true,(341999/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(100129/1000000)⟩, ⟨areaIndex (7,8,9),true,(16393/125000)⟩, ⟨areaIndex (3,8,9),true,(126911/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(130327/250000)⟩, ⟨areaIndex (0,5,9),true,(360953/1000000)⟩, ⟨areaIndex (0,2,5),true,(45253/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 59,[24, 54, 577],⟨areaIndex (0,2,3),true,(422431/1000000)⟩⟩, .regular ⟨.polynomial 14,[24, 5, 578],⟨areaIndex (1,2,3),true,(191093/500000)⟩⟩,
   .regular ⟨.polynomial 49,[25, 582, 22],⟨areaIndex (1,2,9),true,(157309/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 550, 564],⟨areaIndex (1,5,9),false,(213593/250000)⟩⟩,
   .regular ⟨.polynomial 36,[525, 32, 571],⟨areaIndex (2,5,8),false,(95801/200000)⟩⟩, .regular ⟨.polynomial 38,[22, 58, 565],⟨areaIndex (3,4,7),true,(347503/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[573, 14, 563],⟨areaIndex (3,5,9),true,(312911/1000000)⟩⟩, .regular ⟨.polynomial 62,[567, 565, 14],⟨areaIndex (4,7,9),true,(39643/125000)⟩⟩,
   .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(191093/500000)⟩⟩, .regular ⟨.polynomial 18,[44],⟨areaIndex (3,4,5),false,(50961/200000)⟩⟩,
   .regular ⟨.polynomial 19,[24],⟨areaIndex (2,3,4),false,(99687/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[562, 31, 591, 34, 609, 10, 29],⟨areaIndex (0,3,7),true,(213207/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(213207/1000000)⟩, ⟨areaIndex (2,3,4),false,(99687/125000)⟩, ⟨areaIndex (3,4,5),false,(50961/200000)⟩,
   ⟨areaIndex (1,2,5),true,(191093/500000)⟩, ⟨areaIndex (4,7,9),true,(39643/125000)⟩, ⟨areaIndex (3,5,9),true,(312911/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(347503/1000000)⟩, ⟨areaIndex (2,5,8),false,(95801/200000)⟩, ⟨areaIndex (1,5,9),false,(213593/250000)⟩,
   ⟨areaIndex (1,2,9),true,(157309/500000)⟩, ⟨areaIndex (1,2,3),true,(191093/500000)⟩, ⟨areaIndex (0,2,3),true,(422431/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[563, 32, 592, 35, 14, 40, 20],⟨areaIndex (3,7,8),true,(37489/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[564, 33, 593, 36, 59, 52, 570],⟨areaIndex (5,7,8),true,(73013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,7,9, false⟩,[561, 572, 14, 15, 594, 6],⟨areaIndex (7,8,9),true,(6569/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[4, 9, 36, 592, 590, 587],⟨areaIndex (2,7,9),true,(12233/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[5, 10, 37, 593, 5],⟨areaIndex (3,4,7),false,(279643/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 11, 38, 594, 538, 586],⟨areaIndex (3,5,7),false,(625237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[7, 12, 39, 595, 561, 34],⟨areaIndex (4,7,9),false,(553209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[8, 36, 22, 47, 30, 51, 608],⟨areaIndex (0,5,8),true,(156203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[9, 37, 23, 48, 11, 602, 601],⟨areaIndex (1,5,8),true,(58703/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[10, 38, 24, 49, 541, 11],⟨areaIndex (4,5,8),false,(168093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[51, 9, 593, 599, 21, 60],⟨areaIndex (0,2,7),true,(117743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[52, 10, 594, 600, 34, 55, 3],⟨areaIndex (0,5,7),true,(25987/125000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(25987/125000)⟩, ⟨areaIndex (0,2,7),true,(117743/1000000)⟩, ⟨areaIndex (4,5,8),false,(168093/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(58703/250000)⟩, ⟨areaIndex (0,5,8),true,(156203/1000000)⟩, ⟨areaIndex (4,7,9),false,(553209/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(625237/1000000)⟩, ⟨areaIndex (3,4,7),false,(279643/500000)⟩, ⟨areaIndex (2,7,9),true,(12233/125000)⟩,
   ⟨areaIndex (7,8,9),true,(6569/50000)⟩, ⟨areaIndex (5,7,8),true,(73013/500000)⟩, ⟨areaIndex (3,7,8),true,(37489/250000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[53, 11, 595, 601, 22, 61],⟨areaIndex (1,2,7),true,(199/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[54, 12, 596, 602, 16, 607, 4],⟨areaIndex (1,5,7),true,(341091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[9, 586, 13, 43, 61, 40, 45],⟨areaIndex (2,5,8),true,(278187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[39, 584, 585, 589, 49, 18, 24],⟨areaIndex (1,2,8),true,(169829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[9, 13, 586, 588, 617, 4, 38],⟨areaIndex (0,5,8),true,(1967/12500)⟩⟩, .regular ⟨.polynomial 20,[600, 15],⟨areaIndex (2,3,5),true,(186469/250000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 18, 607],⟨areaIndex (0,2,3),true,(8479/20000)⟩⟩, .regular ⟨.polynomial 52,[8, 37, 15],⟨areaIndex (0,2,9),true,(39467/125000)⟩⟩,
   .regular ⟨.polynomial 22,[622, 3, 599],⟨areaIndex (0,3,5),true,(1073/3125)⟩⟩, .regular ⟨.polynomial 40,[8, 37, 610],⟨areaIndex (1,2,3),true,(382629/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 614, 18],⟨areaIndex (1,2,9),true,(315239/1000000)⟩⟩, .regular ⟨.polynomial 42,[556, 8, 602],⟨areaIndex (2,3,8),false,(535813/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(535813/1000000)⟩, ⟨areaIndex (1,2,9),true,(315239/1000000)⟩, ⟨areaIndex (1,2,3),true,(382629/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(1073/3125)⟩, ⟨areaIndex (0,2,9),true,(39467/125000)⟩, ⟨areaIndex (0,2,3),true,(8479/20000)⟩,
   ⟨areaIndex (2,3,5),true,(186469/250000)⟩, ⟨areaIndex (0,5,8),true,(1967/12500)⟩, ⟨areaIndex (1,2,8),true,(169829/500000)⟩,
   ⟨areaIndex (2,5,8),true,(278187/1000000)⟩, ⟨areaIndex (1,5,7),true,(341091/1000000)⟩, ⟨areaIndex (1,2,7),true,(199/1600)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 23,[613, 607, 23],⟨areaIndex (2,3,8),true,(83989/250000)⟩⟩, .regular ⟨.polynomial 25,[608, 21, 22],⟨areaIndex (2,8,9),true,(80561/250000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 609, 10, 615, 2],⟨areaIndex (1,2,7),true,(25073/200000)⟩⟩, .regular ⟨.polynomial 44,[30, 611, 4, 53, 502],⟨areaIndex (1,2,4),true,(389909/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[619, 611, 617, 43, 4],⟨areaIndex (2,4,7),true,(145789/1000000)⟩⟩, .regular ⟨.polynomial 54,[618, 613, 616, 0, 30],⟨areaIndex (2,7,9),true,(97931/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 35, 9, 617, 563],⟨areaIndex (0,3,9),true,(181467/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 36, 625, 618, 564],⟨areaIndex (1,3,9),true,(194701/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[623, 611, 7, 613, 565],⟨areaIndex (3,4,8),true,(105607/1000000)⟩⟩, .regular ⟨.polynomial 63,[624, 38, 589, 35, 566],⟨areaIndex (3,4,9),true,(109673/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 607, 635, 618, 566],⟨areaIndex (0,4,9),true,(65343/125000)⟩⟩, .regular ⟨.polynomial 64,[7, 1, 630, 619, 36],⟨areaIndex (1,4,9),true,(333563/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(333563/500000)⟩, ⟨areaIndex (0,4,9),true,(65343/125000)⟩, ⟨areaIndex (3,4,9),true,(109673/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(105607/1000000)⟩, ⟨areaIndex (1,3,9),true,(194701/1000000)⟩, ⟨areaIndex (0,3,9),true,(181467/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(97931/1000000)⟩, ⟨areaIndex (2,4,7),true,(145789/1000000)⟩, ⟨areaIndex (1,2,4),true,(389909/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(25073/200000)⟩, ⟨areaIndex (2,8,9),true,(80561/250000)⟩, ⟨areaIndex (2,3,8),true,(83989/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 30,[8, 609, 629, 620, 595],⟨areaIndex (2,4,5),true,(101813/500000)⟩⟩, .regular ⟨.polynomial 30,[596, 569, 630, 621, 9],⟨areaIndex (4,5,9),false,(102763/200000)⟩⟩,
   .regular ⟨.polynomial 30,[597, 570, 10, 611, 622],⟨areaIndex (1,4,5),false,(47517/200000)⟩⟩, .regular ⟨.polynomial 46,[647, 2, 640, 42, 0],⟨areaIndex (0,2,5),true,(229309/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 609, 14, 619, 47],⟨areaIndex (3,8,9),true,(127791/1000000)⟩⟩, .regular ⟨.polynomial 56,[613, 610, 611, 39, 31],⟨areaIndex (7,8,9),true,(33061/250000)⟩⟩,
   .regular ⟨.polynomial 32,[626, 650, 7, 45, 22, 635, 50],⟨areaIndex (0,2,4),true,(87107/250000)⟩⟩, .regular ⟨.polynomial 47,[25, 635, 48, 16, 630, 29, 518],⟨areaIndex (1,3,7),true,(33251/200000)⟩⟩,
   .regular ⟨.polynomial 75,[7, 636, 617, 17, 628, 30, 519],⟨areaIndex (1,4,7),true,(344359/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 624, 617, 27, 628, 626, 39],⟨areaIndex (2,4,8),true,(73231/500000)⟩⟩,
   .regular ⟨.polynomial 65,[657, 13, 18, 648, 655, 21, 536],⟨areaIndex (1,3,8),true,(55569/500000)⟩⟩, .regular ⟨.polynomial 76,[25, 619, 642, 630, 19, 46, 48],⟨areaIndex (1,7,8),true,(200149/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(200149/1000000)⟩, ⟨areaIndex (1,3,8),true,(55569/500000)⟩, ⟨areaIndex (2,4,8),true,(73231/500000)⟩,
   ⟨areaIndex (1,4,7),true,(344359/1000000)⟩, ⟨areaIndex (1,3,7),true,(33251/200000)⟩, ⟨areaIndex (0,2,4),true,(87107/250000)⟩,
   ⟨areaIndex (7,8,9),true,(33061/250000)⟩, ⟨areaIndex (3,8,9),true,(127791/1000000)⟩, ⟨areaIndex (0,2,5),true,(229309/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(47517/200000)⟩, ⟨areaIndex (4,5,9),false,(102763/200000)⟩, ⟨areaIndex (2,4,5),true,(101813/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 48,[5, 617, 649, 22, 8, 618, 580],⟨areaIndex (0,8,9),true,(273523/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 5, 638],⟨areaIndex (1,2,3),true,(19231/50000)⟩⟩,
   .regular ⟨.polynomial 49,[23, 642, 20],⟨areaIndex (1,2,9),true,(39537/125000)⟩⟩, .regular ⟨.polynomial 77,[634, 21, 9],⟨areaIndex (2,8,9),true,(12927/40000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 51, 624],⟨areaIndex (3,4,7),true,(348563/1000000)⟩⟩, .regular ⟨.polynomial 39,[632, 12, 622],⟨areaIndex (3,5,9),true,(313791/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (1,2,5),true,(19231/50000)⟩⟩, .regular ⟨.polynomial 18,[37],⟨areaIndex (3,4,5),false,(63531/250000)⟩⟩,
   .regular ⟨.polynomial 19,[19],⟨areaIndex (2,3,4),false,(398187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[620, 27, 649, 30, 10, 32, 16],⟨areaIndex (3,7,8),true,(75359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[1, 5, 29, 647, 1],⟨areaIndex (3,4,7),false,(111517/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[2, 26, 13, 34, 4, 653, 652],⟨areaIndex (1,5,8),true,(235673/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(235673/1000000)⟩, ⟨areaIndex (3,4,7),false,(111517/200000)⟩, ⟨areaIndex (3,7,8),true,(75359/500000)⟩,
   ⟨areaIndex (2,3,4),false,(398187/500000)⟩, ⟨areaIndex (3,4,5),false,(63531/250000)⟩, ⟨areaIndex (1,2,5),true,(19231/50000)⟩,
   ⟨areaIndex (3,5,9),true,(313791/1000000)⟩, ⟨areaIndex (3,4,7),true,(348563/1000000)⟩, ⟨areaIndex (2,8,9),true,(12927/40000)⟩,
   ⟨areaIndex (1,2,9),true,(39537/125000)⟩, ⟨areaIndex (1,2,3),true,(19231/50000)⟩, ⟨areaIndex (0,8,9),true,(273523/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 2, 643, 649, 20, 39, 43],⟨areaIndex (0,5,7),true,(104941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,2, false⟩,[37, 3, 644, 650, 11, 45],⟨areaIndex (1,2,7),true,(125711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[38, 4, 645, 651, 7, 656, 2],⟨areaIndex (1,5,7),true,(171397/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[39, 5, 646, 652, 654, 17],⟨areaIndex (2,4,7),true,(145877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[26, 633, 634, 638, 36, 9, 13],⟨areaIndex (1,2,8),true,(170993/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(170993/500000)⟩, ⟨areaIndex (2,4,7),true,(145877/1000000)⟩, ⟨areaIndex (1,5,7),true,(171397/500000)⟩,
   ⟨areaIndex (1,2,7),true,(125711/1000000)⟩, ⟨areaIndex (0,5,7),true,(104941/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(181467/1000000)⟩, ⟨areaIndex (0,4,9),true,(65343/125000)⟩, ⟨areaIndex (0,5,7),true,(104941/500000)⟩,
   ⟨areaIndex (0,8,9),true,(273523/1000000)⟩, ⟨areaIndex (1,2,7),true,(125711/1000000)⟩, ⟨areaIndex (1,2,8),true,(170993/500000)⟩,
   ⟨areaIndex (1,2,9),true,(39537/125000)⟩, ⟨areaIndex (1,3,7),true,(33251/200000)⟩, ⟨areaIndex (1,3,9),true,(194701/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(344359/1000000)⟩, ⟨areaIndex (1,4,9),true,(333563/500000)⟩, ⟨areaIndex (1,5,7),true,(171397/500000)⟩,
   ⟨areaIndex (1,7,8),true,(200149/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(83989/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(101813/500000)⟩, ⟨areaIndex (2,4,7),true,(145877/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(73231/500000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(12927/40000)⟩, ⟨areaIndex (3,4,5),false,(63531/250000)⟩, ⟨areaIndex (3,4,7),true,(348563/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(111517/200000)⟩, ⟨areaIndex (3,4,8),true,(105607/1000000)⟩, ⟨areaIndex (3,4,9),true,(109673/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(313791/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(127791/1000000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hsub : exported.all (state51.contains) = true := by decide +kernel
  intro e he
  exact hb52 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppppmStage0
