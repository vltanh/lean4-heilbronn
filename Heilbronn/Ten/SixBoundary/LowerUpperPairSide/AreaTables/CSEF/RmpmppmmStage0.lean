module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppmmStage0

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
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(411435457/500000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,8,9),false,(76696447357/125000000000)⟩,
   ⟨areaIndex (2,5,9),false,(28001935873/31250000000)⟩, ⟨areaIndex (2,4,9),false,(51061038067/62500000000)⟩, ⟨areaIndex (2,3,9),false,(230934688629/500000000000)⟩,
   ⟨areaIndex (2,3,8),false,(163530787477/250000000000)⟩, ⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(894341/1000000)⟩, ⟨areaIndex (1,4,5),false,(147501/500000)⟩, ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,9),false,(2269486653/3906250000)⟩,
   ⟨areaIndex (1,2,5),false,(48513/62500)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(414407423533/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(776209632863/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(162310823497/200000000000)⟩, ⟨areaIndex (0,2,3),false,(43933703463/50000000000)⟩, ⟨areaIndex (0,1,9),false,(86399572819/125000000000)⟩,
   ⟨areaIndex (0,1,5),false,(129828757689/500000000000)⟩, ⟨areaIndex (0,1,4),false,(147501/500000)⟩, ⟨areaIndex (0,1,3),false,(18448889489/25000000000)⟩,
   ⟨areaIndex (0,1,2),false,(1618442193/3125000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(38216064039/62500000000)⟩,
   ⟨areaIndex (1,3,4),true,(352499/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(10401222873/50000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (411435457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (76696447357/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (28001935873/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (163530787477/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (704013608767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (776209632863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (162310823497/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43933703463/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (86399572819/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (129828757689/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (147501/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (18448889489/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (1618442193/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (10401222873/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 3 5 2 4 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 9 2 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 9 0 1 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,4,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 7 1 3 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,3,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,5,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 3 4 5 8 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,4,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (0,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 0 7 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 9 0 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 7 8 1 2 3 4

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 8 9 0 2 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,4,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,7,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,3,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 42, 33],⟨areaIndex (2,4,8),false,(246867/500000)⟩⟩, .regular ⟨.polynomial 1,[68, 51, 66, 55, 27],⟨areaIndex (1,2,5),true,(56109/500000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 50, 66, 53, 11],⟨areaIndex (0,1,3),true,(252893/1000000)⟩⟩, .regular ⟨.polynomial 3,[47, 42, 45, 43, 11],⟨areaIndex (2,5,8),true,(54301/500000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 41, 47, 43, 10],⟨areaIndex (2,4,7),true,(111891/1000000)⟩⟩, .regular ⟨.polynomial 5,[49, 42, 48, 1, 11],⟨areaIndex (2,5,7),true,(114109/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 38, 48, 40, 13],⟨areaIndex (3,4,8),true,(18821/200000)⟩⟩, .regular ⟨.polynomial 7,[72, 51, 66, 5, 19],⟨areaIndex (0,2,5),true,(48401/500000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 36, 43, 1, 7],⟨areaIndex (3,8,9),true,(105729/1000000)⟩⟩, .regular ⟨.polynomial 9,[37, 53, 44, 43, 47, 41, 9],⟨areaIndex (2,4,8),true,(141499/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 38, 42, 48, 52, 39, 11],⟨areaIndex (2,5,8),true,(6711/40000)⟩⟩, .regular ⟨.polynomial 11,[62, 66, 71, 57, 77, 42, 37],⟨areaIndex (4,7,9),true,(68661/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(68661/500000)⟩, ⟨areaIndex (2,5,8),true,(6711/40000)⟩, ⟨areaIndex (2,4,8),true,(141499/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(105729/1000000)⟩, ⟨areaIndex (0,2,5),true,(48401/500000)⟩, ⟨areaIndex (3,4,8),true,(18821/200000)⟩,
   ⟨areaIndex (2,5,7),true,(114109/1000000)⟩, ⟨areaIndex (2,4,7),true,(111891/1000000)⟩, ⟨areaIndex (2,5,8),true,(54301/500000)⟩,
   ⟨areaIndex (0,1,3),true,(252893/1000000)⟩, ⟨areaIndex (1,2,5),true,(56109/500000)⟩, ⟨areaIndex (2,4,8),false,(246867/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 67, 71, 58, 77, 43, 38],⟨areaIndex (5,7,9),true,(123939/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 48, 53, 4, 57, 41, 21],⟨areaIndex (5,8,9),true,(58713/500000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 70, 7],⟨areaIndex (0,3,4),true,(56021/200000)⟩⟩, .regular ⟨.polynomial 15,[23, 58, 10],⟨areaIndex (3,4,7),false,(660843/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 6, 9],⟨areaIndex (2,3,8),false,(63013/100000)⟩⟩, .regular ⟨.polynomial 17,[12, 53, 5],⟨areaIndex (2,4,9),true,(342213/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 54, 5],⟨areaIndex (2,5,9),true,(41381/125000)⟩⟩, .regular ⟨.polynomial 19,[51, 10, 5],⟨areaIndex (3,5,9),true,(63231/200000)⟩⟩,
   .regular ⟨.polynomial 20,[74],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[67],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[42, 59, 78, 85, 82, 67, 3],⟨areaIndex (3,5,7),true,(339591/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(339591/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(63231/200000)⟩, ⟨areaIndex (2,5,9),true,(41381/125000)⟩,
   ⟨areaIndex (2,4,9),true,(342213/1000000)⟩, ⟨areaIndex (2,3,8),false,(63013/100000)⟩, ⟨areaIndex (3,4,7),false,(660843/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(56021/200000)⟩, ⟨areaIndex (5,8,9),true,(58713/500000)⟩, ⟨areaIndex (5,7,9),true,(123939/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[43, 60, 79, 86, 82, 66, 15],⟨areaIndex (3,7,8),true,(11963/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[43, 18, 81, 83, 80, 56, 13],⟨areaIndex (7,8,9),true,(97973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[43, 69, 75, 79, 92, 89, 11],⟨areaIndex (0,4,7),true,(142753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[44, 70, 76, 80, 74, 67, 61],⟨areaIndex (4,5,7),true,(12049/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[36, 21, 18, 70, 95, 25, 94],⟨areaIndex (0,1,8),true,(123213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[37, 22, 19, 71, 21, 88, 86],⟨areaIndex (0,5,8),true,(123813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[38, 23, 20, 72, 9, 80, 77],⟨areaIndex (1,5,8),true,(20717/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[9, 63, 20, 73, 39, 71],⟨areaIndex (2,4,8),false,(239079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[10, 64, 21, 74, 77, 66],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[11, 65, 22, 75, 74, 13],⟨areaIndex (3,8,9),true,(106787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[17, 9, 71, 77, 26, 93, 4],⟨areaIndex (0,5,7),true,(63839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[18, 10, 72, 78, 14, 85, 4],⟨areaIndex (1,5,7),true,(11219/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(11219/40000)⟩, ⟨areaIndex (0,5,7),true,(63839/500000)⟩, ⟨areaIndex (3,8,9),true,(106787/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(99767/1000000)⟩, ⟨areaIndex (2,4,8),false,(239079/500000)⟩, ⟨areaIndex (1,5,8),true,(20717/100000)⟩,
   ⟨areaIndex (0,5,8),true,(123813/1000000)⟩, ⟨areaIndex (0,1,8),true,(123213/1000000)⟩, ⟨areaIndex (4,5,7),true,(12049/125000)⟩,
   ⟨areaIndex (0,4,7),true,(142753/1000000)⟩, ⟨areaIndex (7,8,9),true,(97973/1000000)⟩, ⟨areaIndex (3,7,8),true,(11963/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[19, 11, 73, 79, 81, 26],⟨areaIndex (2,4,7),true,(12331/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[20, 12, 74, 80, 81, 26],⟨areaIndex (2,5,7),true,(31797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[41, 25, 74, 0, 28, 68, 66],⟨areaIndex (4,7,8),true,(24927/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[41, 13, 75, 76, 106, 10, 103],⟨areaIndex (0,1,7),true,(125771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[24, 1, 15, 7, 99, 97, 5],⟨areaIndex (0,5,8),true,(63149/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[42, 69, 7, 8, 38, 107, 105],⟨areaIndex (0,1,8),true,(37577/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[43, 70, 8, 9, 87, 24],⟨areaIndex (2,4,8),true,(28439/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[44, 71, 9, 10, 87, 83, 24],⟨areaIndex (2,5,8),true,(216901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[45, 72, 10, 11, 20, 16, 31],⟨areaIndex (5,7,8),true,(66471/500000)⟩⟩, .support 23 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [24, 55] ⟨areaIndex (1,2,4),true,(24931/100000)⟩,
   .regular ⟨.polynomial 24,[83, 7],⟨areaIndex (2,3,4),true,(349779/500000)⟩⟩, .regular ⟨.polynomial 25,[84, 2],⟨areaIndex (2,3,5),true,(91599/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(91599/125000)⟩, ⟨areaIndex (2,3,4),true,(349779/500000)⟩, ⟨areaIndex (1,2,4),true,(24931/100000)⟩,
   ⟨areaIndex (5,7,8),true,(66471/500000)⟩, ⟨areaIndex (2,5,8),true,(216901/1000000)⟩, ⟨areaIndex (2,4,8),true,(28439/200000)⟩,
   ⟨areaIndex (0,1,8),true,(37577/250000)⟩, ⟨areaIndex (0,5,8),true,(63149/500000)⟩, ⟨areaIndex (0,1,7),true,(125771/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(24927/250000)⟩, ⟨areaIndex (2,5,7),true,(31797/250000)⟩, ⟨areaIndex (2,4,7),true,(12331/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[8, 103, 94],⟨areaIndex (0,1,9),true,(311771/1000000)⟩⟩, .regular ⟨.polynomial 27,[107, 105, 16],⟨areaIndex (0,3,4),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[108, 9, 82],⟨areaIndex (0,3,5),true,(156149/500000)⟩⟩, .regular ⟨.polynomial 29,[29, 7, 83],⟨areaIndex (2,3,8),false,(597099/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[95, 89, 27],⟨areaIndex (2,3,8),true,(30563/100000)⟩⟩, .regular ⟨.polynomial 31,[16, 89, 41],⟨areaIndex (2,4,9),true,(11051/31250)⟩⟩,
   .regular ⟨.polynomial 32,[91, 90, 28],⟨areaIndex (2,8,9),true,(283973/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 21, 83],⟨areaIndex (3,4,9),true,(149777/500000)⟩⟩,
   .regular ⟨.polynomial 2,[122, 104, 7, 107, 65],⟨areaIndex (0,1,3),true,(139363/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 94, 100, 14, 5],⟨areaIndex (2,4,7),true,(26221/200000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 95, 101, 14, 6],⟨areaIndex (2,5,7),true,(147917/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 91, 6, 93, 37],⟨areaIndex (3,4,8),true,(103067/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(103067/1000000)⟩, ⟨areaIndex (2,5,7),true,(147917/1000000)⟩, ⟨areaIndex (2,4,7),true,(26221/200000)⟩,
   ⟨areaIndex (0,1,3),true,(139363/500000)⟩, ⟨areaIndex (3,4,9),true,(149777/500000)⟩, ⟨areaIndex (2,8,9),true,(283973/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(11051/31250)⟩, ⟨areaIndex (2,3,8),true,(30563/100000)⟩, ⟨areaIndex (2,3,8),false,(597099/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(156149/500000)⟩, ⟨areaIndex (0,3,4),true,(285767/1000000)⟩, ⟨areaIndex (0,1,9),true,(311771/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[123, 90, 117, 17, 37],⟨areaIndex (0,4,8),true,(106439/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 95, 108, 14, 74],⟨areaIndex (2,4,5),true,(27143/250000)⟩⟩,
   .regular ⟨.polynomial 7,[127, 14, 11, 41, 74],⟨areaIndex (0,2,5),true,(156821/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 91, 8, 3, 31],⟨areaIndex (3,8,9),true,(60327/500000)⟩⟩,
   .regular ⟨.polynomial 36,[115, 119, 8, 24, 112, 37, 73],⟨areaIndex (0,3,7),true,(15997/100000)⟩⟩, .regular ⟨.polynomial 9,[93, 17, 10, 99, 11, 97, 65],⟨areaIndex (2,4,8),true,(484/3125)⟩⟩,
   .regular ⟨.polynomial 37,[120, 96, 116, 0, 45, 6, 44],⟨areaIndex (1,4,8),true,(41181/250000)⟩⟩, .regular ⟨.polynomial 11,[118, 122, 17, 113, 133, 98, 93],⟨areaIndex (4,7,9),true,(5527/40000)⟩⟩,
   .regular ⟨.polynomial 12,[118, 123, 17, 114, 133, 99, 94],⟨areaIndex (5,7,9),true,(25627/200000)⟩⟩, .regular ⟨.polynomial 13,[103, 14, 7, 5, 21, 97, 77],⟨areaIndex (5,8,9),true,(24871/200000)⟩⟩,
   .regular ⟨.polynomial 38,[132, 5, 113],⟨areaIndex (0,2,3),true,(34597/100000)⟩⟩, .regular ⟨.polynomial 14,[129, 10, 11],⟨areaIndex (0,3,4),true,(151253/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(151253/500000)⟩, ⟨areaIndex (0,2,3),true,(34597/100000)⟩, ⟨areaIndex (5,8,9),true,(24871/200000)⟩,
   ⟨areaIndex (5,7,9),true,(25627/200000)⟩, ⟨areaIndex (4,7,9),true,(5527/40000)⟩, ⟨areaIndex (1,4,8),true,(41181/250000)⟩,
   ⟨areaIndex (2,4,8),true,(484/3125)⟩, ⟨areaIndex (0,3,7),true,(15997/100000)⟩, ⟨areaIndex (3,8,9),true,(60327/500000)⟩,
   ⟨areaIndex (0,2,5),true,(156821/1000000)⟩, ⟨areaIndex (2,4,5),true,(27143/250000)⟩, ⟨areaIndex (0,4,8),true,(106439/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 39,[36, 118, 3],⟨areaIndex (1,5,9),true,(50161/100000)⟩⟩, .regular ⟨.polynomial 15,[81, 116, 15],⟨areaIndex (3,4,7),false,(641629/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 110, 5],⟨areaIndex (2,5,9),true,(92263/250000)⟩⟩, .regular ⟨.polynomial 19,[107, 11, 5],⟨areaIndex (3,5,9),true,(338009/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[29],⟨areaIndex (2,4,5),false,(150221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[100, 123, 132, 37, 16, 10, 105],⟨areaIndex (4,7,8),true,(52229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[97, 114, 133, 140, 27, 30, 2],⟨areaIndex (3,5,7),true,(93023/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[98, 115, 134, 141, 137, 26, 15],⟨areaIndex (3,7,8),true,(125199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[98, 20, 19, 138, 135, 111, 12],⟨areaIndex (7,8,9),true,(98069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[98, 124, 130, 134, 128, 19, 115],⟨areaIndex (4,5,7),true,(96783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[90, 22, 16, 29, 19, 31, 139],⟨areaIndex (0,5,8),true,(13983/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[91, 23, 17, 30, 62, 133, 130],⟨areaIndex (1,5,8),true,(108391/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(108391/500000)⟩, ⟨areaIndex (0,5,8),true,(13983/100000)⟩, ⟨areaIndex (4,5,7),true,(96783/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(98069/1000000)⟩, ⟨areaIndex (3,7,8),true,(125199/1000000)⟩, ⟨areaIndex (3,5,7),true,(93023/250000)⟩,
   ⟨areaIndex (4,7,8),true,(52229/500000)⟩, ⟨areaIndex (2,4,5),false,(150221/500000)⟩, ⟨areaIndex (3,5,9),true,(338009/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(92263/250000)⟩, ⟨areaIndex (3,4,7),false,(641629/1000000)⟩, ⟨areaIndex (1,5,9),true,(50161/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[62, 116, 40, 31, 100, 97, 131],⟨areaIndex (1,4,8),false,(545261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[63, 117, 41, 32, 93, 23],⟨areaIndex (2,4,8),false,(28041/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[64, 118, 42, 33, 127, 10],⟨areaIndex (3,8,9),true,(61717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[35, 7, 124, 130, 150, 15, 26],⟨areaIndex (0,4,7),true,(158277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 8, 125, 131, 25, 37, 5],⟨areaIndex (0,5,7),true,(34051/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[37, 9, 126, 132, 43, 140, 22],⟨areaIndex (1,4,7),true,(266609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[38, 10, 127, 133, 69, 140, 6],⟨areaIndex (1,5,7),true,(291299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[39, 11, 128, 134, 44, 25],⟨areaIndex (2,4,7),true,(133081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[94, 11, 128, 129, 159, 50, 43],⟨areaIndex (0,1,7),true,(26969/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[19, 15, 13, 33, 42, 150, 4],⟨areaIndex (0,5,8),true,(141111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[95, 122, 7, 34, 37, 160, 45],⟨areaIndex (0,1,8),true,(7973/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[96, 123, 8, 35, 24, 158, 156],⟨areaIndex (0,2,8),true,(4741/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(4741/20000)⟩, ⟨areaIndex (0,1,8),true,(7973/50000)⟩, ⟨areaIndex (0,5,8),true,(141111/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(26969/200000)⟩, ⟨areaIndex (2,4,7),true,(133081/1000000)⟩, ⟨areaIndex (1,5,7),true,(291299/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(266609/1000000)⟩, ⟨areaIndex (0,5,7),true,(34051/200000)⟩, ⟨areaIndex (0,4,7),true,(158277/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(61717/500000)⟩, ⟨areaIndex (2,4,8),false,(28041/62500)⟩, ⟨areaIndex (1,4,8),false,(545261/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[97, 124, 9, 36, 146, 143, 23],⟨areaIndex (1,5,8),true,(116121/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[98, 125, 10, 37, 49, 35, 22],⟨areaIndex (2,5,8),true,(46181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[99, 126, 11, 38, 19, 16, 29],⟨areaIndex (5,7,8),true,(34583/250000)⟩⟩, .regular ⟨.polynomial 24,[136, 21],⟨areaIndex (2,3,4),true,(176077/250000)⟩⟩,
   .regular ⟨.polynomial 25,[137, 1],⟨areaIndex (2,3,5),true,(369091/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 156, 147],⟨areaIndex (0,1,9),true,(64169/200000)⟩⟩,
   .regular ⟨.polynomial 28,[160, 8, 134],⟨areaIndex (0,3,5),true,(327111/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 149, 35],⟨areaIndex (1,4,9),true,(62223/125000)⟩⟩,
   .regular ⟨.polynomial 29,[82, 6, 136],⟨areaIndex (2,3,8),false,(116619/200000)⟩⟩, .regular ⟨.polynomial 30,[148, 142, 25],⟨areaIndex (2,3,8),true,(311199/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 142, 38],⟨areaIndex (2,4,9),true,(11383/31250)⟩⟩, .regular ⟨.polynomial 32,[144, 143, 26],⟨areaIndex (2,8,9),true,(284069/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(284069/1000000)⟩, ⟨areaIndex (2,4,9),true,(11383/31250)⟩, ⟨areaIndex (2,3,8),true,(311199/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(116619/200000)⟩, ⟨areaIndex (1,4,9),true,(62223/125000)⟩, ⟨areaIndex (0,3,5),true,(327111/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(64169/200000)⟩, ⟨areaIndex (2,3,5),true,(369091/500000)⟩, ⟨areaIndex (2,3,4),true,(176077/250000)⟩,
   ⟨areaIndex (5,7,8),true,(34583/250000)⟩, ⟨areaIndex (2,5,8),true,(46181/200000)⟩, ⟨areaIndex (1,5,8),true,(116121/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[48, 21, 136],⟨areaIndex (3,4,9),true,(319501/1000000)⟩⟩, .regular ⟨.polynomial 2,[175, 157, 7, 160, 118],⟨areaIndex (0,1,3),true,(285879/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[164, 48, 89, 10, 88],⟨areaIndex (1,2,4),true,(250047/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 148, 154, 45, 6],⟨areaIndex (2,4,7),true,(27407/200000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 149, 155, 14, 7],⟨areaIndex (2,5,7),true,(154563/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 145, 7, 147, 91],⟨areaIndex (3,4,8),true,(833/8000)⟩⟩,
   .regular ⟨.polynomial 34,[177, 144, 171, 48, 37],⟨areaIndex (0,4,8),true,(56167/500000)⟩⟩, .regular ⟨.polynomial 35,[4, 149, 162, 15, 128],⟨areaIndex (2,4,5),true,(109209/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[167, 144, 12, 2, 117],⟨areaIndex (1,4,8),true,(169159/1000000)⟩⟩, .regular ⟨.polynomial 43,[164, 145, 13, 147, 32],⟨areaIndex (4,5,9),true,(102923/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[183, 17, 15, 97, 130],⟨areaIndex (0,2,5),true,(161501/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 147, 11, 5, 33],⟨areaIndex (3,8,9),true,(65217/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(65217/500000)⟩, ⟨areaIndex (0,2,5),true,(161501/1000000)⟩, ⟨areaIndex (4,5,9),true,(102923/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(169159/1000000)⟩, ⟨areaIndex (2,4,5),true,(109209/1000000)⟩, ⟨areaIndex (0,4,8),true,(56167/500000)⟩,
   ⟨areaIndex (3,4,8),true,(833/8000)⟩, ⟨areaIndex (2,5,7),true,(154563/1000000)⟩, ⟨areaIndex (2,4,7),true,(27407/200000)⟩,
   ⟨areaIndex (1,2,4),true,(250047/1000000)⟩, ⟨areaIndex (0,1,3),true,(285879/1000000)⟩, ⟨areaIndex (3,4,9),true,(319501/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[171, 175, 11, 27, 168, 32, 129],⟨areaIndex (0,3,7),true,(8543/50000)⟩⟩, .regular ⟨.polynomial 44,[151, 162, 149, 20, 3, 15, 129],⟨areaIndex (5,8,9),true,(25257/200000)⟩⟩,
   .regular ⟨.polynomial 9,[150, 21, 14, 156, 15, 154, 122],⟨areaIndex (2,4,8),true,(156701/1000000)⟩⟩, .regular ⟨.polynomial 11,[174, 178, 51, 169, 189, 154, 149],⟨areaIndex (4,7,9),true,(28057/200000)⟩⟩,
   .regular ⟨.polynomial 12,[174, 179, 21, 170, 189, 155, 150],⟨areaIndex (5,7,9),true,(65001/500000)⟩⟩, .regular ⟨.polynomial 38,[187, 4, 168],⟨areaIndex (0,2,3),true,(17843/50000)⟩⟩,
   .regular ⟨.polynomial 14,[184, 11, 12],⟨areaIndex (0,3,4),true,(309459/1000000)⟩⟩, .regular ⟨.polynomial 39,[36, 173, 2],⟨areaIndex (1,5,9),true,(514301/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[136, 171, 16],⟨areaIndex (3,4,7),false,(635699/1000000)⟩⟩, .regular ⟨.polynomial 18,[16, 165, 4],⟨areaIndex (2,5,9),true,(75513/200000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 10, 158],⟨areaIndex (3,4,9),true,(327559/1000000)⟩⟩, .regular ⟨.polynomial 22,[31],⟨areaIndex (2,4,5),false,(73923/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(73923/250000)⟩, ⟨areaIndex (3,4,9),true,(327559/1000000)⟩, ⟨areaIndex (2,5,9),true,(75513/200000)⟩,
   ⟨areaIndex (3,4,7),false,(635699/1000000)⟩, ⟨areaIndex (1,5,9),true,(514301/1000000)⟩, ⟨areaIndex (0,3,4),true,(309459/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(17843/50000)⟩, ⟨areaIndex (5,7,9),true,(65001/500000)⟩, ⟨areaIndex (4,7,9),true,(28057/200000)⟩,
   ⟨areaIndex (2,4,8),true,(156701/1000000)⟩, ⟨areaIndex (5,8,9),true,(25257/200000)⟩, ⟨areaIndex (0,3,7),true,(8543/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[155, 178, 187, 39, 17, 15, 160],⟨areaIndex (4,7,8),true,(13231/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[156, 179, 188, 40, 39, 36, 11],⟨areaIndex (5,7,8),true,(17817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[153, 170, 189, 196, 192, 28, 14],⟨areaIndex (3,7,8),true,(15907/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[153, 21, 20, 193, 190, 166, 11],⟨areaIndex (7,8,9),true,(19661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[144, 22, 13, 30, 17, 33, 193],⟨areaIndex (0,5,8),true,(143613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[115, 169, 39, 31, 153, 150, 184],⟨areaIndex (1,4,8),false,(539121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[116, 170, 40, 32, 146, 22],⟨areaIndex (2,4,8),false,(88491/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[34, 4, 176, 182, 13, 43],⟨areaIndex (0,2,7),true,(23681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[35, 5, 177, 183, 203, 13, 25],⟨areaIndex (0,4,7),true,(164657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 6, 178, 184, 22, 38, 4],⟨areaIndex (0,5,7),true,(176783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[37, 7, 179, 185, 31, 193, 25],⟨areaIndex (1,4,7),true,(10891/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[38, 8, 180, 186, 122, 193, 46],⟨areaIndex (1,5,7),true,(18933/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(18933/62500)⟩, ⟨areaIndex (1,4,7),true,(10891/40000)⟩, ⟨areaIndex (0,5,7),true,(176783/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(164657/1000000)⟩, ⟨areaIndex (0,2,7),true,(23681/250000)⟩, ⟨areaIndex (2,4,8),false,(88491/200000)⟩,
   ⟨areaIndex (1,4,8),false,(539121/1000000)⟩, ⟨areaIndex (0,5,8),true,(143613/1000000)⟩, ⟨areaIndex (7,8,9),true,(19661/200000)⟩,
   ⟨areaIndex (3,7,8),true,(15907/125000)⟩, ⟨areaIndex (5,7,8),true,(17817/125000)⟩, ⟨areaIndex (4,7,8),true,(13231/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[39, 9, 181, 187, 44, 21],⟨areaIndex (2,4,7),true,(5493/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[147, 9, 181, 182, 212, 50, 43],⟨areaIndex (0,1,7),true,(17201/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[17, 13, 11, 32, 43, 203, 4],⟨areaIndex (0,5,8),true,(18213/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[148, 175, 27, 33, 37, 213, 45],⟨areaIndex (0,1,8),true,(32419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[149, 176, 28, 34, 22, 211, 209],⟨areaIndex (0,2,8),true,(119309/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[150, 177, 29, 35, 199, 196, 21],⟨areaIndex (1,5,8),true,(234749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[151, 178, 30, 36, 49, 34, 20],⟨areaIndex (2,5,8),true,(116879/500000)⟩⟩, .regular ⟨.polynomial 24,[188, 18],⟨areaIndex (2,3,4),true,(352849/500000)⟩⟩,
   .regular ⟨.polynomial 25,[189, 18],⟨areaIndex (2,3,5),true,(371193/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 208, 199],⟨areaIndex (0,1,9),true,(40451/125000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 33, 197],⟨areaIndex (0,2,3),true,(44823/125000)⟩⟩, .regular ⟨.polynomial 28,[213, 8, 187],⟨areaIndex (0,3,5),true,(41463/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(41463/125000)⟩, ⟨areaIndex (0,2,3),true,(44823/125000)⟩, ⟨areaIndex (0,1,9),true,(40451/125000)⟩,
   ⟨areaIndex (2,3,5),true,(371193/500000)⟩, ⟨areaIndex (2,3,4),true,(352849/500000)⟩, ⟨areaIndex (2,5,8),true,(116879/500000)⟩,
   ⟨areaIndex (1,5,8),true,(234749/1000000)⟩, ⟨areaIndex (0,2,8),true,(119309/500000)⟩, ⟨areaIndex (0,1,8),true,(32419/200000)⟩,
   ⟨areaIndex (0,5,8),true,(18213/125000)⟩, ⟨areaIndex (0,1,7),true,(17201/125000)⟩, ⟨areaIndex (2,4,7),true,(5493/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[13, 202, 32],⟨areaIndex (1,4,9),true,(12639/25000)⟩⟩, .regular ⟨.polynomial 29,[135, 6, 189],⟨areaIndex (2,3,8),false,(290121/500000)⟩⟩,
   .regular ⟨.polynomial 30,[201, 195, 23],⟨areaIndex (2,3,8),true,(39157/125000)⟩⟩, .regular ⟨.polynomial 31,[14, 195, 35],⟨areaIndex (2,4,9),true,(37061/100000)⟩⟩,
   .regular ⟨.polynomial 32,[197, 196, 24],⟨areaIndex (2,8,9),true,(56861/200000)⟩⟩, .regular ⟨.polynomial 2,[227, 209, 7, 212, 170],⟨areaIndex (0,1,3),true,(288057/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 199, 13, 205, 4],⟨areaIndex (0,2,7),true,(47859/500000)⟩⟩, .regular ⟨.polynomial 41,[217, 47, 142, 11, 141],⟨areaIndex (1,2,4),true,(250671/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 201, 207, 41, 6],⟨areaIndex (2,4,7),true,(138223/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 202, 208, 14, 7],⟨areaIndex (2,5,7),true,(78227/500000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 198, 7, 200, 144],⟨areaIndex (3,4,8),true,(104479/1000000)⟩⟩, .regular ⟨.polynomial 34,[230, 197, 224, 44, 35],⟨areaIndex (0,4,8),true,(14339/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(14339/125000)⟩, ⟨areaIndex (3,4,8),true,(104479/1000000)⟩, ⟨areaIndex (2,5,7),true,(78227/500000)⟩,
   ⟨areaIndex (2,4,7),true,(138223/1000000)⟩, ⟨areaIndex (1,2,4),true,(250671/1000000)⟩, ⟨areaIndex (0,2,7),true,(47859/500000)⟩,
   ⟨areaIndex (0,1,3),true,(288057/1000000)⟩, ⟨areaIndex (2,8,9),true,(56861/200000)⟩, ⟨areaIndex (2,4,9),true,(37061/100000)⟩,
   ⟨areaIndex (2,3,8),true,(39157/125000)⟩, ⟨areaIndex (2,3,8),false,(290121/500000)⟩, ⟨areaIndex (1,4,9),true,(12639/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[4, 202, 215, 16, 181],⟨areaIndex (2,4,5),true,(54719/500000)⟩⟩, .regular ⟨.polynomial 42,[220, 197, 12, 2, 170],⟨areaIndex (1,4,8),true,(170583/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[217, 198, 13, 200, 32],⟨areaIndex (4,5,9),true,(105437/1000000)⟩⟩, .regular ⟨.polynomial 7,[236, 18, 15, 150, 183],⟨areaIndex (0,2,5),true,(16319/100000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 200, 11, 5, 33],⟨areaIndex (3,8,9),true,(132977/1000000)⟩⟩, .regular ⟨.polynomial 36,[224, 228, 42, 27, 221, 32, 182],⟨areaIndex (0,3,7),true,(175077/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 32, 208, 11, 5, 0, 152],⟨areaIndex (0,4,7),true,(84243/500000)⟩⟩, .regular ⟨.polynomial 44,[205, 216, 203, 22, 4, 16, 183],⟨areaIndex (5,8,9),true,(127891/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[204, 23, 15, 210, 16, 208, 176],⟨areaIndex (2,4,8),true,(157921/1000000)⟩⟩, .regular ⟨.polynomial 11,[228, 232, 50, 223, 243, 208, 203],⟨areaIndex (4,7,9),true,(141161/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[25, 233, 22, 214, 6, 209, 200],⟨areaIndex (5,7,9),true,(26191/200000)⟩⟩, .regular ⟨.polynomial 38,[16, 5, 222],⟨areaIndex (0,2,3),true,(72759/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(72759/200000)⟩, ⟨areaIndex (5,7,9),true,(26191/200000)⟩, ⟨areaIndex (4,7,9),true,(141161/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(157921/1000000)⟩, ⟨areaIndex (5,8,9),true,(127891/1000000)⟩, ⟨areaIndex (0,4,7),true,(84243/500000)⟩,
   ⟨areaIndex (0,3,7),true,(175077/1000000)⟩, ⟨areaIndex (3,8,9),true,(132977/1000000)⟩, ⟨areaIndex (0,2,5),true,(16319/100000)⟩,
   ⟨areaIndex (4,5,9),true,(105437/1000000)⟩, ⟨areaIndex (1,4,8),true,(170583/1000000)⟩, ⟨areaIndex (2,4,5),true,(54719/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 50,[17, 235, 216],⟨areaIndex (0,2,9),true,(140859/500000)⟩⟩, .regular ⟨.polynomial 14,[239, 13, 14],⟨areaIndex (0,3,4),true,(312191/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[38, 228, 3],⟨areaIndex (1,5,9),true,(526883/1000000)⟩⟩, .regular ⟨.polynomial 15,[191, 226, 18],⟨areaIndex (3,4,7),false,(634511/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 220, 5],⟨areaIndex (2,5,9),true,(380409/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 12, 213],⟨areaIndex (3,4,9),true,(41307/125000)⟩⟩,
   .regular ⟨.polynomial 22,[34],⟨areaIndex (2,4,5),false,(147151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[210, 233, 242, 41, 19, 17, 215],⟨areaIndex (4,7,8),true,(2659/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[211, 234, 243, 42, 41, 38, 12],⟨areaIndex (5,7,8),true,(28933/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[208, 225, 244, 26, 247, 30, 16],⟨areaIndex (3,7,8),true,(128029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[208, 23, 22, 248, 245, 221, 12],⟨areaIndex (7,8,9),true,(24601/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[169, 223, 40, 32, 207, 204, 238],⟨areaIndex (1,4,8),false,(536853/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(536853/1000000)⟩, ⟨areaIndex (7,8,9),true,(24601/250000)⟩, ⟨areaIndex (3,7,8),true,(128029/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(28933/200000)⟩, ⟨areaIndex (4,7,8),true,(2659/25000)⟩, ⟨areaIndex (2,4,5),false,(147151/500000)⟩,
   ⟨areaIndex (3,4,9),true,(41307/125000)⟩, ⟨areaIndex (2,5,9),true,(380409/1000000)⟩, ⟨areaIndex (3,4,7),false,(634511/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(526883/1000000)⟩, ⟨areaIndex (0,3,4),true,(312191/1000000)⟩, ⟨areaIndex (0,2,9),true,(140859/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[170, 224, 41, 33, 200, 23],⟨areaIndex (2,4,8),false,(88033/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[35, 3, 230, 236, 13, 44],⟨areaIndex (0,2,7),true,(96553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 4, 231, 237, 22, 38, 47],⟨areaIndex (0,5,7),true,(179373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[37, 5, 232, 238, 31, 246, 25],⟨areaIndex (1,4,7),true,(273909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[38, 6, 233, 239, 175, 246, 46],⟨areaIndex (1,5,7),true,(30489/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[39, 7, 234, 240, 45, 20],⟨areaIndex (2,4,7),true,(138419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[200, 7, 234, 235, 265, 50, 44],⟨areaIndex (0,1,7),true,(69213/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[15, 11, 9, 32, 43, 256, 4],⟨areaIndex (0,5,8),true,(29447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[201, 228, 27, 33, 38, 266, 46],⟨areaIndex (0,1,8),true,(5091/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[202, 229, 28, 34, 21, 264, 20],⟨areaIndex (0,2,8),true,(29999/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[203, 230, 29, 35, 252, 249, 19],⟨areaIndex (1,5,8),true,(59213/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[204, 231, 30, 36, 50, 34, 18],⟨areaIndex (2,5,8),true,(4701/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(4701/20000)⟩, ⟨areaIndex (1,5,8),true,(59213/250000)⟩, ⟨areaIndex (0,2,8),true,(29999/125000)⟩,
   ⟨areaIndex (0,1,8),true,(5091/31250)⟩, ⟨areaIndex (0,5,8),true,(29447/200000)⟩, ⟨areaIndex (0,1,7),true,(69213/500000)⟩,
   ⟨areaIndex (2,4,7),true,(138419/1000000)⟩, ⟨areaIndex (1,5,7),true,(30489/100000)⟩, ⟨areaIndex (1,4,7),true,(273909/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(179373/1000000)⟩, ⟨areaIndex (0,2,7),true,(96553/1000000)⟩, ⟨areaIndex (2,4,8),false,(88033/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[241, 16],⟨areaIndex (2,3,4),true,(70621/100000)⟩⟩, .regular ⟨.polynomial 25,[242, 16],⟨areaIndex (2,3,5),true,(148903/200000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 261, 252],⟨areaIndex (0,1,9),true,(162213/500000)⟩⟩, .regular ⟨.polynomial 46,[13, 33, 250],⟨areaIndex (0,2,3),true,(36463/100000)⟩⟩,
   .regular ⟨.polynomial 28,[266, 8, 240],⟨areaIndex (0,3,5),true,(66647/200000)⟩⟩, .regular ⟨.polynomial 40,[13, 255, 31],⟨areaIndex (1,4,9),true,(50807/100000)⟩⟩,
   .regular ⟨.polynomial 29,[188, 6, 242],⟨areaIndex (2,3,8),false,(11579/20000)⟩⟩, .regular ⟨.polynomial 30,[254, 248, 21],⟨areaIndex (2,3,8),true,(314029/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 248, 34],⟨areaIndex (2,4,9),true,(18629/50000)⟩⟩, .regular ⟨.polynomial 32,[250, 249, 22],⟨areaIndex (2,8,9),true,(71101/250000)⟩⟩,
   .regular ⟨.polynomial 2,[280, 262, 7, 265, 223],⟨areaIndex (0,1,3),true,(144351/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 252, 13, 258, 4],⟨areaIndex (0,2,7),true,(97123/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(97123/1000000)⟩, ⟨areaIndex (0,1,3),true,(144351/500000)⟩, ⟨areaIndex (2,8,9),true,(71101/250000)⟩,
   ⟨areaIndex (2,4,9),true,(18629/50000)⟩, ⟨areaIndex (2,3,8),true,(314029/1000000)⟩, ⟨areaIndex (2,3,8),false,(11579/20000)⟩,
   ⟨areaIndex (1,4,9),true,(50807/100000)⟩, ⟨areaIndex (0,3,5),true,(66647/200000)⟩, ⟨areaIndex (0,2,3),true,(36463/100000)⟩,
   ⟨areaIndex (0,1,9),true,(162213/500000)⟩, ⟨areaIndex (2,3,5),true,(148903/200000)⟩, ⟨areaIndex (2,3,4),true,(70621/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[270, 47, 195, 11, 194],⟨areaIndex (1,2,4),true,(250899/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 254, 260, 40, 6],⟨areaIndex (2,4,7),true,(13881/100000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 255, 261, 14, 7],⟨areaIndex (2,5,7),true,(157353/1000000)⟩⟩, .regular ⟨.polynomial 6,[14, 251, 7, 253, 197],⟨areaIndex (3,4,8),true,(104611/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[283, 250, 277, 43, 33],⟨areaIndex (0,4,8),true,(115639/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 255, 268, 16, 234],⟨areaIndex (2,4,5),true,(109523/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[273, 250, 12, 2, 223],⟨areaIndex (1,4,8),true,(85529/500000)⟩⟩, .regular ⟨.polynomial 43,[270, 251, 13, 253, 31],⟨areaIndex (4,5,9),true,(106317/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[289, 18, 15, 203, 236],⟨areaIndex (0,2,5),true,(81911/500000)⟩⟩, .regular ⟨.polynomial 8,[13, 253, 11, 5, 32],⟨areaIndex (3,8,9),true,(133941/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[277, 281, 40, 27, 274, 51, 235],⟨areaIndex (0,3,7),true,(177019/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 32, 261, 11, 5, 0, 205],⟨areaIndex (0,4,7),true,(170997/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(170997/1000000)⟩, ⟨areaIndex (0,3,7),true,(177019/1000000)⟩, ⟨areaIndex (3,8,9),true,(133941/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(81911/500000)⟩, ⟨areaIndex (4,5,9),true,(106317/1000000)⟩, ⟨areaIndex (1,4,8),true,(85529/500000)⟩,
   ⟨areaIndex (2,4,5),true,(109523/1000000)⟩, ⟨areaIndex (0,4,8),true,(115639/1000000)⟩, ⟨areaIndex (3,4,8),true,(104611/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(157353/1000000)⟩, ⟨areaIndex (2,4,7),true,(13881/100000)⟩, ⟨areaIndex (1,2,4),true,(250899/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 44,[258, 269, 256, 22, 4, 16, 236],⟨areaIndex (5,8,9),true,(128533/1000000)⟩⟩, .regular ⟨.polynomial 9,[257, 23, 15, 263, 16, 261, 229],⟨areaIndex (2,4,8),true,(31679/200000)⟩⟩,
   .regular ⟨.polynomial 11,[281, 285, 48, 276, 296, 261, 256],⟨areaIndex (4,7,9),true,(28301/200000)⟩⟩, .regular ⟨.polynomial 49,[25, 286, 22, 267, 6, 262, 253],⟨areaIndex (5,7,9),true,(131409/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 5, 275],⟨areaIndex (0,2,3),true,(183571/500000)⟩⟩, .regular ⟨.polynomial 50,[17, 288, 269],⟨areaIndex (0,2,9),true,(283123/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[292, 13, 14],⟨areaIndex (0,3,4),true,(1253/4000)⟩⟩, .regular ⟨.polynomial 39,[38, 281, 3],⟨areaIndex (1,5,9),true,(529299/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[244, 279, 18],⟨areaIndex (3,4,7),false,(158481/250000)⟩⟩, .regular ⟨.polynomial 18,[18, 273, 5],⟨areaIndex (2,5,9),true,(190881/500000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 12, 266],⟨areaIndex (3,4,9),true,(10361/31250)⟩⟩, .regular ⟨.polynomial 22,[34],⟨areaIndex (2,4,5),false,(29379/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(29379/100000)⟩, ⟨areaIndex (3,4,9),true,(10361/31250)⟩, ⟨areaIndex (2,5,9),true,(190881/500000)⟩,
   ⟨areaIndex (3,4,7),false,(158481/250000)⟩, ⟨areaIndex (1,5,9),true,(529299/1000000)⟩, ⟨areaIndex (0,3,4),true,(1253/4000)⟩,
   ⟨areaIndex (0,2,9),true,(283123/1000000)⟩, ⟨areaIndex (0,2,3),true,(183571/500000)⟩, ⟨areaIndex (5,7,9),true,(131409/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(28301/200000)⟩, ⟨areaIndex (2,4,8),true,(31679/200000)⟩, ⟨areaIndex (5,8,9),true,(128533/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[263, 286, 295, 41, 19, 17, 268],⟨areaIndex (4,7,8),true,(26637/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[264, 287, 296, 42, 41, 38, 12],⟨areaIndex (5,7,8),true,(145623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[261, 278, 297, 26, 300, 30, 16],⟨areaIndex (3,7,8),true,(32087/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[261, 23, 22, 301, 298, 274, 12],⟨areaIndex (7,8,9),true,(49221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[222, 276, 40, 32, 260, 257, 291],⟨areaIndex (1,4,8),false,(67/125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[223, 277, 41, 33, 253, 23],⟨areaIndex (2,4,8),false,(54913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[35, 3, 283, 289, 13, 44],⟨areaIndex (0,2,7),true,(97527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 4, 284, 290, 22, 38, 47],⟨areaIndex (0,5,7),true,(18079/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[37, 5, 285, 291, 31, 299, 25],⟨areaIndex (1,4,7),true,(274527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[38, 6, 286, 292, 228, 299, 46],⟨areaIndex (1,5,7),true,(30637/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[39, 7, 287, 293, 45, 20],⟨areaIndex (2,4,7),true,(69443/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[253, 7, 287, 288, 318, 50, 44],⟨areaIndex (0,1,7),true,(69337/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(69337/500000)⟩, ⟨areaIndex (2,4,7),true,(69443/500000)⟩, ⟨areaIndex (1,5,7),true,(30637/100000)⟩,
   ⟨areaIndex (1,4,7),true,(274527/1000000)⟩, ⟨areaIndex (0,5,7),true,(18079/100000)⟩, ⟨areaIndex (0,2,7),true,(97527/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(54913/125000)⟩, ⟨areaIndex (1,4,8),false,(67/125)⟩, ⟨areaIndex (7,8,9),true,(49221/500000)⟩,
   ⟨areaIndex (3,7,8),true,(32087/250000)⟩, ⟨areaIndex (5,7,8),true,(145623/1000000)⟩, ⟨areaIndex (4,7,8),true,(26637/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[15, 11, 9, 32, 43, 309, 4],⟨areaIndex (0,5,8),true,(29573/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[254, 281, 27, 33, 38, 319, 46],⟨areaIndex (0,1,8),true,(163163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[255, 282, 28, 34, 21, 317, 20],⟨areaIndex (0,2,8),true,(240667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[256, 283, 29, 35, 305, 302, 19],⟨areaIndex (1,5,8),true,(14831/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[257, 284, 30, 36, 50, 34, 18],⟨areaIndex (2,5,8),true,(235651/1000000)⟩⟩, .regular ⟨.polynomial 24,[294, 16],⟨areaIndex (2,3,4),true,(353199/500000)⟩⟩,
   .regular ⟨.polynomial 25,[295, 16],⟨areaIndex (2,3,5),true,(745473/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 314, 305],⟨areaIndex (0,1,9),true,(162337/500000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 33, 303],⟨areaIndex (0,2,3),true,(183773/500000)⟩⟩, .regular ⟨.polynomial 28,[319, 8, 293],⟨areaIndex (0,3,5),true,(66773/200000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 308, 31],⟨areaIndex (1,4,9),true,(63629/125000)⟩⟩, .regular ⟨.polynomial 29,[241, 6, 295],⟨areaIndex (2,3,8),false,(578349/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(578349/1000000)⟩, ⟨areaIndex (1,4,9),true,(63629/125000)⟩, ⟨areaIndex (0,3,5),true,(66773/200000)⟩,
   ⟨areaIndex (0,2,3),true,(183773/500000)⟩, ⟨areaIndex (0,1,9),true,(162337/500000)⟩, ⟨areaIndex (2,3,5),true,(745473/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(353199/500000)⟩, ⟨areaIndex (2,5,8),true,(235651/1000000)⟩, ⟨areaIndex (1,5,8),true,(14831/62500)⟩,
   ⟨areaIndex (0,2,8),true,(240667/1000000)⟩, ⟨areaIndex (0,1,8),true,(163163/1000000)⟩, ⟨areaIndex (0,5,8),true,(29573/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[307, 301, 21],⟨areaIndex (2,3,8),true,(78587/250000)⟩⟩, .regular ⟨.polynomial 31,[14, 301, 34],⟨areaIndex (2,4,9),true,(373391/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[303, 302, 22],⟨areaIndex (2,8,9),true,(142221/500000)⟩⟩, .regular ⟨.polynomial 2,[333, 315, 7, 318, 276],⟨areaIndex (0,1,3),true,(144449/500000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 305, 13, 311, 4],⟨areaIndex (0,2,7),true,(48901/500000)⟩⟩, .regular ⟨.polynomial 41,[323, 47, 248, 11, 247],⟨areaIndex (1,2,4),true,(250983/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 307, 313, 40, 6],⟨areaIndex (2,4,7),true,(6953/50000)⟩⟩, .regular ⟨.polynomial 5,[12, 308, 314, 14, 7],⟨areaIndex (2,5,7),true,(157767/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 304, 7, 306, 250],⟨areaIndex (3,4,8),true,(104663/1000000)⟩⟩, .regular ⟨.polynomial 34,[336, 303, 330, 43, 33],⟨areaIndex (0,4,8),true,(115991/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 308, 321, 16, 287],⟨areaIndex (2,4,5),true,(54777/500000)⟩⟩, .regular ⟨.polynomial 42,[326, 303, 12, 2, 276],⟨areaIndex (1,4,8),true,(171241/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(171241/1000000)⟩, ⟨areaIndex (2,4,5),true,(54777/500000)⟩, ⟨areaIndex (0,4,8),true,(115991/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(104663/1000000)⟩, ⟨areaIndex (2,5,7),true,(157767/1000000)⟩, ⟨areaIndex (2,4,7),true,(6953/50000)⟩,
   ⟨areaIndex (1,2,4),true,(250983/1000000)⟩, ⟨areaIndex (0,2,7),true,(48901/500000)⟩, ⟨areaIndex (0,1,3),true,(144449/500000)⟩,
   ⟨areaIndex (2,8,9),true,(142221/500000)⟩, ⟨areaIndex (2,4,9),true,(373391/1000000)⟩, ⟨areaIndex (2,3,8),true,(78587/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[323, 304, 13, 306, 31],⟨areaIndex (4,5,9),true,(106653/1000000)⟩⟩, .regular ⟨.polynomial 7,[342, 18, 15, 256, 289],⟨areaIndex (0,2,5),true,(164089/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 306, 11, 5, 32],⟨areaIndex (3,8,9),true,(67157/500000)⟩⟩, .regular ⟨.polynomial 36,[330, 334, 40, 27, 327, 51, 288],⟨areaIndex (0,3,7),true,(11129/62500)⟩⟩,
   .regular ⟨.polynomial 48,[22, 32, 314, 11, 5, 0, 258],⟨areaIndex (0,4,7),true,(8617/50000)⟩⟩, .regular ⟨.polynomial 44,[311, 322, 309, 22, 4, 16, 289],⟨areaIndex (5,8,9),true,(128797/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[310, 23, 15, 316, 16, 314, 282],⟨areaIndex (2,4,8),true,(793/5000)⟩⟩, .regular ⟨.polynomial 11,[334, 338, 48, 329, 349, 314, 309],⟨areaIndex (4,7,9),true,(141639/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[25, 339, 22, 320, 6, 315, 306],⟨areaIndex (5,7,9),true,(26321/200000)⟩⟩, .regular ⟨.polynomial 38,[16, 5, 328],⟨areaIndex (0,2,3),true,(184433/500000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 341, 322],⟨areaIndex (0,2,9),true,(141901/500000)⟩⟩, .regular ⟨.polynomial 14,[345, 13, 14],⟨areaIndex (0,3,4),true,(156827/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(156827/500000)⟩, ⟨areaIndex (0,2,9),true,(141901/500000)⟩, ⟨areaIndex (0,2,3),true,(184433/500000)⟩,
   ⟨areaIndex (5,7,9),true,(26321/200000)⟩, ⟨areaIndex (4,7,9),true,(141639/1000000)⟩, ⟨areaIndex (2,4,8),true,(793/5000)⟩,
   ⟨areaIndex (5,8,9),true,(128797/1000000)⟩, ⟨areaIndex (0,4,7),true,(8617/50000)⟩, ⟨areaIndex (0,3,7),true,(11129/62500)⟩,
   ⟨areaIndex (3,8,9),true,(67157/500000)⟩, ⟨areaIndex (0,2,5),true,(164089/1000000)⟩, ⟨areaIndex (4,5,9),true,(106653/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[38, 334, 3],⟨areaIndex (1,5,9),true,(21239/40000)⟩⟩, .regular ⟨.polynomial 15,[297, 332, 18],⟨areaIndex (3,4,7),false,(316837/500000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 326, 5],⟨areaIndex (2,5,9),true,(95593/250000)⟩⟩, .regular ⟨.polynomial 45,[18, 12, 319],⟨areaIndex (3,4,9),true,(331977/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[34],⟨areaIndex (2,4,5),false,(146801/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[316, 339, 348, 41, 19, 17, 321],⟨areaIndex (4,7,8),true,(5331/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[317, 340, 349, 42, 41, 38, 12],⟨areaIndex (5,7,8),true,(145961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[314, 331, 350, 26, 353, 30, 16],⟨areaIndex (3,7,8),true,(32121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[314, 23, 22, 354, 351, 327, 12],⟨areaIndex (7,8,9),true,(98457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[275, 329, 40, 32, 313, 310, 344],⟨areaIndex (1,4,8),false,(535649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[276, 330, 41, 33, 306, 23],⟨areaIndex (2,4,8),false,(8779/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[35, 3, 336, 342, 13, 44],⟨areaIndex (0,2,7),true,(49007/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(49007/500000)⟩, ⟨areaIndex (2,4,8),false,(8779/20000)⟩, ⟨areaIndex (1,4,8),false,(535649/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(98457/1000000)⟩, ⟨areaIndex (3,7,8),true,(32121/250000)⟩, ⟨areaIndex (5,7,8),true,(145961/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(5331/50000)⟩, ⟨areaIndex (2,4,5),false,(146801/500000)⟩, ⟨areaIndex (3,4,9),true,(331977/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(95593/250000)⟩, ⟨areaIndex (3,4,7),false,(316837/500000)⟩, ⟨areaIndex (1,5,9),true,(21239/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 4, 337, 343, 22, 38, 47],⟨areaIndex (0,5,7),true,(90689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[37, 5, 338, 344, 31, 352, 25],⟨areaIndex (1,4,7),true,(54957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[38, 6, 339, 345, 281, 352, 46],⟨areaIndex (1,5,7),true,(153363/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[39, 7, 340, 346, 45, 20],⟨areaIndex (2,4,7),true,(139093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[306, 7, 340, 341, 371, 50, 44],⟨areaIndex (0,1,7),true,(138749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[15, 11, 9, 32, 43, 362, 4],⟨areaIndex (0,5,8),true,(37031/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[307, 334, 27, 33, 38, 372, 46],⟨areaIndex (0,1,8),true,(40811/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[308, 335, 28, 34, 21, 370, 20],⟨areaIndex (0,2,8),true,(120503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[309, 336, 29, 35, 358, 355, 19],⟨areaIndex (1,5,8),true,(237581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[310, 337, 30, 36, 50, 34, 18],⟨areaIndex (2,5,8),true,(117957/500000)⟩⟩,
   .regular ⟨.polynomial 24,[347, 16],⟨areaIndex (2,3,4),true,(70647/100000)⟩⟩, .regular ⟨.polynomial 25,[348, 16],⟨areaIndex (2,3,5),true,(745811/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(745811/1000000)⟩, ⟨areaIndex (2,3,4),true,(70647/100000)⟩, ⟨areaIndex (2,5,8),true,(117957/500000)⟩,
   ⟨areaIndex (1,5,8),true,(237581/1000000)⟩, ⟨areaIndex (0,2,8),true,(120503/500000)⟩, ⟨areaIndex (0,1,8),true,(40811/250000)⟩,
   ⟨areaIndex (0,5,8),true,(37031/250000)⟩, ⟨areaIndex (0,1,7),true,(138749/1000000)⟩, ⟨areaIndex (2,4,7),true,(139093/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(153363/500000)⟩, ⟨areaIndex (1,4,7),true,(54957/200000)⟩, ⟨areaIndex (0,5,7),true,(90689/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[7, 367, 358],⟨areaIndex (0,1,9),true,(324749/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 33, 356],⟨areaIndex (0,2,3),true,(184539/500000)⟩⟩,
   .regular ⟨.polynomial 28,[372, 8, 346],⟨areaIndex (0,3,5),true,(83531/250000)⟩⟩, .regular ⟨.polynomial 40,[13, 361, 31],⟨areaIndex (1,4,9),true,(31839/62500)⟩⟩,
   .regular ⟨.polynomial 29,[294, 6, 348],⟨areaIndex (2,3,8),false,(289043/500000)⟩⟩, .regular ⟨.polynomial 30,[360, 354, 21],⟨areaIndex (2,3,8),true,(78621/250000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 354, 34],⟨areaIndex (2,4,9),true,(93433/250000)⟩⟩, .regular ⟨.polynomial 32,[356, 355, 22],⟨areaIndex (2,8,9),true,(284457/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[386, 368, 7, 371, 329],⟨areaIndex (0,1,3),true,(288957/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 358, 13, 364, 4],⟨areaIndex (0,2,7),true,(98147/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[376, 47, 301, 11, 300],⟨areaIndex (1,2,4),true,(50203/200000)⟩⟩, .regular ⟨.polynomial 4,[12, 360, 366, 40, 6],⟨areaIndex (2,4,7),true,(4349/31250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(4349/31250)⟩, ⟨areaIndex (1,2,4),true,(50203/200000)⟩, ⟨areaIndex (0,2,7),true,(98147/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(288957/1000000)⟩, ⟨areaIndex (2,8,9),true,(284457/1000000)⟩, ⟨areaIndex (2,4,9),true,(93433/250000)⟩,
   ⟨areaIndex (2,3,8),true,(78621/250000)⟩, ⟨areaIndex (2,3,8),false,(289043/500000)⟩, ⟨areaIndex (1,4,9),true,(31839/62500)⟩,
   ⟨areaIndex (0,3,5),true,(83531/250000)⟩, ⟨areaIndex (0,2,3),true,(184539/500000)⟩, ⟨areaIndex (0,1,9),true,(324749/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 5,[12, 361, 367, 14, 7],⟨areaIndex (2,5,7),true,(31587/200000)⟩⟩, .regular ⟨.polynomial 6,[14, 357, 7, 359, 303],⟨areaIndex (3,4,8),true,(26171/250000)⟩⟩,
   .regular ⟨.polynomial 34,[389, 356, 383, 43, 33],⟨areaIndex (0,4,8),true,(11613/100000)⟩⟩, .regular ⟨.polynomial 35,[4, 361, 374, 16, 340],⟨areaIndex (2,4,5),true,(21913/200000)⟩⟩,
   .regular ⟨.polynomial 42,[379, 356, 12, 2, 329],⟨areaIndex (1,4,8),true,(42829/250000)⟩⟩, .regular ⟨.polynomial 43,[376, 357, 13, 359, 31],⟨areaIndex (4,5,9),true,(106791/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[395, 18, 15, 309, 342],⟨areaIndex (0,2,5),true,(82097/500000)⟩⟩, .regular ⟨.polynomial 8,[13, 359, 11, 5, 32],⟨areaIndex (3,8,9),true,(33617/250000)⟩⟩,
   .regular ⟨.polynomial 36,[383, 387, 40, 27, 380, 51, 341],⟨areaIndex (0,3,7),true,(178577/1000000)⟩⟩, .regular ⟨.polynomial 48,[22, 32, 367, 11, 5, 0, 311],⟨areaIndex (0,4,7),true,(10807/62500)⟩⟩,
   .regular ⟨.polynomial 44,[364, 375, 362, 22, 4, 16, 342],⟨areaIndex (5,8,9),true,(1289/10000)⟩⟩, .regular ⟨.polynomial 9,[363, 23, 15, 369, 16, 367, 335],⟨areaIndex (2,4,8),true,(79339/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(79339/500000)⟩, ⟨areaIndex (5,8,9),true,(1289/10000)⟩, ⟨areaIndex (0,4,7),true,(10807/62500)⟩,
   ⟨areaIndex (0,3,7),true,(178577/1000000)⟩, ⟨areaIndex (3,8,9),true,(33617/250000)⟩, ⟨areaIndex (0,2,5),true,(82097/500000)⟩,
   ⟨areaIndex (4,5,9),true,(106791/1000000)⟩, ⟨areaIndex (1,4,8),true,(42829/250000)⟩, ⟨areaIndex (2,4,5),true,(21913/200000)⟩,
   ⟨areaIndex (0,4,8),true,(11613/100000)⟩, ⟨areaIndex (3,4,8),true,(26171/250000)⟩, ⟨areaIndex (2,5,7),true,(31587/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 11,[387, 391, 48, 382, 402, 367, 362],⟨areaIndex (4,7,9),true,(141689/1000000)⟩⟩, .regular ⟨.polynomial 49,[25, 392, 22, 373, 6, 368, 359],⟨areaIndex (5,7,9),true,(823/6250)⟩⟩,
   .regular ⟨.polynomial 38,[16, 5, 381],⟨areaIndex (0,2,3),true,(92431/250000)⟩⟩, .regular ⟨.polynomial 50,[17, 394, 375],⟨areaIndex (0,2,9),true,(284147/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[398, 13, 14],⟨areaIndex (0,3,4),true,(156907/500000)⟩⟩, .regular ⟨.polynomial 39,[38, 387, 3],⟨areaIndex (1,5,9),true,(265703/500000)⟩⟩,
   .regular ⟨.polynomial 15,[350, 385, 18],⟨areaIndex (3,4,7),false,(316783/500000)⟩⟩, .regular ⟨.polynomial 18,[18, 379, 5],⟨areaIndex (2,5,9),true,(76523/200000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 12, 372],⟨areaIndex (3,4,9),true,(41519/125000)⟩⟩, .regular ⟨.polynomial 22,[34],⟨areaIndex (2,4,5),false,(29353/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[369, 392, 401, 41, 19, 17, 374],⟨areaIndex (4,7,8),true,(106649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[370, 393, 402, 42, 41, 38, 12],⟨areaIndex (5,7,8),true,(146109/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(146109/1000000)⟩, ⟨areaIndex (4,7,8),true,(106649/1000000)⟩, ⟨areaIndex (2,4,5),false,(29353/100000)⟩,
   ⟨areaIndex (3,4,9),true,(41519/125000)⟩, ⟨areaIndex (2,5,9),true,(76523/200000)⟩, ⟨areaIndex (3,4,7),false,(316783/500000)⟩,
   ⟨areaIndex (1,5,9),true,(265703/500000)⟩, ⟨areaIndex (0,3,4),true,(156907/500000)⟩, ⟨areaIndex (0,2,9),true,(284147/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(92431/250000)⟩, ⟨areaIndex (5,7,9),true,(823/6250)⟩, ⟨areaIndex (4,7,9),true,(141689/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[367, 384, 403, 26, 406, 30, 16],⟨areaIndex (3,7,8),true,(4017/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[367, 23, 22, 407, 404, 380, 12],⟨areaIndex (7,8,9),true,(98463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[328, 382, 40, 32, 366, 363, 397],⟨areaIndex (1,4,8),false,(535499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[329, 383, 41, 33, 359, 23],⟨areaIndex (2,4,8),false,(1097/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[35, 3, 389, 395, 13, 44],⟨areaIndex (0,2,7),true,(98251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 4, 390, 396, 22, 38, 47],⟨areaIndex (0,5,7),true,(9081/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[37, 5, 391, 397, 31, 405, 25],⟨areaIndex (1,4,7),true,(137447/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[38, 6, 392, 398, 334, 405, 46],⟨areaIndex (1,5,7),true,(153469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[39, 7, 393, 399, 45, 20],⟨areaIndex (2,4,7),true,(139181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[359, 7, 393, 394, 424, 50, 44],⟨areaIndex (0,1,7),true,(138773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[15, 11, 9, 32, 43, 415, 4],⟨areaIndex (0,5,8),true,(148231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[360, 387, 27, 33, 38, 425, 46],⟨areaIndex (0,1,8),true,(163269/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(163269/1000000)⟩, ⟨areaIndex (0,5,8),true,(148231/1000000)⟩, ⟨areaIndex (0,1,7),true,(138773/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(139181/1000000)⟩, ⟨areaIndex (1,5,7),true,(153469/500000)⟩, ⟨areaIndex (1,4,7),true,(137447/500000)⟩,
   ⟨areaIndex (0,5,7),true,(9081/50000)⟩, ⟨areaIndex (0,2,7),true,(98251/1000000)⟩, ⟨areaIndex (2,4,8),false,(1097/2500)⟩,
   ⟨areaIndex (1,4,8),false,(535499/1000000)⟩, ⟨areaIndex (7,8,9),true,(98463/1000000)⟩, ⟨areaIndex (3,7,8),true,(4017/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[361, 388, 28, 34, 21, 423, 20],⟨areaIndex (0,2,8),true,(9647/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[362, 389, 29, 35, 411, 408, 19],⟨areaIndex (1,5,8),true,(237659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[363, 390, 30, 36, 50, 34, 18],⟨areaIndex (2,5,8),true,(59003/250000)⟩⟩, .regular ⟨.polynomial 24,[400, 16],⟨areaIndex (2,3,4),true,(706499/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[401, 16],⟨areaIndex (2,3,5),true,(745959/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 420, 411],⟨areaIndex (0,1,9),true,(324773/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 33, 409],⟨areaIndex (0,2,3),true,(92457/250000)⟩⟩, .regular ⟨.polynomial 28,[425, 8, 399],⟨areaIndex (0,3,5),true,(334231/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 414, 31],⟨areaIndex (1,4,9),true,(509583/1000000)⟩⟩, .regular ⟨.polynomial 29,[347, 6, 401],⟨areaIndex (2,3,8),false,(144497/250000)⟩⟩,
   .regular ⟨.polynomial 30,[413, 407, 21],⟨areaIndex (2,3,8),true,(19659/62500)⟩⟩, .regular ⟨.polynomial 31,[14, 407, 34],⟨areaIndex (2,4,9),true,(37387/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(37387/100000)⟩, ⟨areaIndex (2,3,8),true,(19659/62500)⟩, ⟨areaIndex (2,3,8),false,(144497/250000)⟩,
   ⟨areaIndex (1,4,9),true,(509583/1000000)⟩, ⟨areaIndex (0,3,5),true,(334231/1000000)⟩, ⟨areaIndex (0,2,3),true,(92457/250000)⟩,
   ⟨areaIndex (0,1,9),true,(324773/1000000)⟩, ⟨areaIndex (2,3,5),true,(745959/1000000)⟩, ⟨areaIndex (2,3,4),true,(706499/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(59003/250000)⟩, ⟨areaIndex (1,5,8),true,(237659/1000000)⟩, ⟨areaIndex (0,2,8),true,(9647/40000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 32,[409, 408, 22],⟨areaIndex (2,8,9),true,(284463/1000000)⟩⟩, .regular ⟨.polynomial 2,[439, 421, 7, 424, 382],⟨areaIndex (0,1,3),true,(18061/62500)⟩⟩,
   .regular ⟨.polynomial 47,[7, 411, 13, 417, 4],⟨areaIndex (0,2,7),true,(12289/125000)⟩⟩, .regular ⟨.polynomial 41,[429, 47, 354, 11, 353],⟨areaIndex (1,2,4),true,(251027/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 413, 419, 40, 6],⟨areaIndex (2,4,7),true,(139209/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 414, 420, 14, 7],⟨areaIndex (2,5,7),true,(79001/500000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 410, 7, 412, 356],⟨areaIndex (3,4,8),true,(104693/1000000)⟩⟩, .regular ⟨.polynomial 34,[442, 409, 436, 43, 33],⟨areaIndex (0,4,8),true,(116183/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 414, 427, 16, 393],⟨areaIndex (2,4,5),true,(10957/100000)⟩⟩, .regular ⟨.polynomial 42,[432, 409, 12, 2, 382],⟨areaIndex (1,4,8),true,(85673/500000)⟩⟩,
   .regular ⟨.polynomial 43,[429, 410, 13, 412, 31],⟨areaIndex (4,5,9),true,(3339/31250)⟩⟩, .regular ⟨.polynomial 7,[448, 18, 15, 362, 395],⟨areaIndex (0,2,5),true,(82119/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(82119/500000)⟩, ⟨areaIndex (4,5,9),true,(3339/31250)⟩, ⟨areaIndex (1,4,8),true,(85673/500000)⟩,
   ⟨areaIndex (2,4,5),true,(10957/100000)⟩, ⟨areaIndex (0,4,8),true,(116183/1000000)⟩, ⟨areaIndex (3,4,8),true,(104693/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(79001/500000)⟩, ⟨areaIndex (2,4,7),true,(139209/1000000)⟩, ⟨areaIndex (1,2,4),true,(251027/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(12289/125000)⟩, ⟨areaIndex (0,1,3),true,(18061/62500)⟩, ⟨areaIndex (2,8,9),true,(284463/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 8,[13, 412, 11, 5, 32],⟨areaIndex (3,8,9),true,(67267/500000)⟩⟩, .regular ⟨.polynomial 36,[436, 440, 40, 27, 433, 51, 394],⟨areaIndex (0,3,7),true,(178791/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 32, 420, 11, 5, 0, 364],⟨areaIndex (0,4,7),true,(3463/20000)⟩⟩, .regular ⟨.polynomial 44,[417, 428, 415, 22, 4, 16, 395],⟨areaIndex (5,8,9),true,(8059/62500)⟩⟩,
   .regular ⟨.polynomial 9,[416, 23, 15, 422, 16, 420, 388],⟨areaIndex (2,4,8),true,(158711/1000000)⟩⟩, .regular ⟨.polynomial 11,[440, 444, 48, 435, 455, 420, 415],⟨areaIndex (4,7,9),true,(14171/100000)⟩⟩,
   .regular ⟨.polynomial 49,[25, 445, 22, 426, 6, 421, 412],⟨areaIndex (5,7,9),true,(131711/1000000)⟩⟩, .regular ⟨.polynomial 38,[16, 5, 434],⟨areaIndex (0,2,3),true,(370103/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 447, 428],⟨areaIndex (0,2,9),true,(35539/125000)⟩⟩, .regular ⟨.polynomial 14,[451, 13, 14],⟨areaIndex (0,3,4),true,(78469/250000)⟩⟩,
   .regular ⟨.polynomial 39,[38, 440, 3],⟨areaIndex (1,5,9),true,(531649/1000000)⟩⟩, .regular ⟨.polynomial 15,[403, 438, 18],⟨areaIndex (3,4,7),false,(25341/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(25341/40000)⟩, ⟨areaIndex (1,5,9),true,(531649/1000000)⟩, ⟨areaIndex (0,3,4),true,(78469/250000)⟩,
   ⟨areaIndex (0,2,9),true,(35539/125000)⟩, ⟨areaIndex (0,2,3),true,(370103/1000000)⟩, ⟨areaIndex (5,7,9),true,(131711/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(14171/100000)⟩, ⟨areaIndex (2,4,8),true,(158711/1000000)⟩, ⟨areaIndex (5,8,9),true,(8059/62500)⟩,
   ⟨areaIndex (0,4,7),true,(3463/20000)⟩, ⟨areaIndex (0,3,7),true,(178791/1000000)⟩, ⟨areaIndex (3,8,9),true,(67267/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 18,[18, 432, 5],⟨areaIndex (2,5,9),true,(382713/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 12, 425],⟨areaIndex (3,4,9),true,(332227/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[34],⟨areaIndex (2,4,5),false,(293501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[422, 445, 454, 41, 19, 17, 427],⟨areaIndex (4,7,8),true,(5333/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[423, 446, 455, 42, 41, 38, 12],⟨areaIndex (5,7,8),true,(73083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[420, 437, 456, 26, 459, 30, 16],⟨areaIndex (3,7,8),true,(128571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[420, 23, 22, 460, 457, 433, 12],⟨areaIndex (7,8,9),true,(19693/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[381, 435, 40, 32, 419, 416, 450],⟨areaIndex (1,4,8),false,(535433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[382, 436, 41, 33, 412, 23],⟨areaIndex (2,4,8),false,(219367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[35, 3, 442, 448, 13, 44],⟨areaIndex (0,2,7),true,(24589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 4, 443, 449, 22, 38, 47],⟨areaIndex (0,5,7),true,(181719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[37, 5, 444, 450, 31, 458, 25],⟨areaIndex (1,4,7),true,(34367/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(34367/125000)⟩, ⟨areaIndex (0,5,7),true,(181719/1000000)⟩, ⟨areaIndex (0,2,7),true,(24589/250000)⟩,
   ⟨areaIndex (2,4,8),false,(219367/500000)⟩, ⟨areaIndex (1,4,8),false,(535433/1000000)⟩, ⟨areaIndex (7,8,9),true,(19693/200000)⟩,
   ⟨areaIndex (3,7,8),true,(128571/1000000)⟩, ⟨areaIndex (5,7,8),true,(73083/500000)⟩, ⟨areaIndex (4,7,8),true,(5333/50000)⟩,
   ⟨areaIndex (2,4,5),false,(293501/1000000)⟩, ⟨areaIndex (3,4,9),true,(332227/1000000)⟩, ⟨areaIndex (2,5,9),true,(382713/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[38, 6, 445, 451, 44, 19],⟨areaIndex (2,4,7),true,(69607/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[411, 6, 445, 446, 476, 49, 43],⟨areaIndex (0,1,7),true,(6939/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[14, 10, 8, 31, 42, 467, 3],⟨areaIndex (0,5,8),true,(74137/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[412, 439, 26, 32, 37, 477, 45],⟨areaIndex (0,1,8),true,(81639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[413, 440, 27, 33, 20, 475, 19],⟨areaIndex (0,2,8),true,(60313/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[414, 441, 28, 34, 463, 460, 18],⟨areaIndex (1,5,8),true,(237701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[415, 442, 29, 35, 49, 33, 17],⟨areaIndex (2,5,8),true,(118027/500000)⟩⟩, .regular ⟨.polynomial 24,[452, 15],⟨areaIndex (2,3,4),true,(70651/100000)⟩⟩,
   .regular ⟨.polynomial 25,[453, 15],⟨areaIndex (2,3,5),true,(23313/31250)⟩⟩, .regular ⟨.polynomial 26,[7, 472, 463],⟨areaIndex (0,1,9),true,(16239/50000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 32, 461],⟨areaIndex (0,2,3),true,(370147/1000000)⟩⟩, .regular ⟨.polynomial 28,[477, 8, 451],⟨areaIndex (0,3,5),true,(167137/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(167137/500000)⟩, ⟨areaIndex (0,2,3),true,(370147/1000000)⟩, ⟨areaIndex (0,1,9),true,(16239/50000)⟩,
   ⟨areaIndex (2,3,5),true,(23313/31250)⟩, ⟨areaIndex (2,3,4),true,(70651/100000)⟩, ⟨areaIndex (2,5,8),true,(118027/500000)⟩,
   ⟨areaIndex (1,5,8),true,(237701/1000000)⟩, ⟨areaIndex (0,2,8),true,(60313/250000)⟩, ⟨areaIndex (0,1,8),true,(81639/500000)⟩,
   ⟨areaIndex (0,5,8),true,(74137/500000)⟩, ⟨areaIndex (0,1,7),true,(6939/50000)⟩, ⟨areaIndex (2,4,7),true,(69607/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[12, 466, 30],⟨areaIndex (1,4,9),true,(254823/500000)⟩⟩, .regular ⟨.polynomial 29,[399, 6, 453],⟨areaIndex (2,3,8),false,(288973/500000)⟩⟩,
   .regular ⟨.polynomial 30,[465, 459, 20],⟨areaIndex (2,3,8),true,(314571/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 459, 33],⟨areaIndex (2,4,9),true,(93481/250000)⟩⟩,
   .regular ⟨.polynomial 32,[461, 460, 21],⟨areaIndex (2,8,9),true,(56893/200000)⟩⟩, .regular ⟨.polynomial 47,[6, 462, 12, 468, 3],⟨areaIndex (0,2,7),true,(98383/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[480, 45, 405, 10, 404],⟨areaIndex (1,2,4),true,(31379/125000)⟩⟩, .regular ⟨.polynomial 4,[11, 464, 470, 38, 5],⟨areaIndex (2,4,7),true,(69613/500000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 465, 471, 13, 6],⟨areaIndex (2,5,7),true,(158029/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 461, 6, 463, 407],⟨areaIndex (3,4,8),true,(104697/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[493, 460, 487, 41, 31],⟨areaIndex (0,4,8),true,(23241/200000)⟩⟩, .regular ⟨.polynomial 35,[4, 465, 478, 15, 444],⟨areaIndex (2,4,5),true,(27393/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(27393/250000)⟩, ⟨areaIndex (0,4,8),true,(23241/200000)⟩, ⟨areaIndex (3,4,8),true,(104697/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(158029/1000000)⟩, ⟨areaIndex (2,4,7),true,(69613/500000)⟩, ⟨areaIndex (1,2,4),true,(31379/125000)⟩,
   ⟨areaIndex (0,2,7),true,(98383/1000000)⟩, ⟨areaIndex (2,8,9),true,(56893/200000)⟩, ⟨areaIndex (2,4,9),true,(93481/250000)⟩,
   ⟨areaIndex (2,3,8),true,(314571/1000000)⟩, ⟨areaIndex (2,3,8),false,(288973/500000)⟩, ⟨areaIndex (1,4,9),true,(254823/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 42,[483, 460, 11, 2, 433],⟨areaIndex (1,4,8),true,(171359/1000000)⟩⟩, .regular ⟨.polynomial 43,[480, 461, 12, 463, 29],⟨areaIndex (4,5,9),true,(106873/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[499, 17, 14, 413, 446],⟨areaIndex (0,2,5),true,(32851/200000)⟩⟩, .regular ⟨.polynomial 8,[12, 463, 10, 5, 30],⟨areaIndex (3,8,9),true,(134563/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[487, 491, 38, 26, 484, 49, 445],⟨areaIndex (0,3,7),true,(559/3125)⟩⟩, .regular ⟨.polynomial 48,[21, 30, 471, 11, 5, 0, 415],⟨areaIndex (0,4,7),true,(2707/15625)⟩⟩,
   .regular ⟨.polynomial 44,[468, 479, 466, 21, 4, 15, 446],⟨areaIndex (5,8,9),true,(128963/1000000)⟩⟩, .regular ⟨.polynomial 9,[467, 22, 14, 473, 15, 471, 439],⟨areaIndex (2,4,8),true,(39681/250000)⟩⟩,
   .regular ⟨.polynomial 11,[491, 495, 46, 486, 506, 471, 466],⟨areaIndex (4,7,9),true,(141717/1000000)⟩⟩, .regular ⟨.polynomial 49,[24, 496, 21, 477, 6, 472, 463],⟨areaIndex (5,7,9),true,(32931/250000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 5, 485],⟨areaIndex (0,2,3),true,(370263/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 498, 479],⟨areaIndex (0,2,9),true,(284383/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(284383/1000000)⟩, ⟨areaIndex (0,2,3),true,(370263/1000000)⟩, ⟨areaIndex (5,7,9),true,(32931/250000)⟩,
   ⟨areaIndex (4,7,9),true,(141717/1000000)⟩, ⟨areaIndex (2,4,8),true,(39681/250000)⟩, ⟨areaIndex (5,8,9),true,(128963/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(2707/15625)⟩, ⟨areaIndex (0,3,7),true,(559/3125)⟩, ⟨areaIndex (3,8,9),true,(134563/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(32851/200000)⟩, ⟨areaIndex (4,5,9),true,(106873/1000000)⟩, ⟨areaIndex (1,4,8),true,(171359/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 14,[502, 13, 14],⟨areaIndex (0,3,4),true,(156951/500000)⟩⟩, .regular ⟨.polynomial 15,[453, 488, 17],⟨areaIndex (3,4,7),false,(158377/250000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 482, 4],⟨areaIndex (2,5,9),true,(382753/1000000)⟩⟩, .regular ⟨.polynomial 45,[17, 11, 475],⟨areaIndex (3,4,9),true,(16613/50000)⟩⟩,
   .regular ⟨.polynomial 22,[32],⟨areaIndex (2,4,5),false,(29349/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[472, 495, 504, 39, 18, 16, 477],⟨areaIndex (4,7,8),true,(21333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[473, 496, 505, 40, 39, 36, 11],⟨areaIndex (5,7,8),true,(146191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[470, 487, 506, 25, 509, 28, 15],⟨areaIndex (3,7,8),true,(128583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[470, 22, 21, 510, 507, 483, 11],⟨areaIndex (7,8,9),true,(49233/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[431, 485, 38, 30, 469, 466, 500],⟨areaIndex (1,4,8),false,(535403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[432, 486, 39, 31, 462, 22],⟨areaIndex (2,4,8),false,(27419/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[33, 3, 492, 498, 12, 42],⟨areaIndex (0,2,7),true,(98401/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(98401/1000000)⟩, ⟨areaIndex (2,4,8),false,(27419/62500)⟩, ⟨areaIndex (1,4,8),false,(535403/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(49233/500000)⟩, ⟨areaIndex (3,7,8),true,(128583/1000000)⟩, ⟨areaIndex (5,7,8),true,(146191/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(21333/200000)⟩, ⟨areaIndex (2,4,5),false,(29349/100000)⟩, ⟨areaIndex (3,4,9),true,(16613/50000)⟩,
   ⟨areaIndex (2,5,9),true,(382753/1000000)⟩, ⟨areaIndex (3,4,7),false,(158377/250000)⟩, ⟨areaIndex (0,3,4),true,(156951/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 4, 493, 499, 21, 36, 45],⟨areaIndex (0,5,7),true,(181759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[35, 5, 494, 500, 30, 508, 24],⟨areaIndex (1,4,7),true,(54991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[36, 6, 495, 501, 42, 18],⟨areaIndex (2,4,7),true,(34807/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[461, 6, 495, 496, 526, 47, 41],⟨areaIndex (0,1,7),true,(138783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[14, 10, 8, 30, 40, 517, 3],⟨areaIndex (0,5,8),true,(37073/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,2, false⟩,[462, 489, 25, 31, 18, 524, 17],⟨areaIndex (0,2,8),true,(60321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[463, 490, 26, 32, 45, 30, 15],⟨areaIndex (2,5,8),true,(236071/1000000)⟩⟩, .regular ⟨.polynomial 24,[500, 13],⟨areaIndex (2,3,4),true,(141303/200000)⟩⟩,
   .regular ⟨.polynomial 25,[501, 13],⟨areaIndex (2,3,5),true,(746041/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 520, 511],⟨areaIndex (0,1,9),true,(324783/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 29, 509],⟨areaIndex (0,2,3),true,(370281/1000000)⟩⟩, .regular ⟨.polynomial 28,[525, 6, 499],⟨areaIndex (0,3,5),true,(83573/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(83573/250000)⟩, ⟨areaIndex (0,2,3),true,(370281/1000000)⟩, ⟨areaIndex (0,1,9),true,(324783/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(746041/1000000)⟩, ⟨areaIndex (2,3,4),true,(141303/200000)⟩, ⟨areaIndex (2,5,8),true,(236071/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(60321/250000)⟩, ⟨areaIndex (0,5,8),true,(37073/250000)⟩, ⟨areaIndex (0,1,7),true,(138783/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(34807/250000)⟩, ⟨areaIndex (1,4,7),true,(54991/200000)⟩, ⟨areaIndex (0,5,7),true,(181759/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 40,[10, 514, 27],⟨areaIndex (1,4,9),true,(63709/125000)⟩⟩, .regular ⟨.polynomial 29,[447, 6, 501],⟨areaIndex (2,3,8),false,(577929/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[513, 507, 18],⟨areaIndex (2,3,8),true,(314583/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 514, 508],⟨areaIndex (3,7,8),false,(391929/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 508, 31],⟨areaIndex (2,4,9),true,(74789/200000)⟩⟩, .regular ⟨.polynomial 32,[510, 509, 20],⟨areaIndex (2,8,9),true,(142233/500000)⟩⟩,
   .regular ⟨.polynomial 2,[540, 522, 8, 525, 483],⟨areaIndex (0,1,3),true,(288983/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 512, 13, 518, 5],⟨areaIndex (0,2,7),true,(24603/250000)⟩⟩,
   .regular ⟨.polynomial 41,[530, 44, 455, 12, 454],⟨areaIndex (1,2,4),true,(125517/500000)⟩⟩, .regular ⟨.polynomial 4,[13, 514, 520, 37, 7],⟨areaIndex (2,4,7),true,(139233/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 515, 521, 15, 8],⟨areaIndex (2,5,7),true,(3951/25000)⟩⟩, .regular ⟨.polynomial 51,[4, 8, 537, 533, 501],⟨areaIndex (1,3,8),true,(132991/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(132991/1000000)⟩, ⟨areaIndex (2,5,7),true,(3951/25000)⟩, ⟨areaIndex (2,4,7),true,(139233/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(125517/500000)⟩, ⟨areaIndex (0,2,7),true,(24603/250000)⟩, ⟨areaIndex (0,1,3),true,(288983/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(142233/500000)⟩, ⟨areaIndex (2,4,9),true,(74789/200000)⟩, ⟨areaIndex (3,7,8),false,(391929/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(314583/1000000)⟩, ⟨areaIndex (2,3,8),false,(577929/1000000)⟩, ⟨areaIndex (1,4,9),true,(63709/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 52,[5, 32, 35, 528, 493],⟨areaIndex (0,3,9),true,(102643/500000)⟩⟩, .regular ⟨.polynomial 6,[17, 513, 10, 515, 459],⟨areaIndex (3,4,8),true,(104699/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[545, 512, 539, 42, 33],⟨areaIndex (0,4,8),true,(116213/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 517, 530, 19, 496],⟨areaIndex (2,4,5),true,(109573/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[535, 512, 15, 2, 485],⟨areaIndex (1,4,8),true,(42841/250000)⟩⟩, .regular ⟨.polynomial 43,[532, 513, 16, 515, 31],⟨areaIndex (4,5,9),true,(106883/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[551, 21, 18, 465, 498],⟨areaIndex (0,2,5),true,(164263/1000000)⟩⟩, .regular ⟨.polynomial 8,[16, 515, 13, 5, 32],⟨areaIndex (3,8,9),true,(134577/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[539, 543, 40, 28, 536, 50, 497],⟨areaIndex (0,3,7),true,(178917/1000000)⟩⟩, .regular ⟨.polynomial 44,[519, 530, 517, 24, 3, 18, 497],⟨areaIndex (5,8,9),true,(12897/100000)⟩⟩,
   .regular ⟨.polynomial 9,[518, 25, 16, 524, 17, 522, 490],⟨areaIndex (2,4,8),true,(158729/1000000)⟩⟩, .regular ⟨.polynomial 53,[545, 41, 542, 528, 14, 39, 499],⟨areaIndex (1,7,8),true,(2303/15625)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(2303/15625)⟩, ⟨areaIndex (2,4,8),true,(158729/1000000)⟩, ⟨areaIndex (5,8,9),true,(12897/100000)⟩,
   ⟨areaIndex (0,3,7),true,(178917/1000000)⟩, ⟨areaIndex (3,8,9),true,(134577/1000000)⟩, ⟨areaIndex (0,2,5),true,(164263/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(106883/1000000)⟩, ⟨areaIndex (1,4,8),true,(42841/250000)⟩, ⟨areaIndex (2,4,5),true,(109573/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(116213/1000000)⟩, ⟨areaIndex (3,4,8),true,(104699/1000000)⟩, ⟨areaIndex (0,3,9),true,(102643/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 11,[543, 547, 47, 538, 558, 523, 518],⟨areaIndex (4,7,9),true,(141721/1000000)⟩⟩, .regular ⟨.polynomial 49,[28, 548, 25, 529, 6, 524, 515],⟨areaIndex (5,7,9),true,(131729/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[27, 4, 26, 20, 7, 6, 472],⟨areaIndex (0,8,9),true,(181869/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 6, 538],⟨areaIndex (0,2,3),true,(370329/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[554, 13, 14],⟨areaIndex (0,3,4),true,(39239/125000)⟩⟩, .regular ⟨.polynomial 55,[39, 543, 4],⟨areaIndex (1,4,9),true,(127419/250000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 544, 45],⟨areaIndex (1,8,9),true,(169429/500000)⟩⟩, .regular ⟨.polynomial 15,[507, 542, 21],⟨areaIndex (3,4,7),false,(633501/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[508, 29, 9],⟨areaIndex (3,4,8),false,(196211/500000)⟩⟩, .regular ⟨.polynomial 57,[479, 30, 533],⟨areaIndex (2,5,8),false,(499417/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 538, 9],⟨areaIndex (2,4,9),true,(186977/500000)⟩⟩, .regular ⟨.polynomial 18,[24, 539, 9],⟨areaIndex (2,5,9),true,(382769/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(382769/1000000)⟩, ⟨areaIndex (2,4,9),true,(186977/500000)⟩, ⟨areaIndex (2,5,8),false,(499417/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(196211/500000)⟩, ⟨areaIndex (3,4,7),false,(633501/1000000)⟩, ⟨areaIndex (1,8,9),true,(169429/500000)⟩,
   ⟨areaIndex (1,4,9),true,(127419/250000)⟩, ⟨areaIndex (0,3,4),true,(39239/125000)⟩, ⟨areaIndex (0,2,3),true,(370329/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(181869/1000000)⟩, ⟨areaIndex (5,7,9),true,(131729/1000000)⟩, ⟨areaIndex (4,7,9),true,(141721/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 45,[22, 505, 532],⟨areaIndex (3,8,9),false,(496301/1000000)⟩⟩, .regular ⟨.polynomial 45,[23, 17, 533],⟨areaIndex (3,4,9),true,(83069/250000)⟩⟩,
   .regular ⟨.polynomial 19,[538, 18, 16],⟨areaIndex (3,5,9),true,(356547/1000000)⟩⟩, .regular ⟨.polynomial 21,[42],⟨areaIndex (3,4,5),false,(253959/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[44],⟨areaIndex (2,4,5),false,(58697/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[532, 555, 564, 49, 12, 560, 3],⟨areaIndex (3,4,7),true,(370219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[533, 556, 565, 50, 27, 25, 538],⟨areaIndex (4,7,8),true,(106667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[530, 547, 566, 35, 43, 46, 4],⟨areaIndex (3,5,7),true,(24539/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[531, 548, 567, 36, 570, 41, 24],⟨areaIndex (3,7,8),true,(128589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[521, 3, 35, 556, 565, 524, 522],⟨areaIndex (1,7,9),false,(441509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[522, 4, 36, 557, 492, 548],⟨areaIndex (3,5,7),false,(653707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, true⟩,[493, 3, 36, 558, 537, 535],⟨areaIndex (0,2,7),false,(243903/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(243903/500000)⟩, ⟨areaIndex (3,5,7),false,(653707/1000000)⟩, ⟨areaIndex (1,7,9),false,(441509/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(128589/1000000)⟩, ⟨areaIndex (3,5,7),true,(24539/62500)⟩, ⟨areaIndex (4,7,8),true,(106667/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(370219/1000000)⟩, ⟨areaIndex (2,4,5),false,(58697/200000)⟩, ⟨areaIndex (3,4,5),false,(253959/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(356547/1000000)⟩, ⟨areaIndex (3,4,9),true,(83069/250000)⟩, ⟨areaIndex (3,8,9),false,(496301/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[494, 4, 37, 559, 494],⟨areaIndex (2,5,7),false,(6584/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, true⟩,[495, 549, 54, 46, 544, 543, 541],⟨areaIndex (0,1,8),false,(1099/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, false⟩,[496, 550, 55, 47, 539, 536, 575],⟨areaIndex (0,4,8),false,(126831/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, false⟩,[497, 551, 56, 48, 535, 532, 566],⟨areaIndex (1,4,8),false,(53539/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[498, 552, 57, 49, 528, 36],⟨areaIndex (2,4,8),false,(438691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, true⟩,[499, 553, 58, 50, 17, 521],⟨areaIndex (5,8,9),false,(206923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[52, 9, 559, 565, 35, 54, 61],⟨areaIndex (0,5,7),true,(11361/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[53, 10, 560, 566, 528, 18],⟨areaIndex (3,7,9),false,(51097/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,3, true⟩,[24, 13, 11, 42, 542, 35],⟨areaIndex (0,3,8),false,(261357/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[25, 14, 12, 43, 57, 582, 2],⟨areaIndex (0,5,8),true,(1483/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[527, 554, 38, 44, 51, 592, 60],⟨areaIndex (0,1,8),true,(163283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[528, 555, 39, 45, 578, 29],⟨areaIndex (1,4,8),true,(34273/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(34273/200000)⟩, ⟨areaIndex (0,1,8),true,(163283/1000000)⟩, ⟨areaIndex (0,5,8),true,(1483/10000)⟩,
   ⟨areaIndex (0,3,8),false,(261357/500000)⟩, ⟨areaIndex (3,7,9),false,(51097/125000)⟩, ⟨areaIndex (0,5,7),true,(11361/62500)⟩,
   ⟨areaIndex (5,8,9),false,(206923/500000)⟩, ⟨areaIndex (2,4,8),false,(438691/1000000)⟩, ⟨areaIndex (1,4,8),false,(53539/100000)⟩,
   ⟨areaIndex (0,4,8),false,(126831/250000)⟩, ⟨areaIndex (0,1,8),false,(1099/2000)⟩, ⟨areaIndex (2,5,7),false,(6584/15625)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,9, true⟩,[529, 556, 40, 46, 539, 537],⟨areaIndex (1,8,9),false,(733913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[530, 557, 41, 47, 64, 45, 25],⟨areaIndex (2,5,8),true,(118039/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(118039/500000)⟩, ⟨areaIndex (1,8,9),false,(733913/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(18448889489/25000000000)⟩, ⟨areaIndex (0,1,4),false,(147501/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(163283/1000000)⟩, ⟨areaIndex (0,1,8),false,(1099/2000)⟩, ⟨areaIndex (0,1,9),true,(324783/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(370329/1000000)⟩, ⟨areaIndex (0,2,3),false,(43933703463/50000000000)⟩, ⟨areaIndex (0,2,5),true,(164263/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(776209632863/1000000000000)⟩, ⟨areaIndex (0,2,7),false,(243903/500000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(83573/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),false,(261357/500000)⟩,
   ⟨areaIndex (0,3,9),true,(102643/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(126831/250000)⟩,
   ⟨areaIndex (0,5,8),true,(1483/10000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(181869/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),false,(48513/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),false,(2269486653/3906250000)⟩, ⟨areaIndex (1,3,5),true,(38216064039/62500000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(132991/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),false,(704013608767/1000000000000)⟩, ⟨areaIndex (1,4,8),true,(34273/200000)⟩, ⟨areaIndex (1,4,8),false,(53539/100000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),false,(441509/1000000)⟩, ⟨areaIndex (1,8,9),true,(169429/500000)⟩,
   ⟨areaIndex (1,8,9),false,(733913/1000000)⟩, ⟨areaIndex (2,3,4),true,(141303/200000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩,
   ⟨areaIndex (2,3,5),true,(746041/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(314583/1000000)⟩, ⟨areaIndex (2,3,8),false,(577929/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(230934688629/500000000000)⟩, ⟨areaIndex (2,4,5),false,(58697/200000)⟩, ⟨areaIndex (2,4,8),true,(158729/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(438691/1000000)⟩, ⟨areaIndex (2,4,9),true,(186977/500000)⟩, ⟨areaIndex (2,4,9),false,(51061038067/62500000000)⟩,
   ⟨areaIndex (2,5,7),true,(3951/25000)⟩, ⟨areaIndex (2,5,7),false,(6584/15625)⟩, ⟨areaIndex (2,5,8),true,(118039/500000)⟩,
   ⟨areaIndex (2,5,8),false,(499417/1000000)⟩, ⟨areaIndex (2,5,9),true,(382769/1000000)⟩, ⟨areaIndex (2,5,9),false,(28001935873/31250000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(142233/500000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(253959/1000000)⟩, ⟨areaIndex (3,4,8),true,(104699/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(196211/500000)⟩, ⟨areaIndex (3,4,9),true,(83069/250000)⟩, ⟨areaIndex (3,5,7),false,(653707/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),false,(411435457/500000000)⟩, ⟨areaIndex (3,7,8),true,(128589/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(391929/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(51097/125000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(106883/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(131729/1000000)⟩, ⟨areaIndex (5,8,9),true,(12897/100000)⟩, ⟨areaIndex (5,8,9),false,(206923/500000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmppmmStage0
