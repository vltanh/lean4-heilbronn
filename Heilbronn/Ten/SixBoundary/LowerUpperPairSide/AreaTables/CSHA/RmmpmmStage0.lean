module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(692393/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((214453/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(396223/500000)), ((52917/500000),(695331/1000000)), ((7721/62500),(34201/40000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(65154706367/78500000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(434706281/500000000)⟩, ⟨areaIndex (1,4,9),false,(447083/500000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(447083/500000)⟩, ⟨areaIndex (0,3,4),false,(423754219673/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(87964404571/100000000000)⟩, ⟨areaIndex (0,1,5),false,(518307935757/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(785577806489/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(52917/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(52917/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(12035595429/100000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(93854262381/500000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (65154706367/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (434706281/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (447083/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (447083/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (423754219673/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (87964404571/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (518307935757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (785577806489/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (52917/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (52917/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (12035595429/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (93854262381/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,1,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 8 2 3 4 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 0 2 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 2 4 5 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 0 1 3 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 4 0 5 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 1 3 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 4 1 5 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 4 5 7 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 5 0 1 3 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 9 1 3 4 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 4 2 5 7 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 8 0 1 2 3

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 4 8 0 1 3 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 7 0 2 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 8 0 1 3 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 5 9 1 2 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 8 0 1 2 3

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 2 3 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,3,5)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,1,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,5,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,3,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,4,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,3,7,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,5,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,7,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((-1),[(3,4,8),(0,3,8)]), ((-1023/1000),[(3,4,8)]), ((1023/1000),[(0,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,5,7) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,3,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,5,7) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (2,3,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,5,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,8,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 7 2 3 4 5

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 0 8 1 3 5 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 8 2 3 5 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 8 0 3 4 5

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 8 1 4 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 5 7 1 2 4 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 7 2 3 4 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 5 7 2 4 8 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 7 8 2 3 4 5

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,1,5,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,3,5,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,4,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,3,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,5,7,8)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (2,3,5,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (2,4,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def terms81 : SignedPoly := [((1),[(0,4,7),(2,4,7)]), ((1023/1000),[(0,4,7)]), ((1023/1000),[(0,2,4)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms82 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms83 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation84 : Relation := .fan (1,3,4) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (1,4,7) 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (2,3,5) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (2,4,9) 8

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .fan (2,5,9) 8

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 0 8 1 3 4 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 1 3 0 2 4 5

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 3 7 1 2 4 9

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (0,2,3,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (0,2,5,7)

def clause96 : Clause := [(relation96.index facts true).getD []]

def terms97 : SignedPoly := [((-1),[(0,4,5),(0,5,8)]), ((-1023/1000),[(0,4,5)]), ((1023/1000),[(4,5,8)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms97 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 8) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   clause81_holds S hs,
   clause82_holds S hs,
   clause83_holds S hs,
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   clause97_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 49],⟨areaIndex (1,7,8),false,(219131/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 16],⟨areaIndex (3,7,8),false,(269563/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 56, 45],⟨areaIndex (0,1,7),false,(446981/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 34, 30],⟨areaIndex (3,4,7),false,(497413/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 56, 63, 59, 15],⟨areaIndex (0,3,5),true,(48203/500000)⟩⟩, .regular ⟨.polynomial 5,[49, 43, 47, 45, 11],⟨areaIndex (1,5,8),true,(105203/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 43, 47, 45, 12],⟨areaIndex (1,7,9),true,(101199/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 36, 65, 53, 15],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 33, 65, 54, 16],⟨areaIndex (1,2,4),true,(59077/500000)⟩⟩, .regular ⟨.polynomial 9,[70, 33, 65, 55, 17],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 36, 67, 40, 13],⟨areaIndex (0,2,8),true,(134473/1000000)⟩⟩, .regular ⟨.polynomial 11,[69, 54, 65, 3, 23],⟨areaIndex (2,3,7),true,(22947/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(22947/200000)⟩, ⟨areaIndex (0,2,8),true,(134473/1000000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (1,2,4),true,(59077/500000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (1,7,9),true,(101199/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(105203/1000000)⟩, ⟨areaIndex (0,3,5),true,(48203/500000)⟩, ⟨areaIndex (3,4,7),false,(497413/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(446981/1000000)⟩, ⟨areaIndex (3,7,8),false,(269563/1000000)⟩, ⟨areaIndex (1,7,8),false,(219131/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[72, 34, 7, 57, 17],⟨areaIndex (0,3,4),true,(66377/500000)⟩⟩, .regular ⟨.polynomial 13,[0, 56, 67, 58, 25],⟨areaIndex (3,4,7),true,(125749/500000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 27, 7, 29, 13],⟨areaIndex (4,7,9),true,(161357/1000000)⟩⟩, .regular ⟨.polynomial 15,[51, 28, 8, 29, 14],⟨areaIndex (5,7,9),true,(161357/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 50, 65, 58, 14],⟨areaIndex (0,1,8),true,(128341/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 31, 66, 11, 16],⟨areaIndex (0,5,8),true,(24779/250000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 31, 51, 32, 17],⟨areaIndex (5,8,9),true,(163057/1000000)⟩⟩, .regular ⟨.polynomial 19,[51, 1, 41, 8, 47, 72, 21],⟨areaIndex (0,4,8),true,(59/625)⟩⟩,
   .regular ⟨.polynomial 20,[52, 69, 47, 73, 8, 0, 16],⟨areaIndex (0,2,8),true,(203693/1000000)⟩⟩, .regular ⟨.polynomial 21,[78, 64, 48, 81, 72, 13, 27],⟨areaIndex (0,2,7),true,(268973/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 64, 39, 14, 48, 66, 28],⟨areaIndex (2,5,8),true,(29043/250000)⟩⟩, .regular ⟨.polynomial 23,[20, 26, 66, 80, 77, 14, 83],⟨areaIndex (2,4,7),false,(97461/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(97461/200000)⟩, ⟨areaIndex (2,5,8),true,(29043/250000)⟩, ⟨areaIndex (0,2,7),true,(268973/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(203693/1000000)⟩, ⟨areaIndex (0,4,8),true,(59/625)⟩, ⟨areaIndex (5,8,9),true,(163057/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(24779/250000)⟩, ⟨areaIndex (0,1,8),true,(128341/1000000)⟩, ⟨areaIndex (5,7,9),true,(161357/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(161357/1000000)⟩, ⟨areaIndex (3,4,7),true,(125749/500000)⟩, ⟨areaIndex (0,3,4),true,(66377/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[84, 51, 67, 81, 78, 15, 27],⟨areaIndex (0,1,7),true,(4386/15625)⟩⟩, .regular ⟨.polynomial 24,[75, 51, 39, 82, 74, 53, 1],⟨areaIndex (0,5,8),true,(109267/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[69, 51, 45, 17, 67, 53, 29],⟨areaIndex (1,7,9),true,(116719/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 18, 60, 55, 62, 53, 28],⟨areaIndex (1,5,8),true,(136549/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[42, 53, 41, 56, 12, 54, 4],⟨areaIndex (5,8,9),true,(183439/1000000)⟩⟩, .regular ⟨.polynomial 28,[26, 31, 72, 85, 83, 19, 89],⟨areaIndex (2,5,7),false,(566923/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 76, 69, 59, 73, 55, 36],⟨areaIndex (2,7,9),true,(127357/1000000)⟩⟩, .regular ⟨.polynomial 30,[45, 63, 54, 53, 8, 17, 1],⟨areaIndex (3,4,8),true,(90319/500000)⟩⟩,
   .regular ⟨.polynomial 31,[93, 0, 24, 12, 92, 58, 41],⟨areaIndex (1,4,8),true,(25947/250000)⟩⟩, .regular ⟨.polynomial 32,[93, 48, 76, 13, 87, 0, 30],⟨areaIndex (3,4,8),true,(228819/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[91, 48, 60, 84, 13, 52, 4],⟨areaIndex (0,4,8),true,(54987/500000)⟩⟩, .regular ⟨.polynomial 34,[95, 49, 78, 9, 89, 7, 32],⟨areaIndex (3,5,8),true,(252361/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(252361/1000000)⟩, ⟨areaIndex (0,4,8),true,(54987/500000)⟩, ⟨areaIndex (3,4,8),true,(228819/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(25947/250000)⟩, ⟨areaIndex (3,4,8),true,(90319/500000)⟩, ⟨areaIndex (2,7,9),true,(127357/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(566923/1000000)⟩, ⟨areaIndex (5,8,9),true,(183439/1000000)⟩, ⟨areaIndex (1,5,8),true,(136549/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(116719/1000000)⟩, ⟨areaIndex (0,5,8),true,(109267/1000000)⟩, ⟨areaIndex (0,1,7),true,(4386/15625)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[27, 7, 62, 71, 83, 52, 36],⟨areaIndex (1,4,8),true,(104211/1000000)⟩⟩, .regular ⟨.polynomial 36,[98, 57, 29, 86, 97, 60, 46],⟨areaIndex (1,7,8),true,(18871/200000)⟩⟩,
   .regular ⟨.polynomial 37,[70, 51, 59, 61, 67, 53, 39],⟨areaIndex (3,7,8),true,(49301/500000)⟩⟩, .regular ⟨.polynomial 38,[99, 49, 44],⟨areaIndex (0,3,5),false,(407233/500000)⟩⟩,
   .regular ⟨.polynomial 39,[52, 15, 83],⟨areaIndex (0,3,7),false,(445277/1000000)⟩⟩, .regular ⟨.polynomial 40,[94, 90, 2],⟨areaIndex (0,3,7),true,(142301/500000)⟩⟩,
   .regular ⟨.polynomial 40,[1, 91, 3],⟨areaIndex (0,3,8),false,(10147/40000)⟩⟩, .regular ⟨.polynomial 41,[17, 92, 57],⟨areaIndex (0,5,7),true,(295267/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[87, 6, 5],⟨areaIndex (1,3,8),true,(285957/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 7, 60],⟨areaIndex (1,4,7),true,(145783/500000)⟩⟩,
   .regular ⟨.polynomial 44,[34, 69, 7],⟨areaIndex (2,3,8),true,(306337/1000000)⟩⟩, .regular ⟨.polynomial 45,[24, 70, 61],⟨areaIndex (2,5,7),true,(75543/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(75543/250000)⟩, ⟨areaIndex (2,3,8),true,(306337/1000000)⟩, ⟨areaIndex (1,4,7),true,(145783/500000)⟩,
   ⟨areaIndex (1,3,8),true,(285957/1000000)⟩, ⟨areaIndex (0,5,7),true,(295267/1000000)⟩, ⟨areaIndex (0,3,8),false,(10147/40000)⟩,
   ⟨areaIndex (0,3,7),true,(142301/500000)⟩, ⟨areaIndex (0,3,7),false,(445277/1000000)⟩, ⟨areaIndex (0,3,5),false,(407233/500000)⟩,
   ⟨areaIndex (3,7,8),true,(49301/500000)⟩, ⟨areaIndex (1,7,8),true,(18871/200000)⟩, ⟨areaIndex (1,4,8),true,(104211/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[71, 17, 61],⟨areaIndex (2,8,9),true,(313357/1000000)⟩⟩, .support 47 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [5, 19] ⟨areaIndex (0,2,5),true,(32909/250000)⟩,
   .support 48 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [6, 9] ⟨areaIndex (0,3,5),true,(166747/1000000)⟩, .support 49 ⟨areaIndex (3,4,8), areaIndex (0,3,8), areaIndex (0,3,4), (1023/1000)⟩ [17, 8] ⟨areaIndex (0,3,4),true,(86039/500000)⟩,
   .regular ⟨.polynomial 50,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 51,[85],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[66, 97, 12, 29, 66],⟨areaIndex (0,1,7),false,(441379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[67, 98, 13, 30, 66, 62],⟨areaIndex (0,4,7),false,(182437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[68, 99, 14, 31, 66, 16],⟨areaIndex (0,5,7),false,(309531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[69, 100, 15, 32, 116, 62],⟨areaIndex (1,5,7),false,(8173/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[70, 101, 16, 33, 116, 50],⟨areaIndex (2,3,7),true,(1804/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[71, 102, 17, 34, 116, 50, 62],⟨areaIndex (2,4,7),false,(50773/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(50773/125000)⟩, ⟨areaIndex (2,3,7),true,(1804/15625)⟩, ⟨areaIndex (1,5,7),false,(8173/15625)⟩,
   ⟨areaIndex (0,5,7),false,(309531/500000)⟩, ⟨areaIndex (0,4,7),false,(182437/250000)⟩, ⟨areaIndex (0,1,7),false,(441379/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,3,4),true,(86039/500000)⟩,
   ⟨areaIndex (0,3,5),true,(166747/1000000)⟩, ⟨areaIndex (0,2,5),true,(32909/250000)⟩, ⟨areaIndex (2,8,9),true,(313357/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[72, 103, 18, 35, 10, 50, 7],⟨areaIndex (2,5,7),false,(437219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[73, 104, 19, 36, 9, 106],⟨areaIndex (3,4,7),true,(26071/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[74, 105, 20, 37, 11, 106],⟨areaIndex (3,5,7),true,(52021/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[75, 106, 21, 38, 115, 103, 85],⟨areaIndex (4,5,7),true,(97459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[8, 79, 113, 29, 125, 55, 112],⟨areaIndex (1,2,8),true,(19241/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[8, 79, 114, 39, 8],⟨areaIndex (0,5,8),false,(216531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[72, 4, 20, 109, 112, 95, 91],⟨areaIndex (2,7,9),true,(38877/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[9, 81, 29, 39, 112, 89, 5],⟨areaIndex (3,4,8),true,(60909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[10, 82, 30, 40, 105, 84, 53],⟨areaIndex (4,8,9),true,(2177/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[72, 7, 96, 10, 16, 91],⟨areaIndex (3,5,7),false,(483141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[73, 2, 96, 23, 17, 92],⟨areaIndex (3,5,8),false,(45763/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[18, 8, 23, 12, 132, 131, 130],⟨areaIndex (0,1,7),true,(146613/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(146613/500000)⟩, ⟨areaIndex (3,5,8),false,(45763/100000)⟩, ⟨areaIndex (3,5,7),false,(483141/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(2177/10000)⟩, ⟨areaIndex (3,4,8),true,(60909/250000)⟩, ⟨areaIndex (2,7,9),true,(38877/250000)⟩,
   ⟨areaIndex (0,5,8),false,(216531/500000)⟩, ⟨areaIndex (1,2,8),true,(19241/200000)⟩, ⟨areaIndex (4,5,7),true,(97459/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(52021/200000)⟩, ⟨areaIndex (3,4,7),true,(26071/100000)⟩, ⟨areaIndex (2,5,7),false,(437219/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[12, 87, 95, 98, 22, 124, 28],⟨areaIndex (0,5,8),true,(148157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[74, 58, 6, 100, 73, 89],⟨areaIndex (5,7,9),false,(26021/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,5, true⟩,[75, 5, 25, 100, 64, 114, 109],⟨areaIndex (1,5,8),true,(171547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, true⟩,[76, 6, 26, 101, 103, 99],⟨areaIndex (2,5,8),true,(58859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[15, 90, 99, 0, 15],⟨areaIndex (2,5,8),false,(251219/1000000)⟩⟩, .regular ⟨.polynomial 0,[126, 39],⟨areaIndex (0,1,3),true,(138841/200000)⟩⟩,
   .regular ⟨.polynomial 52,[39, 93],⟨areaIndex (1,3,4),true,(174613/250000)⟩⟩, .regular ⟨.polynomial 1,[40, 94],⟨areaIndex (2,3,4),true,(174613/250000)⟩⟩,
   .regular ⟨.polynomial 53,[41, 94],⟨areaIndex (2,3,5),true,(174613/250000)⟩⟩, .regular ⟨.polynomial 2,[93, 9, 124],⟨areaIndex (0,3,7),false,(86551/200000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 131, 96],⟨areaIndex (0,5,7),true,(334157/1000000)⟩⟩, .regular ⟨.polynomial 55,[38, 8, 47],⟨areaIndex (1,3,5),true,(141973/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(141973/200000)⟩, ⟨areaIndex (0,5,7),true,(334157/1000000)⟩, ⟨areaIndex (0,3,7),false,(86551/200000)⟩,
   ⟨areaIndex (2,3,5),true,(174613/250000)⟩, ⟨areaIndex (2,3,4),true,(174613/250000)⟩, ⟨areaIndex (1,3,4),true,(174613/250000)⟩,
   ⟨areaIndex (0,1,3),true,(138841/200000)⟩, ⟨areaIndex (2,5,8),false,(251219/1000000)⟩, ⟨areaIndex (2,5,8),true,(58859/500000)⟩,
   ⟨areaIndex (1,5,8),true,(171547/1000000)⟩, ⟨areaIndex (5,7,9),false,(26021/62500)⟩, ⟨areaIndex (0,5,8),true,(148157/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[9, 46, 98],⟨areaIndex (1,5,7),true,(179451/500000)⟩⟩, .regular ⟨.polynomial 57,[26, 108, 46],⟨areaIndex (2,3,8),true,(153529/500000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 109, 100],⟨areaIndex (2,5,7),true,(151859/500000)⟩⟩, .regular ⟨.polynomial 59,[110, 20, 100],⟨areaIndex (2,8,9),true,(85377/250000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 137, 16, 141, 6],⟨areaIndex (0,1,8),true,(212201/1000000)⟩⟩, .regular ⟨.polynomial 9,[150, 113, 39, 135, 97],⟨areaIndex (1,2,5),true,(110639/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[40, 112, 142, 9, 36],⟨areaIndex (0,3,5),true,(252281/1000000)⟩⟩, .regular ⟨.polynomial 61,[51, 37, 41, 113, 10],⟨areaIndex (0,4,5),false,(3393/10000)⟩⟩,
   .regular ⟨.polynomial 62,[70, 135, 50, 140, 37],⟨areaIndex (2,3,7),true,(729/6250)⟩⟩, .regular ⟨.polynomial 63,[51, 8, 10, 136, 38],⟨areaIndex (3,5,7),true,(75457/250000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 107, 67, 108, 20],⟨areaIndex (1,7,8),true,(53121/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 108, 68, 109, 94],⟨areaIndex (5,7,9),true,(40371/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(40371/200000)⟩, ⟨areaIndex (1,7,8),true,(53121/500000)⟩, ⟨areaIndex (3,5,7),true,(75457/250000)⟩,
   ⟨areaIndex (2,3,7),true,(729/6250)⟩, ⟨areaIndex (0,4,5),false,(3393/10000)⟩, ⟨areaIndex (0,3,5),true,(252281/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(110639/1000000)⟩, ⟨areaIndex (0,1,8),true,(212201/1000000)⟩, ⟨areaIndex (2,8,9),true,(85377/250000)⟩,
   ⟨areaIndex (2,5,7),true,(151859/500000)⟩, ⟨areaIndex (2,3,8),true,(153529/500000)⟩, ⟨areaIndex (1,5,7),true,(179451/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[9, 109, 29, 110, 22],⟨areaIndex (2,7,8),true,(5129/50000)⟩⟩, .regular ⟨.polynomial 17,[8, 111, 146, 22, 96],⟨areaIndex (0,5,8),true,(10179/62500)⟩⟩,
   .regular ⟨.polynomial 65,[18, 15, 120, 76, 126, 56, 45],⟨areaIndex (0,4,7),true,(9941/31250)⟩⟩, .regular ⟨.polynomial 66,[15, 148, 14, 152, 142, 1, 29],⟨areaIndex (0,1,8),true,(237077/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[19, 149, 13, 153, 7, 2, 30],⟨areaIndex (0,2,8),true,(116113/500000)⟩⟩, .regular ⟨.polynomial 21,[158, 144, 128, 23, 2, 93, 107],⟨areaIndex (0,2,7),true,(5473/20000)⟩⟩,
   .regular ⟨.polynomial 27,[116, 127, 115, 130, 6, 128, 42],⟨areaIndex (5,8,9),true,(114673/500000)⟩⟩, .regular ⟨.polynomial 68,[125, 2, 155, 17, 12, 129, 26],⟨areaIndex (0,3,4),true,(293033/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[144, 16, 120, 39, 139, 130, 108],⟨areaIndex (2,5,8),true,(7663/62500)⟩⟩, .regular ⟨.polynomial 33,[162, 119, 131, 22, 4, 41, 44],⟨areaIndex (0,4,8),true,(162769/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[97, 120, 132, 21, 41, 42, 45],⟨areaIndex (1,4,8),true,(61459/500000)⟩⟩, .regular ⟨.polynomial 71,[27, 121, 133, 13, 21, 43, 46],⟨areaIndex (3,4,8),true,(70303/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(70303/250000)⟩, ⟨areaIndex (1,4,8),true,(61459/500000)⟩, ⟨areaIndex (0,4,8),true,(162769/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(7663/62500)⟩, ⟨areaIndex (0,3,4),true,(293033/1000000)⟩, ⟨areaIndex (5,8,9),true,(114673/500000)⟩,
   ⟨areaIndex (0,2,7),true,(5473/20000)⟩, ⟨areaIndex (0,2,8),true,(116113/500000)⟩, ⟨areaIndex (0,1,8),true,(237077/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(9941/31250)⟩, ⟨areaIndex (0,5,8),true,(10179/62500)⟩, ⟨areaIndex (2,7,8),true,(5129/50000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 72,[134, 12, 20, 44, 133, 122, 47],⟨areaIndex (4,8,9),true,(266679/1000000)⟩⟩, .regular ⟨.polynomial 34,[31, 123, 152, 11, 67, 34, 54],⟨areaIndex (3,5,8),true,(291201/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[30, 124, 132, 13, 138, 71, 57],⟨areaIndex (4,7,8),true,(93639/1000000)⟩⟩, .regular ⟨.polynomial 37,[31, 124, 132, 14, 140, 0, 112],⟨areaIndex (3,7,8),true,(50123/500000)⟩⟩,
   .regular ⟨.polynomial 74,[40, 29, 54],⟨areaIndex (0,1,5),true,(104311/1000000)⟩⟩, .regular ⟨.polynomial 75,[166, 47, 42],⟨areaIndex (0,3,5),false,(199423/250000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 163, 2],⟨areaIndex (0,3,7),true,(143123/500000)⟩⟩, .regular ⟨.polynomial 76,[9, 164, 4],⟨areaIndex (0,4,7),true,(10919/31250)⟩⟩,
   .regular ⟨.polynomial 41,[18, 165, 130],⟨areaIndex (0,5,7),true,(5451/15625)⟩⟩, .regular ⟨.polynomial 77,[160, 32, 23],⟨areaIndex (1,3,5),true,(75373/100000)⟩⟩,
   .regular ⟨.polynomial 42,[161, 23, 6],⟨areaIndex (1,3,8),true,(9359/31250)⟩⟩, .regular ⟨.polynomial 78,[44, 24, 133],⟨areaIndex (1,5,7),true,(370789/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(370789/1000000)⟩, ⟨areaIndex (1,3,8),true,(9359/31250)⟩, ⟨areaIndex (1,3,5),true,(75373/100000)⟩,
   ⟨areaIndex (0,5,7),true,(5451/15625)⟩, ⟨areaIndex (0,4,7),true,(10919/31250)⟩, ⟨areaIndex (0,3,7),true,(143123/500000)⟩,
   ⟨areaIndex (0,3,5),false,(199423/250000)⟩, ⟨areaIndex (0,1,5),true,(104311/1000000)⟩, ⟨areaIndex (3,7,8),true,(50123/500000)⟩,
   ⟨areaIndex (4,7,8),true,(93639/1000000)⟩, ⟨areaIndex (3,5,8),true,(291201/1000000)⟩, ⟨areaIndex (4,8,9),true,(266679/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 79,[27, 33, 26],⟨areaIndex (2,3,5),true,(361093/500000)⟩⟩, .regular ⟨.polynomial 44,[28, 24, 9],⟨areaIndex (2,3,8),true,(159733/500000)⟩⟩,
   .regular ⟨.polynomial 80,[148, 25, 11],⟨areaIndex (2,4,7),true,(289219/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 26, 137],⟨areaIndex (2,5,7),true,(79547/250000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 57, 137],⟨areaIndex (2,8,9),true,(21943/62500)⟩⟩, .support 81 ⟨areaIndex (0,4,7), areaIndex (2,4,7), areaIndex (0,2,4), (1023/1000)⟩ [9, 65] ⟨areaIndex (0,2,4),true,(105337/500000)⟩,
   .support 47 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [9, 65] ⟨areaIndex (0,2,5),true,(199763/1000000)⟩, .regular ⟨.polynomial 82,[14],⟨areaIndex (0,4,5),true,(104311/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[36],⟨areaIndex (0,1,5),false,(3393/10000)⟩⟩, .regular ⟨.polynomial 50,[8],⟨areaIndex (3,4,5),false,(138907/500000)⟩⟩,
   .regular ⟨.polynomial 51,[50],⟨areaIndex (2,4,5),false,(75387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[143, 174, 16, 59, 143],⟨areaIndex (0,1,7),false,(87947/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(87947/200000)⟩, ⟨areaIndex (2,4,5),false,(75387/250000)⟩, ⟨areaIndex (3,4,5),false,(138907/500000)⟩,
   ⟨areaIndex (0,1,5),false,(3393/10000)⟩, ⟨areaIndex (0,4,5),true,(104311/1000000)⟩, ⟨areaIndex (0,2,5),true,(199763/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(105337/500000)⟩, ⟨areaIndex (2,8,9),true,(21943/62500)⟩, ⟨areaIndex (2,5,7),true,(79547/250000)⟩,
   ⟨areaIndex (2,4,7),true,(289219/1000000)⟩, ⟨areaIndex (2,3,8),true,(159733/500000)⟩, ⟨areaIndex (2,3,5),true,(361093/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[144, 175, 17, 60, 3, 18],⟨areaIndex (0,5,7),false,(109379/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[145, 176, 18, 61, 20, 138],⟨areaIndex (1,5,7),false,(2599/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[146, 177, 19, 62, 8, 125, 137],⟨areaIndex (2,4,7),false,(200797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[147, 178, 20, 63, 8, 45, 82],⟨areaIndex (2,5,7),false,(425641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[148, 179, 21, 64, 32, 57],⟨areaIndex (3,4,7),true,(55479/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[149, 180, 22, 65, 9, 177, 159],⟨areaIndex (4,5,7),true,(9877/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[150, 19, 191, 38, 10, 178, 160],⟨areaIndex (4,5,8),true,(98593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[6, 153, 188, 41, 6],⟨areaIndex (0,5,8),false,(72179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[7, 154, 189, 42, 62, 22, 183],⟨areaIndex (1,3,8),true,(307593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,7, false⟩,[8, 155, 190, 43, 69, 21],⟨areaIndex (1,7,8),true,(28229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[8, 156, 0, 67, 13, 10],⟨areaIndex (0,1,8),false,(339243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[146, 6, 20, 50, 90, 165],⟨areaIndex (3,5,7),false,(235559/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(235559/500000)⟩, ⟨areaIndex (0,1,8),false,(339243/1000000)⟩, ⟨areaIndex (1,7,8),true,(28229/250000)⟩,
   ⟨areaIndex (1,3,8),true,(307593/1000000)⟩, ⟨areaIndex (0,5,8),false,(72179/200000)⟩, ⟨areaIndex (4,5,8),true,(98593/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(9877/100000)⟩, ⟨areaIndex (3,4,7),true,(55479/200000)⟩, ⟨areaIndex (2,5,7),false,(425641/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(200797/500000)⟩, ⟨areaIndex (1,5,7),false,(2599/5000)⟩, ⟨areaIndex (0,5,7),false,(109379/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[147, 36, 170, 22, 54, 26, 184],⟨areaIndex (1,5,8),true,(44173/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[148, 37, 171, 23, 14, 15],⟨areaIndex (4,5,8),false,(94103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[93, 52, 22, 53, 207, 68, 33],⟨areaIndex (0,1,7),true,(61073/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[12, 36, 50, 173, 20, 19, 30],⟨areaIndex (0,5,8),true,(229/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[12, 162, 51, 43, 12],⟨areaIndex (2,5,8),false,(230061/1000000)⟩⟩, .regular ⟨.polynomial 0,[198, 7],⟨areaIndex (0,1,3),true,(356383/500000)⟩⟩,
   .regular ⟨.polynomial 83,[199, 53],⟨areaIndex (0,2,3),true,(70243/100000)⟩⟩, .regular ⟨.polynomial 1,[39, 40],⟨areaIndex (2,3,4),true,(140147/200000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 201, 166],⟨areaIndex (0,5,7),true,(923/2500)⟩⟩, .regular ⟨.polynomial 84,[12, 46, 45],⟨areaIndex (1,3,4),true,(711723/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 9, 44],⟨areaIndex (1,3,5),true,(387743/500000)⟩⟩, .regular ⟨.polynomial 85,[48, 13, 44],⟨areaIndex (1,4,7),true,(329473/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(329473/1000000)⟩, ⟨areaIndex (1,3,5),true,(387743/500000)⟩, ⟨areaIndex (1,3,4),true,(711723/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(923/2500)⟩, ⟨areaIndex (2,3,4),true,(140147/200000)⟩, ⟨areaIndex (0,2,3),true,(70243/100000)⟩,
   ⟨areaIndex (0,1,3),true,(356383/500000)⟩, ⟨areaIndex (2,5,8),false,(230061/1000000)⟩, ⟨areaIndex (0,5,8),true,(229/1250)⟩,
   ⟨areaIndex (0,1,7),true,(61073/200000)⟩, ⟨areaIndex (4,5,8),false,(94103/500000)⟩, ⟨areaIndex (1,5,8),true,(44173/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 56,[11, 14, 170],⟨areaIndex (1,5,7),true,(23913/62500)⟩⟩, .regular ⟨.polynomial 86,[64, 33, 63],⟨areaIndex (2,3,5),true,(46041/62500)⟩⟩,
   .regular ⟨.polynomial 87,[184, 33, 49],⟨areaIndex (2,4,9),true,(710767/1000000)⟩⟩, .regular ⟨.polynomial 88,[54, 34, 56],⟨areaIndex (2,5,9),true,(351521/500000)⟩⟩,
   .regular ⟨.polynomial 7,[221, 189, 9, 206, 168],⟨areaIndex (1,2,3),true,(3331/31250)⟩⟩, .regular ⟨.polynomial 8,[222, 2, 35, 207, 169],⟨areaIndex (1,2,4),true,(61739/500000)⟩⟩,
   .regular ⟨.polynomial 9,[223, 2, 35, 208, 170],⟨areaIndex (1,2,5),true,(120981/1000000)⟩⟩, .regular ⟨.polynomial 61,[36, 185, 35, 5, 49],⟨areaIndex (2,4,5),true,(119619/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[62, 207, 49, 212, 32],⟨areaIndex (2,3,7),true,(29603/250000)⟩⟩, .regular ⟨.polynomial 89,[18, 179, 214, 8, 32],⟨areaIndex (1,7,8),true,(11699/100000)⟩⟩,
   .regular ⟨.polynomial 90,[51, 42, 13, 1, 22],⟨areaIndex (0,2,7),true,(286123/1000000)⟩⟩, .regular ⟨.polynomial 16,[220, 1, 216, 26, 24],⟨areaIndex (3,7,8),true,(23279/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23279/200000)⟩, ⟨areaIndex (0,2,7),true,(286123/1000000)⟩, ⟨areaIndex (1,7,8),true,(11699/100000)⟩,
   ⟨areaIndex (2,3,7),true,(29603/250000)⟩, ⟨areaIndex (2,4,5),true,(119619/1000000)⟩, ⟨areaIndex (1,2,5),true,(120981/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(61739/500000)⟩, ⟨areaIndex (1,2,3),true,(3331/31250)⟩, ⟨areaIndex (2,5,9),true,(351521/500000)⟩,
   ⟨areaIndex (2,4,9),true,(710767/1000000)⟩, ⟨areaIndex (2,3,5),true,(46041/62500)⟩, ⟨areaIndex (1,5,7),true,(23913/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 91,[67, 29, 20, 194, 19],⟨areaIndex (0,4,8),true,(173577/1000000)⟩⟩, .regular ⟨.polynomial 65,[17, 16, 191, 2, 5, 54, 116],⟨areaIndex (0,4,7),true,(352327/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[16, 219, 14, 223, 213, 1, 27],⟨areaIndex (3,4,7),true,(333017/1000000)⟩⟩, .regular ⟨.polynomial 66,[16, 220, 14, 224, 214, 23, 28],⟨areaIndex (3,5,7),true,(183851/500000)⟩⟩,
   .regular ⟨.polynomial 93,[8, 22, 44, 11, 45, 18, 177],⟨areaIndex (0,2,4),true,(120463/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 216, 50, 23, 3, 12, 179],⟨areaIndex (0,2,7),true,(297603/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 50, 217, 47, 59, 11, 121],⟨areaIndex (0,1,7),true,(38589/125000)⟩⟩, .regular ⟨.polynomial 94,[13, 194, 16, 218, 221, 4, 179],⟨areaIndex (2,3,7),true,(30351/250000)⟩⟩,
   .regular ⟨.polynomial 71,[24, 190, 202, 4, 54, 38, 40],⟨areaIndex (3,4,8),true,(307579/1000000)⟩⟩, .regular ⟨.polynomial 38,[27, 48, 182],⟨areaIndex (0,3,5),false,(154173/250000)⟩⟩,
   .regular ⟨.polynomial 74,[3, 25, 44],⟨areaIndex (0,1,5),true,(4941/31250)⟩⟩, .regular ⟨.polynomial 95,[5, 64, 3],⟨areaIndex (0,2,3),true,(705253/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(705253/1000000)⟩, ⟨areaIndex (0,1,5),true,(4941/31250)⟩, ⟨areaIndex (0,3,5),false,(154173/250000)⟩,
   ⟨areaIndex (3,4,8),true,(307579/1000000)⟩, ⟨areaIndex (2,3,7),true,(30351/250000)⟩, ⟨areaIndex (0,1,7),true,(38589/125000)⟩,
   ⟨areaIndex (0,2,7),true,(297603/1000000)⟩, ⟨areaIndex (0,2,4),true,(120463/500000)⟩, ⟨areaIndex (3,5,7),true,(183851/500000)⟩,
   ⟨areaIndex (3,4,7),true,(333017/1000000)⟩, ⟨areaIndex (0,4,7),true,(352327/1000000)⟩, ⟨areaIndex (0,4,8),true,(173577/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 96,[6, 27, 44],⟨areaIndex (0,2,5),true,(120581/500000)⟩⟩, .regular ⟨.polynomial 40,[234, 230, 13],⟨areaIndex (0,3,7),true,(60479/200000)⟩⟩,
   .regular ⟨.polynomial 79,[6, 58, 10],⟨areaIndex (2,3,5),true,(403647/500000)⟩⟩, .support 97 ⟨areaIndex (0,4,5), areaIndex (0,5,8), areaIndex (4,5,8), (1023/1000)⟩ [37, 43] ⟨areaIndex (0,4,5),false,(36349/125000)⟩,
   .regular ⟨.polynomial 82,[5],⟨areaIndex (0,4,5),true,(4941/31250)⟩⟩, .regular ⟨.polynomial 82,[1],⟨areaIndex (0,1,5),false,(36349/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[198, 229, 4, 11, 0, 8],⟨areaIndex (0,5,7),false,(42633/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[199, 230, 5, 12, 6, 24, 134],⟨areaIndex (2,5,7),false,(79411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[197, 12, 6, 14, 3, 24, 210],⟨areaIndex (4,5,7),true,(111137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[2, 203, 238, 41, 9, 6, 13],⟨areaIndex (2,3,8),true,(79677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,5,7, false⟩,[193, 13, 216, 0, 2, 18, 1],⟨areaIndex (5,7,8),false,(16477/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(16477/200000)⟩, ⟨areaIndex (2,3,8),true,(79677/200000)⟩, ⟨areaIndex (4,5,7),true,(111137/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(79411/200000)⟩, ⟨areaIndex (0,5,7),false,(42633/100000)⟩, ⟨areaIndex (0,1,5),false,(36349/125000)⟩,
   ⟨areaIndex (0,4,5),true,(4941/31250)⟩, ⟨areaIndex (0,4,5),false,(36349/125000)⟩, ⟨areaIndex (2,3,5),true,(403647/500000)⟩,
   ⟨areaIndex (0,3,7),true,(60479/200000)⟩, ⟨areaIndex (0,2,5),true,(120581/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 205) (u := 0)
    (index := areaIndex (5,7,8)) (low := (93/1000))
    (high := (16477/200000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmpmmStage0
