module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmLLmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((60041/500000),(182493/500000)), ((53651/500000),(69629/200000)), ((366909/500000),(881577/1000000)), ((394337/500000),(907/1000)), ((154689/1000000),(25139/62500)), ((394337/500000),(493309/500000)), ((107323/1000000),(67321/125000)), ((76107/500000),(152203/200000)), ((693397/1000000),(216529/250000)), ((245709/500000),(666793/1000000)), ((223199/1000000),(573557/1000000)), ((455341/1000000),(796851/1000000)), ((871603/1000000),(1)), ((7507/62500),(44649/200000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true, Bracket.fact (5,7,9) false,
   Bracket.fact (6,7,9) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,6,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(472820399949/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(15007427559/31250000000)⟩, ⟨areaIndex (3,5,9),false,(398555356173/500000000000)⟩,
   ⟨areaIndex (2,5,7),false,(309916146919/500000000000)⟩, ⟨areaIndex (2,4,5),false,(251761876039/500000000000)⟩, ⟨areaIndex (2,3,5),false,(232048219619/250000000000)⟩,
   ⟨areaIndex (1,3,9),false,(43903333989/62500000000)⟩, ⟨areaIndex (1,2,4),false,(30971/40000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(108317/125000)⟩, ⟨areaIndex (0,4,9),false,(87991335933/100000000000)⟩, ⟨areaIndex (0,3,5),false,(108317/125000)⟩,
   ⟨areaIndex (0,2,7),false,(585972784759/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(412007666527/500000000000)⟩, ⟨areaIndex (0,2,3),false,(421406538039/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(394337/500000)⟩,
   ⟨areaIndex (2,3,4),true,(248238123961/500000000000)⟩, ⟨areaIndex (1,5,9),true,(113663526733/250000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(394337/500000)⟩, ⟨areaIndex (1,3,4),true,(602805347/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(94763327157/500000000000)⟩, ⟨areaIndex (1,2,5),true,(152085133801/500000000000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(46160966483/125000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(5112380313/50000000000)⟩, ⟨areaIndex (0,2,5),true,(19431867549/62500000000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(19084588883/31250000000)⟩, ⟨areaIndex (0,1,9),true,(52333525253/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(56496162867/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(5994476837/31250000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (472820399949/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (15007427559/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (398555356173/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (309916146919/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (251761876039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (232048219619/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (43903333989/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (30971/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (108317/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (87991335933/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (108317/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (585972784759/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (412007666527/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (421406538039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (394337/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (248238123961/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (113663526733/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (394337/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (602805347/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (94763327157/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (152085133801/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (46160966483/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (5112380313/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (19431867549/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (19084588883/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (52333525253/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (56496162867/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (5994476837/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 4 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 5 7 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 6 3 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 2 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 9 0 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 9 1 2 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (1,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,6,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,7,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (5,7,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def relation26 : Relation := .fan (2,3,6) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (5,7,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 4 8 2 3 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 2 4 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 8 2 3 4 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,4,7,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 4 2 5 6 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[43, 39, 33],⟨areaIndex (1,2,3),true,(187763/500000)⟩⟩, .regular ⟨.polynomial 1,[55, 33, 53, 37, 15],⟨areaIndex (2,4,9),true,(13681/100000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 34, 44, 37, 10],⟨areaIndex (2,5,9),true,(146447/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 36, 58, 42, 11],⟨areaIndex (0,3,7),true,(107543/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 37, 43, 40, 12],⟨areaIndex (3,4,7),true,(14731/100000)⟩⟩, .regular ⟨.polynomial 5,[45, 38, 44, 40, 13],⟨areaIndex (3,5,7),true,(211373/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 37, 60, 44, 13],⟨areaIndex (0,4,8),true,(96929/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 24, 36, 1, 10],⟨areaIndex (3,5,8),true,(150047/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 24, 5, 2, 10],⟨areaIndex (2,5,7),true,(984/3125)⟩⟩, .regular ⟨.polynomial 9,[44, 24, 6, 1, 11],⟨areaIndex (2,5,8),true,(59791/500000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 25, 34, 27, 10],⟨areaIndex (3,5,8),true,(178079/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 35, 48, 43, 17],⟨areaIndex (2,5,9),true,(152073/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(152073/1000000)⟩, ⟨areaIndex (3,5,8),true,(178079/1000000)⟩, ⟨areaIndex (2,5,8),true,(59791/500000)⟩,
   ⟨areaIndex (2,5,7),true,(984/3125)⟩, ⟨areaIndex (3,5,8),true,(150047/1000000)⟩, ⟨areaIndex (0,4,8),true,(96929/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(211373/1000000)⟩, ⟨areaIndex (3,4,7),true,(14731/100000)⟩, ⟨areaIndex (0,3,7),true,(107543/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(146447/1000000)⟩, ⟨areaIndex (2,4,9),true,(13681/100000)⟩, ⟨areaIndex (1,2,3),true,(187763/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 63, 29, 67, 2, 8, 23],⟨areaIndex (2,7,8),true,(57089/500000)⟩⟩, .regular ⟨.polynomial 13,[31, 12, 40, 54, 11, 52, 19],⟨areaIndex (2,4,7),true,(147637/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 12, 29, 0, 30, 45, 18],⟨areaIndex (7,8,9),true,(104067/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 43, 31, 49, 36, 45, 17],⟨areaIndex (2,6,7),true,(26633/200000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 40, 42, 41, 14, 5, 21],⟨areaIndex (4,8,9),true,(1051/10000)⟩⟩, .regular ⟨.polynomial 17,[71, 32, 48, 63, 10, 5, 18],⟨areaIndex (0,2,8),true,(236603/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 34, 51, 55, 57, 6, 20],⟨areaIndex (1,2,7),true,(202227/1000000)⟩⟩, .regular ⟨.polynomial 19,[0, 58, 52],⟨areaIndex (1,2,3),true,(388227/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 4, 43],⟨areaIndex (2,3,6),true,(63833/200000)⟩⟩, .regular ⟨.polynomial 21,[11, 8, 38],⟨areaIndex (2,5,7),true,(8169/25000)⟩⟩,
   .regular ⟨.polynomial 22,[44, 43, 7],⟨areaIndex (3,8,9),true,(290067/1000000)⟩⟩, .regular ⟨.polynomial 23,[40, 38, 8],⟨areaIndex (5,7,9),true,(290067/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(290067/1000000)⟩, ⟨areaIndex (3,8,9),true,(290067/1000000)⟩, ⟨areaIndex (2,5,7),true,(8169/25000)⟩,
   ⟨areaIndex (2,3,6),true,(63833/200000)⟩, ⟨areaIndex (1,2,3),true,(388227/1000000)⟩, ⟨areaIndex (1,2,7),true,(202227/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(236603/1000000)⟩, ⟨areaIndex (4,8,9),true,(1051/10000)⟩, ⟨areaIndex (2,6,7),true,(26633/200000)⟩,
   ⟨areaIndex (7,8,9),true,(104067/1000000)⟩, ⟨areaIndex (2,4,7),true,(147637/1000000)⟩, ⟨areaIndex (2,7,8),true,(57089/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(388227/1000000)⟩⟩, .regular ⟨.polynomial 25,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[34, 59, 65, 7, 83, 8, 77],⟨areaIndex (0,7,8),true,(112243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[1, 21, 5, 60, 1],⟨areaIndex (2,5,7),false,(602627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[32, 48, 18, 59, 55, 46, 4],⟨areaIndex (7,8,9),true,(129397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 46, 16, 19, 65, 54, 24],⟨areaIndex (3,4,8),true,(166043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[32, 6, 51, 24, 10, 5, 72],⟨areaIndex (1,2,7),true,(234877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[33, 7, 52, 25, 10, 61, 59],⟨areaIndex (2,6,7),true,(1753/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[34, 47, 9, 21, 92, 90, 88],⟨areaIndex (0,1,8),true,(1674/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[35, 48, 10, 22, 68, 21],⟨areaIndex (2,5,8),true,(125989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[35, 49, 17, 54, 88, 87, 86],⟨areaIndex (0,2,8),true,(65627/250000)⟩⟩, .regular ⟨.polynomial 0,[4, 74, 68],⟨areaIndex (1,2,3),true,(420877/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(420877/1000000)⟩, ⟨areaIndex (0,2,8),true,(65627/250000)⟩, ⟨areaIndex (2,5,8),true,(125989/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(1674/15625)⟩, ⟨areaIndex (2,6,7),true,(1753/10000)⟩, ⟨areaIndex (1,2,7),true,(234877/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(166043/1000000)⟩, ⟨areaIndex (7,8,9),true,(129397/1000000)⟩, ⟨areaIndex (2,5,7),false,(602627/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(112243/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(388227/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[69, 4, 59],⟨areaIndex (2,3,6),true,(3613/10000)⟩⟩, .regular ⟨.polynomial 27,[68, 3, 57],⟨areaIndex (2,4,5),true,(311989/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[55, 53, 9],⟨areaIndex (5,7,9),true,(315397/1000000)⟩⟩, .regular ⟨.polynomial 2,[14, 71, 81, 74, 47],⟨areaIndex (2,5,9),true,(157711/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[75, 55, 0, 29, 42],⟨areaIndex (2,5,8),true,(127249/1000000)⟩⟩, .regular ⟨.polynomial 13,[59, 5, 68, 82, 39, 80, 47],⟨areaIndex (2,4,7),true,(153641/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[36, 70, 3, 5, 63, 72, 44],⟨areaIndex (2,6,7),true,(178469/1000000)⟩⟩, .regular ⟨.polynomial 29,[67, 74, 3, 13, 75, 63, 17],⟨areaIndex (4,8,9),true,(109567/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 5, 77, 81, 83, 4, 46],⟨areaIndex (1,2,7),true,(29747/125000)⟩⟩, .regular ⟨.polynomial 30,[99, 16, 43, 18, 97, 64, 55],⟨areaIndex (2,7,8),true,(26063/200000)⟩⟩,
   .regular ⟨.polynomial 31,[82, 63, 71, 0, 8, 68, 20],⟨areaIndex (4,7,8),true,(48129/500000)⟩⟩, .regular ⟨.polynomial 19,[2, 86, 80],⟨areaIndex (1,2,3),true,(52997/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(52997/125000)⟩, ⟨areaIndex (4,7,8),true,(48129/500000)⟩, ⟨areaIndex (2,7,8),true,(26063/200000)⟩,
   ⟨areaIndex (1,2,7),true,(29747/125000)⟩, ⟨areaIndex (4,8,9),true,(109567/1000000)⟩, ⟨areaIndex (2,6,7),true,(178469/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(153641/1000000)⟩, ⟨areaIndex (2,5,8),true,(127249/1000000)⟩, ⟨areaIndex (2,5,9),true,(157711/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(315397/1000000)⟩, ⟨areaIndex (2,4,5),true,(311989/1000000)⟩, ⟨areaIndex (2,3,6),true,(3613/10000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 20,[81, 5, 71],⟨areaIndex (2,3,6),true,(364469/1000000)⟩⟩, .regular ⟨.polynomial 32,[80, 8, 69],⟨areaIndex (2,4,5),true,(313249/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(52997/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[59, 84, 90, 6, 18, 16, 102],⟨areaIndex (0,7,8),true,(117609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[56, 72, 11, 83, 79, 70, 13],⟨areaIndex (7,8,9),true,(33519/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[25, 70, 7, 12, 89, 78, 48],⟨areaIndex (3,4,8),true,(83367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[56, 15, 75, 48, 6, 3, 96],⟨areaIndex (1,2,7),true,(131287/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[57, 16, 76, 49, 6, 85, 83],⟨areaIndex (2,6,7),true,(200413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[57, 71, 12, 76, 110, 109, 108],⟨areaIndex (0,2,8),true,(264449/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 96, 90],⟨areaIndex (1,2,3),true,(224287/500000)⟩⟩,
   .regular ⟨.polynomial 26,[91, 2, 81],⟨areaIndex (2,3,6),true,(386413/1000000)⟩⟩, .regular ⟨.polynomial 28,[76, 74, 6],⟨areaIndex (5,7,9),true,(80019/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(80019/250000)⟩, ⟨areaIndex (2,3,6),true,(386413/1000000)⟩, ⟨areaIndex (1,2,3),true,(224287/500000)⟩,
   ⟨areaIndex (0,2,8),true,(264449/1000000)⟩, ⟨areaIndex (2,6,7),true,(200413/1000000)⟩, ⟨areaIndex (1,2,7),true,(131287/500000)⟩,
   ⟨areaIndex (3,4,8),true,(83367/500000)⟩, ⟨areaIndex (7,8,9),true,(33519/250000)⟩, ⟨areaIndex (0,7,8),true,(117609/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(52997/125000)⟩, ⟨areaIndex (2,4,5),true,(313249/1000000)⟩, ⟨areaIndex (2,3,6),true,(364469/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[114, 87, 112, 18, 72],⟨areaIndex (2,4,9),true,(68477/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 93, 103, 96, 69],⟨areaIndex (2,5,9),true,(81251/500000)⟩⟩,
   .regular ⟨.polynomial 9,[97, 77, 0, 51, 64],⟨areaIndex (2,5,8),true,(128319/1000000)⟩⟩, .regular ⟨.polynomial 13,[81, 5, 90, 104, 2, 102, 69],⟨areaIndex (2,4,7),true,(157327/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[88, 95, 2, 10, 96, 84, 38],⟨areaIndex (4,8,9),true,(13821/125000)⟩⟩, .regular ⟨.polynomial 30,[119, 12, 4, 13, 117, 18, 75],⟨areaIndex (2,7,8),true,(67619/500000)⟩⟩,
   .regular ⟨.polynomial 31,[102, 83, 91, 0, 16, 88, 40],⟨areaIndex (4,7,8),true,(24223/250000)⟩⟩, .regular ⟨.polynomial 32,[98, 4, 87],⟨areaIndex (2,4,5),true,(314319/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (1,2,5),true,(224287/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[77, 102, 108, 14, 36, 12, 120],⟨areaIndex (0,7,8),true,(117869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[74, 90, 7, 101, 97, 88, 10],⟨areaIndex (7,8,9),true,(6747/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[43, 88, 5, 8, 107, 96, 66],⟨areaIndex (3,4,8),true,(16683/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(16683/100000)⟩, ⟨areaIndex (7,8,9),true,(6747/50000)⟩, ⟨areaIndex (0,7,8),true,(117869/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(224287/500000)⟩, ⟨areaIndex (2,4,5),true,(314319/1000000)⟩, ⟨areaIndex (4,7,8),true,(24223/250000)⟩,
   ⟨areaIndex (2,7,8),true,(67619/500000)⟩, ⟨areaIndex (4,8,9),true,(13821/125000)⟩, ⟨areaIndex (2,4,7),true,(157327/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(128319/1000000)⟩, ⟨areaIndex (2,5,9),true,(81251/500000)⟩, ⟨areaIndex (2,4,9),true,(68477/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[74, 12, 93, 66, 14, 3, 114],⟨areaIndex (1,2,7),true,(17329/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[75, 13, 94, 67, 14, 103, 101],⟨areaIndex (2,6,7),true,(105409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[75, 89, 9, 94, 128, 127, 126],⟨areaIndex (0,2,8),true,(66221/250000)⟩⟩, .regular ⟨.polynomial 0,[2, 114, 108],⟨areaIndex (1,2,3),true,(14477/31250)⟩⟩,
   .regular ⟨.polynomial 26,[109, 2, 99],⟨areaIndex (2,3,6),true,(198409/500000)⟩⟩, .regular ⟨.polynomial 28,[94, 92, 6],⟨areaIndex (5,7,9),true,(16047/50000)⟩⟩,
   .regular ⟨.polynomial 33,[132, 105, 130, 14, 90],⟨areaIndex (2,4,9),true,(137597/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 111, 121, 114, 87],⟨areaIndex (2,5,9),true,(82899/500000)⟩⟩,
   .regular ⟨.polynomial 9,[115, 95, 0, 69, 82],⟨areaIndex (2,5,8),true,(25811/200000)⟩⟩, .regular ⟨.polynomial 13,[99, 5, 108, 122, 2, 120, 87],⟨areaIndex (2,4,7),true,(159357/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[106, 113, 2, 10, 114, 102, 56],⟨areaIndex (4,8,9),true,(111191/1000000)⟩⟩, .regular ⟨.polynomial 30,[137, 12, 4, 13, 135, 16, 93],⟨areaIndex (2,7,8),true,(136119/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(136119/1000000)⟩, ⟨areaIndex (4,8,9),true,(111191/1000000)⟩, ⟨areaIndex (2,4,7),true,(159357/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(25811/200000)⟩, ⟨areaIndex (2,5,9),true,(82899/500000)⟩, ⟨areaIndex (2,4,9),true,(137597/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(16047/50000)⟩, ⟨areaIndex (2,3,6),true,(198409/500000)⟩, ⟨areaIndex (1,2,3),true,(14477/31250)⟩,
   ⟨areaIndex (0,2,8),true,(66221/250000)⟩, ⟨areaIndex (2,6,7),true,(105409/500000)⟩, ⟨areaIndex (1,2,7),true,(17329/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 31,[120, 101, 109, 0, 16, 106, 58],⟨areaIndex (4,7,8),true,(24273/250000)⟩⟩, .regular ⟨.polynomial 32,[116, 4, 105],⟨areaIndex (2,4,5),true,(63011/200000)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (1,2,5),true,(14477/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[95, 120, 126, 14, 54, 12, 138],⟨areaIndex (0,7,8),true,(117927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[96, 121, 127, 15, 1, 62],⟨areaIndex (2,5,7),false,(300917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[93, 109, 8, 120, 116, 107, 11],⟨areaIndex (7,8,9),true,(1351/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 107, 6, 9, 126, 115, 85],⟨areaIndex (3,4,8),true,(83497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[93, 13, 112, 85, 15, 4, 133],⟨areaIndex (1,2,7),true,(142639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[94, 14, 113, 86, 15, 122, 120],⟨areaIndex (2,6,7),true,(8613/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[94, 108, 10, 113, 147, 146, 145],⟨areaIndex (0,2,8),true,(53031/200000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 133, 127],⟨areaIndex (1,2,3),true,(235639/500000)⟩⟩, .regular ⟨.polynomial 26,[128, 2, 118],⟨areaIndex (2,3,6),true,(16053/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(16053/40000)⟩, ⟨areaIndex (1,2,3),true,(235639/500000)⟩, ⟨areaIndex (0,2,8),true,(53031/200000)⟩,
   ⟨areaIndex (2,6,7),true,(8613/40000)⟩, ⟨areaIndex (1,2,7),true,(142639/500000)⟩, ⟨areaIndex (3,4,8),true,(83497/500000)⟩,
   ⟨areaIndex (7,8,9),true,(1351/10000)⟩, ⟨areaIndex (2,5,7),false,(300917/500000)⟩, ⟨areaIndex (0,7,8),true,(117927/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(14477/31250)⟩, ⟨areaIndex (2,4,5),true,(63011/200000)⟩, ⟨areaIndex (4,7,8),true,(24273/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[113, 111, 6],⟨areaIndex (5,7,9),true,(3211/10000)⟩⟩, .regular ⟨.polynomial 33,[151, 124, 149, 15, 109],⟨areaIndex (2,4,9),true,(137951/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 130, 140, 133, 106],⟨areaIndex (2,5,9),true,(83883/500000)⟩⟩, .regular ⟨.polynomial 9,[134, 114, 0, 88, 101],⟨areaIndex (2,5,8),true,(25899/200000)⟩⟩,
   .regular ⟨.polynomial 13,[118, 5, 127, 141, 2, 139, 106],⟨areaIndex (2,4,7),true,(32093/200000)⟩⟩, .regular ⟨.polynomial 29,[125, 132, 2, 10, 133, 121, 75],⟨areaIndex (4,8,9),true,(3487/31250)⟩⟩,
   .regular ⟨.polynomial 30,[156, 12, 4, 14, 154, 17, 112],⟨areaIndex (2,7,8),true,(5453/40000)⟩⟩, .regular ⟨.polynomial 31,[139, 120, 128, 0, 17, 125, 77],⟨areaIndex (4,7,8),true,(97189/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[135, 4, 124],⟨areaIndex (2,4,5),true,(63099/200000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (1,2,5),true,(235639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[114, 139, 145, 14, 73, 12, 157],⟨areaIndex (0,7,8),true,(29491/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[115, 140, 146, 15, 1, 81],⟨areaIndex (2,5,7),false,(15019/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(15019/25000)⟩, ⟨areaIndex (0,7,8),true,(29491/250000)⟩, ⟨areaIndex (1,2,5),true,(235639/500000)⟩,
   ⟨areaIndex (2,4,5),true,(63099/200000)⟩, ⟨areaIndex (4,7,8),true,(97189/1000000)⟩, ⟨areaIndex (2,7,8),true,(5453/40000)⟩,
   ⟨areaIndex (4,8,9),true,(3487/31250)⟩, ⟨areaIndex (2,4,7),true,(32093/200000)⟩, ⟨areaIndex (2,5,8),true,(25899/200000)⟩,
   ⟨areaIndex (2,5,9),true,(83883/500000)⟩, ⟨areaIndex (2,4,9),true,(137951/1000000)⟩, ⟨areaIndex (5,7,9),true,(3211/10000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[112, 128, 8, 139, 135, 126, 11],⟨areaIndex (7,8,9),true,(135129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 126, 6, 9, 145, 134, 104],⟨areaIndex (3,4,8),true,(83583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[112, 13, 131, 104, 15, 4, 152],⟨areaIndex (1,2,7),true,(57903/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[113, 14, 132, 105, 15, 141, 139],⟨areaIndex (2,6,7),true,(108601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[113, 127, 10, 132, 166, 165, 164],⟨areaIndex (0,2,8),true,(10613/40000)⟩⟩, .regular ⟨.polynomial 0,[2, 152, 146],⟨areaIndex (1,2,3),true,(95103/200000)⟩⟩,
   .regular ⟨.polynomial 26,[147, 2, 137],⟨areaIndex (2,3,6),true,(201601/500000)⟩⟩, .regular ⟨.polynomial 28,[132, 130, 6],⟨areaIndex (5,7,9),true,(321129/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[170, 143, 168, 15, 128],⟨areaIndex (2,4,9),true,(4317/31250)⟩⟩, .regular ⟨.polynomial 2,[11, 149, 159, 152, 125],⟨areaIndex (2,5,9),true,(4221/25000)⟩⟩,
   .regular ⟨.polynomial 9,[153, 133, 0, 107, 120],⟨areaIndex (2,5,8),true,(25947/200000)⟩⟩, .regular ⟨.polynomial 13,[137, 5, 146, 160, 2, 158, 125],⟨areaIndex (2,4,7),true,(161051/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(161051/1000000)⟩, ⟨areaIndex (2,5,8),true,(25947/200000)⟩, ⟨areaIndex (2,5,9),true,(4221/25000)⟩,
   ⟨areaIndex (2,4,9),true,(4317/31250)⟩, ⟨areaIndex (5,7,9),true,(321129/1000000)⟩, ⟨areaIndex (2,3,6),true,(201601/500000)⟩,
   ⟨areaIndex (1,2,3),true,(95103/200000)⟩, ⟨areaIndex (0,2,8),true,(10613/40000)⟩, ⟨areaIndex (2,6,7),true,(108601/500000)⟩,
   ⟨areaIndex (1,2,7),true,(57903/200000)⟩, ⟨areaIndex (3,4,8),true,(83583/500000)⟩, ⟨areaIndex (7,8,9),true,(135129/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[144, 151, 2, 10, 152, 140, 94],⟨areaIndex (4,8,9),true,(55907/500000)⟩⟩, .regular ⟨.polynomial 30,[175, 12, 4, 14, 173, 17, 131],⟨areaIndex (2,7,8),true,(136391/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[158, 139, 147, 0, 17, 144, 96],⟨areaIndex (4,7,8),true,(97241/1000000)⟩⟩, .regular ⟨.polynomial 32,[154, 4, 143],⟨areaIndex (2,4,5),true,(63147/200000)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (1,2,5),true,(95103/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[133, 158, 164, 14, 92, 12, 176],⟨areaIndex (0,7,8),true,(58993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[134, 159, 165, 15, 1, 100],⟨areaIndex (2,5,7),false,(9378/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[131, 147, 8, 158, 154, 145, 11],⟨areaIndex (7,8,9),true,(27027/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 145, 6, 9, 164, 153, 123],⟨areaIndex (3,4,8),true,(83629/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[131, 13, 150, 123, 15, 4, 171],⟨areaIndex (1,2,7),true,(29173/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[132, 14, 151, 124, 15, 160, 158],⟨areaIndex (2,6,7),true,(217969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[132, 146, 10, 151, 185, 184, 183],⟨areaIndex (0,2,8),true,(10617/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(10617/40000)⟩, ⟨areaIndex (2,6,7),true,(217969/1000000)⟩, ⟨areaIndex (1,2,7),true,(29173/100000)⟩,
   ⟨areaIndex (3,4,8),true,(83629/500000)⟩, ⟨areaIndex (7,8,9),true,(27027/200000)⟩, ⟨areaIndex (2,5,7),false,(9378/15625)⟩,
   ⟨areaIndex (0,7,8),true,(58993/500000)⟩, ⟨areaIndex (1,2,5),true,(95103/200000)⟩, ⟨areaIndex (2,4,5),true,(63147/200000)⟩,
   ⟨areaIndex (4,7,8),true,(97241/1000000)⟩, ⟨areaIndex (2,7,8),true,(136391/1000000)⟩, ⟨areaIndex (4,8,9),true,(55907/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[2, 171, 165],⟨areaIndex (1,2,3),true,(47773/100000)⟩⟩, .regular ⟨.polynomial 26,[166, 2, 156],⟨areaIndex (2,3,6),true,(403969/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[151, 149, 6],⟨areaIndex (5,7,9),true,(64227/200000)⟩⟩, .regular ⟨.polynomial 33,[189, 162, 187, 15, 147],⟨areaIndex (2,4,9),true,(138247/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 168, 178, 171, 144],⟨areaIndex (2,5,9),true,(2647/15625)⟩⟩, .regular ⟨.polynomial 9,[172, 152, 0, 126, 139],⟨areaIndex (2,5,8),true,(64931/500000)⟩⟩,
   .regular ⟨.polynomial 13,[156, 5, 165, 179, 2, 177, 144],⟨areaIndex (2,4,7),true,(80679/500000)⟩⟩, .regular ⟨.polynomial 29,[163, 170, 2, 10, 171, 159, 113],⟨areaIndex (4,8,9),true,(22387/200000)⟩⟩,
   .regular ⟨.polynomial 30,[194, 12, 4, 14, 192, 17, 150],⟨areaIndex (2,7,8),true,(136419/1000000)⟩⟩, .regular ⟨.polynomial 31,[177, 158, 166, 0, 17, 163, 115],⟨areaIndex (4,7,8),true,(24317/250000)⟩⟩,
   .regular ⟨.polynomial 34,[175, 1, 164],⟨areaIndex (2,3,8),true,(322419/1000000)⟩⟩, .regular ⟨.polynomial 32,[174, 5, 163],⟨areaIndex (2,4,5),true,(157931/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(157931/500000)⟩, ⟨areaIndex (2,3,8),true,(322419/1000000)⟩, ⟨areaIndex (4,7,8),true,(24317/250000)⟩,
   ⟨areaIndex (2,7,8),true,(136419/1000000)⟩, ⟨areaIndex (4,8,9),true,(22387/200000)⟩, ⟨areaIndex (2,4,7),true,(80679/500000)⟩,
   ⟨areaIndex (2,5,8),true,(64931/500000)⟩, ⟨areaIndex (2,5,9),true,(2647/15625)⟩, ⟨areaIndex (2,4,9),true,(138247/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(64227/200000)⟩, ⟨areaIndex (2,3,6),true,(403969/1000000)⟩, ⟨areaIndex (1,2,3),true,(47773/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 24,[11],⟨areaIndex (1,2,5),true,(47773/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[153, 178, 184, 15, 112, 13, 196],⟨areaIndex (0,7,8),true,(59/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[154, 179, 185, 16, 1, 120],⟨areaIndex (2,5,7),false,(119979/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[121, 136, 9, 4, 208, 207, 205],⟨areaIndex (0,1,8),true,(107149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[152, 168, 10, 179, 175, 166, 13],⟨areaIndex (7,8,9),true,(4223/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 166, 8, 11, 185, 174, 144],⟨areaIndex (3,4,8),true,(83653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[152, 15, 171, 144, 17, 5, 192],⟨areaIndex (1,2,7),true,(73221/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[153, 16, 172, 145, 17, 181, 179],⟨areaIndex (2,6,7),true,(218281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[153, 167, 12, 172, 206, 205, 204],⟨areaIndex (0,2,8),true,(132739/500000)⟩⟩, .regular ⟨.polynomial 0,[2, 192, 186],⟨areaIndex (1,2,3),true,(119721/250000)⟩⟩,
   .regular ⟨.polynomial 26,[187, 2, 177],⟨areaIndex (2,3,6),true,(404281/1000000)⟩⟩, .regular ⟨.polynomial 28,[172, 170, 6],⟨areaIndex (5,7,9),true,(20071/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(20071/62500)⟩, ⟨areaIndex (2,3,6),true,(404281/1000000)⟩, ⟨areaIndex (1,2,3),true,(119721/250000)⟩,
   ⟨areaIndex (0,2,8),true,(132739/500000)⟩, ⟨areaIndex (2,6,7),true,(218281/1000000)⟩, ⟨areaIndex (1,2,7),true,(73221/250000)⟩,
   ⟨areaIndex (3,4,8),true,(83653/500000)⟩, ⟨areaIndex (7,8,9),true,(4223/31250)⟩, ⟨areaIndex (0,1,8),true,(107149/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(119979/200000)⟩, ⟨areaIndex (0,7,8),true,(59/500)⟩, ⟨areaIndex (1,2,5),true,(47773/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[210, 183, 208, 17, 168],⟨areaIndex (2,4,9),true,(1383/10000)⟩⟩, .regular ⟨.polynomial 2,[12, 189, 199, 192, 165],⟨areaIndex (2,5,9),true,(33941/200000)⟩⟩,
   .regular ⟨.polynomial 9,[193, 173, 0, 147, 160],⟨areaIndex (2,5,8),true,(16241/125000)⟩⟩, .regular ⟨.polynomial 13,[177, 5, 186, 200, 2, 198, 165],⟨areaIndex (2,4,7),true,(80759/500000)⟩⟩,
   .regular ⟨.polynomial 29,[184, 191, 2, 10, 192, 180, 134],⟨areaIndex (4,8,9),true,(111999/1000000)⟩⟩, .regular ⟨.polynomial 30,[215, 12, 4, 15, 213, 19, 171],⟨areaIndex (2,7,8),true,(8527/62500)⟩⟩,
   .regular ⟨.polynomial 31,[198, 179, 187, 0, 18, 184, 136],⟨areaIndex (4,7,8),true,(48641/500000)⟩⟩, .regular ⟨.polynomial 34,[196, 1, 185],⟨areaIndex (2,3,8),true,(5038/15625)⟩⟩,
   .regular ⟨.polynomial 32,[195, 5, 184],⟨areaIndex (2,4,5),true,(39491/125000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (1,2,5),true,(119721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[174, 199, 205, 15, 18, 13, 217],⟨areaIndex (0,7,8),true,(118009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[141, 156, 8, 3, 228, 227, 225],⟨areaIndex (0,1,8),true,(26789/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(26789/250000)⟩, ⟨areaIndex (0,7,8),true,(118009/1000000)⟩, ⟨areaIndex (1,2,5),true,(119721/250000)⟩,
   ⟨areaIndex (2,4,5),true,(39491/125000)⟩, ⟨areaIndex (2,3,8),true,(5038/15625)⟩, ⟨areaIndex (4,7,8),true,(48641/500000)⟩,
   ⟨areaIndex (2,7,8),true,(8527/62500)⟩, ⟨areaIndex (4,8,9),true,(111999/1000000)⟩, ⟨areaIndex (2,4,7),true,(80759/500000)⟩,
   ⟨areaIndex (2,5,8),true,(16241/125000)⟩, ⟨areaIndex (2,5,9),true,(33941/200000)⟩, ⟨areaIndex (2,4,9),true,(1383/10000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[170, 12, 189, 162, 14, 2, 210],⟨areaIndex (1,2,7),true,(73371/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[171, 13, 190, 163, 14, 199, 197],⟨areaIndex (2,6,7),true,(218407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[171, 185, 9, 190, 224, 223, 222],⟨areaIndex (0,2,8),true,(132753/500000)⟩⟩, .regular ⟨.polynomial 0,[2, 210, 204],⟨areaIndex (1,2,3),true,(119871/250000)⟩⟩,
   .regular ⟨.polynomial 26,[205, 2, 195],⟨areaIndex (2,3,6),true,(404407/1000000)⟩⟩, .regular ⟨.polynomial 33,[227, 200, 225, 13, 185],⟨areaIndex (2,4,9),true,(17291/125000)⟩⟩,
   .regular ⟨.polynomial 13,[192, 2, 201, 215, 0, 213, 180],⟨areaIndex (2,4,7),true,(161601/1000000)⟩⟩, .regular ⟨.polynomial 30,[229, 26, 1, 8, 227, 12, 185],⟨areaIndex (2,7,8),true,(136439/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[212, 193, 201, 0, 11, 198, 150],⟨areaIndex (4,7,8),true,(9729/100000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (1,2,5),true,(119871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[186, 211, 217, 9, 10, 7, 229],⟨areaIndex (0,7,8),true,(118013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[181, 23, 200, 173, 7, 1, 221],⟨areaIndex (1,2,7),true,(73449/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(73449/250000)⟩, ⟨areaIndex (0,7,8),true,(118013/1000000)⟩, ⟨areaIndex (1,2,5),true,(119871/250000)⟩,
   ⟨areaIndex (4,7,8),true,(9729/100000)⟩, ⟨areaIndex (2,7,8),true,(136439/1000000)⟩, ⟨areaIndex (2,4,7),true,(161601/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(17291/125000)⟩, ⟨areaIndex (2,3,6),true,(404407/1000000)⟩, ⟨areaIndex (1,2,3),true,(119871/250000)⟩,
   ⟨areaIndex (0,2,8),true,(132753/500000)⟩, ⟨areaIndex (2,6,7),true,(218407/1000000)⟩, ⟨areaIndex (1,2,7),true,(73371/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[182, 24, 201, 174, 7, 210, 208],⟨areaIndex (2,6,7),true,(109229/500000)⟩⟩, .regular ⟨.polynomial 0,[1, 220, 214],⟨areaIndex (1,2,3),true,(119949/250000)⟩⟩,
   .regular ⟨.polynomial 26,[215, 1, 205],⟨areaIndex (2,3,6),true,(202229/500000)⟩⟩, .regular ⟨.polynomial 33,[237, 210, 235, 8, 195],⟨areaIndex (2,4,9),true,(138343/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 216, 226, 219, 192],⟨areaIndex (2,5,9),true,(8497/50000)⟩⟩, .regular ⟨.polynomial 9,[220, 200, 0, 174, 187],⟨areaIndex (2,5,8),true,(129981/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[216, 234, 214, 236, 1, 235, 199],⟨areaIndex (5,6,9),true,(54001/500000)⟩⟩, .regular ⟨.polynomial 30,[241, 38, 3, 8, 239, 10, 197],⟨areaIndex (2,7,8),true,(136443/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[221, 0, 210],⟨areaIndex (2,3,8),true,(322443/1000000)⟩⟩, .regular ⟨.polynomial 32,[220, 3, 209],⟨areaIndex (2,4,5),true,(315981/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (1,2,5),true,(119949/250000)⟩⟩, .regular ⟨.polynomial 36,[1],⟨areaIndex (2,3,4),false,(684019/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(684019/1000000)⟩, ⟨areaIndex (1,2,5),true,(119949/250000)⟩, ⟨areaIndex (2,4,5),true,(315981/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(322443/1000000)⟩, ⟨areaIndex (2,7,8),true,(136443/1000000)⟩, ⟨areaIndex (5,6,9),true,(54001/500000)⟩,
   ⟨areaIndex (2,5,8),true,(129981/1000000)⟩, ⟨areaIndex (2,5,9),true,(8497/50000)⟩, ⟨areaIndex (2,4,9),true,(138343/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(202229/500000)⟩, ⟨areaIndex (1,2,3),true,(119949/250000)⟩, ⟨areaIndex (2,6,7),true,(109229/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[201, 5, 237, 239, 253, 1, 234],⟨areaIndex (1,2,6),true,(8407/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[201, 226, 232, 13, 2, 167],⟨areaIndex (2,5,7),false,(599619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[168, 183, 8, 5, 3, 234],⟨areaIndex (1,5,8),true,(103613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 212, 7, 9, 231, 220, 190],⟨areaIndex (3,4,8),true,(167351/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(167351/1000000)⟩, ⟨areaIndex (1,5,8),true,(103613/500000)⟩, ⟨areaIndex (2,5,7),false,(599619/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(8407/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(8407/62500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(103613/500000)⟩, ⟨areaIndex (2,3,4),false,(684019/1000000)⟩, ⟨areaIndex (2,3,6),true,(202229/500000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(167351/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(178079/1000000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (5,7,9),true,(20071/62500)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllmpStage1
