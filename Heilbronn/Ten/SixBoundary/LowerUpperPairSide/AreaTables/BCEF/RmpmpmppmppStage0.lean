module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((133353/1000000),(41173/62500)), ((21461/200000),(201211/500000)), ((59513/125000),(881577/1000000)), ((303577/500000),(907/1000)), ((21461/200000),(796009/1000000)), ((303577/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((1041/3125),(388931/500000)), ((25051/200000),(265937/500000)), ((13247/50000),(907/1000)), ((208439/500000),(88237/100000)), ((813419/1000000),(1)), ((120103/1000000),(557019/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(73697416877/200000000000)⟩, ⟨areaIndex (2,5,9),false,(98636871747/125000000000)⟩, ⟨areaIndex (2,3,5),false,(119465291/125000000)⟩,
   ⟨areaIndex (1,5,9),false,(190493184759/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178539/200000)⟩, ⟨areaIndex (1,3,9),false,(140491803483/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198004127/200000000)⟩, ⟨areaIndex (1,3,4),false,(178539/200000)⟩, ⟨areaIndex (1,2,9),false,(3369407931/7812500000)⟩,
   ⟨areaIndex (1,2,4),false,(12098/15625)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(866647/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(866647/1000000)⟩, ⟨areaIndex (0,2,9),false,(76290611763/125000000000)⟩, ⟨areaIndex (0,1,2),false,(249055477/488281250)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303577/500000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (73697416877/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (98636871747/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119465291/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190493184759/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178539/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140491803483/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198004127/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178539/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (3369407931/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (12098/15625) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (866647/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (866647/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (76290611763/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (249055477/488281250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303577/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,1,4,5,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 1 2 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 8 1 3 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 7 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 2 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 1 3 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 7 1 3 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 7 1 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 8 0 1 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 9 0 2 4 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 9 1 2 3 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,5,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,5,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,4,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,5,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (5,7,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,1,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,2,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,2,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,5,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,2,8) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,3,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,3,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨8,1,2,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 7 0 1 5 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 8 1 3 7 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 9 2 3 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,1,7,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,2,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,2,8,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (1,5,8,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (2,4,9) 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (2,5,8) 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨8,1,2,7,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨9,0,2,7,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 1 5 0 3 8 9

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 1 7 0 3 5 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 1 7 0 3 5 9

def clause85 : Clause := [(relation85.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 26],⟨areaIndex (7,8,9),false,(37849/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 39, 17],⟨areaIndex (1,5,8),false,(290233/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 27, 18],⟨areaIndex (2,5,8),false,(120619/200000)⟩⟩, .regular ⟨.polynomial 2,[4, 31, 19],⟨areaIndex (2,8,9),false,(83419/200000)⟩⟩,
   .regular ⟨.polynomial 3,[65, 47, 63, 50, 7],⟨areaIndex (0,1,3),true,(205091/1000000)⟩⟩, .regular ⟨.polynomial 4,[40, 32, 39, 33, 7],⟨areaIndex (2,8,9),true,(94681/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[35, 0, 33, 32, 3],⟨areaIndex (2,7,9),true,(60809/500000)⟩⟩, .regular ⟨.polynomial 6,[40, 27, 34, 31, 9],⟨areaIndex (4,5,9),true,(94681/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[44, 24, 36, 28, 9],⟨areaIndex (3,5,8),true,(57337/500000)⟩⟩, .regular ⟨.polynomial 8,[49, 2, 48, 35, 8],⟨areaIndex (1,2,7),true,(26367/250000)⟩⟩,
   .regular ⟨.polynomial 9,[66, 26, 60, 38, 6],⟨areaIndex (0,5,8),true,(124417/1000000)⟩⟩, .regular ⟨.polynomial 10,[51, 28, 49, 29, 10],⟨areaIndex (1,4,8),true,(18281/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(18281/100000)⟩, ⟨areaIndex (0,5,8),true,(124417/1000000)⟩, ⟨areaIndex (1,2,7),true,(26367/250000)⟩,
   ⟨areaIndex (3,5,8),true,(57337/500000)⟩, ⟨areaIndex (4,5,9),true,(94681/1000000)⟩, ⟨areaIndex (2,7,9),true,(60809/500000)⟩,
   ⟨areaIndex (2,8,9),true,(94681/1000000)⟩, ⟨areaIndex (0,1,3),true,(205091/1000000)⟩, ⟨areaIndex (2,8,9),false,(83419/200000)⟩,
   ⟨areaIndex (2,5,8),false,(120619/200000)⟩, ⟨areaIndex (1,5,8),false,(290233/500000)⟩, ⟨areaIndex (7,8,9),false,(37849/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[60, 28, 50, 39, 15],⟨areaIndex (2,8,9),true,(212369/1000000)⟩⟩, .regular ⟨.polynomial 12,[56, 5, 54, 34, 17],⟨areaIndex (3,5,9),true,(101891/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[56, 30, 52, 6, 17],⟨areaIndex (4,8,9),true,(95497/1000000)⟩⟩, .regular ⟨.polynomial 14,[43, 74, 31, 77, 2, 76, 16],⟨areaIndex (0,1,8),true,(26927/200000)⟩⟩,
   .regular ⟨.polynomial 15,[37, 0, 58, 71, 59, 69, 23],⟨areaIndex (0,8,9),true,(1803/15625)⟩⟩, .regular ⟨.polynomial 16,[50, 62, 46, 64, 49, 63, 27],⟨areaIndex (4,5,7),true,(156137/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[47, 62, 44, 64, 46, 63, 28],⟨areaIndex (5,7,8),true,(32803/250000)⟩⟩, .regular ⟨.polynomial 18,[45, 62, 6, 64, 12, 63, 18],⟨areaIndex (1,2,3),true,(150619/500000)⟩⟩,
   .regular ⟨.polynomial 19,[48, 59, 36, 10, 47, 60, 16],⟨areaIndex (1,5,7),true,(120233/500000)⟩⟩, .regular ⟨.polynomial 20,[66, 51, 60, 58, 64, 53, 30],⟨areaIndex (3,7,9),true,(50267/500000)⟩⟩,
   .regular ⟨.polynomial 21,[68, 48, 13, 12, 66, 51, 20],⟨areaIndex (2,3,7),true,(133011/1000000)⟩⟩, .regular ⟨.polynomial 22,[39, 13, 61, 52, 64, 49, 23],⟨areaIndex (1,5,8),true,(272187/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(272187/1000000)⟩, ⟨areaIndex (2,3,7),true,(133011/1000000)⟩, ⟨areaIndex (3,7,9),true,(50267/500000)⟩,
   ⟨areaIndex (1,5,7),true,(120233/500000)⟩, ⟨areaIndex (1,2,3),true,(150619/500000)⟩, ⟨areaIndex (5,7,8),true,(32803/250000)⟩,
   ⟨areaIndex (4,5,7),true,(156137/1000000)⟩, ⟨areaIndex (0,8,9),true,(1803/15625)⟩, ⟨areaIndex (0,1,8),true,(26927/200000)⟩,
   ⟨areaIndex (4,8,9),true,(95497/1000000)⟩, ⟨areaIndex (3,5,9),true,(101891/1000000)⟩, ⟨areaIndex (2,8,9),true,(212369/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[40, 14, 62, 53, 65, 50, 22],⟨areaIndex (2,7,9),true,(172787/1000000)⟩⟩, .regular ⟨.polynomial 23,[86, 44, 66, 80, 84, 16, 36],⟨areaIndex (1,3,8),true,(12137/100000)⟩⟩,
   .regular ⟨.polynomial 24,[84, 42, 57, 78, 82, 18, 27],⟨areaIndex (0,4,8),true,(2481/25000)⟩⟩, .regular ⟨.polynomial 25,[7, 43, 1, 54, 76, 13, 30],⟨areaIndex (2,3,8),true,(73847/500000)⟩⟩,
   .regular ⟨.polynomial 26,[85, 79, 3],⟨areaIndex (0,2,9),true,(358787/1000000)⟩⟩, .regular ⟨.polynomial 27,[84, 18, 20],⟨areaIndex (0,3,5),true,(332091/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 13, 46],⟨areaIndex (0,5,9),true,(332809/1000000)⟩⟩, .regular ⟨.polynomial 29,[21, 76, 8],⟨areaIndex (1,2,3),true,(331479/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[40, 35, 59],⟨areaIndex (1,2,5),false,(689751/1000000)⟩⟩, .regular ⟨.polynomial 31,[23, 73, 59],⟨areaIndex (1,2,8),true,(72867/250000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 22, 56],⟨areaIndex (1,3,4),true,(19859/50000)⟩⟩, .regular ⟨.polynomial 33,[80, 74, 13],⟨areaIndex (1,3,9),true,(143267/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(143267/500000)⟩, ⟨areaIndex (1,3,4),true,(19859/50000)⟩, ⟨areaIndex (1,2,8),true,(72867/250000)⟩,
   ⟨areaIndex (1,2,5),false,(689751/1000000)⟩, ⟨areaIndex (1,2,3),true,(331479/1000000)⟩, ⟨areaIndex (0,5,9),true,(332809/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(332091/1000000)⟩, ⟨areaIndex (0,2,9),true,(358787/1000000)⟩, ⟨areaIndex (2,3,8),true,(73847/500000)⟩,
   ⟨areaIndex (0,4,8),true,(2481/25000)⟩, ⟨areaIndex (1,3,8),true,(12137/100000)⟩, ⟨areaIndex (2,7,9),true,(172787/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[68, 65, 18],⟨areaIndex (2,4,5),true,(342137/1000000)⟩⟩, .regular ⟨.polynomial 35,[68, 24, 22],⟨areaIndex (2,4,9),true,(200433/500000)⟩⟩,
   .regular ⟨.polynomial 36,[67, 64, 19],⟨areaIndex (2,5,8),true,(79303/250000)⟩⟩, .regular ⟨.polynomial 37,[0, 40, 55],⟨areaIndex (2,8,9),false,(378883/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 56, 55],⟨areaIndex (5,7,9),true,(79303/250000)⟩⟩, .regular ⟨.polynomial 39,[36],⟨areaIndex (0,3,4),false,(794909/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (2,4,9),false,(657863/1000000)⟩⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (2,4,5),false,(299567/500000)⟩⟩,
   .regular ⟨.polynomial 41,[12],⟨areaIndex (1,2,5),true,(331479/1000000)⟩⟩, .regular ⟨.polynomial 41,[12],⟨areaIndex (1,2,3),false,(689751/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 42,[83],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),false,(689751/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(331479/1000000)⟩, ⟨areaIndex (2,4,5),false,(299567/500000)⟩, ⟨areaIndex (2,4,9),false,(657863/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(794909/1000000)⟩, ⟨areaIndex (5,7,9),true,(79303/250000)⟩, ⟨areaIndex (2,8,9),false,(378883/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(79303/250000)⟩, ⟨areaIndex (2,4,9),true,(200433/500000)⟩, ⟨areaIndex (2,4,5),true,(342137/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 43,[11],⟨areaIndex (2,3,4),false,(657863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[62, 24, 100, 106, 104, 21, 68],⟨areaIndex (3,7,8),true,(50667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[8, 72, 23, 105, 109, 14, 92],⟨areaIndex (1,8,9),true,(328493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[63, 42, 40, 106, 111, 96, 30],⟨areaIndex (1,7,8),true,(13603/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[64, 43, 41, 107, 103, 30, 11],⟨areaIndex (7,8,9),true,(118141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, true⟩,[64, 69, 36, 42, 67, 20, 61],⟨areaIndex (1,2,8),false,(158341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[8, 31, 99, 44, 38, 110, 109],⟨areaIndex (0,7,8),true,(126107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[1, 81, 3, 45, 19, 89, 74],⟨areaIndex (3,7,9),true,(121417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[61, 0, 95, 101, 117, 26, 25],⟨areaIndex (0,5,7),true,(78201/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[60, 73, 6, 33, 12, 58],⟨areaIndex (2,5,8),false,(407533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[61, 74, 7, 34, 106, 85],⟨areaIndex (2,8,9),true,(15527/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[62, 75, 8, 35, 24, 83, 80],⟨areaIndex (3,4,8),true,(1227/10000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(1227/10000)⟩, ⟨areaIndex (2,8,9),true,(15527/62500)⟩, ⟨areaIndex (2,5,8),false,(407533/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(78201/500000)⟩, ⟨areaIndex (3,7,9),true,(121417/1000000)⟩, ⟨areaIndex (0,7,8),true,(126107/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(158341/250000)⟩, ⟨areaIndex (7,8,9),true,(118141/1000000)⟩, ⟨areaIndex (1,7,8),true,(13603/125000)⟩,
   ⟨areaIndex (1,8,9),true,(328493/1000000)⟩, ⟨areaIndex (3,7,8),true,(50667/500000)⟩, ⟨areaIndex (2,3,4),false,(657863/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[13, 51, 21, 32, 13],⟨areaIndex (3,5,8),false,(221047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 43, 90, 93, 12, 13],⟨areaIndex (3,4,7),false,(50113/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 43, 88, 91, 17, 28],⟨areaIndex (1,2,7),true,(142157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 44, 89, 92, 99, 35],⟨areaIndex (2,3,7),true,(48019/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[6, 45, 90, 93, 91, 5],⟨areaIndex (2,7,9),true,(43013/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[7, 46, 91, 94, 18, 4],⟨areaIndex (3,5,7),false,(74241/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[8, 47, 92, 95, 8],⟨areaIndex (5,7,8),false,(221533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[9, 48, 93, 96, 27, 83],⟨areaIndex (7,8,9),false,(184737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[69, 27, 3, 97, 130, 129, 127],⟨areaIndex (0,1,7),true,(114921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[70, 28, 4, 98, 70],⟨areaIndex (5,7,9),false,(48103/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[71, 86, 11, 31, 132, 131, 129],⟨areaIndex (0,1,8),true,(167771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[72, 87, 12, 32, 42, 82],⟨areaIndex (0,8,9),false,(74767/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(74767/200000)⟩, ⟨areaIndex (0,1,8),true,(167771/1000000)⟩, ⟨areaIndex (5,7,9),false,(48103/100000)⟩,
   ⟨areaIndex (0,1,7),true,(114921/1000000)⟩, ⟨areaIndex (7,8,9),false,(184737/1000000)⟩, ⟨areaIndex (5,7,8),false,(221533/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(74241/125000)⟩, ⟨areaIndex (2,7,9),true,(43013/200000)⟩, ⟨areaIndex (2,3,7),true,(48019/250000)⟩,
   ⟨areaIndex (1,2,7),true,(142157/1000000)⟩, ⟨areaIndex (3,4,7),false,(50113/100000)⟩, ⟨areaIndex (3,5,8),false,(221047/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,1,2, true⟩,[73, 88, 13, 33, 39, 80],⟨areaIndex (1,2,8),false,(252279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[74, 89, 14, 34, 41, 79, 37],⟨areaIndex (1,3,8),false,(160553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[75, 90, 15, 35, 122, 77],⟨areaIndex (1,8,9),false,(89273/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[76, 91, 16, 36, 111, 61],⟨areaIndex (3,5,8),true,(1918/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[14, 94, 26, 16, 46, 130, 19],⟨areaIndex (0,5,8),true,(76447/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[11, 58, 27, 1, 113, 13],⟨areaIndex (2,3,8),true,(31621/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[8, 25, 94, 59, 102, 101, 99],⟨areaIndex (3,4,8),true,(403/3125)⟩⟩, .regular ⟨.polynomial 44,[27, 97],⟨areaIndex (1,4,9),true,(354337/500000)⟩⟩,
   .regular ⟨.polynomial 45,[106, 30],⟨areaIndex (2,3,5),true,(10956/15625)⟩⟩, .regular ⟨.polynomial 0,[107, 28],⟨areaIndex (2,5,9),true,(717991/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 133, 121],⟨areaIndex (0,1,9),true,(300921/1000000)⟩⟩, .regular ⟨.polynomial 47,[140, 28, 109],⟨areaIndex (0,2,8),true,(312107/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(312107/1000000)⟩, ⟨areaIndex (0,1,9),true,(300921/1000000)⟩, ⟨areaIndex (2,5,9),true,(717991/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(10956/15625)⟩, ⟨areaIndex (1,4,9),true,(354337/500000)⟩, ⟨areaIndex (3,4,8),true,(403/3125)⟩,
   ⟨areaIndex (2,3,8),true,(31621/200000)⟩, ⟨areaIndex (0,5,8),true,(76447/500000)⟩, ⟨areaIndex (3,5,8),true,(1918/15625)⟩,
   ⟨areaIndex (1,8,9),false,(89273/200000)⟩, ⟨areaIndex (1,3,8),false,(160553/500000)⟩, ⟨areaIndex (1,2,8),false,(252279/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[141, 135, 19],⟨areaIndex (0,2,9),true,(80213/200000)⟩⟩, .regular ⟨.polynomial 49,[8, 68, 101],⟨areaIndex (0,5,9),true,(180643/500000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 34, 112],⟨areaIndex (1,2,8),true,(343981/1000000)⟩⟩, .regular ⟨.polynomial 51,[61, 75, 8],⟨areaIndex (1,3,4),true,(21657/50000)⟩⟩,
   .regular ⟨.polynomial 52,[133, 127, 32],⟨areaIndex (1,3,9),true,(307417/1000000)⟩⟩, .regular ⟨.polynomial 53,[8, 115, 11, 118, 31],⟨areaIndex (2,3,7),true,(196091/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[119, 31, 8, 116, 32],⟨areaIndex (2,7,9),true,(11027/50000)⟩⟩, .regular ⟨.polynomial 54,[10, 112, 125, 115, 42],⟨areaIndex (3,5,9),true,(112271/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[153, 10, 6, 47, 95],⟨areaIndex (0,2,5),true,(195841/1000000)⟩⟩, .regular ⟨.polynomial 6,[56, 1, 11, 117, 46],⟨areaIndex (4,5,9),true,(11597/100000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 110, 55, 2, 95],⟨areaIndex (3,5,8),true,(127771/1000000)⟩⟩, .regular ⟨.polynomial 56,[40, 134, 146, 43, 27],⟨areaIndex (0,1,7),true,(29567/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(29567/250000)⟩, ⟨areaIndex (3,5,8),true,(127771/1000000)⟩, ⟨areaIndex (4,5,9),true,(11597/100000)⟩,
   ⟨areaIndex (0,2,5),true,(195841/1000000)⟩, ⟨areaIndex (3,5,9),true,(112271/1000000)⟩, ⟨areaIndex (2,7,9),true,(11027/50000)⟩,
   ⟨areaIndex (2,3,7),true,(196091/1000000)⟩, ⟨areaIndex (1,3,9),true,(307417/1000000)⟩, ⟨areaIndex (1,3,4),true,(21657/50000)⟩,
   ⟨areaIndex (1,2,8),true,(343981/1000000)⟩, ⟨areaIndex (0,5,9),true,(180643/500000)⟩, ⟨areaIndex (0,2,9),true,(80213/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[44, 5, 135, 122, 28],⟨areaIndex (1,2,7),true,(44183/250000)⟩⟩, .regular ⟨.polynomial 57,[26, 116, 152, 46, 23],⟨areaIndex (0,8,9),true,(143729/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 117, 153, 47, 26],⟨areaIndex (1,3,8),true,(123457/1000000)⟩⟩, .regular ⟨.polynomial 9,[15, 115, 1, 60, 59],⟨areaIndex (0,5,8),true,(196943/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 116, 49, 61, 60],⟨areaIndex (1,5,8),true,(359457/1000000)⟩⟩, .regular ⟨.polynomial 59,[62, 51, 127, 6, 34],⟨areaIndex (2,3,8),true,(99369/500000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 118, 4, 20, 62],⟨areaIndex (0,5,9),true,(185407/500000)⟩⟩, .regular ⟨.polynomial 11,[151, 119, 52, 21, 106],⟨areaIndex (2,8,9),true,(128353/500000)⟩⟩,
   .regular ⟨.polynomial 61,[138, 10, 22, 125, 61],⟨areaIndex (3,5,9),true,(58947/500000)⟩⟩, .regular ⟨.polynomial 16,[68, 150, 134, 17, 137, 151, 59],⟨areaIndex (4,5,7),true,(93197/500000)⟩⟩,
   .regular ⟨.polynomial 17,[135, 7, 132, 152, 67, 151, 60],⟨areaIndex (5,7,8),true,(141279/1000000)⟩⟩, .regular ⟨.polynomial 19,[68, 146, 123, 10, 25, 55, 67],⟨areaIndex (1,5,7),true,(163733/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(163733/500000)⟩, ⟨areaIndex (5,7,8),true,(141279/1000000)⟩, ⟨areaIndex (4,5,7),true,(93197/500000)⟩,
   ⟨areaIndex (3,5,9),true,(58947/500000)⟩, ⟨areaIndex (2,8,9),true,(128353/500000)⟩, ⟨areaIndex (0,5,9),true,(185407/500000)⟩,
   ⟨areaIndex (2,3,8),true,(99369/500000)⟩, ⟨areaIndex (1,5,8),true,(359457/1000000)⟩, ⟨areaIndex (0,5,8),true,(196943/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(123457/1000000)⟩, ⟨areaIndex (0,8,9),true,(143729/1000000)⟩, ⟨areaIndex (1,2,7),true,(44183/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 62,[169, 17, 5, 11, 25, 137, 111],⟨areaIndex (0,2,7),true,(119721/1000000)⟩⟩, .regular ⟨.polynomial 63,[154, 5, 148, 7, 20, 135, 36],⟨areaIndex (3,7,9),true,(14061/100000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 126, 60, 28, 136, 5, 40],⟨areaIndex (2,3,8),true,(52989/250000)⟩⟩, .regular ⟨.polynomial 65,[15, 162, 150],⟨areaIndex (0,1,9),true,(76067/250000)⟩⟩,
   .regular ⟨.polynomial 66,[3, 57, 138],⟨areaIndex (0,2,8),true,(84707/250000)⟩⟩, .regular ⟨.polynomial 26,[4, 164, 22],⟨areaIndex (0,2,9),true,(433261/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 159, 24],⟨areaIndex (1,2,3),true,(465823/1000000)⟩⟩, .regular ⟨.polynomial 30,[123, 118, 33],⟨areaIndex (1,2,5),false,(4161/6250)⟩⟩,
   .regular ⟨.polynomial 31,[19, 64, 142],⟨areaIndex (1,2,8),true,(94639/250000)⟩⟩, .regular ⟨.polynomial 67,[0, 42, 13],⟨areaIndex (1,2,9),true,(188897/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[163, 157, 8],⟨areaIndex (1,3,9),true,(32661/100000)⟩⟩, .regular ⟨.polynomial 68,[18, 68, 135],⟨areaIndex (1,5,9),true,(15619/20000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(15619/20000)⟩, ⟨areaIndex (1,3,9),true,(32661/100000)⟩, ⟨areaIndex (1,2,9),true,(188897/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94639/250000)⟩, ⟨areaIndex (1,2,5),false,(4161/6250)⟩, ⟨areaIndex (1,2,3),true,(465823/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(433261/1000000)⟩, ⟨areaIndex (0,2,8),true,(84707/250000)⟩, ⟨areaIndex (0,1,9),true,(76067/250000)⟩,
   ⟨areaIndex (2,3,8),true,(52989/250000)⟩, ⟨areaIndex (3,7,9),true,(14061/100000)⟩, ⟨areaIndex (0,2,7),true,(119721/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[152, 149, 14],⟨areaIndex (2,4,5),true,(186197/500000)⟩⟩, .regular ⟨.polynomial 36,[150, 147, 14],⟨areaIndex (2,5,8),true,(327279/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 123, 138],⟨areaIndex (2,8,9),false,(23051/62500)⟩⟩, .regular ⟨.polynomial 38,[16, 139, 70],⟨areaIndex (5,7,9),true,(17621/50000)⟩⟩,
   .regular ⟨.polynomial 41,[9],⟨areaIndex (1,2,5),true,(465823/1000000)⟩⟩, .regular ⟨.polynomial 41,[9],⟨areaIndex (1,2,3),false,(4161/6250)⟩⟩,
   .regular ⟨.polynomial 43,[5],⟨areaIndex (2,3,4),false,(313803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[140, 36, 178, 18, 182, 16, 146],⟨areaIndex (3,7,8),true,(55563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[140, 33, 28, 183, 32, 173, 20],⟨areaIndex (1,7,8),true,(24377/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[141, 34, 29, 184, 17, 10, 9],⟨areaIndex (1,8,9),true,(360497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[142, 35, 30, 185, 181, 20, 6],⟨areaIndex (7,8,9),true,(131657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[5, 41, 176, 34, 60, 18, 186],⟨areaIndex (0,7,8),true,(74681/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(74681/500000)⟩, ⟨areaIndex (7,8,9),true,(131657/1000000)⟩, ⟨areaIndex (1,8,9),true,(360497/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24377/200000)⟩, ⟨areaIndex (3,7,8),true,(55563/500000)⟩, ⟨areaIndex (2,3,4),false,(313803/500000)⟩,
   ⟨areaIndex (1,2,3),false,(4161/6250)⟩, ⟨areaIndex (1,2,5),true,(465823/1000000)⟩, ⟨areaIndex (5,7,9),true,(17621/50000)⟩,
   ⟨areaIndex (2,8,9),false,(23051/62500)⟩, ⟨areaIndex (2,5,8),true,(327279/1000000)⟩, ⟨areaIndex (2,4,5),true,(186197/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[59, 158, 3, 35, 31, 10],⟨areaIndex (5,7,8),true,(29063/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,5,9, true⟩,[60, 159, 4, 36, 13, 51, 149],⟨areaIndex (5,7,9),true,(18539/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,1,5, false⟩,[137, 150, 4, 33, 137],⟨areaIndex (1,5,8),false,(498969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[138, 151, 5, 34, 10, 136],⟨areaIndex (2,5,8),false,(367901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[139, 152, 6, 35, 18, 54],⟨areaIndex (2,8,9),true,(58039/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,9, true⟩,[140, 153, 7, 36, 57, 43],⟨areaIndex (4,8,9),true,(113089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[63, 7, 177, 9, 146, 15],⟨areaIndex (2,7,9),false,(150251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[3, 6, 165, 168, 46, 26],⟨areaIndex (0,2,7),true,(33789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[4, 7, 166, 169, 58, 3],⟨areaIndex (2,7,9),true,(127427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[5, 8, 167, 170, 5],⟨areaIndex (5,7,8),false,(181901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[6, 9, 168, 171, 19, 158],⟨areaIndex (7,8,9),false,(31769/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[144, 159, 6, 21, 205, 204, 31],⟨areaIndex (0,1,8),true,(180623/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(180623/1000000)⟩, ⟨areaIndex (7,8,9),false,(31769/200000)⟩, ⟨areaIndex (5,7,8),false,(181901/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(127427/500000)⟩, ⟨areaIndex (0,2,7),true,(33789/250000)⟩, ⟨areaIndex (2,7,9),false,(150251/500000)⟩,
   ⟨areaIndex (4,8,9),true,(113089/1000000)⟩, ⟨areaIndex (2,8,9),true,(58039/200000)⟩, ⟨areaIndex (2,5,8),false,(367901/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(498969/1000000)⟩, ⟨areaIndex (5,7,9),true,(18539/50000)⟩, ⟨areaIndex (5,7,8),true,(29063/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[145, 160, 7, 22, 30, 155],⟨areaIndex (0,8,9),false,(354001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,2, true⟩,[146, 161, 8, 23, 29, 153],⟨areaIndex (1,2,8),false,(490047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[147, 162, 9, 24, 31, 152, 27],⟨areaIndex (1,3,8),false,(54473/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[148, 163, 10, 25, 22, 27],⟨areaIndex (1,5,8),true,(378801/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[174, 17],⟨areaIndex (2,5,9),true,(731507/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 200, 8],⟨areaIndex (0,2,9),true,(48301/100000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 21, 176],⟨areaIndex (1,2,7),false,(137581/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 21, 167],⟨areaIndex (1,5,9),true,(416149/500000)⟩⟩,
   .regular ⟨.polynomial 69,[183, 15, 14],⟨areaIndex (2,4,9),true,(124071/250000)⟩⟩, .regular ⟨.polynomial 70,[182, 179, 20],⟨areaIndex (2,5,8),true,(66263/200000)⟩⟩,
   .regular ⟨.polynomial 71,[186, 5, 1, 183, 15],⟨areaIndex (2,4,5),true,(379979/1000000)⟩⟩, .regular ⟨.polynomial 5,[184, 18, 6, 181, 19],⟨areaIndex (2,7,9),true,(258271/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(258271/1000000)⟩, ⟨areaIndex (2,4,5),true,(379979/1000000)⟩, ⟨areaIndex (2,5,8),true,(66263/200000)⟩,
   ⟨areaIndex (2,4,9),true,(124071/250000)⟩, ⟨areaIndex (1,5,9),true,(416149/500000)⟩, ⟨areaIndex (1,2,7),false,(137581/500000)⟩,
   ⟨areaIndex (0,2,9),true,(48301/100000)⟩, ⟨areaIndex (2,5,9),true,(731507/1000000)⟩, ⟨areaIndex (1,5,8),true,(378801/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(54473/200000)⟩, ⟨areaIndex (1,2,8),false,(490047/1000000)⟩, ⟨areaIndex (0,8,9),false,(354001/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 72,[1, 177, 3, 180, 29],⟨areaIndex (4,5,9),true,(64923/500000)⟩⟩, .regular ⟨.polynomial 73,[32, 173, 5, 3, 158],⟨areaIndex (1,5,8),true,(202177/500000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 197, 209, 29, 15],⟨areaIndex (0,1,7),true,(19851/125000)⟩⟩, .regular ⟨.polynomial 74,[51, 185, 30, 188, 8],⟨areaIndex (5,7,8),true,(2373/15625)⟩⟩,
   .regular ⟨.polynomial 74,[9, 18, 31, 189, 186],⟨areaIndex (1,5,7),false,(52039/125000)⟩⟩, .regular ⟨.polynomial 8,[32, 5, 200, 187, 10],⟨areaIndex (7,8,9),true,(29167/200000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 19, 201, 188, 6],⟨areaIndex (1,7,8),false,(67873/500000)⟩⟩, .regular ⟨.polynomial 8,[12, 20, 202, 189, 34],⟨areaIndex (2,7,9),false,(287641/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[35, 30, 203, 4, 21],⟨areaIndex (1,5,7),true,(23339/62500)⟩⟩, .regular ⟨.polynomial 76,[194, 3, 191, 31, 23],⟨areaIndex (2,7,9),true,(4127/15625)⟩⟩,
   .regular ⟨.polynomial 76,[195, 4, 192, 32, 2],⟨areaIndex (5,7,8),true,(167031/1000000)⟩⟩, .regular ⟨.polynomial 57,[23, 186, 222, 37, 20],⟨areaIndex (0,8,9),true,(184767/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(184767/1000000)⟩, ⟨areaIndex (5,7,8),true,(167031/1000000)⟩, ⟨areaIndex (2,7,9),true,(4127/15625)⟩,
   ⟨areaIndex (1,5,7),true,(23339/62500)⟩, ⟨areaIndex (2,7,9),false,(287641/1000000)⟩, ⟨areaIndex (1,7,8),false,(67873/500000)⟩,
   ⟨areaIndex (7,8,9),true,(29167/200000)⟩, ⟨areaIndex (1,5,7),false,(52039/125000)⟩, ⟨areaIndex (5,7,8),true,(2373/15625)⟩,
   ⟨areaIndex (0,1,7),true,(19851/125000)⟩, ⟨areaIndex (1,5,8),true,(202177/500000)⟩, ⟨areaIndex (4,5,9),true,(64923/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 57,[24, 187, 223, 38, 23],⟨areaIndex (1,3,8),true,(71079/500000)⟩⟩, .regular ⟨.polynomial 77,[37, 185, 1, 2, 26],⟨areaIndex (0,5,8),true,(35217/125000)⟩⟩,
   .regular ⟨.polynomial 78,[12, 196, 41, 16, 28],⟨areaIndex (1,2,8),true,(214367/500000)⟩⟩, .regular ⟨.polynomial 58,[0, 187, 41, 17, 36],⟨areaIndex (2,8,9),true,(319279/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[26, 29, 42, 198, 43],⟨areaIndex (2,8,9),false,(363583/1000000)⟩⟩, .regular ⟨.polynomial 80,[44, 189, 43, 6, 30],⟨areaIndex (1,5,8),true,(90087/200000)⟩⟩,
   .regular ⟨.polynomial 81,[46, 190, 193, 7, 31],⟨areaIndex (3,5,8),true,(81427/500000)⟩⟩, .regular ⟨.polynomial 60,[25, 191, 7, 26, 2],⟨areaIndex (0,5,9),true,(495287/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[189, 33, 227, 4, 10],⟨areaIndex (0,8,9),false,(254627/1000000)⟩⟩, .regular ⟨.polynomial 12,[58, 20, 25, 198, 181],⟨areaIndex (3,5,9),true,(67107/500000)⟩⟩,
   .regular ⟨.polynomial 17,[36, 52, 207, 9, 24, 223, 204],⟨areaIndex (1,3,5),false,(25897/31250)⟩⟩, .regular ⟨.polynomial 83,[2, 0, 234, 27, 198, 240, 5],⟨areaIndex (0,3,9),false,(34677/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(34677/125000)⟩, ⟨areaIndex (1,3,5),false,(25897/31250)⟩, ⟨areaIndex (3,5,9),true,(67107/500000)⟩,
   ⟨areaIndex (0,8,9),false,(254627/1000000)⟩, ⟨areaIndex (0,5,9),true,(495287/1000000)⟩, ⟨areaIndex (3,5,8),true,(81427/500000)⟩,
   ⟨areaIndex (1,5,8),true,(90087/200000)⟩, ⟨areaIndex (2,8,9),false,(363583/1000000)⟩, ⟨areaIndex (2,8,9),true,(319279/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(214367/500000)⟩, ⟨areaIndex (0,5,8),true,(35217/125000)⟩, ⟨areaIndex (1,3,8),true,(71079/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 84,[5, 21, 10, 225, 235, 15, 17],⟨areaIndex (0,3,5),true,(639373/1000000)⟩⟩, .regular ⟨.polynomial 85,[1, 20, 3, 22, 5, 226, 220],⟨areaIndex (0,3,5),false,(517373/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(517373/1000000)⟩, ⟨areaIndex (0,3,5),true,(639373/1000000)⟩] ++ state14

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (0,3,5)) (low := (639373/1000000))
    (high := (517373/1000000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmppStage0
