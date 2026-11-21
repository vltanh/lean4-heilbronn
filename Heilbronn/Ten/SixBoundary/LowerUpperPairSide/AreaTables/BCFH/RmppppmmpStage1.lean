module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppppmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(136721/250000)), ((21139/200000),(479937/1000000)), ((71017/125000),(881577/1000000)), ((32763/62500),(907/1000)), ((71017/125000),(881577/1000000)), ((572979/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((297131/1000000),(177201/250000)), ((212863/1000000),(622081/1000000)), ((211197/1000000),(663091/1000000)), ((95629/200000),(887363/1000000)), ((11371/15625),(1)), ((119863/1000000),(582699/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(95364534883/125000000000)⟩, ⟨areaIndex (2,5,8),false,(657090921657/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(118395419/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(40743108017/62500000000)⟩,
   ⟨areaIndex (1,2,8),false,(344244489583/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(307/400)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(756090424033/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(216088495733/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4372421811/6250000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(29635465117/125000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(33911504267/250000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(71017/125000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (95364534883/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (657090921657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (118395419/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (40743108017/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (344244489583/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (307/400) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (756090424033/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (216088495733/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4372421811/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (29635465117/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (33911504267/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (71017/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 1 2 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 7 2 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 0 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 7 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (4,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 4 2 5 7 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 8 0 3 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,5,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,2,8) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 43, 27],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 35, 28],⟨areaIndex (2,3,8),false,(143791/250000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 36, 27],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 57, 65, 63, 21],⟨areaIndex (0,2,5),true,(56307/500000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 41, 0, 54, 20],⟨areaIndex (1,2,5),true,(108851/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 43, 52, 44, 5],⟨areaIndex (1,2,3),true,(24467/250000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 39, 44, 43, 9],⟨areaIndex (2,4,9),true,(4121/40000)⟩⟩, .regular ⟨.polynomial 7,[44, 39, 43, 42, 8],⟨areaIndex (2,4,7),true,(55693/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 35, 51, 47, 12],⟨areaIndex (2,3,8),true,(10237/50000)⟩⟩, .regular ⟨.polynomial 9,[4, 36, 54, 43, 12],⟨areaIndex (1,5,8),true,(43023/200000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 37, 44, 41, 13],⟨areaIndex (4,5,8),true,(5971/62500)⟩⟩, .regular ⟨.polynomial 11,[69, 0, 64, 45, 8],⟨areaIndex (0,5,8),true,(4129/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4129/40000)⟩, ⟨areaIndex (4,5,8),true,(5971/62500)⟩, ⟨areaIndex (1,5,8),true,(43023/200000)⟩,
   ⟨areaIndex (2,3,8),true,(10237/50000)⟩, ⟨areaIndex (2,4,7),true,(55693/500000)⟩, ⟨areaIndex (2,4,9),true,(4121/40000)⟩,
   ⟨areaIndex (1,2,3),true,(24467/250000)⟩, ⟨areaIndex (1,2,5),true,(108851/1000000)⟩, ⟨areaIndex (0,2,5),true,(56307/500000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(143791/250000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 76, 46, 75, 3, 74, 15],⟨areaIndex (0,1,8),true,(111417/1000000)⟩⟩, .regular ⟨.polynomial 13,[52, 54, 40, 62, 47, 57, 11],⟨areaIndex (1,5,7),true,(43091/250000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 48, 43, 10, 67, 53, 16],⟨areaIndex (0,3,8),true,(6401/50000)⟩⟩, .regular ⟨.polynomial 15,[60, 47, 42, 64, 58, 50, 14],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[76, 43, 69, 55, 74, 47, 29],⟨areaIndex (2,4,8),true,(40711/250000)⟩⟩, .regular ⟨.polynomial 16,[77, 44, 70, 56, 75, 48, 14],⟨areaIndex (0,3,5),true,(281263/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[81, 44, 0, 60, 80, 48, 22],⟨areaIndex (0,4,7),true,(22753/200000)⟩⟩, .regular ⟨.polynomial 18,[82, 8, 64, 72, 81, 48, 32],⟨areaIndex (1,4,8),true,(113443/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 41, 51, 52, 59, 43, 22],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 9, 48],⟨areaIndex (0,3,5),true,(64849/200000)⟩⟩,
   .regular ⟨.polynomial 21,[75, 10, 11],⟨areaIndex (0,4,5),true,(291761/1000000)⟩⟩, .regular ⟨.polynomial 22,[72, 65, 15],⟨areaIndex (1,2,4),true,(148693/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(148693/500000)⟩, ⟨areaIndex (0,4,5),true,(291761/1000000)⟩, ⟨areaIndex (0,3,5),true,(64849/200000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (1,4,8),true,(113443/1000000)⟩, ⟨areaIndex (0,4,7),true,(22753/200000)⟩,
   ⟨areaIndex (0,3,5),true,(281263/1000000)⟩, ⟨areaIndex (2,4,8),true,(40711/250000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(6401/50000)⟩, ⟨areaIndex (1,5,7),true,(43091/250000)⟩, ⟨areaIndex (0,1,8),true,(111417/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[26, 7, 13],⟨areaIndex (2,5,8),false,(623197/1000000)⟩⟩, .regular ⟨.polynomial 24,[52, 4, 46],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 25,[63],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [75, 2] ⟨areaIndex (1,2,5),true,(109037/1000000)⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 33] ⟨areaIndex (1,2,3),true,(107881/1000000)⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(291761/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[68],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[49, 16, 88, 91, 85, 15, 61],⟨areaIndex (4,7,8),true,(50257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[49, 25, 14, 92, 88, 71, 61],⟨areaIndex (3,7,9),true,(233/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[48, 66, 86, 93, 91, 74, 63],⟨areaIndex (3,4,7),true,(25343/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[47, 24, 23, 88, 98, 81, 80],⟨areaIndex (1,3,8),true,(328741/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(328741/1000000)⟩, ⟨areaIndex (3,4,7),true,(25343/250000)⟩, ⟨areaIndex (3,7,9),true,(233/2000)⟩,
   ⟨areaIndex (4,7,8),true,(50257/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(291761/1000000)⟩, ⟨areaIndex (1,2,3),true,(107881/1000000)⟩, ⟨areaIndex (1,2,5),true,(109037/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (2,5,8),false,(623197/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[48, 25, 24, 89, 97, 78, 22],⟨areaIndex (1,7,8),true,(6407/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[49, 26, 25, 90, 93, 2, 11],⟨areaIndex (3,7,8),true,(116709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[48, 57, 89, 90, 102, 86, 85],⟨areaIndex (1,2,7),true,(57769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[47, 31, 81, 0, 26, 97, 92],⟨areaIndex (0,7,8),true,(58969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[46, 72, 3, 1, 86, 80, 69],⟨areaIndex (3,4,7),true,(121909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[46, 0, 83, 85, 103, 19, 18],⟨areaIndex (0,5,7),true,(30869/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[46, 16, 28, 86, 89, 80, 75],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[47, 70, 33, 7, 107, 60, 58],⟨areaIndex (0,2,8),false,(46567/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[48, 71, 34, 8, 48],⟨areaIndex (1,5,8),false,(56843/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[49, 72, 35, 9, 16, 84],⟨areaIndex (2,3,8),true,(240543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[50, 73, 36, 10, 18, 15],⟨areaIndex (2,5,8),false,(510443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 21, 82, 31, 111, 110, 109],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(112071/1000000)⟩, ⟨areaIndex (2,5,8),false,(510443/1000000)⟩, ⟨areaIndex (2,3,8),true,(240543/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(56843/100000)⟩, ⟨areaIndex (0,2,8),false,(46567/62500)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(30869/200000)⟩, ⟨areaIndex (3,4,7),true,(121909/1000000)⟩, ⟨areaIndex (0,7,8),true,(58969/500000)⟩,
   ⟨areaIndex (1,2,7),true,(57769/500000)⟩, ⟨areaIndex (3,7,8),true,(116709/1000000)⟩, ⟨areaIndex (1,7,8),true,(6407/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 75, 82, 2, 112, 111, 110],⟨areaIndex (0,1,8),true,(75107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[18, 76, 83, 3, 19, 27],⟨areaIndex (0,5,8),true,(16207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[19, 77, 84, 4, 59, 57],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[20, 78, 85, 5, 23, 96],⟨areaIndex (1,5,8),true,(224659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[21, 79, 86, 6, 21],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[22, 80, 87, 7, 90, 84],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 75, 86, 89, 24, 112],⟨areaIndex (0,2,7),true,(103989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 76, 87, 90, 92, 38],⟨areaIndex (2,4,7),true,(9757/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 77, 88, 91, 49, 80, 78],⟨areaIndex (4,7,9),true,(121077/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 78],⟨areaIndex (1,3,5),true,(351181/500000)⟩⟩,
   .regular ⟨.polynomial 32,[90, 20],⟨areaIndex (2,3,5),true,(716559/1000000)⟩⟩, .regular ⟨.polynomial 33,[91, 26],⟨areaIndex (2,4,5),true,(175091/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(175091/250000)⟩, ⟨areaIndex (2,3,5),true,(716559/1000000)⟩, ⟨areaIndex (1,3,5),true,(351181/500000)⟩,
   ⟨areaIndex (4,7,9),true,(121077/1000000)⟩, ⟨areaIndex (2,4,7),true,(9757/62500)⟩, ⟨areaIndex (0,2,7),true,(103989/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,5,8),true,(224659/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,5,8),true,(16207/125000)⟩, ⟨areaIndex (0,1,8),true,(75107/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[12, 116, 104],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 21, 93],⟨areaIndex (0,2,8),true,(314927/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[47, 12, 89],⟨areaIndex (0,3,5),true,(87669/250000)⟩⟩, .regular ⟨.polynomial 37,[119, 114, 29],⟨areaIndex (0,3,9),true,(121/400)⟩⟩,
   .regular ⟨.polynomial 38,[22, 115, 84],⟨areaIndex (0,5,9),true,(68069/200000)⟩⟩, .regular ⟨.polynomial 39,[26, 107, 9],⟨areaIndex (1,2,4),true,(7293/20000)⟩⟩,
   .regular ⟨.polynomial 40,[110, 108, 25],⟨areaIndex (1,3,4),true,(307909/1000000)⟩⟩, .regular ⟨.polynomial 41,[47, 15, 13],⟨areaIndex (1,4,5),true,(437869/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[103, 25, 88],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 36, 90],⟨areaIndex (4,5,7),true,(293281/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[134, 10, 40, 4, 86],⟨areaIndex (1,2,5),true,(38913/200000)⟩⟩, .regular ⟨.polynomial 44,[131, 106, 41, 15, 73],⟨areaIndex (0,2,7),true,(279/2500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(279/2500)⟩, ⟨areaIndex (1,2,5),true,(38913/200000)⟩, ⟨areaIndex (4,5,7),true,(293281/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (1,4,5),true,(437869/1000000)⟩, ⟨areaIndex (1,3,4),true,(307909/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(7293/20000)⟩, ⟨areaIndex (0,5,9),true,(68069/200000)⟩, ⟨areaIndex (0,3,9),true,(121/400)⟩,
   ⟨areaIndex (0,3,5),true,(87669/250000)⟩, ⟨areaIndex (0,2,8),true,(314927/1000000)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[6, 110, 119, 112, 45],⟨areaIndex (1,2,3),true,(2294/15625)⟩⟩, .regular ⟨.polynomial 6,[113, 4, 111, 13, 42],⟨areaIndex (2,4,9),true,(110521/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 106, 57, 109, 27],⟨areaIndex (2,4,7),true,(157271/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 106, 12, 8, 79],⟨areaIndex (0,3,4),true,(137043/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 104, 114, 107, 44],⟨areaIndex (3,5,9),true,(123021/500000)⟩⟩, .regular ⟨.polynomial 48,[47, 104, 14, 111, 46],⟨areaIndex (0,5,8),true,(68893/500000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 105, 20, 112, 47],⟨areaIndex (1,5,8),true,(236001/1000000)⟩⟩, .regular ⟨.polynomial 10,[19, 106, 113, 110, 48],⟨areaIndex (4,5,8),true,(100419/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[115, 60, 112, 12, 114, 122, 88],⟨areaIndex (5,7,8),true,(24881/250000)⟩⟩, .regular ⟨.polynomial 13,[22, 44, 108, 42, 115, 125, 28],⟨areaIndex (1,5,7),true,(205883/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 116, 111, 52, 135, 23, 84],⟨areaIndex (0,3,8),true,(149741/1000000)⟩⟩, .regular ⟨.polynomial 15,[25, 115, 110, 44, 47, 118, 38],⟨areaIndex (2,3,7),true,(469/2500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(469/2500)⟩, ⟨areaIndex (0,3,8),true,(149741/1000000)⟩, ⟨areaIndex (1,5,7),true,(205883/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(24881/250000)⟩, ⟨areaIndex (4,5,8),true,(100419/1000000)⟩, ⟨areaIndex (1,5,8),true,(236001/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(68893/500000)⟩, ⟨areaIndex (3,5,9),true,(123021/500000)⟩, ⟨areaIndex (0,3,4),true,(137043/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(157271/1000000)⟩, ⟨areaIndex (2,4,9),true,(110521/1000000)⟩, ⟨areaIndex (1,2,3),true,(2294/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[144, 111, 137, 25, 22, 115, 97],⟨areaIndex (2,4,8),true,(2641/15625)⟩⟩, .regular ⟨.polynomial 17,[24, 15, 22, 127, 147, 44, 89],⟨areaIndex (0,4,7),true,(132673/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 6, 28, 139, 148, 115, 99],⟨areaIndex (1,4,8),true,(2361/20000)⟩⟩, .regular ⟨.polynomial 50,[10, 140, 22, 116, 23, 7, 100],⟨areaIndex (4,8,9),true,(48237/500000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 48, 120],⟨areaIndex (0,2,8),true,(161269/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 11, 116],⟨areaIndex (0,3,5),true,(380527/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[143, 12, 10],⟨areaIndex (0,4,5),true,(66241/200000)⟩⟩, .regular ⟨.polynomial 52,[5, 142, 34],⟨areaIndex (0,4,9),true,(1387/4000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 134, 17],⟨areaIndex (1,2,4),true,(365809/1000000)⟩⟩, .regular ⟨.polynomial 53,[128, 125, 12],⟨areaIndex (2,5,8),true,(71381/250000)⟩⟩,
   .regular ⟨.polynomial 24,[121, 56, 13],⟨areaIndex (3,5,7),true,(309233/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 62, 14],⟨areaIndex (4,5,7),true,(300457/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(300457/1000000)⟩, ⟨areaIndex (3,5,7),true,(309233/1000000)⟩, ⟨areaIndex (2,5,8),true,(71381/250000)⟩,
   ⟨areaIndex (1,2,4),true,(365809/1000000)⟩, ⟨areaIndex (0,4,9),true,(1387/4000)⟩, ⟨areaIndex (0,4,5),true,(66241/200000)⟩,
   ⟨areaIndex (0,3,5),true,(380527/1000000)⟩, ⟨areaIndex (0,2,8),true,(161269/500000)⟩, ⟨areaIndex (4,8,9),true,(48237/500000)⟩,
   ⟨areaIndex (1,4,8),true,(2361/20000)⟩, ⟨areaIndex (0,4,7),true,(132673/1000000)⟩, ⟨areaIndex (2,4,8),true,(2641/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[36],⟨areaIndex (2,4,9),false,(74909/250000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(66241/200000)⟩⟩,
   .regular ⟨.polynomial 29,[39],⟨areaIndex (3,4,5),false,(283441/1000000)⟩⟩, .regular ⟨.polynomial 30,[39],⟨areaIndex (2,3,4),false,(74909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[117, 16, 156, 28, 153, 15, 129],⟨areaIndex (4,7,8),true,(101179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[57, 133, 61, 29, 9, 27, 13],⟨areaIndex (4,7,9),true,(8121/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[114, 22, 24, 155, 41, 35, 44],⟨areaIndex (1,3,8),true,(87069/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[115, 23, 25, 156, 55, 145, 21],⟨areaIndex (1,7,8),true,(54499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[116, 24, 26, 157, 160, 63, 9],⟨areaIndex (3,7,8),true,(124051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[116, 3, 156, 19, 169, 12, 152],⟨areaIndex (1,2,7),true,(60913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[114, 31, 148, 0, 57, 17, 159],⟨areaIndex (0,7,8),true,(13211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[56, 139, 3, 1, 40, 147, 136],⟨areaIndex (3,4,7),true,(31727/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(31727/250000)⟩, ⟨areaIndex (0,7,8),true,(13211/100000)⟩, ⟨areaIndex (1,2,7),true,(60913/500000)⟩,
   ⟨areaIndex (3,7,8),true,(124051/1000000)⟩, ⟨areaIndex (1,7,8),true,(54499/500000)⟩, ⟨areaIndex (1,3,8),true,(87069/250000)⟩,
   ⟨areaIndex (4,7,9),true,(8121/62500)⟩, ⟨areaIndex (4,7,8),true,(101179/1000000)⟩, ⟨areaIndex (2,3,4),false,(74909/250000)⟩,
   ⟨areaIndex (3,4,5),false,(283441/1000000)⟩, ⟨areaIndex (0,2,5),true,(66241/200000)⟩, ⟨areaIndex (2,4,9),false,(74909/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[112, 135, 29, 5, 112],⟨areaIndex (1,5,8),false,(109779/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[113, 136, 30, 6, 36, 50],⟨areaIndex (2,3,8),true,(265827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[114, 137, 31, 7, 39, 79],⟨areaIndex (2,5,8),false,(121129/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[80, 16, 146, 27, 175, 50, 173],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[81, 139, 18, 2, 176, 51, 174],⟨areaIndex (0,1,8),true,(39389/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[82, 140, 19, 3, 15, 23],⟨areaIndex (0,5,8),true,(123/800)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[83, 141, 20, 4, 123, 121],⟨areaIndex (1,2,8),false,(13411/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[84, 142, 21, 5, 44, 57],⟨areaIndex (1,5,8),true,(241053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[85, 143, 22, 6, 85],⟨areaIndex (2,3,8),false,(132119/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[86, 144, 23, 7, 57, 148],⟨areaIndex (4,5,8),true,(3159/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[120, 22, 153, 43, 18, 19],⟨areaIndex (3,4,7),false,(132569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 38, 151, 154, 21, 30],⟨areaIndex (0,2,7),true,(62741/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(62741/500000)⟩, ⟨areaIndex (3,4,7),false,(132569/500000)⟩, ⟨areaIndex (4,5,8),true,(3159/31250)⟩,
   ⟨areaIndex (2,3,8),false,(132119/250000)⟩, ⟨areaIndex (1,5,8),true,(241053/1000000)⟩, ⟨areaIndex (1,2,8),false,(13411/20000)⟩,
   ⟨areaIndex (0,5,8),true,(123/800)⟩, ⟨areaIndex (0,1,8),true,(39389/250000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(121129/250000)⟩, ⟨areaIndex (2,3,8),true,(265827/1000000)⟩, ⟨areaIndex (1,5,8),false,(109779/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 39, 152, 155, 60, 35],⟨areaIndex (2,4,7),true,(166873/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 40],⟨areaIndex (1,3,5),true,(178843/250000)⟩⟩,
   .regular ⟨.polynomial 32,[154, 17],⟨areaIndex (2,3,5),true,(723901/1000000)⟩⟩, .regular ⟨.polynomial 33,[155, 22],⟨areaIndex (2,4,5),true,(701029/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 180, 168],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 18, 157],⟨areaIndex (0,2,8),true,(5478/15625)⟩⟩,
   .regular ⟨.polynomial 36,[43, 12, 153],⟨areaIndex (0,3,5),true,(396491/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 169, 6],⟨areaIndex (1,2,4),true,(381699/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[172, 170, 20],⟨areaIndex (1,3,4),true,(78227/250000)⟩⟩, .regular ⟨.polynomial 41,[42, 13, 11],⟨areaIndex (1,4,5),true,(460191/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[194, 6, 32, 2, 146],⟨areaIndex (1,2,5),true,(54339/250000)⟩⟩, .regular ⟨.polynomial 55,[33, 163, 5, 166, 20],⟨areaIndex (0,2,7),true,(65433/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(65433/500000)⟩, ⟨areaIndex (1,2,5),true,(54339/250000)⟩, ⟨areaIndex (1,4,5),true,(460191/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(78227/250000)⟩, ⟨areaIndex (1,2,4),true,(381699/1000000)⟩, ⟨areaIndex (0,3,5),true,(396491/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(5478/15625)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩, ⟨areaIndex (2,4,5),true,(701029/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(723901/1000000)⟩, ⟨areaIndex (1,3,5),true,(178843/250000)⟩, ⟨areaIndex (2,4,7),true,(166873/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[4, 170, 179, 172, 35],⟨areaIndex (1,2,3),true,(77613/500000)⟩⟩, .regular ⟨.polynomial 56,[10, 165, 23, 168, 22],⟨areaIndex (2,3,7),true,(47493/250000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 166, 49, 169, 23],⟨areaIndex (2,4,7),true,(167001/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 166, 8, 6, 139],⟨areaIndex (0,3,4),true,(38369/250000)⟩⟩,
   .regular ⟨.polynomial 48,[38, 163, 9, 42, 105],⟨areaIndex (0,5,8),true,(6351/40000)⟩⟩, .regular ⟨.polynomial 9,[6, 164, 15, 43, 106],⟨areaIndex (1,5,8),true,(123743/500000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 165, 44, 169, 107],⟨areaIndex (4,5,8),true,(101157/1000000)⟩⟩, .regular ⟨.polynomial 57,[183, 4, 181, 5, 20],⟨areaIndex (1,2,7),true,(31303/250000)⟩⟩,
   .regular ⟨.polynomial 49,[175, 53, 172, 10, 46, 182, 148],⟨areaIndex (5,7,8),true,(103533/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 37, 168, 1, 47, 185, 24],⟨areaIndex (1,5,7),true,(13849/62500)⟩⟩,
   .regular ⟨.polynomial 14,[6, 48, 171, 44, 195, 19, 144],⟨areaIndex (0,3,8),true,(161013/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 175, 170, 3, 40, 178, 34],⟨areaIndex (2,3,7),true,(20143/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(20143/100000)⟩, ⟨areaIndex (0,3,8),true,(161013/1000000)⟩, ⟨areaIndex (1,5,7),true,(13849/62500)⟩,
   ⟨areaIndex (5,7,8),true,(103533/1000000)⟩, ⟨areaIndex (1,2,7),true,(31303/250000)⟩, ⟨areaIndex (4,5,8),true,(101157/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(123743/500000)⟩, ⟨areaIndex (0,5,8),true,(6351/40000)⟩, ⟨areaIndex (0,3,4),true,(38369/250000)⟩,
   ⟨areaIndex (2,4,7),true,(167001/1000000)⟩, ⟨areaIndex (2,3,7),true,(47493/250000)⟩, ⟨areaIndex (1,2,3),true,(77613/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[204, 171, 197, 21, 18, 175, 157],⟨areaIndex (2,4,8),true,(2712/15625)⟩⟩, .regular ⟨.polynomial 18,[20, 6, 23, 198, 207, 174, 158],⟨areaIndex (1,4,8),true,(1199/10000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 39, 178],⟨areaIndex (0,2,8),true,(44497/125000)⟩⟩, .regular ⟨.polynomial 20,[4, 10, 174],⟨areaIndex (0,3,5),true,(103197/250000)⟩⟩,
   .regular ⟨.polynomial 21,[201, 11, 9],⟨areaIndex (0,4,5),true,(88233/250000)⟩⟩, .regular ⟨.polynomial 53,[184, 181, 8],⟨areaIndex (2,5,8),true,(289533/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[177, 45, 9],⟨areaIndex (3,5,7),true,(40073/125000)⟩⟩, .regular ⟨.polynomial 54,[12, 50, 10],⟨areaIndex (4,5,7),true,(305869/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28],⟨areaIndex (2,4,9),false,(298971/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(88233/250000)⟩⟩,
   .regular ⟨.polynomial 29,[31],⟨areaIndex (3,4,5),false,(276099/1000000)⟩⟩, .regular ⟨.polynomial 30,[31],⟨areaIndex (2,3,4),false,(298971/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(298971/1000000)⟩, ⟨areaIndex (3,4,5),false,(276099/1000000)⟩, ⟨areaIndex (0,2,5),true,(88233/250000)⟩,
   ⟨areaIndex (2,4,9),false,(298971/1000000)⟩, ⟨areaIndex (4,5,7),true,(305869/1000000)⟩, ⟨areaIndex (3,5,7),true,(40073/125000)⟩,
   ⟨areaIndex (2,5,8),true,(289533/1000000)⟩, ⟨areaIndex (0,4,5),true,(88233/250000)⟩, ⟨areaIndex (0,3,5),true,(103197/250000)⟩,
   ⟨areaIndex (0,2,8),true,(44497/125000)⟩, ⟨areaIndex (1,4,8),true,(1199/10000)⟩, ⟨areaIndex (2,4,8),true,(2712/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[173, 12, 212, 24, 209, 11, 185],⟨areaIndex (4,7,8),true,(25417/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[169, 18, 20, 210, 32, 28, 35],⟨areaIndex (1,3,8),true,(70489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[170, 19, 21, 211, 46, 200, 16],⟨areaIndex (1,7,8),true,(111153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[171, 20, 22, 212, 215, 51, 8],⟨areaIndex (3,7,8),true,(7951/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[168, 25, 202, 20, 47, 13, 213],⟨areaIndex (0,7,8),true,(8651/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[46, 193, 2, 21, 32, 201, 190],⟨areaIndex (3,4,7),true,(127713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[166, 189, 24, 4, 166],⟨areaIndex (1,5,8),false,(272363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[167, 190, 25, 5, 30, 40],⟨areaIndex (2,3,8),true,(272247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[168, 191, 26, 6, 33, 133],⟨areaIndex (2,5,8),false,(119639/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[134, 14, 200, 21, 229, 40, 227],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[135, 193, 16, 2, 230, 41, 228],⟨areaIndex (0,1,8),true,(159087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[136, 194, 17, 3, 13, 19],⟨areaIndex (0,5,8),true,(83979/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(83979/500000)⟩, ⟨areaIndex (0,1,8),true,(159087/1000000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(119639/250000)⟩, ⟨areaIndex (2,3,8),true,(272247/1000000)⟩, ⟨areaIndex (1,5,8),false,(272363/500000)⟩,
   ⟨areaIndex (3,4,7),true,(127713/1000000)⟩, ⟨areaIndex (0,7,8),true,(8651/62500)⟩, ⟨areaIndex (3,7,8),true,(7951/62500)⟩,
   ⟨areaIndex (1,7,8),true,(111153/1000000)⟩, ⟨areaIndex (1,3,8),true,(70489/200000)⟩, ⟨areaIndex (4,7,8),true,(25417/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[137, 195, 18, 4, 177, 175],⟨areaIndex (1,2,8),false,(167547/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[138, 196, 19, 5, 38, 47],⟨areaIndex (1,5,8),true,(31331/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[139, 197, 20, 6, 139],⟨areaIndex (2,3,8),false,(524467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[140, 198, 21, 7, 47, 202],⟨areaIndex (4,5,8),true,(1587/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[174, 20, 207, 37, 16, 17],⟨areaIndex (3,4,7),false,(263099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 32, 205, 208, 19, 26],⟨areaIndex (0,2,7),true,(27553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 33, 206, 209, 50, 29],⟨areaIndex (2,4,7),true,(42491/250000)⟩⟩, .regular ⟨.polynomial 31,[16, 34],⟨areaIndex (1,3,5),true,(11274/15625)⟩⟩,
   .regular ⟨.polynomial 32,[208, 16],⟨areaIndex (2,3,5),true,(363533/500000)⟩⟩, .regular ⟨.polynomial 33,[209, 20],⟨areaIndex (2,4,5),true,(350759/500000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 234, 222],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 18, 211],⟨areaIndex (0,2,8),true,(369181/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(369181/1000000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (2,4,5),true,(350759/500000)⟩,
   ⟨areaIndex (2,3,5),true,(363533/500000)⟩, ⟨areaIndex (1,3,5),true,(11274/15625)⟩, ⟨areaIndex (2,4,7),true,(42491/250000)⟩,
   ⟨areaIndex (0,2,7),true,(27553/200000)⟩, ⟨areaIndex (3,4,7),false,(263099/1000000)⟩, ⟨areaIndex (4,5,8),true,(1587/15625)⟩,
   ⟨areaIndex (2,3,8),false,(524467/1000000)⟩, ⟨areaIndex (1,5,8),true,(31331/125000)⟩, ⟨areaIndex (1,2,8),false,(167547/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[37, 12, 207],⟨areaIndex (0,3,5),true,(421971/1000000)⟩⟩, .regular ⟨.polynomial 39,[41, 223, 6],⟨areaIndex (1,2,4),true,(24261/62500)⟩⟩,
   .regular ⟨.polynomial 40,[226, 224, 20],⟨areaIndex (1,3,4),true,(313713/1000000)⟩⟩, .regular ⟨.polynomial 41,[37, 13, 11],⟨areaIndex (1,4,5),true,(118029/250000)⟩⟩,
   .regular ⟨.polynomial 4,[248, 6, 30, 2, 200],⟨areaIndex (1,2,5),true,(7169/31250)⟩⟩, .regular ⟨.polynomial 55,[31, 217, 5, 220, 20],⟨areaIndex (0,2,7),true,(140331/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 224, 233, 226, 33],⟨areaIndex (1,2,3),true,(78793/500000)⟩⟩, .regular ⟨.polynomial 7,[9, 219, 42, 222, 22],⟨areaIndex (2,4,7),true,(170059/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 219, 7, 5, 192],⟨areaIndex (0,3,4),true,(16189/100000)⟩⟩, .regular ⟨.polynomial 48,[35, 216, 8, 39, 158],⟨areaIndex (0,5,8),true,(170889/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 217, 14, 40, 159],⟨areaIndex (1,5,8),true,(253851/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 218, 41, 222, 160],⟨areaIndex (4,5,8),true,(50809/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(50809/500000)⟩, ⟨areaIndex (1,5,8),true,(253851/1000000)⟩, ⟨areaIndex (0,5,8),true,(170889/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(16189/100000)⟩, ⟨areaIndex (2,4,7),true,(170059/1000000)⟩, ⟨areaIndex (1,2,3),true,(78793/500000)⟩,
   ⟨areaIndex (0,2,7),true,(140331/1000000)⟩, ⟨areaIndex (1,2,5),true,(7169/31250)⟩, ⟨areaIndex (1,4,5),true,(118029/250000)⟩,
   ⟨areaIndex (1,3,4),true,(313713/1000000)⟩, ⟨areaIndex (1,2,4),true,(24261/62500)⟩, ⟨areaIndex (0,3,5),true,(421971/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 57,[236, 4, 234, 48, 19],⟨areaIndex (1,2,7),true,(131313/1000000)⟩⟩, .regular ⟨.polynomial 49,[228, 47, 225, 9, 43, 235, 201],⟨areaIndex (5,7,8),true,(21133/200000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 35, 221, 1, 44, 238, 23],⟨areaIndex (1,5,7),true,(57179/250000)⟩⟩, .regular ⟨.polynomial 14,[6, 45, 224, 41, 248, 18, 197],⟨areaIndex (0,3,8),true,(1671/10000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 228, 223, 3, 38, 231, 33],⟨areaIndex (2,3,7),true,(205777/1000000)⟩⟩, .regular ⟨.polynomial 16,[257, 224, 250, 20, 17, 228, 210],⟨areaIndex (2,4,8),true,(175867/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19, 6, 22, 251, 260, 227, 211],⟨areaIndex (1,4,8),true,(120731/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 38, 231],⟨areaIndex (0,2,8),true,(371747/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 10, 227],⟨areaIndex (0,3,5),true,(430989/1000000)⟩⟩, .regular ⟨.polynomial 21,[254, 11, 9],⟨areaIndex (0,4,5),true,(365507/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[237, 234, 8],⟨areaIndex (2,5,8),true,(58333/200000)⟩⟩, .regular ⟨.polynomial 24,[230, 43, 9],⟨areaIndex (3,5,7),true,(325881/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(325881/1000000)⟩, ⟨areaIndex (2,5,8),true,(58333/200000)⟩, ⟨areaIndex (0,4,5),true,(365507/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(430989/1000000)⟩, ⟨areaIndex (0,2,8),true,(371747/1000000)⟩, ⟨areaIndex (1,4,8),true,(120731/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(175867/1000000)⟩, ⟨areaIndex (2,3,7),true,(205777/1000000)⟩, ⟨areaIndex (0,3,8),true,(1671/10000)⟩,
   ⟨areaIndex (1,5,7),true,(57179/250000)⟩, ⟨areaIndex (5,7,8),true,(21133/200000)⟩, ⟨areaIndex (1,2,7),true,(131313/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 54,[12, 47, 10],⟨areaIndex (4,5,7),true,(308951/1000000)⟩⟩, .regular ⟨.polynomial 25,[27],⟨areaIndex (2,4,9),false,(149241/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(365507/1000000)⟩⟩, .regular ⟨.polynomial 29,[30],⟨areaIndex (3,4,5),false,(136467/500000)⟩⟩,
   .regular ⟨.polynomial 30,[30],⟨areaIndex (2,3,4),false,(149241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[226, 12, 265, 23, 262, 11, 238],⟨areaIndex (4,7,8),true,(25479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[222, 18, 20, 263, 31, 27, 34],⟨areaIndex (1,3,8),true,(70739/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[223, 19, 21, 264, 45, 253, 16],⟨areaIndex (1,7,8),true,(56023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[224, 20, 22, 265, 268, 50, 8],⟨areaIndex (3,7,8),true,(64279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[221, 25, 255, 20, 46, 13, 266],⟨areaIndex (0,7,8),true,(4403/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[45, 246, 2, 21, 31, 254, 243],⟨areaIndex (3,4,7),true,(63939/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[219, 242, 24, 4, 219],⟨areaIndex (1,5,8),false,(135869/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(135869/250000)⟩, ⟨areaIndex (3,4,7),true,(63939/500000)⟩, ⟨areaIndex (0,7,8),true,(4403/31250)⟩,
   ⟨areaIndex (3,7,8),true,(64279/500000)⟩, ⟨areaIndex (1,7,8),true,(56023/500000)⟩, ⟨areaIndex (1,3,8),true,(70739/200000)⟩,
   ⟨areaIndex (4,7,8),true,(25479/250000)⟩, ⟨areaIndex (2,3,4),false,(149241/500000)⟩, ⟨areaIndex (3,4,5),false,(136467/500000)⟩,
   ⟨areaIndex (0,2,5),true,(365507/1000000)⟩, ⟨areaIndex (2,4,9),false,(149241/500000)⟩, ⟨areaIndex (4,5,7),true,(308951/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[220, 243, 25, 5, 29, 39],⟨areaIndex (2,3,8),true,(274513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[221, 244, 26, 6, 32, 186],⟨areaIndex (2,5,8),false,(476279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[187, 14, 253, 21, 282, 39, 280],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[188, 246, 16, 2, 283, 40, 281],⟨areaIndex (0,1,8),true,(79819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[189, 247, 17, 3, 13, 19],⟨areaIndex (0,5,8),true,(176071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[190, 248, 18, 4, 230, 228],⟨areaIndex (1,2,8),false,(167499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[191, 249, 19, 5, 37, 46],⟨areaIndex (1,5,8),true,(255547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[192, 250, 20, 6, 192],⟨areaIndex (2,3,8),false,(104467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[193, 251, 21, 7, 46, 255],⟨areaIndex (4,5,8),true,(25459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[227, 20, 260, 37, 16, 17],⟨areaIndex (3,4,7),false,(262067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 32, 258, 261, 19, 26],⟨areaIndex (0,2,7),true,(71979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 33, 259, 262, 49, 29],⟨areaIndex (2,4,7),true,(171321/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(171321/1000000)⟩, ⟨areaIndex (0,2,7),true,(71979/500000)⟩, ⟨areaIndex (3,4,7),false,(262067/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25459/250000)⟩, ⟨areaIndex (2,3,8),false,(104467/200000)⟩, ⟨areaIndex (1,5,8),true,(255547/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(167499/250000)⟩, ⟨areaIndex (0,5,8),true,(176071/1000000)⟩, ⟨areaIndex (0,1,8),true,(79819/500000)⟩,
   ⟨areaIndex (0,1,7),true,(14281/125000)⟩, ⟨areaIndex (2,5,8),false,(476279/1000000)⟩, ⟨areaIndex (2,3,8),true,(274513/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[16, 34],⟨areaIndex (1,3,5),true,(724561/1000000)⟩⟩, .regular ⟨.polynomial 32,[261, 16],⟨areaIndex (2,3,5),true,(91051/125000)⟩⟩,
   .regular ⟨.polynomial 33,[262, 20],⟨areaIndex (2,4,5),true,(350883/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 287, 275],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 18, 264],⟨areaIndex (0,2,8),true,(188927/500000)⟩⟩, .regular ⟨.polynomial 36,[37, 12, 260],⟨areaIndex (0,3,5),true,(436171/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[41, 276, 6],⟨areaIndex (1,2,4),true,(197817/500000)⟩⟩, .regular ⟨.polynomial 40,[279, 277, 20],⟨areaIndex (1,3,4),true,(156939/500000)⟩⟩,
   .regular ⟨.polynomial 41,[37, 13, 11],⟨areaIndex (1,4,5),true,(239057/500000)⟩⟩, .regular ⟨.polynomial 4,[301, 6, 30, 2, 253],⟨areaIndex (1,2,5),true,(238063/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[31, 270, 5, 273, 20],⟨areaIndex (0,2,7),true,(145151/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 277, 286, 279, 33],⟨areaIndex (1,2,3),true,(20021/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(20021/125000)⟩, ⟨areaIndex (0,2,7),true,(145151/1000000)⟩, ⟨areaIndex (1,2,5),true,(238063/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(239057/500000)⟩, ⟨areaIndex (1,3,4),true,(156939/500000)⟩, ⟨areaIndex (1,2,4),true,(197817/500000)⟩,
   ⟨areaIndex (0,3,5),true,(436171/1000000)⟩, ⟨areaIndex (0,2,8),true,(188927/500000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩,
   ⟨areaIndex (2,4,5),true,(350883/500000)⟩, ⟨areaIndex (2,3,5),true,(91051/125000)⟩, ⟨areaIndex (1,3,5),true,(724561/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 7,[9, 272, 42, 275, 22],⟨areaIndex (2,4,7),true,(171369/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 272, 7, 5, 245],⟨areaIndex (0,3,4),true,(166463/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 269, 8, 39, 211],⟨areaIndex (0,5,8),true,(177737/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 270, 14, 40, 212],⟨areaIndex (1,5,8),true,(257407/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 271, 41, 275, 213],⟨areaIndex (4,5,8),true,(50931/500000)⟩⟩, .regular ⟨.polynomial 57,[289, 4, 287, 48, 19],⟨areaIndex (1,2,7),true,(66919/500000)⟩⟩,
   .regular ⟨.polynomial 49,[281, 47, 278, 9, 43, 288, 254],⟨areaIndex (5,7,8),true,(106739/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 35, 274, 1, 44, 291, 23],⟨areaIndex (1,5,7),true,(23201/100000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 45, 277, 41, 301, 18, 250],⟨areaIndex (0,3,8),true,(170473/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 281, 276, 3, 38, 284, 33],⟨areaIndex (2,3,7),true,(103707/500000)⟩⟩,
   .regular ⟨.polynomial 16,[310, 277, 303, 20, 17, 281, 263],⟨areaIndex (2,4,8),true,(7077/40000)⟩⟩, .regular ⟨.polynomial 18,[19, 6, 22, 304, 313, 280, 264],⟨areaIndex (1,4,8),true,(7571/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(7571/62500)⟩, ⟨areaIndex (2,4,8),true,(7077/40000)⟩, ⟨areaIndex (2,3,7),true,(103707/500000)⟩,
   ⟨areaIndex (0,3,8),true,(170473/1000000)⟩, ⟨areaIndex (1,5,7),true,(23201/100000)⟩, ⟨areaIndex (5,7,8),true,(106739/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(66919/500000)⟩, ⟨areaIndex (4,5,8),true,(50931/500000)⟩, ⟨areaIndex (1,5,8),true,(257407/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(177737/1000000)⟩, ⟨areaIndex (0,3,4),true,(166463/1000000)⟩, ⟨areaIndex (2,4,7),true,(171369/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 51,[13, 38, 284],⟨areaIndex (0,2,8),true,(379047/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 10, 280],⟨areaIndex (0,3,5),true,(44121/100000)⟩⟩,
   .regular ⟨.polynomial 21,[307, 11, 9],⟨areaIndex (0,4,5),true,(372599/1000000)⟩⟩, .regular ⟨.polynomial 53,[290, 287, 8],⟨areaIndex (2,5,8),true,(292739/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[283, 43, 9],⟨areaIndex (3,5,7),true,(328297/1000000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (2,4,9),false,(149117/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(372599/1000000)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (3,4,5),false,(33949/125000)⟩⟩,
   .regular ⟨.polynomial 30,[29],⟨areaIndex (2,3,4),false,(149117/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[278, 11, 317, 22, 314, 10, 290],⟨areaIndex (4,7,8),true,(102029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[274, 17, 19, 315, 30, 26, 33],⟨areaIndex (1,3,8),true,(88557/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[275, 18, 20, 316, 44, 305, 15],⟨areaIndex (1,7,8),true,(112451/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(112451/1000000)⟩, ⟨areaIndex (1,3,8),true,(88557/250000)⟩, ⟨areaIndex (4,7,8),true,(102029/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(149117/500000)⟩, ⟨areaIndex (3,4,5),false,(33949/125000)⟩, ⟨areaIndex (0,2,5),true,(372599/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(149117/500000)⟩, ⟨areaIndex (3,5,7),true,(328297/1000000)⟩, ⟨areaIndex (2,5,8),true,(292739/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(372599/1000000)⟩, ⟨areaIndex (0,3,5),true,(44121/100000)⟩, ⟨areaIndex (0,2,8),true,(379047/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[276, 19, 21, 317, 320, 49, 7],⟨areaIndex (3,7,8),true,(16149/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[273, 24, 307, 19, 45, 12, 318],⟨areaIndex (0,7,8),true,(35501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[44, 298, 2, 20, 30, 306, 295],⟨areaIndex (3,4,7),true,(63963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[271, 294, 23, 4, 271],⟨areaIndex (1,5,8),false,(542943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[272, 295, 24, 5, 28, 38],⟨areaIndex (2,3,8),true,(275627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[273, 296, 25, 6, 31, 238],⟨areaIndex (2,5,8),false,(237489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[239, 13, 305, 20, 334, 38, 332],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[240, 14, 306, 21, 10, 11],⟨areaIndex (3,4,7),false,(130781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[241, 299, 16, 3, 336, 40, 334],⟨areaIndex (0,1,8),true,(15989/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[242, 300, 17, 4, 14, 19],⟨areaIndex (0,5,8),true,(180607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[243, 301, 18, 5, 283, 281],⟨areaIndex (1,2,8),false,(669899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[244, 302, 19, 6, 37, 46],⟨areaIndex (1,5,8),true,(51653/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(51653/200000)⟩, ⟨areaIndex (1,2,8),false,(669899/1000000)⟩, ⟨areaIndex (0,5,8),true,(180607/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(15989/100000)⟩, ⟨areaIndex (3,4,7),false,(130781/500000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩,
   ⟨areaIndex (2,5,8),false,(237489/500000)⟩, ⟨areaIndex (2,3,8),true,(275627/1000000)⟩, ⟨areaIndex (1,5,8),false,(542943/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(63963/500000)⟩, ⟨areaIndex (0,7,8),true,(35501/250000)⟩, ⟨areaIndex (3,7,8),true,(16149/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[245, 303, 20, 7, 245],⟨areaIndex (2,3,8),false,(521261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[246, 304, 21, 8, 46, 308],⟨areaIndex (4,5,8),true,(25493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 31, 310, 313, 19, 25],⟨areaIndex (0,2,7),true,(147171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 32, 311, 314, 48, 28],⟨areaIndex (2,4,7),true,(86023/500000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 33],⟨areaIndex (1,3,5),true,(18151/25000)⟩⟩, .regular ⟨.polynomial 32,[313, 16],⟨areaIndex (2,3,5),true,(364521/500000)⟩⟩,
   .regular ⟨.polynomial 33,[314, 20],⟨areaIndex (2,4,5),true,(701879/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 339, 327],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 18, 316],⟨areaIndex (0,2,8),true,(15287/40000)⟩⟩, .regular ⟨.polynomial 36,[36, 11, 312],⟨areaIndex (0,3,5),true,(5551/12500)⟩⟩,
   .regular ⟨.polynomial 39,[40, 328, 6],⟨areaIndex (1,2,4),true,(99721/250000)⟩⟩, .regular ⟨.polynomial 58,[41, 23, 319],⟨areaIndex (1,2,8),true,(339289/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(339289/1000000)⟩, ⟨areaIndex (1,2,4),true,(99721/250000)⟩, ⟨areaIndex (0,3,5),true,(5551/12500)⟩,
   ⟨areaIndex (0,2,8),true,(15287/40000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (2,4,5),true,(701879/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(364521/500000)⟩, ⟨areaIndex (1,3,5),true,(18151/25000)⟩, ⟨areaIndex (2,4,7),true,(86023/500000)⟩,
   ⟨areaIndex (0,2,7),true,(147171/1000000)⟩, ⟨areaIndex (4,5,8),true,(25493/250000)⟩, ⟨areaIndex (2,3,8),false,(521261/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[332, 330, 21],⟨areaIndex (1,3,4),true,(156963/500000)⟩⟩, .regular ⟨.polynomial 41,[37, 13, 11],⟨areaIndex (1,4,5),true,(481373/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[354, 7, 31, 3, 306],⟨areaIndex (1,2,5),true,(242631/1000000)⟩⟩, .regular ⟨.polynomial 55,[32, 323, 6, 326, 21],⟨areaIndex (0,2,7),true,(147783/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 330, 339, 332, 34],⟨areaIndex (1,2,3),true,(80657/500000)⟩⟩, .regular ⟨.polynomial 7,[10, 325, 42, 328, 23],⟨areaIndex (2,4,7),true,(43017/250000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 325, 8, 5, 298],⟨areaIndex (0,3,4),true,(5281/31250)⟩⟩, .regular ⟨.polynomial 48,[36, 322, 9, 39, 264],⟨areaIndex (0,5,8),true,(181533/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 323, 40, 327, 265],⟨areaIndex (4,5,8),true,(101983/1000000)⟩⟩, .regular ⟨.polynomial 57,[341, 3, 339, 47, 25],⟨areaIndex (1,2,7),true,(134927/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 325, 35, 42, 21],⟨areaIndex (1,5,8),true,(259467/1000000)⟩⟩, .regular ⟨.polynomial 49,[334, 47, 331, 9, 43, 341, 307],⟨areaIndex (5,7,8),true,(107307/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(107307/1000000)⟩, ⟨areaIndex (1,5,8),true,(259467/1000000)⟩, ⟨areaIndex (1,2,7),true,(134927/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(101983/1000000)⟩, ⟨areaIndex (0,5,8),true,(181533/1000000)⟩, ⟨areaIndex (0,3,4),true,(5281/31250)⟩,
   ⟨areaIndex (2,4,7),true,(43017/250000)⟩, ⟨areaIndex (1,2,3),true,(80657/500000)⟩, ⟨areaIndex (0,2,7),true,(147783/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(242631/1000000)⟩, ⟨areaIndex (1,4,5),true,(481373/1000000)⟩, ⟨areaIndex (1,3,4),true,(156963/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 13,[18, 36, 327, 2, 44, 344, 23],⟨areaIndex (1,5,7),true,(29197/125000)⟩⟩, .regular ⟨.polynomial 14,[6, 45, 330, 42, 354, 19, 303],⟨areaIndex (0,3,8),true,(172331/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 334, 329, 4, 39, 337, 34],⟨areaIndex (2,3,7),true,(208149/1000000)⟩⟩, .regular ⟨.polynomial 16,[363, 330, 356, 21, 18, 334, 316],⟨areaIndex (2,4,8),true,(177449/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[20, 7, 23, 357, 366, 333, 317],⟨areaIndex (1,4,8),true,(60667/500000)⟩⟩, .regular ⟨.polynomial 51,[13, 39, 337],⟨areaIndex (0,2,8),true,(382787/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 10, 333],⟨areaIndex (0,3,5),true,(27929/62500)⟩⟩, .regular ⟨.polynomial 21,[360, 11, 10],⟨areaIndex (0,4,5),true,(94129/250000)⟩⟩,
   .regular ⟨.polynomial 53,[343, 340, 8],⟨areaIndex (2,5,8),true,(293307/1000000)⟩⟩, .regular ⟨.polynomial 24,[336, 44, 9],⟨areaIndex (3,5,7),true,(329499/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[27],⟨areaIndex (2,4,9),false,(298121/1000000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(94129/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(94129/250000)⟩, ⟨areaIndex (2,4,9),false,(298121/1000000)⟩, ⟨areaIndex (3,5,7),true,(329499/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(293307/1000000)⟩, ⟨areaIndex (0,4,5),true,(94129/250000)⟩, ⟨areaIndex (0,3,5),true,(27929/62500)⟩,
   ⟨areaIndex (0,2,8),true,(382787/1000000)⟩, ⟨areaIndex (1,4,8),true,(60667/500000)⟩, ⟨areaIndex (2,4,8),true,(177449/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(208149/1000000)⟩, ⟨areaIndex (0,3,8),true,(172331/1000000)⟩, ⟨areaIndex (1,5,7),true,(29197/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[30],⟨areaIndex (3,4,5),false,(135479/500000)⟩⟩, .regular ⟨.polynomial 30,[30],⟨areaIndex (2,3,4),false,(298121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[331, 11, 370, 22, 367, 10, 343],⟨areaIndex (4,7,8),true,(51043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[327, 18, 19, 368, 31, 26, 34],⟨areaIndex (1,3,8),true,(88621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[328, 19, 20, 369, 45, 358, 15],⟨areaIndex (1,7,8),true,(56321/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[329, 20, 21, 370, 373, 50, 7],⟨areaIndex (3,7,8),true,(64759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[326, 24, 360, 20, 45, 12, 371],⟨areaIndex (0,7,8),true,(142569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[44, 351, 2, 21, 30, 359, 348],⟨areaIndex (3,4,7),true,(25589/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[324, 347, 21, 4, 324],⟨areaIndex (1,5,8),false,(542687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[325, 348, 22, 5, 28, 39],⟨areaIndex (2,3,8),true,(5523/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[326, 349, 23, 6, 31, 291],⟨areaIndex (2,5,8),false,(94863/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[292, 13, 358, 20, 9, 10],⟨areaIndex (3,4,7),false,(6533/25000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(6533/25000)⟩, ⟨areaIndex (2,5,8),false,(94863/200000)⟩, ⟨areaIndex (2,3,8),true,(5523/20000)⟩,
   ⟨areaIndex (1,5,8),false,(542687/1000000)⟩, ⟨areaIndex (3,4,7),true,(25589/200000)⟩, ⟨areaIndex (0,7,8),true,(142569/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(64759/500000)⟩, ⟨areaIndex (1,7,8),true,(56321/500000)⟩, ⟨areaIndex (1,3,8),true,(88621/250000)⟩,
   ⟨areaIndex (4,7,8),true,(51043/500000)⟩, ⟨areaIndex (2,3,4),false,(298121/1000000)⟩, ⟨areaIndex (3,4,5),false,(135479/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[293, 351, 15, 2, 388, 40, 386],⟨areaIndex (0,1,8),true,(8001/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[294, 352, 16, 3, 13, 18],⟨areaIndex (0,5,8),true,(183113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[295, 353, 17, 4, 335, 333],⟨areaIndex (1,2,8),false,(83731/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[296, 354, 18, 5, 36, 46],⟨areaIndex (1,5,8),true,(129833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[297, 355, 19, 6, 297],⟨areaIndex (2,3,8),false,(520693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[298, 356, 20, 7, 46, 360],⟨areaIndex (4,5,8),true,(51021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 30, 362, 365, 18, 24],⟨areaIndex (0,2,7),true,(74439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 31, 363, 366, 48, 27],⟨areaIndex (2,4,7),true,(172411/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 32],⟨areaIndex (1,3,5),true,(726799/1000000)⟩⟩, .regular ⟨.polynomial 32,[365, 15],⟨areaIndex (2,3,5),true,(91171/125000)⟩⟩,
   .regular ⟨.polynomial 33,[366, 19],⟨areaIndex (2,4,5),true,(43871/62500)⟩⟩, .regular ⟨.polynomial 35,[4, 16, 367],⟨areaIndex (0,2,8),true,(384447/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(384447/1000000)⟩, ⟨areaIndex (2,4,5),true,(43871/62500)⟩, ⟨areaIndex (2,3,5),true,(91171/125000)⟩,
   ⟨areaIndex (1,3,5),true,(726799/1000000)⟩, ⟨areaIndex (2,4,7),true,(172411/1000000)⟩, ⟨areaIndex (0,2,7),true,(74439/500000)⟩,
   ⟨areaIndex (4,5,8),true,(51021/500000)⟩, ⟨areaIndex (2,3,8),false,(520693/1000000)⟩, ⟨areaIndex (1,5,8),true,(129833/500000)⟩,
   ⟨areaIndex (1,2,8),false,(83731/125000)⟩, ⟨areaIndex (0,5,8),true,(183113/1000000)⟩, ⟨areaIndex (0,1,8),true,(8001/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[34, 10, 363],⟨areaIndex (0,3,5),true,(112111/250000)⟩⟩, .regular ⟨.polynomial 39,[39, 379, 5],⟨areaIndex (1,2,4),true,(200169/500000)⟩⟩,
   .regular ⟨.polynomial 58,[40, 21, 370],⟨areaIndex (1,2,8),true,(340569/1000000)⟩⟩, .regular ⟨.polynomial 40,[383, 381, 19],⟨areaIndex (1,3,4),true,(62789/200000)⟩⟩,
   .regular ⟨.polynomial 41,[35, 12, 10],⟨areaIndex (1,4,5),true,(241521/500000)⟩⟩, .regular ⟨.polynomial 4,[405, 6, 29, 3, 357],⟨areaIndex (1,2,5),true,(245031/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[30, 374, 6, 377, 19],⟨areaIndex (0,2,7),true,(149203/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 381, 390, 383, 32],⟨areaIndex (1,2,3),true,(161829/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 376, 40, 379, 21],⟨areaIndex (2,4,7),true,(86211/500000)⟩⟩, .regular ⟨.polynomial 46,[61, 376, 8, 5, 349],⟨areaIndex (0,3,4),true,(10649/62500)⟩⟩,
   .regular ⟨.polynomial 48,[34, 373, 9, 37, 315],⟨areaIndex (0,5,8),true,(22953/125000)⟩⟩, .regular ⟨.polynomial 10,[12, 374, 38, 378, 316],⟨areaIndex (4,5,8),true,(3189/31250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(3189/31250)⟩, ⟨areaIndex (0,5,8),true,(22953/125000)⟩, ⟨areaIndex (0,3,4),true,(10649/62500)⟩,
   ⟨areaIndex (2,4,7),true,(86211/500000)⟩, ⟨areaIndex (1,2,3),true,(161829/1000000)⟩, ⟨areaIndex (0,2,7),true,(149203/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(245031/1000000)⟩, ⟨areaIndex (1,4,5),true,(241521/500000)⟩, ⟨areaIndex (1,3,4),true,(62789/200000)⟩,
   ⟨areaIndex (1,2,8),true,(340569/1000000)⟩, ⟨areaIndex (1,2,4),true,(200169/500000)⟩, ⟨areaIndex (0,3,5),true,(112111/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 57,[392, 3, 390, 45, 24],⟨areaIndex (1,2,7),true,(135439/1000000)⟩⟩, .regular ⟨.polynomial 59,[10, 376, 33, 40, 20],⟨areaIndex (1,5,8),true,(260509/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[385, 45, 382, 9, 41, 392, 358],⟨areaIndex (5,7,8),true,(107599/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 34, 378, 2, 42, 395, 22],⟨areaIndex (1,5,7),true,(117181/500000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 43, 381, 40, 405, 18, 354],⟨areaIndex (0,3,8),true,(3467/20000)⟩⟩, .regular ⟨.polynomial 15,[20, 385, 380, 4, 37, 388, 32],⟨areaIndex (2,3,7),true,(208509/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[414, 381, 407, 20, 18, 385, 367],⟨areaIndex (2,4,8),true,(177723/1000000)⟩⟩, .regular ⟨.polynomial 18,[71, 7, 22, 408, 417, 384, 368],⟨areaIndex (1,4,8),true,(121437/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 37, 388],⟨areaIndex (0,2,8),true,(96193/250000)⟩⟩, .regular ⟨.polynomial 20,[4, 10, 384],⟨areaIndex (0,3,5),true,(224987/500000)⟩⟩,
   .regular ⟨.polynomial 21,[411, 11, 10],⟨areaIndex (0,4,5),true,(23667/62500)⟩⟩, .regular ⟨.polynomial 53,[394, 391, 8],⟨areaIndex (2,5,8),true,(293599/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(293599/1000000)⟩, ⟨areaIndex (0,4,5),true,(23667/62500)⟩, ⟨areaIndex (0,3,5),true,(224987/500000)⟩,
   ⟨areaIndex (0,2,8),true,(96193/250000)⟩, ⟨areaIndex (1,4,8),true,(121437/1000000)⟩, ⟨areaIndex (2,4,8),true,(177723/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(208509/1000000)⟩, ⟨areaIndex (0,3,8),true,(3467/20000)⟩, ⟨areaIndex (1,5,7),true,(117181/500000)⟩,
   ⟨areaIndex (5,7,8),true,(107599/1000000)⟩, ⟨areaIndex (1,5,8),true,(260509/1000000)⟩, ⟨areaIndex (1,2,7),true,(135439/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 24,[387, 42, 9],⟨areaIndex (3,5,7),true,(330117/1000000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (2,4,9),false,(18629/62500)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(23667/62500)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (3,4,5),false,(33829/125000)⟩⟩,
   .regular ⟨.polynomial 30,[29],⟨areaIndex (2,3,4),false,(18629/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[382, 11, 421, 22, 418, 10, 394],⟨areaIndex (4,7,8),true,(20423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[378, 18, 19, 419, 82, 26, 33],⟨areaIndex (1,3,8),true,(44327/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[379, 19, 20, 420, 96, 409, 15],⟨areaIndex (1,7,8),true,(56369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[380, 20, 21, 421, 424, 48, 7],⟨areaIndex (3,7,8),true,(12969/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[377, 24, 411, 20, 44, 12, 422],⟨areaIndex (0,7,8),true,(71433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[43, 402, 2, 21, 30, 410, 399],⟨areaIndex (3,4,7),true,(63977/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[375, 398, 21, 4, 375],⟨areaIndex (1,5,8),false,(108511/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(108511/200000)⟩, ⟨areaIndex (3,4,7),true,(63977/500000)⟩, ⟨areaIndex (0,7,8),true,(71433/500000)⟩,
   ⟨areaIndex (3,7,8),true,(12969/100000)⟩, ⟨areaIndex (1,7,8),true,(56369/500000)⟩, ⟨areaIndex (1,3,8),true,(44327/125000)⟩,
   ⟨areaIndex (4,7,8),true,(20423/200000)⟩, ⟨areaIndex (2,3,4),false,(18629/62500)⟩, ⟨areaIndex (3,4,5),false,(33829/125000)⟩,
   ⟨areaIndex (0,2,5),true,(23667/62500)⟩, ⟨areaIndex (2,4,9),false,(18629/62500)⟩, ⟨areaIndex (3,5,7),true,(330117/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[376, 399, 22, 5, 28, 38],⟨areaIndex (2,3,8),true,(69103/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[377, 400, 23, 6, 31, 342],⟨areaIndex (2,5,8),false,(29623/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[343, 13, 409, 20, 9, 10],⟨areaIndex (3,4,7),false,(65299/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[344, 402, 15, 2, 439, 91, 437],⟨areaIndex (0,1,8),true,(160087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[345, 403, 16, 3, 13, 18],⟨areaIndex (0,5,8),true,(36897/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[346, 404, 17, 4, 386, 384],⟨areaIndex (1,2,8),false,(669821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[347, 405, 18, 5, 347],⟨areaIndex (2,3,8),false,(520401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[348, 406, 19, 6, 44, 410],⟨areaIndex (4,5,8),true,(51039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 29, 412, 415, 17, 23],⟨areaIndex (0,2,7),true,(149799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 30, 413, 416, 46, 26],⟨areaIndex (2,4,7),true,(86301/500000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 31],⟨areaIndex (1,3,5),true,(727187/1000000)⟩⟩, .regular ⟨.polynomial 32,[415, 14],⟨areaIndex (2,3,5),true,(36477/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(36477/50000)⟩, ⟨areaIndex (1,3,5),true,(727187/1000000)⟩, ⟨areaIndex (2,4,7),true,(86301/500000)⟩,
   ⟨areaIndex (0,2,7),true,(149799/1000000)⟩, ⟨areaIndex (4,5,8),true,(51039/500000)⟩, ⟨areaIndex (2,3,8),false,(520401/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(669821/1000000)⟩, ⟨areaIndex (0,5,8),true,(36897/200000)⟩, ⟨areaIndex (0,1,8),true,(160087/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(65299/250000)⟩, ⟨areaIndex (2,5,8),false,(29623/62500)⟩, ⟨areaIndex (2,3,8),true,(69103/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 33,[416, 18],⟨areaIndex (2,4,5),true,(140393/200000)⟩⟩, .regular ⟨.polynomial 35,[4, 15, 417],⟨areaIndex (0,2,8),true,(77133/200000)⟩⟩,
   .regular ⟨.polynomial 36,[33, 9, 413],⟨areaIndex (0,3,5),true,(90167/200000)⟩⟩, .regular ⟨.polynomial 39,[38, 429, 5],⟨areaIndex (1,2,4),true,(401041/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[39, 20, 420],⟨areaIndex (1,2,8),true,(341177/1000000)⟩⟩, .regular ⟨.polynomial 40,[433, 431, 18],⟨areaIndex (1,3,4),true,(156977/500000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 40, 10],⟨areaIndex (1,4,5),true,(60503/125000)⟩⟩, .regular ⟨.polynomial 4,[455, 6, 28, 3, 407],⟨areaIndex (1,2,5),true,(49263/200000)⟩⟩,
   .regular ⟨.polynomial 55,[29, 424, 6, 427, 18],⟨areaIndex (0,2,7),true,(74987/500000)⟩⟩, .regular ⟨.polynomial 45,[5, 431, 440, 433, 31],⟨areaIndex (1,2,3),true,(162079/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 426, 39, 429, 20],⟨areaIndex (2,4,7),true,(2697/15625)⟩⟩, .regular ⟨.polynomial 46,[111, 426, 8, 5, 399],⟨areaIndex (0,3,4),true,(171147/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(171147/1000000)⟩, ⟨areaIndex (2,4,7),true,(2697/15625)⟩, ⟨areaIndex (1,2,3),true,(162079/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(74987/500000)⟩, ⟨areaIndex (1,2,5),true,(49263/200000)⟩, ⟨areaIndex (1,4,5),true,(60503/125000)⟩,
   ⟨areaIndex (1,3,4),true,(156977/500000)⟩, ⟨areaIndex (1,2,8),true,(341177/1000000)⟩, ⟨areaIndex (1,2,4),true,(401041/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(90167/200000)⟩, ⟨areaIndex (0,2,8),true,(77133/200000)⟩, ⟨areaIndex (2,4,5),true,(140393/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 48,[33, 423, 9, 36, 365],⟨areaIndex (0,5,8),true,(46191/250000)⟩⟩, .regular ⟨.polynomial 10,[12, 424, 37, 428, 366],⟨areaIndex (4,5,8),true,(319/3125)⟩⟩,
   .regular ⟨.polynomial 57,[442, 3, 440, 44, 23],⟨areaIndex (1,2,7),true,(67849/500000)⟩⟩, .regular ⟨.polynomial 59,[10, 426, 32, 39, 20],⟨areaIndex (1,5,8),true,(261037/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[435, 44, 432, 9, 40, 442, 408],⟨areaIndex (5,7,8),true,(26941/250000)⟩⟩, .regular ⟨.polynomial 13,[17, 33, 428, 2, 41, 445, 22],⟨areaIndex (1,5,7),true,(58691/250000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 42, 431, 39, 455, 18, 404],⟨areaIndex (0,3,8),true,(86953/500000)⟩⟩, .regular ⟨.polynomial 15,[20, 435, 430, 4, 36, 438, 31],⟨areaIndex (2,3,7),true,(208693/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[464, 431, 457, 20, 18, 435, 417],⟨areaIndex (2,4,8),true,(17787/100000)⟩⟩, .regular ⟨.polynomial 18,[121, 7, 22, 458, 467, 434, 418],⟨areaIndex (1,4,8),true,(7593/62500)⟩⟩,
   .regular ⟨.polynomial 51,[13, 36, 438],⟨areaIndex (0,2,8),true,(4823/12500)⟩⟩, .regular ⟨.polynomial 20,[4, 10, 434],⟨areaIndex (0,3,5),true,(45167/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(45167/100000)⟩, ⟨areaIndex (0,2,8),true,(4823/12500)⟩, ⟨areaIndex (1,4,8),true,(7593/62500)⟩,
   ⟨areaIndex (2,4,8),true,(17787/100000)⟩, ⟨areaIndex (2,3,7),true,(208693/1000000)⟩, ⟨areaIndex (0,3,8),true,(86953/500000)⟩,
   ⟨areaIndex (1,5,7),true,(58691/250000)⟩, ⟨areaIndex (5,7,8),true,(26941/250000)⟩, ⟨areaIndex (1,5,8),true,(261037/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(67849/500000)⟩, ⟨areaIndex (4,5,8),true,(319/3125)⟩, ⟨areaIndex (0,5,8),true,(46191/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[461, 11, 10],⟨areaIndex (0,4,5),true,(94961/250000)⟩⟩, .regular ⟨.polynomial 53,[444, 441, 8],⟨areaIndex (2,5,8),true,(73441/250000)⟩⟩,
   .regular ⟨.polynomial 24,[437, 41, 9],⟨areaIndex (3,5,7),true,(165227/500000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (2,4,9),false,(59607/200000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(94961/250000)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (3,4,5),false,(13523/50000)⟩⟩,
   .regular ⟨.polynomial 30,[29],⟨areaIndex (2,3,4),false,(59607/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[432, 11, 471, 22, 468, 10, 444],⟨areaIndex (4,7,8),true,(102131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[428, 18, 19, 469, 132, 26, 33],⟨areaIndex (1,3,8),true,(70937/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[429, 19, 20, 470, 146, 459, 15],⟨areaIndex (1,7,8),true,(112787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[430, 20, 21, 471, 474, 47, 7],⟨areaIndex (3,7,8),true,(16223/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[427, 24, 461, 20, 43, 12, 472],⟨areaIndex (0,7,8),true,(5721/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(5721/40000)⟩, ⟨areaIndex (3,7,8),true,(16223/125000)⟩, ⟨areaIndex (1,7,8),true,(112787/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(70937/200000)⟩, ⟨areaIndex (4,7,8),true,(102131/1000000)⟩, ⟨areaIndex (2,3,4),false,(59607/200000)⟩,
   ⟨areaIndex (3,4,5),false,(13523/50000)⟩, ⟨areaIndex (0,2,5),true,(94961/250000)⟩, ⟨areaIndex (2,4,9),false,(59607/200000)⟩,
   ⟨areaIndex (3,5,7),true,(165227/500000)⟩, ⟨areaIndex (2,5,8),true,(73441/250000)⟩, ⟨areaIndex (0,4,5),true,(94961/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[42, 452, 2, 21, 30, 460, 449],⟨areaIndex (3,4,7),true,(63979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[425, 448, 21, 4, 425],⟨areaIndex (1,5,8),false,(271243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[426, 449, 22, 5, 28, 38],⟨areaIndex (2,3,8),true,(69137/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[427, 450, 23, 6, 31, 392],⟨areaIndex (2,5,8),false,(94757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[393, 13, 459, 20, 9, 10],⟨areaIndex (3,4,7),false,(261131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[394, 452, 15, 2, 489, 141, 487],⟨areaIndex (0,1,8),true,(1281/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[395, 453, 16, 3, 13, 18],⟨areaIndex (0,5,8),true,(46309/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[396, 454, 17, 4, 436, 434],⟨areaIndex (1,2,8),false,(334903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[397, 455, 18, 5, 397],⟨areaIndex (2,3,8),false,(130059/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[398, 456, 19, 6, 44, 460],⟨areaIndex (4,5,8),true,(102097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 29, 462, 465, 17, 23],⟨areaIndex (0,2,7),true,(150297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 30, 463, 466, 46, 26],⟨areaIndex (2,4,7),true,(5397/31250)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(5397/31250)⟩, ⟨areaIndex (0,2,7),true,(150297/1000000)⟩, ⟨areaIndex (4,5,8),true,(102097/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(130059/250000)⟩, ⟨areaIndex (1,2,8),false,(334903/500000)⟩, ⟨areaIndex (0,5,8),true,(46309/250000)⟩,
   ⟨areaIndex (0,1,8),true,(1281/8000)⟩, ⟨areaIndex (3,4,7),false,(261131/1000000)⟩, ⟨areaIndex (2,5,8),false,(94757/200000)⟩,
   ⟨areaIndex (2,3,8),true,(69137/250000)⟩, ⟨areaIndex (1,5,8),false,(271243/500000)⟩, ⟨areaIndex (3,4,7),true,(63979/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 31,[14, 31],⟨areaIndex (1,3,5),true,(727401/1000000)⟩⟩, .regular ⟨.polynomial 32,[465, 14],⟨areaIndex (2,3,5),true,(364817/500000)⟩⟩,
   .regular ⟨.polynomial 33,[466, 18],⟨areaIndex (2,4,5),true,(701981/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 15, 467],⟨areaIndex (0,2,8),true,(193161/500000)⟩⟩,
   .regular ⟨.polynomial 36,[33, 9, 463],⟨areaIndex (0,3,5),true,(226071/500000)⟩⟩, .regular ⟨.polynomial 39,[38, 479, 5],⟨areaIndex (1,2,4),true,(200701/500000)⟩⟩,
   .regular ⟨.polynomial 58,[39, 20, 470],⟨areaIndex (1,2,8),true,(68297/200000)⟩⟩, .regular ⟨.polynomial 40,[483, 481, 18],⟨areaIndex (1,3,4),true,(156979/500000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 40, 10],⟨areaIndex (1,4,5),true,(242311/500000)⟩⟩, .regular ⟨.polynomial 4,[505, 6, 28, 3, 457],⟨areaIndex (1,2,5),true,(49401/200000)⟩⟩,
   .regular ⟨.polynomial 55,[29, 474, 6, 477, 18],⟨areaIndex (0,2,7),true,(150391/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 481, 490, 483, 31],⟨areaIndex (1,2,3),true,(5069/31250)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(5069/31250)⟩, ⟨areaIndex (0,2,7),true,(150391/1000000)⟩, ⟨areaIndex (1,2,5),true,(49401/200000)⟩,
   ⟨areaIndex (1,4,5),true,(242311/500000)⟩, ⟨areaIndex (1,3,4),true,(156979/500000)⟩, ⟨areaIndex (1,2,8),true,(68297/200000)⟩,
   ⟨areaIndex (1,2,4),true,(200701/500000)⟩, ⟨areaIndex (0,3,5),true,(226071/500000)⟩, ⟨areaIndex (0,2,8),true,(193161/500000)⟩,
   ⟨areaIndex (2,4,5),true,(701981/1000000)⟩, ⟨areaIndex (2,3,5),true,(364817/500000)⟩, ⟨areaIndex (1,3,5),true,(727401/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 7,[9, 476, 39, 479, 20],⟨areaIndex (2,4,7),true,(172707/1000000)⟩⟩, .regular ⟨.polynomial 46,[161, 476, 8, 5, 449],⟨areaIndex (0,3,4),true,(171563/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[33, 473, 9, 36, 415],⟨areaIndex (0,5,8),true,(185389/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 474, 37, 478, 416],⟨areaIndex (4,5,8),true,(102099/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[492, 3, 490, 44, 23],⟨areaIndex (1,2,7),true,(16979/125000)⟩⟩, .regular ⟨.polynomial 59,[10, 476, 32, 39, 20],⟨areaIndex (1,5,8),true,(261327/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[485, 44, 482, 9, 40, 492, 458],⟨areaIndex (5,7,8),true,(53931/500000)⟩⟩, .regular ⟨.polynomial 13,[17, 33, 478, 2, 41, 495, 22],⟨areaIndex (1,5,7),true,(234981/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 42, 481, 39, 505, 18, 454],⟨areaIndex (0,3,8),true,(174211/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 485, 480, 4, 36, 488, 31],⟨areaIndex (2,3,7),true,(208791/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[514, 481, 507, 20, 18, 485, 467],⟨areaIndex (2,4,8),true,(3559/20000)⟩⟩, .regular ⟨.polynomial 18,[171, 7, 22, 508, 517, 484, 468],⟨areaIndex (1,4,8),true,(60759/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(60759/500000)⟩, ⟨areaIndex (2,4,8),true,(3559/20000)⟩, ⟨areaIndex (2,3,7),true,(208791/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(174211/1000000)⟩, ⟨areaIndex (1,5,7),true,(234981/1000000)⟩, ⟨areaIndex (5,7,8),true,(53931/500000)⟩,
   ⟨areaIndex (1,5,8),true,(261327/1000000)⟩, ⟨areaIndex (1,2,7),true,(16979/125000)⟩, ⟨areaIndex (4,5,8),true,(102099/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(185389/1000000)⟩, ⟨areaIndex (0,3,4),true,(171563/1000000)⟩, ⟨areaIndex (2,4,7),true,(172707/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 51,[13, 36, 488],⟨areaIndex (0,2,8),true,(24151/62500)⟩⟩, .regular ⟨.polynomial 20,[4, 10, 484],⟨areaIndex (0,3,5),true,(2263/5000)⟩⟩,
   .regular ⟨.polynomial 21,[511, 11, 10],⟨areaIndex (0,4,5),true,(47561/125000)⟩⟩, .regular ⟨.polynomial 53,[494, 491, 8],⟨areaIndex (2,5,8),true,(146931/500000)⟩⟩,
   .regular ⟨.polynomial 24,[487, 41, 9],⟨areaIndex (3,5,7),true,(165323/500000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (0,2,5),true,(47561/125000)⟩⟩,
   .regular ⟨.polynomial 29,[28],⟨areaIndex (3,4,5),false,(135183/500000)⟩⟩, .regular ⟨.polynomial 30,[28],⟨areaIndex (2,3,4),false,(298019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[481, 10, 520, 21, 517, 9, 493],⟨areaIndex (4,7,8),true,(5107/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[477, 17, 18, 518, 181, 25, 32],⟨areaIndex (1,3,8),true,(354723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[478, 18, 19, 519, 195, 508, 14],⟨areaIndex (1,7,8),true,(112813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[479, 19, 20, 520, 523, 46, 6],⟨areaIndex (3,7,8),true,(32459/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(32459/250000)⟩, ⟨areaIndex (1,7,8),true,(112813/1000000)⟩, ⟨areaIndex (1,3,8),true,(354723/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(5107/50000)⟩, ⟨areaIndex (2,3,4),false,(298019/1000000)⟩, ⟨areaIndex (3,4,5),false,(135183/500000)⟩,
   ⟨areaIndex (0,2,5),true,(47561/125000)⟩, ⟨areaIndex (3,5,7),true,(165323/500000)⟩, ⟨areaIndex (2,5,8),true,(146931/500000)⟩,
   ⟨areaIndex (0,4,5),true,(47561/125000)⟩, ⟨areaIndex (0,3,5),true,(2263/5000)⟩, ⟨areaIndex (0,2,8),true,(24151/62500)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[476, 23, 510, 19, 42, 11, 521],⟨areaIndex (0,7,8),true,(143111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[41, 501, 2, 20, 29, 509, 498],⟨areaIndex (3,4,7),true,(127961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[474, 497, 20, 4, 26, 36],⟨areaIndex (2,3,8),true,(138311/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[475, 498, 21, 5, 29, 440],⟨areaIndex (2,5,8),false,(94737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[441, 11, 507, 18, 8, 9],⟨areaIndex (3,4,7),false,(32637/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[442, 500, 13, 2, 11, 15],⟨areaIndex (0,5,8),true,(185653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[443, 501, 14, 3, 443],⟨areaIndex (2,3,8),false,(260069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[444, 502, 15, 4, 40, 506],⟨areaIndex (4,5,8),true,(102109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[4, 25, 508, 511, 14, 19],⟨areaIndex (0,2,7),true,(18821/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 26, 509, 512, 42, 22],⟨areaIndex (2,4,7),true,(172759/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 27],⟨areaIndex (1,3,5),true,(29101/40000)⟩⟩, .regular ⟨.polynomial 32,[511, 11],⟨areaIndex (2,3,5),true,(364843/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(364843/500000)⟩, ⟨areaIndex (1,3,5),true,(29101/40000)⟩, ⟨areaIndex (2,4,7),true,(172759/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(18821/125000)⟩, ⟨areaIndex (4,5,8),true,(102109/1000000)⟩, ⟨areaIndex (2,3,8),false,(260069/500000)⟩,
   ⟨areaIndex (0,5,8),true,(185653/1000000)⟩, ⟨areaIndex (3,4,7),false,(32637/125000)⟩, ⟨areaIndex (2,5,8),false,(94737/200000)⟩,
   ⟨areaIndex (2,3,8),true,(138311/500000)⟩, ⟨areaIndex (3,4,7),true,(127961/1000000)⟩, ⟨areaIndex (0,7,8),true,(143111/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 33,[512, 15],⟨areaIndex (2,4,5),true,(70199/100000)⟩⟩, .regular ⟨.polynomial 35,[4, 12, 513],⟨areaIndex (0,2,8),true,(386679/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 8, 509],⟨areaIndex (0,3,5),true,(7076/15625)⟩⟩, .regular ⟨.polynomial 39,[34, 525, 5],⟨areaIndex (1,2,4),true,(401591/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[35, 17, 516],⟨areaIndex (1,2,8),true,(68329/200000)⟩⟩, .regular ⟨.polynomial 40,[529, 527, 15],⟨areaIndex (1,3,4),true,(313961/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 36, 10],⟨areaIndex (1,4,5),true,(242477/500000)⟩⟩, .regular ⟨.polynomial 4,[551, 6, 25, 3, 503],⟨areaIndex (1,2,5),true,(247381/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 520, 33, 523, 16],⟨areaIndex (2,4,7),true,(172761/1000000)⟩⟩, .regular ⟨.polynomial 48,[27, 516, 6, 29, 458],⟨areaIndex (0,5,8),true,(92869/500000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 517, 30, 521, 459],⟨areaIndex (4,5,8),true,(10211/100000)⟩⟩, .regular ⟨.polynomial 57,[535, 2, 533, 37, 18],⟨areaIndex (1,2,7),true,(27181/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(27181/200000)⟩, ⟨areaIndex (4,5,8),true,(10211/100000)⟩, ⟨areaIndex (0,5,8),true,(92869/500000)⟩,
   ⟨areaIndex (2,4,7),true,(172761/1000000)⟩, ⟨areaIndex (1,2,5),true,(247381/1000000)⟩, ⟨areaIndex (1,4,5),true,(242477/500000)⟩,
   ⟨areaIndex (1,3,4),true,(313961/1000000)⟩, ⟨areaIndex (1,2,8),true,(68329/200000)⟩, ⟨areaIndex (1,2,4),true,(401591/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(7076/15625)⟩, ⟨areaIndex (0,2,8),true,(386679/1000000)⟩, ⟨areaIndex (2,4,5),true,(70199/100000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 59,[7, 519, 26, 32, 17],⟨areaIndex (1,5,8),true,(261493/1000000)⟩⟩, .regular ⟨.polynomial 49,[528, 37, 525, 6, 33, 535, 501],⟨areaIndex (5,7,8),true,(107917/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[554, 521, 547, 14, 12, 525, 507],⟨areaIndex (2,4,8),true,(177993/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 537, 6],⟨areaIndex (1,2,4),true,(200833/500000)⟩⟩,
   .regular ⟨.polynomial 29,[16],⟨areaIndex (3,4,5),false,(135157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[509, 6, 7, 550, 213, 11, 18],⟨areaIndex (1,3,8),true,(70949/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[502, 525, 5, 0, 10, 467],⟨areaIndex (2,5,8),false,(473629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 5, 531, 534, 18, 4],⟨areaIndex (2,4,7),true,(17279/100000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(17279/100000)⟩, ⟨areaIndex (2,5,8),false,(473629/1000000)⟩, ⟨areaIndex (1,3,8),true,(70949/200000)⟩,
   ⟨areaIndex (3,4,5),false,(135157/500000)⟩, ⟨areaIndex (1,2,4),true,(200833/500000)⟩, ⟨areaIndex (2,4,8),true,(177993/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(107917/1000000)⟩, ⟨areaIndex (1,5,8),true,(261493/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(200833/500000)⟩, ⟨areaIndex (2,4,5),true,(70199/100000)⟩, ⟨areaIndex (2,4,7),true,(17279/100000)⟩,
   ⟨areaIndex (3,4,5),false,(135157/500000)⟩]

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
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmpStage1
