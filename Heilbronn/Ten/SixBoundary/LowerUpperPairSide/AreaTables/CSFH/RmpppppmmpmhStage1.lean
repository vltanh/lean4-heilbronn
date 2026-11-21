module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((756997/2000000),(318567/500000)), ((149637/1000000),(289437/500000)), ((311299/500000),(880739/1000000)), ((508511/1000000),(907/1000)), ((311299/500000),(880739/1000000)), ((723423/1000000),(1)), ((149637/1000000),(675709/1000000)), ((127201/1000000),(531419/1000000)), ((14253/40000),(787739/1000000)), ((120193/500000),(161213/250000)), ((149637/1000000),(57959/100000)), ((589679/1000000),(223271/250000)), ((389031/500000),(1)), ((127201/1000000),(552159/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (3,5,6) true, Bracket.fact (3,5,7) true, Bracket.fact (4,6,9) true,
   Bracket.fact (4,6,8) false, Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,3,6) false, Bracket.fact (0,6,9) true,
   Bracket.fact (0,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(400846484029/500000000000)⟩, ⟨areaIndex (3,5,9),false,(400219617/500000000)⟩, ⟨areaIndex (2,5,9),false,(360587544541/500000000000)⟩,
   ⟨areaIndex (2,4,5),false,(880739/1000000)⟩, ⟨areaIndex (2,3,9),false,(147148851099/500000000000)⟩, ⟨areaIndex (2,3,5),false,(471049193/500000000)⟩,
   ⟨areaIndex (1,8,9),false,(189861397373/250000000000)⟩, ⟨areaIndex (1,4,9),false,(790201887839/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(880739/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(2989917389/3906250000)⟩, ⟨areaIndex (1,3,5),false,(986083759/1000000000)⟩, ⟨areaIndex (1,3,4),false,(609857128929/1000000000000)⟩,
   ⟨areaIndex (0,5,9),false,(1243003/2000000)⟩, ⟨areaIndex (0,4,9),false,(337131603541/400000000000)⟩, ⟨areaIndex (0,4,5),false,(1094761219217/2000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(1243003/2000000)⟩, ⟨areaIndex (0,2,4),false,(880739/1000000)⟩, ⟨areaIndex (0,2,3),false,(437407755487/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(77120245491/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(119261/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(491787865503/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(661234249967/2000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(62592244513/500000000000)⟩, ⟨areaIndex (0,2,4),true,(311299/500000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(657304058117/2000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(31836254437/80000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (400846484029/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (400219617/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (360587544541/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (147148851099/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (471049193/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (189861397373/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (790201887839/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (880739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (2989917389/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (986083759/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (609857128929/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (1243003/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (337131603541/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1094761219217/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1243003/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880739/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (437407755487/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (77120245491/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119261/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (491787865503/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (661234249967/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (62592244513/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (311299/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (657304058117/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (31836254437/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,2,4,5,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 1 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 0 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 7 0 1 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (3,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (4,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 7 2 3 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 5 8 1 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 8 2 3 5 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,5,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((105741/100000),[(2,5,9)]), ((105741/100000),[(0,2,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 0 1 2 9 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 37, 24],⟨areaIndex (2,4,8),false,(694739/1000000)⟩⟩, .regular ⟨.polynomial 1,[68, 59, 65, 63, 19],⟨areaIndex (0,2,5),true,(27181/250000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 57, 0, 59, 16],⟨areaIndex (0,2,8),true,(124251/1000000)⟩⟩, .regular ⟨.polynomial 3,[69, 48, 68, 50, 14],⟨areaIndex (0,1,7),true,(110803/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 49, 51, 50, 15],⟨areaIndex (1,5,7),true,(90413/500000)⟩⟩, .regular ⟨.polynomial 5,[72, 45, 3, 56, 21],⟨areaIndex (1,2,5),true,(107723/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 41, 3, 45, 5],⟨areaIndex (0,2,7),true,(3999/40000)⟩⟩, .regular ⟨.polynomial 7,[1, 48, 57, 49, 9],⟨areaIndex (1,2,3),true,(103387/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 44, 49, 48, 13],⟨areaIndex (2,4,9),true,(103827/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 38, 56, 51, 19],⟨areaIndex (2,3,7),true,(5919/62500)⟩⟩,
   .regular ⟨.polynomial 10,[2, 37, 58, 51, 15],⟨areaIndex (1,3,9),true,(49563/500000)⟩⟩, .regular ⟨.polynomial 11,[53, 31, 47, 39, 12],⟨areaIndex (2,5,8),true,(113049/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(113049/1000000)⟩, ⟨areaIndex (1,3,9),true,(49563/500000)⟩, ⟨areaIndex (2,3,7),true,(5919/62500)⟩,
   ⟨areaIndex (2,4,9),true,(103827/1000000)⟩, ⟨areaIndex (1,2,3),true,(103387/1000000)⟩, ⟨areaIndex (0,2,7),true,(3999/40000)⟩,
   ⟨areaIndex (1,2,5),true,(107723/1000000)⟩, ⟨areaIndex (1,5,7),true,(90413/500000)⟩, ⟨areaIndex (0,1,7),true,(110803/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(124251/1000000)⟩, ⟨areaIndex (0,2,5),true,(27181/250000)⟩, ⟨areaIndex (2,4,8),false,(694739/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 68, 32, 73, 39, 69, 26],⟨areaIndex (3,8,9),true,(62421/500000)⟩⟩, .regular ⟨.polynomial 13,[62, 68, 46, 76, 61, 70, 21],⟨areaIndex (0,3,8),true,(56281/500000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 6, 49, 62, 2, 61, 23],⟨areaIndex (2,5,7),true,(110619/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 80, 67, 61, 69, 60, 22],⟨areaIndex (0,5,7),true,(64697/500000)⟩⟩,
   .regular ⟨.polynomial 16,[82, 41, 76, 61, 80, 48, 26],⟨areaIndex (0,4,7),true,(923/6250)⟩⟩, .regular ⟨.polynomial 17,[3, 72, 45],⟨areaIndex (0,3,5),true,(149281/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 70, 39],⟨areaIndex (0,5,9),true,(157697/500000)⟩⟩, .regular ⟨.polynomial 19,[9, 54, 45],⟨areaIndex (2,3,8),true,(4386/15625)⟩⟩,
   .regular ⟨.polynomial 20,[48, 7, 40],⟨areaIndex (3,5,9),true,(155421/500000)⟩⟩, .support 21 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [72, 32] ⟨areaIndex (1,2,3),true,(4507/40000)⟩,
   .regular ⟨.polynomial 22,[80],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(4507/40000)⟩,
   ⟨areaIndex (3,5,9),true,(155421/500000)⟩, ⟨areaIndex (2,3,8),true,(4386/15625)⟩, ⟨areaIndex (0,5,9),true,(157697/500000)⟩,
   ⟨areaIndex (0,3,5),true,(149281/500000)⟩, ⟨areaIndex (0,4,7),true,(923/6250)⟩, ⟨areaIndex (0,5,7),true,(64697/500000)⟩,
   ⟨areaIndex (2,5,7),true,(110619/1000000)⟩, ⟨areaIndex (0,3,8),true,(56281/500000)⟩, ⟨areaIndex (3,8,9),true,(62421/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[65],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[43, 16, 85, 19, 83, 64, 57],⟨areaIndex (4,7,8),true,(112773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[41, 51, 82, 84, 23, 72, 22],⟨areaIndex (1,7,8),true,(55473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[42, 52, 83, 85, 87, 60, 57],⟨areaIndex (3,7,8),true,(124601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[42, 52, 81, 12, 96, 80, 79],⟨areaIndex (1,2,7),true,(113523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,5, true⟩,[42, 51, 82, 14, 45, 31],⟨areaIndex (3,5,7),false,(10217/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,5, true⟩,[43, 52, 83, 15, 45, 31],⟨areaIndex (4,5,7),false,(25747/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[42, 61, 27, 79, 10, 74],⟨areaIndex (2,3,7),true,(24333/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[42, 4, 5, 80, 83, 74, 67],⟨areaIndex (2,7,9),true,(115599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[40, 53, 78, 6, 83, 65, 64],⟨areaIndex (3,4,7),true,(115777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 63, 23, 15, 102, 101, 99],⟨areaIndex (0,1,8),true,(131009/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(131009/1000000)⟩, ⟨areaIndex (3,4,7),true,(115777/1000000)⟩, ⟨areaIndex (2,7,9),true,(115599/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(24333/250000)⟩, ⟨areaIndex (4,5,7),false,(25747/40000)⟩, ⟨areaIndex (3,5,7),false,(10217/15625)⟩,
   ⟨areaIndex (1,2,7),true,(113523/1000000)⟩, ⟨areaIndex (3,7,8),true,(124601/1000000)⟩, ⟨areaIndex (1,7,8),true,(55473/500000)⟩,
   ⟨areaIndex (4,7,8),true,(112773/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 64, 24, 16, 12],⟨areaIndex (2,3,8),false,(700951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 65, 25, 17, 80, 40],⟨areaIndex (2,4,8),false,(10403/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[14, 66, 26, 18, 42, 40],⟨areaIndex (2,8,9),false,(594023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 10, 74, 6, 106, 105, 3],⟨areaIndex (0,1,7),true,(69369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[43, 65, 25, 79, 81, 70, 19],⟨areaIndex (3,7,9),true,(58001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[44, 65, 29, 79, 103, 18],⟨areaIndex (0,2,8),true,(21037/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[45, 66, 30, 80, 16, 17],⟨areaIndex (3,4,8),false,(266723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[46, 67, 31, 81, 84, 73, 22],⟨areaIndex (3,8,9),true,(162007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[6, 17, 79, 83, 106, 2],⟨areaIndex (0,2,7),true,(55237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 18, 80, 84, 85, 33],⟨areaIndex (2,5,7),true,(112731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[8, 19, 81, 85, 20, 3],⟨areaIndex (3,4,7),false,(257771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[8, 66, 13, 82, 24, 102, 28],⟨areaIndex (0,5,7),true,(156937/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(156937/1000000)⟩, ⟨areaIndex (3,4,7),false,(257771/1000000)⟩, ⟨areaIndex (2,5,7),true,(112731/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(55237/500000)⟩, ⟨areaIndex (3,8,9),true,(162007/1000000)⟩, ⟨areaIndex (3,4,8),false,(266723/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(21037/125000)⟩, ⟨areaIndex (3,7,9),true,(58001/500000)⟩, ⟨areaIndex (0,1,7),true,(69369/500000)⟩,
   ⟨areaIndex (2,8,9),false,(594023/1000000)⟩, ⟨areaIndex (2,4,8),false,(10403/15625)⟩, ⟨areaIndex (2,3,8),false,(700951/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[17, 70, 19, 76, 114, 112, 8],⟨areaIndex (0,1,8),true,(142877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[50, 69, 5, 77, 59, 38],⟨areaIndex (1,3,8),false,(745429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[51, 70, 6, 78, 26, 91],⟨areaIndex (2,3,8),false,(685433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[52, 71, 7, 79, 94, 54, 42],⟨areaIndex (2,4,8),false,(8127/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[53, 72, 8, 80, 56, 54],⟨areaIndex (2,8,9),false,(146947/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[21, 75, 26, 77, 115, 30, 8],⟨areaIndex (0,2,8),true,(213993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[22, 76, 27, 78, 29, 7],⟨areaIndex (3,4,8),false,(12741/50000)⟩⟩, .regular ⟨.polynomial 25,[27, 77],⟨areaIndex (1,3,5),true,(177699/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 108, 77],⟨areaIndex (0,5,9),true,(342937/1000000)⟩⟩, .regular ⟨.polynomial 27,[27, 102, 96],⟨areaIndex (1,2,4),true,(299523/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[105, 103, 23],⟨areaIndex (1,3,4),true,(301777/1000000)⟩⟩, .regular ⟨.polynomial 29,[98, 94, 32],⟨areaIndex (2,4,8),true,(298773/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(298773/1000000)⟩, ⟨areaIndex (1,3,4),true,(301777/1000000)⟩, ⟨areaIndex (1,2,4),true,(299523/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(342937/1000000)⟩, ⟨areaIndex (1,3,5),true,(177699/250000)⟩, ⟨areaIndex (3,4,8),false,(12741/50000)⟩,
   ⟨areaIndex (0,2,8),true,(213993/1000000)⟩, ⟨areaIndex (2,8,9),false,(146947/250000)⟩, ⟨areaIndex (2,4,8),false,(8127/12500)⟩,
   ⟨areaIndex (2,3,8),false,(685433/1000000)⟩, ⟨areaIndex (1,3,8),false,(745429/1000000)⟩, ⟨areaIndex (0,1,8),true,(142877/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 30,[14, 26, 81],⟨areaIndex (2,5,9),true,(32133/100000)⟩⟩, .regular ⟨.polynomial 31,[96, 27, 80],⟨areaIndex (2,8,9),true,(301599/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[90, 33, 84],⟨areaIndex (3,5,7),true,(310601/1000000)⟩⟩, .regular ⟨.polynomial 33,[91, 19, 83],⟨areaIndex (3,5,9),true,(348007/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[88, 37, 86],⟨areaIndex (4,5,7),true,(298773/1000000)⟩⟩, .regular ⟨.polynomial 5,[132, 105, 42, 7, 81],⟨areaIndex (1,2,5),true,(42041/250000)⟩⟩,
   .regular ⟨.polynomial 6,[128, 101, 12, 105, 14],⟨areaIndex (0,2,7),true,(119667/1000000)⟩⟩, .regular ⟨.polynomial 8,[110, 6, 108, 107, 43],⟨areaIndex (2,4,9),true,(113411/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[46, 5, 115, 110, 78],⟨areaIndex (2,3,7),true,(100943/1000000)⟩⟩, .regular ⟨.polynomial 11,[111, 89, 8, 97, 70],⟨areaIndex (2,5,8),true,(117967/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[117, 5, 115, 7, 23],⟨areaIndex (1,5,7),true,(219853/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 126, 104, 22, 15, 128, 79],⟨areaIndex (0,3,8),true,(122007/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(122007/1000000)⟩, ⟨areaIndex (1,5,7),true,(219853/1000000)⟩, ⟨areaIndex (2,5,8),true,(117967/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(100943/1000000)⟩, ⟨areaIndex (2,4,9),true,(113411/1000000)⟩, ⟨areaIndex (0,2,7),true,(119667/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(42041/250000)⟩, ⟨areaIndex (4,5,7),true,(298773/1000000)⟩, ⟨areaIndex (3,5,9),true,(348007/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(310601/1000000)⟩, ⟨areaIndex (2,8,9),true,(301599/1000000)⟩, ⟨areaIndex (2,5,9),true,(32133/100000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[94, 50, 107, 16, 2, 119, 22],⟨areaIndex (2,5,7),true,(58727/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 43, 12, 120, 114, 2, 49],⟨areaIndex (1,7,9),true,(12381/125000)⟩⟩,
   .regular ⟨.polynomial 16,[140, 9, 56, 119, 138, 39, 84],⟨areaIndex (0,4,7),true,(39913/250000)⟩⟩, .regular ⟨.polynomial 37,[16, 97, 120, 103, 122, 99, 28],⟨areaIndex (1,5,8),true,(87991/500000)⟩⟩,
   .regular ⟨.polynomial 38,[119, 97, 109, 42, 116, 35, 52],⟨areaIndex (4,7,9),true,(112841/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 132, 105],⟨areaIndex (0,3,5),true,(308007/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[88, 2, 106],⟨areaIndex (1,3,8),false,(358551/500000)⟩⟩, .support 21 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [21, 90] ⟨areaIndex (1,2,3),true,(120963/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[97, 11, 139, 13, 137, 20, 111],⟨areaIndex (4,7,8),true,(919/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[95, 105, 136, 138, 41, 126, 10],⟨areaIndex (1,7,8),true,(122323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[96, 106, 137, 139, 141, 47, 19],⟨areaIndex (3,7,8),true,(1673/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[96, 6, 135, 8, 150, 25, 133],⟨areaIndex (1,2,7),true,(28947/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(28947/250000)⟩, ⟨areaIndex (3,7,8),true,(1673/12500)⟩, ⟨areaIndex (1,7,8),true,(122323/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(919/8000)⟩, ⟨areaIndex (1,2,3),true,(120963/1000000)⟩, ⟨areaIndex (1,3,8),false,(358551/500000)⟩,
   ⟨areaIndex (0,3,5),true,(308007/1000000)⟩, ⟨areaIndex (4,7,9),true,(112841/1000000)⟩, ⟨areaIndex (1,5,8),true,(87991/500000)⟩,
   ⟨areaIndex (0,4,7),true,(39913/250000)⟩, ⟨areaIndex (1,7,9),true,(12381/125000)⟩, ⟨areaIndex (2,5,7),true,(58727/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[94, 21, 13, 131, 4, 126],⟨areaIndex (2,3,7),true,(51777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 2, 3, 132, 135, 126, 23],⟨areaIndex (2,7,9),true,(30013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[92, 105, 12, 4, 27, 117, 116],⟨areaIndex (3,4,7),true,(59283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[36, 4, 122, 2, 154, 153, 38],⟨areaIndex (0,1,7),true,(141911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[37, 5, 123, 3, 22, 32, 12],⟨areaIndex (1,5,7),true,(242969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[92, 24, 16, 128, 130, 119, 25],⟨areaIndex (3,7,9),true,(59963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[93, 114, 20, 30, 131, 120, 26],⟨areaIndex (3,8,9),true,(35901/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[39, 10, 126, 130, 65, 36],⟨areaIndex (3,4,7),false,(254909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[39, 111, 6, 127, 69, 147, 35],⟨areaIndex (0,5,7),true,(80987/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[62, 115, 10, 121, 159, 157, 5],⟨areaIndex (0,1,8),true,(4479/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[95, 114, 3, 122, 137, 97, 26],⟨areaIndex (2,4,8),false,(649047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[63, 117, 14, 119, 157, 72, 28],⟨areaIndex (0,2,8),true,(220767/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(220767/1000000)⟩, ⟨areaIndex (2,4,8),false,(649047/1000000)⟩, ⟨areaIndex (0,1,8),true,(4479/31250)⟩,
   ⟨areaIndex (0,5,7),true,(80987/500000)⟩, ⟨areaIndex (3,4,7),false,(254909/1000000)⟩, ⟨areaIndex (3,8,9),true,(35901/200000)⟩,
   ⟨areaIndex (3,7,9),true,(59963/500000)⟩, ⟨areaIndex (1,5,7),true,(242969/1000000)⟩, ⟨areaIndex (0,1,7),true,(141911/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(59283/500000)⟩, ⟨areaIndex (2,7,9),true,(30013/250000)⟩, ⟨areaIndex (2,3,7),true,(51777/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[64, 118, 15, 120, 71, 4],⟨areaIndex (3,4,8),false,(254407/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 119],⟨areaIndex (1,3,5),true,(722173/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 150, 119],⟨areaIndex (0,5,9),true,(173987/500000)⟩⟩, .regular ⟨.polynomial 27,[15, 144, 138],⟨areaIndex (1,2,4),true,(75447/250000)⟩⟩,
   .regular ⟨.polynomial 28,[147, 145, 13],⟨areaIndex (1,3,4),true,(152283/500000)⟩⟩, .regular ⟨.polynomial 40,[111, 148, 12],⟨areaIndex (3,5,7),false,(130023/200000)⟩⟩,
   .regular ⟨.polynomial 29,[141, 137, 21],⟨areaIndex (2,4,8),true,(2407/8000)⟩⟩, .regular ⟨.polynomial 30,[30, 17, 124],⟨areaIndex (2,5,9),true,(165253/500000)⟩⟩,
   .regular ⟨.polynomial 31,[139, 18, 123],⟨areaIndex (2,8,9),true,(76513/250000)⟩⟩, .regular ⟨.polynomial 32,[133, 22, 127],⟨areaIndex (3,5,7),true,(1999/6250)⟩⟩,
   .regular ⟨.polynomial 33,[134, 15, 126],⟨areaIndex (3,5,9),true,(73101/200000)⟩⟩, .regular ⟨.polynomial 34,[131, 26, 129],⟨areaIndex (4,5,7),true,(2407/8000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(2407/8000)⟩, ⟨areaIndex (3,5,9),true,(73101/200000)⟩, ⟨areaIndex (3,5,7),true,(1999/6250)⟩,
   ⟨areaIndex (2,8,9),true,(76513/250000)⟩, ⟨areaIndex (2,5,9),true,(165253/500000)⟩, ⟨areaIndex (2,4,8),true,(2407/8000)⟩,
   ⟨areaIndex (3,5,7),false,(130023/200000)⟩, ⟨areaIndex (1,3,4),true,(152283/500000)⟩, ⟨areaIndex (1,2,4),true,(75447/250000)⟩,
   ⟨areaIndex (0,5,9),true,(173987/500000)⟩, ⟨areaIndex (1,3,5),true,(722173/1000000)⟩, ⟨areaIndex (3,4,8),false,(254407/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 5,[175, 148, 85, 8, 124],⟨areaIndex (1,2,5),true,(168881/1000000)⟩⟩, .regular ⟨.polynomial 6,[171, 144, 13, 148, 14],⟨areaIndex (0,2,7),true,(120843/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[153, 6, 151, 150, 86],⟨areaIndex (2,4,9),true,(114617/1000000)⟩⟩, .regular ⟨.polynomial 9,[31, 5, 158, 153, 121],⟨areaIndex (2,3,7),true,(104687/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[154, 132, 8, 140, 113],⟨areaIndex (2,5,8),true,(119033/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 168, 146, 19, 15, 170, 121],⟨areaIndex (0,3,8),true,(123551/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[136, 34, 149, 16, 1, 161, 35],⟨areaIndex (2,5,7),true,(62391/500000)⟩⟩, .regular ⟨.polynomial 36,[8, 31, 11, 162, 156, 26, 91],⟨areaIndex (1,7,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 16,[182, 8, 38, 161, 180, 29, 126],⟨areaIndex (0,4,7),true,(32331/200000)⟩⟩, .regular ⟨.polynomial 41,[10, 14, 13, 148, 158, 141, 93],⟨areaIndex (4,8,9),true,(164671/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 140, 163, 146, 165, 142, 26],⟨areaIndex (1,5,8),true,(5593/31250)⟩⟩, .regular ⟨.polynomial 38,[162, 140, 152, 33, 159, 29, 95],⟨areaIndex (4,7,9),true,(1163/10000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(1163/10000)⟩, ⟨areaIndex (1,5,8),true,(5593/31250)⟩, ⟨areaIndex (4,8,9),true,(164671/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(32331/200000)⟩, ⟨areaIndex (1,7,9),true,(52731/500000)⟩, ⟨areaIndex (2,5,7),true,(62391/500000)⟩,
   ⟨areaIndex (0,3,8),true,(123551/1000000)⟩, ⟨areaIndex (2,5,8),true,(119033/1000000)⟩, ⟨areaIndex (2,3,7),true,(104687/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(114617/1000000)⟩, ⟨areaIndex (0,2,7),true,(120843/1000000)⟩, ⟨areaIndex (1,2,5),true,(168881/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[6, 175, 148],⟨areaIndex (0,3,5),true,(309551/1000000)⟩⟩, .regular ⟨.polynomial 39,[131, 2, 149],⟨areaIndex (1,3,8),false,(178527/250000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 36, 143],⟨areaIndex (2,5,9),true,(168917/500000)⟩⟩, .support 43 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (105741/100000)⟩ [0, 135] ⟨areaIndex (0,2,9),true,(139269/1000000)⟩,
   .support 21 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [24, 135] ⟨areaIndex (1,2,3),true,(60939/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[142, 13, 184, 15, 182, 22, 156],⟨areaIndex (4,7,8),true,(57549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[140, 150, 181, 183, 38, 171, 37],⟨areaIndex (1,7,8),true,(126789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[141, 151, 182, 184, 186, 40, 21],⟨areaIndex (3,7,8),true,(135883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[141, 8, 180, 11, 195, 28, 178],⟨areaIndex (1,2,7),true,(58019/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[139, 23, 40, 176, 4, 171],⟨areaIndex (2,3,7),true,(13123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 2, 3, 177, 180, 171, 25],⟨areaIndex (2,7,9),true,(60373/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[137, 150, 15, 4, 30, 162, 161],⟨areaIndex (3,4,7),true,(118907/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(118907/1000000)⟩, ⟨areaIndex (2,7,9),true,(60373/500000)⟩, ⟨areaIndex (2,3,7),true,(13123/125000)⟩,
   ⟨areaIndex (1,2,7),true,(58019/500000)⟩, ⟨areaIndex (3,7,8),true,(135883/1000000)⟩, ⟨areaIndex (1,7,8),true,(126789/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(57549/500000)⟩, ⟨areaIndex (1,2,3),true,(60939/500000)⟩, ⟨areaIndex (0,2,9),true,(139269/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(168917/500000)⟩, ⟨areaIndex (1,3,8),false,(178527/250000)⟩, ⟨areaIndex (0,3,5),true,(309551/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[81, 4, 167, 2, 199, 198, 38],⟨areaIndex (0,1,7),true,(35521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[82, 5, 168, 3, 24, 35, 14],⟨areaIndex (1,5,7),true,(122749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[137, 26, 19, 173, 175, 164, 27],⟨areaIndex (3,7,9),true,(60887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[138, 159, 22, 32, 176, 165, 28],⟨areaIndex (3,8,9),true,(46523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[41, 10, 171, 175, 110, 39],⟨areaIndex (3,4,7),false,(127381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[84, 156, 6, 172, 114, 192, 38],⟨areaIndex (0,5,7),true,(162771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[36, 160, 10, 166, 204, 202, 5],⟨areaIndex (0,1,8),true,(28729/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[140, 159, 3, 167, 182, 142, 28],⟨areaIndex (2,4,8),false,(648907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[108, 162, 14, 164, 115, 3],⟨areaIndex (3,4,8),false,(127193/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[141, 161, 23, 165, 203, 118, 17],⟨areaIndex (0,2,8),true,(112019/500000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 164],⟨areaIndex (1,3,5),true,(726639/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 195, 164],⟨areaIndex (0,5,9),true,(348771/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(348771/1000000)⟩, ⟨areaIndex (1,3,5),true,(726639/1000000)⟩, ⟨areaIndex (0,2,8),true,(112019/500000)⟩,
   ⟨areaIndex (3,4,8),false,(127193/500000)⟩, ⟨areaIndex (2,4,8),false,(648907/1000000)⟩, ⟨areaIndex (0,1,8),true,(28729/200000)⟩,
   ⟨areaIndex (0,5,7),true,(162771/1000000)⟩, ⟨areaIndex (3,4,7),false,(127381/500000)⟩, ⟨areaIndex (3,8,9),true,(46523/250000)⟩,
   ⟨areaIndex (3,7,9),true,(60887/500000)⟩, ⟨areaIndex (1,5,7),true,(122749/500000)⟩, ⟨areaIndex (0,1,7),true,(35521/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[15, 189, 183],⟨areaIndex (1,2,4),true,(151019/500000)⟩⟩, .regular ⟨.polynomial 28,[192, 190, 13],⟨areaIndex (1,3,4),true,(304907/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[156, 193, 12],⟨areaIndex (3,5,7),false,(323793/500000)⟩⟩, .regular ⟨.polynomial 29,[186, 182, 21],⟨areaIndex (2,4,8),true,(150549/500000)⟩⟩,
   .regular ⟨.polynomial 30,[33, 17, 169],⟨areaIndex (2,5,9),true,(10579/31250)⟩⟩, .regular ⟨.polynomial 31,[184, 18, 168],⟨areaIndex (2,8,9),true,(153373/500000)⟩⟩,
   .regular ⟨.polynomial 32,[178, 22, 172],⟨areaIndex (3,5,7),true,(321883/1000000)⟩⟩, .regular ⟨.polynomial 33,[179, 15, 171],⟨areaIndex (3,5,9),true,(93023/250000)⟩⟩,
   .regular ⟨.polynomial 34,[176, 26, 174],⟨areaIndex (4,5,7),true,(150549/500000)⟩⟩, .regular ⟨.polynomial 5,[220, 193, 130, 8, 169],⟨areaIndex (1,2,5),true,(168961/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[216, 189, 12, 193, 14],⟨areaIndex (0,2,7),true,(60669/500000)⟩⟩, .regular ⟨.polynomial 8,[198, 6, 196, 195, 131],⟨areaIndex (2,4,9),true,(14459/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(14459/125000)⟩, ⟨areaIndex (0,2,7),true,(60669/500000)⟩, ⟨areaIndex (1,2,5),true,(168961/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(150549/500000)⟩, ⟨areaIndex (3,5,9),true,(93023/250000)⟩, ⟨areaIndex (3,5,7),true,(321883/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(153373/500000)⟩, ⟨areaIndex (2,5,9),true,(10579/31250)⟩, ⟨areaIndex (2,4,8),true,(150549/500000)⟩,
   ⟨areaIndex (3,5,7),false,(323793/500000)⟩, ⟨areaIndex (1,3,4),true,(304907/1000000)⟩, ⟨areaIndex (1,2,4),true,(151019/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 9,[31, 5, 203, 198, 166],⟨areaIndex (2,3,7),true,(26309/250000)⟩⟩, .regular ⟨.polynomial 11,[199, 177, 8, 185, 158],⟨areaIndex (2,5,8),true,(23993/200000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 213, 191, 19, 15, 215, 166],⟨areaIndex (0,3,8),true,(31023/250000)⟩⟩, .regular ⟨.polynomial 14,[181, 34, 194, 16, 1, 206, 37],⟨areaIndex (2,5,7),true,(126127/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 31, 11, 207, 201, 26, 136],⟨areaIndex (1,7,9),true,(107487/1000000)⟩⟩, .regular ⟨.polynomial 16,[227, 8, 40, 206, 225, 29, 171],⟨areaIndex (0,4,7),true,(80961/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 14, 13, 193, 203, 186, 138],⟨areaIndex (4,8,9),true,(16777/100000)⟩⟩, .regular ⟨.polynomial 37,[17, 185, 208, 191, 210, 187, 26],⟨areaIndex (1,5,8),true,(179203/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[207, 185, 197, 33, 204, 29, 140],⟨areaIndex (4,7,9),true,(23557/200000)⟩⟩, .regular ⟨.polynomial 17,[6, 220, 193],⟨areaIndex (0,3,5),true,(77523/250000)⟩⟩,
   .regular ⟨.polynomial 39,[176, 2, 194],⟨areaIndex (1,3,8),false,(713881/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 36, 188],⟨areaIndex (2,5,9),true,(339873/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(339873/1000000)⟩, ⟨areaIndex (1,3,8),false,(713881/1000000)⟩, ⟨areaIndex (0,3,5),true,(77523/250000)⟩,
   ⟨areaIndex (4,7,9),true,(23557/200000)⟩, ⟨areaIndex (1,5,8),true,(179203/1000000)⟩, ⟨areaIndex (4,8,9),true,(16777/100000)⟩,
   ⟨areaIndex (0,4,7),true,(80961/500000)⟩, ⟨areaIndex (1,7,9),true,(107487/1000000)⟩, ⟨areaIndex (2,5,7),true,(126127/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(31023/250000)⟩, ⟨areaIndex (2,5,8),true,(23993/200000)⟩, ⟨areaIndex (2,3,7),true,(26309/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.support 43 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (105741/100000)⟩ [0, 180] ⟨areaIndex (0,2,9),true,(140109/1000000)⟩, .support 21 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [24, 180] ⟨areaIndex (1,2,3),true,(121979/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[187, 13, 229, 15, 227, 22, 201],⟨areaIndex (4,7,8),true,(57561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[185, 195, 226, 228, 38, 216, 37],⟨areaIndex (1,7,8),true,(7953/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[186, 196, 227, 229, 231, 40, 21],⟨areaIndex (3,7,8),true,(4259/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[186, 8, 225, 11, 240, 28, 223],⟨areaIndex (1,2,7),true,(23213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[184, 23, 40, 221, 4, 216],⟨areaIndex (2,3,7),true,(105269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 2, 3, 222, 225, 216, 25],⟨areaIndex (2,7,9),true,(24169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[182, 195, 15, 4, 30, 207, 206],⟨areaIndex (3,4,7),true,(118949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[126, 4, 212, 2, 244, 243, 38],⟨areaIndex (0,1,7),true,(71077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[127, 5, 213, 3, 24, 35, 14],⟨areaIndex (1,5,7),true,(1231/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[182, 26, 19, 218, 220, 209, 27],⟨areaIndex (3,7,9),true,(12247/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(12247/100000)⟩, ⟨areaIndex (1,5,7),true,(1231/5000)⟩, ⟨areaIndex (0,1,7),true,(71077/500000)⟩,
   ⟨areaIndex (3,4,7),true,(118949/1000000)⟩, ⟨areaIndex (2,7,9),true,(24169/200000)⟩, ⟨areaIndex (2,3,7),true,(105269/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(23213/200000)⟩, ⟨areaIndex (3,7,8),true,(4259/31250)⟩, ⟨areaIndex (1,7,8),true,(7953/62500)⟩,
   ⟨areaIndex (4,7,8),true,(57561/500000)⟩, ⟨areaIndex (1,2,3),true,(121979/1000000)⟩, ⟨areaIndex (0,2,9),true,(140109/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[183, 204, 22, 32, 221, 210, 28],⟨areaIndex (3,8,9),true,(188413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[41, 10, 216, 220, 155, 40],⟨areaIndex (3,4,7),false,(63687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[129, 201, 6, 217, 159, 237, 38],⟨areaIndex (0,5,7),true,(162897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[36, 205, 10, 211, 249, 247, 5],⟨areaIndex (0,1,8),true,(143853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[185, 204, 3, 212, 227, 187, 28],⟨areaIndex (2,4,8),false,(40549/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[153, 207, 14, 209, 160, 3],⟨areaIndex (3,4,8),false,(15899/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[186, 206, 23, 210, 248, 163, 17],⟨areaIndex (0,2,8),true,(45029/200000)⟩⟩, .regular ⟨.polynomial 25,[15, 209],⟨areaIndex (1,3,5),true,(363549/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 240, 209],⟨areaIndex (0,5,9),true,(348897/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 234, 228],⟨areaIndex (1,2,4),true,(60413/200000)⟩⟩,
   .regular ⟨.polynomial 28,[237, 235, 13],⟨areaIndex (1,3,4),true,(304949/1000000)⟩⟩, .regular ⟨.polynomial 29,[230, 226, 20],⟨areaIndex (2,4,8),true,(150561/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(150561/500000)⟩, ⟨areaIndex (1,3,4),true,(304949/1000000)⟩, ⟨areaIndex (1,2,4),true,(60413/200000)⟩,
   ⟨areaIndex (0,5,9),true,(348897/1000000)⟩, ⟨areaIndex (1,3,5),true,(363549/500000)⟩, ⟨areaIndex (0,2,8),true,(45029/200000)⟩,
   ⟨areaIndex (3,4,8),false,(15899/62500)⟩, ⟨areaIndex (2,4,8),false,(40549/62500)⟩, ⟨areaIndex (0,1,8),true,(143853/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(162897/1000000)⟩, ⟨areaIndex (3,4,7),false,(63687/250000)⟩, ⟨areaIndex (3,8,9),true,(188413/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[32, 16, 213],⟨areaIndex (2,5,9),true,(84993/250000)⟩⟩, .regular ⟨.polynomial 31,[228, 17, 212],⟨areaIndex (2,8,9),true,(61369/200000)⟩⟩,
   .regular ⟨.polynomial 32,[222, 21, 216],⟨areaIndex (3,5,7),true,(20143/62500)⟩⟩, .regular ⟨.polynomial 33,[223, 14, 215],⟨areaIndex (3,5,9),true,(374413/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[220, 25, 218],⟨areaIndex (4,5,7),true,(150561/500000)⟩⟩, .regular ⟨.polynomial 5,[264, 237, 174, 7, 213],⟨areaIndex (1,2,5),true,(168969/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[260, 233, 11, 237, 13],⟨areaIndex (0,2,7),true,(121519/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 4, 246, 241, 209],⟨areaIndex (2,3,7),true,(2633/25000)⟩⟩,
   .regular ⟨.polynomial 11,[242, 220, 7, 228, 201],⟨areaIndex (2,5,8),true,(120133/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 256, 234, 17, 13, 258, 209],⟨areaIndex (0,3,8),true,(62083/500000)⟩⟩,
   .regular ⟨.polynomial 14,[224, 32, 237, 14, 1, 249, 35],⟨areaIndex (2,5,7),true,(63131/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 29, 10, 250, 244, 24, 179],⟨areaIndex (1,7,9),true,(21603/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(21603/200000)⟩, ⟨areaIndex (2,5,7),true,(63131/500000)⟩, ⟨areaIndex (0,3,8),true,(62083/500000)⟩,
   ⟨areaIndex (2,5,8),true,(120133/1000000)⟩, ⟨areaIndex (2,3,7),true,(2633/25000)⟩, ⟨areaIndex (0,2,7),true,(121519/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(168969/1000000)⟩, ⟨areaIndex (4,5,7),true,(150561/500000)⟩, ⟨areaIndex (3,5,9),true,(374413/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(20143/62500)⟩, ⟨areaIndex (2,8,9),true,(61369/200000)⟩, ⟨areaIndex (2,5,9),true,(84993/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 16,[270, 7, 38, 249, 268, 27, 214],⟨areaIndex (0,4,7),true,(161987/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 227, 250, 233, 252, 229, 23],⟨areaIndex (1,5,8),true,(179229/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[249, 227, 239, 30, 246, 26, 182],⟨areaIndex (4,7,9),true,(14791/125000)⟩⟩, .regular ⟨.polynomial 17,[5, 262, 235],⟨areaIndex (0,3,5),true,(155083/500000)⟩⟩,
   .regular ⟨.polynomial 39,[218, 2, 236],⟨areaIndex (1,3,8),false,(142771/200000)⟩⟩, .support 21 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [19, 220] ⟨areaIndex (1,2,3),true,(12199/100000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[227, 10, 269, 11, 267, 18, 241],⟨areaIndex (4,7,8),true,(921/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[225, 235, 266, 268, 33, 256, 32],⟨areaIndex (1,7,8),true,(127379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[226, 236, 267, 269, 271, 35, 17],⟨areaIndex (3,7,8),true,(34091/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[226, 6, 265, 8, 280, 23, 263],⟨areaIndex (1,2,7),true,(29017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[224, 19, 35, 261, 4, 256],⟨areaIndex (2,3,7),true,(105323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[6, 2, 3, 262, 265, 256, 21],⟨areaIndex (2,7,9),true,(120859/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(120859/1000000)⟩, ⟨areaIndex (2,3,7),true,(105323/1000000)⟩, ⟨areaIndex (1,2,7),true,(29017/250000)⟩,
   ⟨areaIndex (3,7,8),true,(34091/250000)⟩, ⟨areaIndex (1,7,8),true,(127379/1000000)⟩, ⟨areaIndex (4,7,8),true,(921/8000)⟩,
   ⟨areaIndex (1,2,3),true,(12199/100000)⟩, ⟨areaIndex (1,3,8),false,(142771/200000)⟩, ⟨areaIndex (0,3,5),true,(155083/500000)⟩,
   ⟨areaIndex (4,7,9),true,(14791/125000)⟩, ⟨areaIndex (1,5,8),true,(179229/1000000)⟩, ⟨areaIndex (0,4,7),true,(161987/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[222, 235, 12, 4, 25, 247, 246],⟨areaIndex (3,4,7),true,(59477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[166, 4, 252, 2, 284, 283, 33],⟨areaIndex (0,1,7),true,(14219/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[167, 5, 253, 3, 20, 30, 12],⟨areaIndex (1,5,7),true,(3848/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[222, 22, 16, 258, 260, 249, 23],⟨areaIndex (3,7,9),true,(24543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[223, 244, 19, 28, 261, 250, 24],⟨areaIndex (3,8,9),true,(94607/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[36, 10, 256, 260, 195, 35],⟨areaIndex (3,4,7),false,(127369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[169, 241, 6, 257, 199, 277, 33],⟨areaIndex (0,5,7),true,(162917/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 245],⟨areaIndex (1,3,5),true,(727229/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 276, 245],⟨areaIndex (0,5,9),true,(348917/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 270, 264],⟨areaIndex (1,2,4),true,(75517/250000)⟩⟩,
   .regular ⟨.polynomial 28,[273, 271, 9],⟨areaIndex (1,3,4),true,(152477/500000)⟩⟩, .regular ⟨.polynomial 29,[266, 262, 16],⟨areaIndex (2,4,8),true,(2409/8000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(2409/8000)⟩, ⟨areaIndex (1,3,4),true,(152477/500000)⟩, ⟨areaIndex (1,2,4),true,(75517/250000)⟩,
   ⟨areaIndex (0,5,9),true,(348917/1000000)⟩, ⟨areaIndex (1,3,5),true,(727229/1000000)⟩, ⟨areaIndex (0,5,7),true,(162917/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(127369/500000)⟩, ⟨areaIndex (3,8,9),true,(94607/500000)⟩, ⟨areaIndex (3,7,9),true,(24543/200000)⟩,
   ⟨areaIndex (1,5,7),true,(3848/15625)⟩, ⟨areaIndex (0,1,7),true,(14219/100000)⟩, ⟨areaIndex (3,4,7),true,(59477/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[25, 12, 249],⟨areaIndex (2,5,9),true,(340121/1000000)⟩⟩, .regular ⟨.polynomial 31,[264, 13, 248],⟨areaIndex (2,8,9),true,(306859/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[258, 17, 252],⟨areaIndex (3,5,7),true,(80591/250000)⟩⟩, .regular ⟨.polynomial 33,[259, 10, 251],⟨areaIndex (3,5,9),true,(187607/500000)⟩⟩,
   .regular ⟨.polynomial 34,[256, 21, 254],⟨areaIndex (4,5,7),true,(2409/8000)⟩⟩, .regular ⟨.polynomial 11,[275, 253, 4, 261, 234],⟨areaIndex (2,5,8),true,(2403/20000)⟩⟩,
   .regular ⟨.polynomial 14,[256, 24, 269, 10, 0, 281, 25],⟨areaIndex (2,5,7),true,(126287/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 21, 6, 282, 276, 16, 211],⟨areaIndex (1,7,9),true,(54071/500000)⟩⟩,
   .regular ⟨.polynomial 16,[302, 3, 28, 281, 300, 19, 246],⟨areaIndex (0,4,7),true,(40499/250000)⟩⟩, .regular ⟨.polynomial 37,[10, 259, 282, 265, 284, 261, 15],⟨areaIndex (1,5,8),true,(179237/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[281, 259, 271, 22, 278, 18, 214],⟨areaIndex (4,7,9),true,(118517/1000000)⟩⟩, .regular ⟨.polynomial 39,[249, 1, 267],⟨areaIndex (1,3,8),false,(713847/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(713847/1000000)⟩, ⟨areaIndex (4,7,9),true,(118517/1000000)⟩, ⟨areaIndex (1,5,8),true,(179237/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(40499/250000)⟩, ⟨areaIndex (1,7,9),true,(54071/500000)⟩, ⟨areaIndex (2,5,7),true,(126287/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2403/20000)⟩, ⟨areaIndex (4,5,7),true,(2409/8000)⟩, ⟨areaIndex (3,5,9),true,(187607/500000)⟩,
   ⟨areaIndex (3,5,7),true,(80591/250000)⟩, ⟨areaIndex (2,8,9),true,(306859/1000000)⟩, ⟨areaIndex (2,5,9),true,(340121/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[5, 24, 261],⟨areaIndex (2,5,9),true,(170073/500000)⟩⟩, .support 21 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [15, 252] ⟨areaIndex (1,2,3),true,(121991/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[256, 266, 297, 299, 24, 287, 23],⟨areaIndex (1,7,8),true,(63699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[257, 267, 298, 300, 302, 26, 12],⟨areaIndex (3,7,8),true,(68189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[257, 5, 296, 7, 311, 18, 294],⟨areaIndex (1,2,7),true,(116069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 1, 2, 292, 295, 286, 15],⟨areaIndex (2,7,9),true,(120861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[252, 265, 10, 3, 19, 277, 276],⟨areaIndex (3,4,7),true,(23791/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[250, 271, 13, 19, 288, 277, 15],⟨areaIndex (3,8,9),true,(189489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[195, 267, 2, 283, 225, 303, 23],⟨areaIndex (0,5,7),true,(4073/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[250, 269, 1, 277, 291, 8],⟨areaIndex (2,5,8),true,(120153/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 272],⟨areaIndex (1,3,5),true,(45453/62500)⟩⟩, .regular ⟨.polynomial 26,[2, 303, 272],⟨areaIndex (0,5,9),true,(8723/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(8723/25000)⟩, ⟨areaIndex (1,3,5),true,(45453/62500)⟩, ⟨areaIndex (2,5,8),true,(120153/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(4073/25000)⟩, ⟨areaIndex (3,8,9),true,(189489/1000000)⟩, ⟨areaIndex (3,4,7),true,(23791/200000)⟩,
   ⟨areaIndex (2,7,9),true,(120861/1000000)⟩, ⟨areaIndex (1,2,7),true,(116069/1000000)⟩, ⟨areaIndex (3,7,8),true,(68189/500000)⟩,
   ⟨areaIndex (1,7,8),true,(63699/500000)⟩, ⟨areaIndex (1,2,3),true,(121991/1000000)⟩, ⟨areaIndex (2,5,9),true,(170073/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[7, 297, 291],⟨areaIndex (1,2,4),true,(302069/1000000)⟩⟩, .regular ⟨.polynomial 32,[281, 9, 275],⟨areaIndex (3,5,7),true,(161189/500000)⟩⟩,
   .regular ⟨.polynomial 33,[282, 6, 274],⟨areaIndex (3,5,9),true,(375489/1000000)⟩⟩, .regular ⟨.polynomial 14,[277, 13, 290, 4, 5, 302, 15],⟨areaIndex (2,5,7),true,(31573/250000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 10, 277],⟨areaIndex (2,5,9),true,(340153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[271, 281, 312, 314, 316, 10, 3],⟨areaIndex (3,7,8),true,(136381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[261, 282, 8, 30, 299, 288, 3],⟨areaIndex (3,8,9),true,(189583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[260, 279, 0, 287, 301, 2],⟨areaIndex (2,5,8),true,(60077/500000)⟩⟩,
   .regular ⟨.polynomial 32,[288, 2, 282],⟨areaIndex (3,5,7),true,(322381/1000000)⟩⟩, .regular ⟨.polynomial 33,[289, 2, 281],⟨areaIndex (3,5,9),true,(375583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[265, 286, 2, 34, 303, 292, 0],⟨areaIndex (3,8,9),true,(37923/200000)⟩⟩, .regular ⟨.polynomial 33,[291, 0, 283],⟨areaIndex (3,5,9),true,(75123/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(75123/200000)⟩, ⟨areaIndex (3,8,9),true,(37923/200000)⟩, ⟨areaIndex (3,5,9),true,(375583/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(322381/1000000)⟩, ⟨areaIndex (2,5,8),true,(60077/500000)⟩, ⟨areaIndex (3,8,9),true,(189583/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(136381/1000000)⟩, ⟨areaIndex (2,5,9),true,(340153/1000000)⟩, ⟨areaIndex (2,5,7),true,(31573/250000)⟩,
   ⟨areaIndex (3,5,9),true,(375489/1000000)⟩, ⟨areaIndex (3,5,7),true,(161189/500000)⟩, ⟨areaIndex (1,2,4),true,(302069/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[267, 288, 4, 36, 305, 294, 0],⟨areaIndex (3,8,9),true,(94813/500000)⟩⟩, .regular ⟨.polynomial 33,[293, 0, 285],⟨areaIndex (3,5,9),true,(187813/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(187813/500000)⟩, ⟨areaIndex (3,8,9),true,(94813/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(8723/25000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(302069/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,5,7),true,(322381/1000000)⟩, ⟨areaIndex (3,5,9),true,(187813/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhStage1
