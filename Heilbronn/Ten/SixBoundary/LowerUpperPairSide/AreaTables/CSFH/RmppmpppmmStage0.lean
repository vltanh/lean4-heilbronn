module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((148759/1000000),(341761/500000)), ((27313/250000),(201211/500000)), ((573301/1000000),(881577/1000000)), ((608481/1000000),(907/1000)), ((573301/1000000),(881577/1000000)), ((608481/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((330043/1000000),(788577/1000000)), ((120413/1000000),(275737/500000)), ((27313/250000),(561247/1000000)), ((5621/15625),(223627/250000)), ((2289/3125),(1)), ((120413/1000000),(141301/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(20286659/25000000)⟩, ⟨areaIndex (2,5,9),false,(187682754601/250000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(946683007/1000000000)⟩, ⟨areaIndex (1,5,9),false,(59531104213/62500000000)⟩, ⟨areaIndex (1,2,4),false,(30893/40000)⟩,
   ⟨areaIndex (0,4,5),false,(750434487057/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(851241/1000000)⟩, ⟨areaIndex (0,2,9),false,(307845086141/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,9),false,(83824440233/125000000000)⟩,
   ⟨areaIndex (0,1,4),false,(72993498391/100000000000)⟩, ⟨areaIndex (0,1,3),false,(193363615929/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(608481/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(51277734783/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(573301/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(206159041161/500000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(178283465191/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (20286659/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (187682754601/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (946683007/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (59531104213/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (30893/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (750434487057/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (851241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (307845086141/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (83824440233/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72993498391/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (193363615929/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (608481/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (51277734783/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (573301/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (206159041161/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (178283465191/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 7 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 0 4 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 1 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 2 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (4,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 8 0 1 7 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 8 2 3 5 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,2,7,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,2,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,3,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 28, 16],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[63, 52, 61, 57, 13],⟨areaIndex (0,2,5),true,(10859/100000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 40, 60, 42, 6],⟨areaIndex (0,1,3),true,(205473/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 38, 1, 47, 13],⟨areaIndex (1,2,5),true,(21541/200000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 31, 36, 35, 7],⟨areaIndex (2,4,9),true,(103077/1000000)⟩⟩, .regular ⟨.polynomial 5,[36, 31, 35, 33, 4],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 24, 58, 38, 9],⟨areaIndex (0,3,9),true,(148923/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 21, 34, 26, 7],⟨areaIndex (2,5,8),true,(13939/125000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 54, 26, 63, 40, 56, 9],⟨areaIndex (0,3,7),true,(26411/200000)⟩⟩, .regular ⟨.polynomial 9,[39, 54, 35, 58, 38, 55, 17],⟨areaIndex (4,7,8),true,(47459/500000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 5, 24, 46, 28, 39, 12],⟨areaIndex (3,8,9),true,(6979/62500)⟩⟩, .regular ⟨.polynomial 11,[64, 3, 32, 9, 61, 46, 13],⟨areaIndex (0,3,8),true,(49889/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(49889/500000)⟩, ⟨areaIndex (3,8,9),true,(6979/62500)⟩, ⟨areaIndex (4,7,8),true,(47459/500000)⟩,
   ⟨areaIndex (0,3,7),true,(26411/200000)⟩, ⟨areaIndex (2,5,8),true,(13939/125000)⟩, ⟨areaIndex (0,3,9),true,(148923/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,9),true,(103077/1000000)⟩, ⟨areaIndex (1,2,5),true,(21541/200000)⟩,
   ⟨areaIndex (0,1,3),true,(205473/1000000)⟩, ⟨areaIndex (0,2,5),true,(10859/100000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[27, 10, 58, 43, 61, 6, 13],⟨areaIndex (0,4,7),true,(135359/1000000)⟩⟩, .regular ⟨.polynomial 13,[54, 7, 35, 9, 52, 44, 16],⟨areaIndex (1,4,7),true,(96873/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 32, 38, 37, 9, 33, 17],⟨areaIndex (4,8,9),true,(119759/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 61, 67, 52, 75, 32, 28],⟨areaIndex (5,7,9),true,(29473/250000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 63, 35],⟨areaIndex (0,3,5),true,(142889/500000)⟩⟩, .regular ⟨.polynomial 17,[47, 43, 7],⟨areaIndex (2,4,8),true,(140459/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 43, 2],⟨areaIndex (2,5,9),true,(63223/200000)⟩⟩, .regular ⟨.polynomial 19,[38, 8, 33],⟨areaIndex (3,5,9),true,(4651/15625)⟩⟩,
   .regular ⟨.polynomial 20,[36, 5, 34],⟨areaIndex (4,5,9),true,(305759/1000000)⟩⟩, .regular ⟨.polynomial 21,[52],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,5,9),false,(694241/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (4,5,9),false,(136777/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(136777/200000)⟩, ⟨areaIndex (2,5,9),false,(694241/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (4,5,9),true,(305759/1000000)⟩, ⟨areaIndex (3,5,9),true,(4651/15625)⟩, ⟨areaIndex (2,5,9),true,(63223/200000)⟩,
   ⟨areaIndex (2,4,8),true,(140459/500000)⟩, ⟨areaIndex (0,3,5),true,(142889/500000)⟩, ⟨areaIndex (5,7,9),true,(29473/250000)⟩,
   ⟨areaIndex (4,8,9),true,(119759/1000000)⟩, ⟨areaIndex (1,4,7),true,(96873/1000000)⟩, ⟨areaIndex (0,4,7),true,(135359/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[68],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 24,[76],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 25,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[38, 64, 73, 86, 80, 68, 47],⟨areaIndex (3,4,7),true,(851/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[37, 58, 15, 83, 21, 60, 48],⟨areaIndex (3,7,9),true,(98899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[37, 54, 75, 84, 12, 64, 9],⟨areaIndex (3,5,7),true,(69847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[38, 55, 76, 85, 81, 61, 9],⟨areaIndex (4,5,7),true,(345727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[39, 56, 77, 86, 81, 13, 16],⟨areaIndex (4,7,8),true,(62713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[40, 57, 78, 87, 79, 24, 46],⟨areaIndex (5,7,8),true,(23949/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[40, 52, 80, 21, 79, 4, 17],⟨areaIndex (7,8,9),true,(48281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[40, 50, 81, 84, 25, 6, 4],⟨areaIndex (3,7,8),true,(69827/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[40, 65, 21, 78, 73, 67, 55],⟨areaIndex (3,7,9),true,(115397/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(115397/1000000)⟩, ⟨areaIndex (3,7,8),true,(69827/500000)⟩, ⟨areaIndex (7,8,9),true,(48281/500000)⟩,
   ⟨areaIndex (5,7,8),true,(23949/250000)⟩, ⟨areaIndex (4,7,8),true,(62713/500000)⟩, ⟨areaIndex (4,5,7),true,(345727/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(69847/200000)⟩, ⟨areaIndex (3,7,9),true,(98899/1000000)⟩, ⟨areaIndex (3,4,7),true,(851/8000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 55, 28, 69, 98, 33, 96],⟨areaIndex (0,1,8),true,(26707/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 56, 29, 70, 10],⟨areaIndex (2,3,8),false,(87811/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 57, 30, 71, 74, 40],⟨areaIndex (2,4,8),false,(334119/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 4, 65, 73, 74, 31],⟨areaIndex (2,5,7),true,(53319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[42, 9, 0, 70, 13, 63],⟨areaIndex (3,5,7),false,(172589/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[43, 57, 33, 23, 19, 18],⟨areaIndex (2,8,9),false,(114379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[44, 58, 34, 24, 74, 62, 22],⟨areaIndex (3,8,9),true,(19777/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 11, 69, 73, 74, 35],⟨areaIndex (2,5,7),true,(14013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[2, 10, 69, 70, 106, 7, 102],⟨areaIndex (0,1,7),true,(25099/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 12, 10, 64, 89, 20, 88],⟨areaIndex (1,2,8),true,(39109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[22, 60, 31, 62, 107, 106, 104],⟨areaIndex (0,1,8),true,(129891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[23, 61, 32, 63, 103, 21, 101],⟨areaIndex (0,2,8),true,(319021/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(319021/1000000)⟩, ⟨areaIndex (0,1,8),true,(129891/1000000)⟩, ⟨areaIndex (1,2,8),true,(39109/250000)⟩,
   ⟨areaIndex (0,1,7),true,(25099/200000)⟩, ⟨areaIndex (2,5,7),true,(14013/125000)⟩, ⟨areaIndex (3,8,9),true,(19777/125000)⟩,
   ⟨areaIndex (2,8,9),false,(114379/200000)⟩, ⟨areaIndex (3,5,7),false,(172589/250000)⟩, ⟨areaIndex (2,5,7),true,(53319/500000)⟩,
   ⟨areaIndex (2,4,8),false,(334119/500000)⟩, ⟨areaIndex (2,3,8),false,(87811/125000)⟩, ⟨areaIndex (0,1,8),true,(26707/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[24, 62, 33, 64, 50, 43],⟨areaIndex (2,4,8),false,(627793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[25, 63, 34, 65, 80, 30],⟨areaIndex (2,5,8),true,(137363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[26, 64, 35, 66, 28, 27],⟨areaIndex (2,8,9),false,(547037/1000000)⟩⟩, .regular ⟨.polynomial 26,[77, 18],⟨areaIndex (2,3,5),true,(347823/500000)⟩⟩,
   .regular ⟨.polynomial 27,[78, 19],⟨areaIndex (2,4,5),true,(347823/500000)⟩⟩, .regular ⟨.polynomial 28,[8, 99, 90],⟨areaIndex (0,1,9),true,(62299/200000)⟩⟩,
   .regular ⟨.polynomial 29,[88, 80, 19],⟨areaIndex (2,3,8),true,(162827/500000)⟩⟩, .regular ⟨.polynomial 30,[85, 81, 23],⟨areaIndex (2,4,8),true,(155713/500000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 81, 40],⟨areaIndex (2,5,9),true,(80749/250000)⟩⟩, .regular ⟨.polynomial 32,[76, 14, 71],⟨areaIndex (3,5,9),true,(43027/125000)⟩⟩,
   .regular ⟨.polynomial 33,[114, 84, 10, 88, 9],⟨areaIndex (0,2,7),true,(66093/500000)⟩⟩, .regular ⟨.polynomial 4,[95, 2, 91, 6, 32],⟨areaIndex (2,4,9),true,(227/2000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(227/2000)⟩, ⟨areaIndex (0,2,7),true,(66093/500000)⟩, ⟨areaIndex (3,5,9),true,(43027/125000)⟩,
   ⟨areaIndex (2,5,9),true,(80749/250000)⟩, ⟨areaIndex (2,4,8),true,(155713/500000)⟩, ⟨areaIndex (2,3,8),true,(162827/500000)⟩,
   ⟨areaIndex (0,1,9),true,(62299/200000)⟩, ⟨areaIndex (2,4,5),true,(347823/500000)⟩, ⟨areaIndex (2,3,5),true,(347823/500000)⟩,
   ⟨areaIndex (2,8,9),false,(547037/1000000)⟩, ⟨areaIndex (2,5,8),true,(137363/1000000)⟩, ⟨areaIndex (2,4,8),false,(627793/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[7, 86, 90, 10, 11],⟨areaIndex (2,5,7),true,(617/5000)⟩⟩, .regular ⟨.polynomial 34,[8, 75, 4, 77, 37],⟨areaIndex (2,5,8),true,(69261/500000)⟩⟩,
   .regular ⟨.polynomial 11,[115, 0, 83, 36, 112, 10, 64],⟨areaIndex (0,3,8),true,(121589/1000000)⟩⟩, .regular ⟨.polynomial 13,[104, 2, 35, 38, 102, 10, 36],⟨areaIndex (1,4,7),true,(7889/62500)⟩⟩,
   .regular ⟨.polynomial 35,[101, 16, 110, 18, 10, 90, 13],⟨areaIndex (0,1,7),true,(133787/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 9, 8, 86, 97, 81, 38],⟨areaIndex (4,8,9),true,(160843/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 112, 49, 91, 40, 30, 76],⟨areaIndex (5,7,9),true,(140219/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 113, 104],⟨areaIndex (0,1,9),true,(319787/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 114, 93],⟨areaIndex (0,2,9),true,(159093/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 116, 88],⟨areaIndex (0,3,5),true,(307589/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[113, 6, 100],⟨areaIndex (1,2,4),true,(9757/31250)⟩⟩, .regular ⟨.polynomial 18,[10, 96, 4],⟨areaIndex (2,5,9),true,(356619/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(356619/1000000)⟩, ⟨areaIndex (1,2,4),true,(9757/31250)⟩, ⟨areaIndex (0,3,5),true,(307589/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(159093/500000)⟩, ⟨areaIndex (0,1,9),true,(319787/1000000)⟩, ⟨areaIndex (5,7,9),true,(140219/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(160843/1000000)⟩, ⟨areaIndex (0,1,7),true,(133787/1000000)⟩, ⟨areaIndex (1,4,7),true,(7889/62500)⟩,
   ⟨areaIndex (0,3,8),true,(121589/1000000)⟩, ⟨areaIndex (2,5,8),true,(69261/500000)⟩, ⟨areaIndex (2,5,7),true,(617/5000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[88, 6, 86],⟨areaIndex (4,5,9),true,(346843/1000000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (2,4,9),false,(152177/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,5,9),false,(653157/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (4,5,9),false,(643381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[84, 101, 122, 17, 13, 21, 33],⟨areaIndex (3,7,8),true,(40069/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[85, 102, 123, 18, 128, 24, 4],⟨areaIndex (4,5,7),true,(356499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[86, 103, 124, 19, 128, 22, 12],⟨areaIndex (4,7,8),true,(70279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[87, 104, 125, 20, 126, 17, 93],⟨areaIndex (5,7,8),true,(24969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[87, 99, 127, 17, 126, 44, 13],⟨areaIndex (7,8,9),true,(102191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[83, 3, 20, 111, 113, 101, 23],⟨areaIndex (3,7,9),true,(119501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[84, 98, 20, 26, 8, 7],⟨areaIndex (2,8,9),false,(529447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[85, 99, 21, 27, 115, 103, 25],⟨areaIndex (3,8,9),true,(11359/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(11359/62500)⟩, ⟨areaIndex (2,8,9),false,(529447/1000000)⟩, ⟨areaIndex (3,7,9),true,(119501/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(102191/1000000)⟩, ⟨areaIndex (5,7,8),true,(24969/250000)⟩, ⟨areaIndex (4,7,8),true,(70279/500000)⟩,
   ⟨areaIndex (4,5,7),true,(356499/1000000)⟩, ⟨areaIndex (3,7,8),true,(40069/250000)⟩, ⟨areaIndex (4,5,9),false,(643381/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(653157/1000000)⟩, ⟨areaIndex (2,4,9),false,(152177/500000)⟩, ⟨areaIndex (4,5,9),true,(346843/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[35, 5, 110, 114, 31, 22],⟨areaIndex (2,5,7),true,(123571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[2, 4, 110, 111, 147, 38, 17],⟨areaIndex (0,1,7),true,(34829/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[10, 100, 20, 102, 142, 60, 17],⟨areaIndex (0,2,8),true,(65441/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[11, 101, 21, 103, 16, 62, 129],⟨areaIndex (1,2,8),true,(171187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[12, 102, 22, 104, 90, 28],⟨areaIndex (2,4,8),false,(610309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[13, 103, 23, 105, 36, 17],⟨areaIndex (2,5,8),true,(152103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[14, 104, 24, 106, 16, 15],⟨areaIndex (2,8,9),false,(20333/40000)⟩⟩, .regular ⟨.polynomial 26,[117, 11],⟨areaIndex (2,3,5),true,(349863/500000)⟩⟩,
   .regular ⟨.polynomial 27,[118, 12],⟨areaIndex (2,4,5),true,(349863/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 139, 130],⟨areaIndex (0,1,9),true,(81329/250000)⟩⟩,
   .regular ⟨.polynomial 29,[128, 120, 17],⟨areaIndex (2,3,8),true,(86569/250000)⟩⟩, .regular ⟨.polynomial 30,[125, 121, 16],⟨areaIndex (2,4,8),true,(163279/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(163279/500000)⟩, ⟨areaIndex (2,3,8),true,(86569/250000)⟩, ⟨areaIndex (0,1,9),true,(81329/250000)⟩,
   ⟨areaIndex (2,4,5),true,(349863/500000)⟩, ⟨areaIndex (2,3,5),true,(349863/500000)⟩, ⟨areaIndex (2,8,9),false,(20333/40000)⟩,
   ⟨areaIndex (2,5,8),true,(152103/1000000)⟩, ⟨areaIndex (2,4,8),false,(610309/1000000)⟩, ⟨areaIndex (1,2,8),true,(171187/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(65441/200000)⟩, ⟨areaIndex (0,1,7),true,(34829/250000)⟩, ⟨areaIndex (2,5,7),true,(123571/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[11, 121, 29],⟨areaIndex (2,5,9),true,(35679/100000)⟩⟩, .regular ⟨.polynomial 32,[116, 13, 111],⟨areaIndex (3,5,9),true,(5746/15625)⟩⟩,
   .regular ⟨.polynomial 33,[154, 124, 11, 128, 9],⟨areaIndex (0,2,7),true,(6861/50000)⟩⟩, .regular ⟨.polynomial 4,[135, 2, 131, 6, 72],⟨areaIndex (2,4,9),true,(118331/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 126, 130, 10, 11],⟨areaIndex (2,5,7),true,(129803/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 115, 4, 117, 25],⟨areaIndex (2,5,8),true,(76359/500000)⟩⟩,
   .regular ⟨.polynomial 11,[155, 0, 123, 76, 152, 10, 104],⟨areaIndex (0,3,8),true,(123943/1000000)⟩⟩, .regular ⟨.polynomial 13,[144, 2, 75, 78, 142, 10, 76],⟨areaIndex (1,4,7),true,(127793/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[141, 17, 150, 16, 10, 130, 13],⟨areaIndex (0,1,7),true,(1507/10000)⟩⟩, .regular ⟨.polynomial 36,[7, 9, 8, 126, 137, 121, 78],⟨areaIndex (4,8,9),true,(89261/500000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 152, 36, 131, 80, 24, 116],⟨areaIndex (5,7,9),true,(72127/500000)⟩⟩, .regular ⟨.polynomial 38,[2, 153, 144],⟨areaIndex (0,1,9),true,(3367/10000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(3367/10000)⟩, ⟨areaIndex (5,7,9),true,(72127/500000)⟩, ⟨areaIndex (4,8,9),true,(89261/500000)⟩,
   ⟨areaIndex (0,1,7),true,(1507/10000)⟩, ⟨areaIndex (1,4,7),true,(127793/1000000)⟩, ⟨areaIndex (0,3,8),true,(123943/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(76359/500000)⟩, ⟨areaIndex (2,5,7),true,(129803/1000000)⟩, ⟨areaIndex (2,4,9),true,(118331/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6861/50000)⟩, ⟨areaIndex (3,5,9),true,(5746/15625)⟩, ⟨areaIndex (2,5,9),true,(35679/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[9, 154, 133],⟨areaIndex (0,2,9),true,(16161/50000)⟩⟩, .regular ⟨.polynomial 16,[6, 156, 128],⟨areaIndex (0,3,5),true,(309943/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[153, 6, 140],⟨areaIndex (1,2,4),true,(313793/1000000)⟩⟩, .regular ⟨.polynomial 41,[84, 9, 130],⟨areaIndex (2,3,8),false,(330641/500000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 137, 5],⟨areaIndex (2,5,9),true,(367057/1000000)⟩⟩, .regular ⟨.polynomial 20,[129, 7, 127],⟨areaIndex (4,5,9),true,(182261/500000)⟩⟩,
   .regular ⟨.polynomial 21,[21],⟨areaIndex (2,4,9),false,(150137/500000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,5,9),false,(317739/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (4,5,9),false,(632943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[125, 142, 163, 18, 14, 22, 33],⟨areaIndex (3,7,8),true,(21301/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[126, 143, 164, 19, 169, 25, 4],⟨areaIndex (4,5,7),true,(361611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[127, 144, 165, 20, 169, 23, 13],⟨areaIndex (4,7,8),true,(147339/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(147339/1000000)⟩, ⟨areaIndex (4,5,7),true,(361611/1000000)⟩, ⟨areaIndex (3,7,8),true,(21301/125000)⟩,
   ⟨areaIndex (4,5,9),false,(632943/1000000)⟩, ⟨areaIndex (2,5,9),false,(317739/500000)⟩, ⟨areaIndex (2,4,9),false,(150137/500000)⟩,
   ⟨areaIndex (4,5,9),true,(182261/500000)⟩, ⟨areaIndex (2,5,9),true,(367057/1000000)⟩, ⟨areaIndex (2,3,8),false,(330641/500000)⟩,
   ⟨areaIndex (1,2,4),true,(313793/1000000)⟩, ⟨areaIndex (0,3,5),true,(309943/1000000)⟩, ⟨areaIndex (0,2,9),true,(16161/50000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[128, 145, 166, 21, 167, 18, 134],⟨areaIndex (5,7,8),true,(5101/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[9, 3, 147, 155, 95, 11, 168],⟨areaIndex (0,5,7),true,(2143/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[124, 3, 21, 152, 154, 142, 24],⟨areaIndex (3,7,9),true,(121983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[125, 139, 21, 27, 155, 143, 25],⟨areaIndex (3,8,9),true,(194771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[35, 4, 150, 154, 31, 22],⟨areaIndex (2,5,7),true,(16237/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[8, 139, 19, 141, 181, 99, 16],⟨areaIndex (0,2,8),true,(328739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[9, 140, 20, 142, 15, 101, 168],⟨areaIndex (1,2,8),true,(177903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[10, 141, 21, 143, 129, 27],⟨areaIndex (2,4,8),false,(302563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[11, 142, 22, 144, 35, 15],⟨areaIndex (2,5,8),true,(31349/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[12, 143, 23, 145, 14, 13],⟨areaIndex (2,8,9),false,(246427/500000)⟩⟩,
   .regular ⟨.polynomial 26,[156, 9],⟨areaIndex (2,3,5),true,(70187/100000)⟩⟩, .regular ⟨.polynomial 27,[157, 10],⟨areaIndex (2,4,5),true,(70187/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(70187/100000)⟩, ⟨areaIndex (2,3,5),true,(70187/100000)⟩, ⟨areaIndex (2,8,9),false,(246427/500000)⟩,
   ⟨areaIndex (2,5,8),true,(31349/200000)⟩, ⟨areaIndex (2,4,8),false,(302563/500000)⟩, ⟨areaIndex (1,2,8),true,(177903/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(328739/1000000)⟩, ⟨areaIndex (2,5,7),true,(16237/125000)⟩, ⟨areaIndex (3,8,9),true,(194771/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(121983/1000000)⟩, ⟨areaIndex (0,5,7),true,(2143/12500)⟩, ⟨areaIndex (5,7,8),true,(5101/50000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[166, 158, 14],⟨areaIndex (2,3,8),true,(44551/125000)⟩⟩, .regular ⟨.polynomial 30,[163, 159, 13],⟨areaIndex (2,4,8),true,(333339/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 159, 27],⟨areaIndex (2,5,9),true,(7343/20000)⟩⟩, .regular ⟨.polynomial 32,[154, 11, 149],⟨areaIndex (3,5,9),true,(380771/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[192, 162, 10, 166, 8],⟨areaIndex (0,2,7),true,(138631/1000000)⟩⟩, .regular ⟨.polynomial 4,[173, 2, 169, 5, 110],⟨areaIndex (2,4,9),true,(119903/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 164, 168, 9, 10],⟨areaIndex (2,5,7),true,(131957/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 159, 1, 162, 22],⟨areaIndex (2,3,4),true,(24149/200000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 154, 5, 156, 23],⟨areaIndex (2,5,8),true,(157073/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 187, 5, 4, 173, 19, 25],⟨areaIndex (0,3,7),true,(210871/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[195, 1, 163, 116, 192, 11, 144],⟨areaIndex (0,3,8),true,(3119/25000)⟩⟩, .regular ⟨.polynomial 13,[184, 4, 115, 118, 182, 11, 116],⟨areaIndex (1,4,7),true,(321/2500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(321/2500)⟩, ⟨areaIndex (0,3,8),true,(3119/25000)⟩, ⟨areaIndex (0,3,7),true,(210871/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(157073/1000000)⟩, ⟨areaIndex (2,3,4),true,(24149/200000)⟩, ⟨areaIndex (2,5,7),true,(131957/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(119903/1000000)⟩, ⟨areaIndex (0,2,7),true,(138631/1000000)⟩, ⟨areaIndex (3,5,9),true,(380771/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(7343/20000)⟩, ⟨areaIndex (2,4,8),true,(333339/1000000)⟩, ⟨areaIndex (2,3,8),true,(44551/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[181, 18, 190, 17, 36, 170, 14],⟨areaIndex (0,1,7),true,(31827/200000)⟩⟩, .regular ⟨.polynomial 36,[9, 11, 10, 166, 177, 161, 118],⟨areaIndex (4,8,9),true,(93561/500000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 192, 36, 171, 120, 23, 156],⟨areaIndex (5,7,9),true,(29103/200000)⟩⟩, .regular ⟨.polynomial 38,[2, 193, 184],⟨areaIndex (0,1,9),true,(69027/200000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 194, 173],⟨areaIndex (0,2,9),true,(324631/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 196, 168],⟨areaIndex (0,3,5),true,(7769/25000)⟩⟩,
   .regular ⟨.polynomial 40,[193, 6, 180],⟨areaIndex (1,2,4),true,(393/1250)⟩⟩, .regular ⟨.polynomial 41,[124, 10, 170],⟨areaIndex (2,3,8),false,(656927/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 177, 5],⟨areaIndex (2,5,9),true,(46309/125000)⟩⟩, .regular ⟨.polynomial 20,[169, 7, 167],⟨areaIndex (4,5,9),true,(186561/500000)⟩⟩,
   .regular ⟨.polynomial 21,[22],⟨areaIndex (2,4,9),false,(29813/100000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,5,9),false,(313439/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(313439/500000)⟩, ⟨areaIndex (2,4,9),false,(29813/100000)⟩, ⟨areaIndex (4,5,9),true,(186561/500000)⟩,
   ⟨areaIndex (2,5,9),true,(46309/125000)⟩, ⟨areaIndex (2,3,8),false,(656927/1000000)⟩, ⟨areaIndex (1,2,4),true,(393/1250)⟩,
   ⟨areaIndex (0,3,5),true,(7769/25000)⟩, ⟨areaIndex (0,2,9),true,(324631/1000000)⟩, ⟨areaIndex (0,1,9),true,(69027/200000)⟩,
   ⟨areaIndex (5,7,9),true,(29103/200000)⟩, ⟨areaIndex (4,8,9),true,(93561/500000)⟩, ⟨areaIndex (0,1,7),true,(31827/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[3],⟨areaIndex (4,5,9),false,(78691/125000)⟩⟩, .regular ⟨.polynomial 43,[17],⟨areaIndex (2,4,5),false,(175851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[168, 192, 16, 21, 208, 24, 179],⟨areaIndex (4,7,8),true,(37639/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[167, 184, 205, 22, 16, 26, 35],⟨areaIndex (3,7,8),true,(87757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[168, 185, 206, 23, 211, 28, 6],⟨areaIndex (4,5,7),true,(364067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[169, 186, 207, 24, 208, 20, 175],⟨areaIndex (5,7,8),true,(51339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[10, 2, 188, 196, 136, 12, 209],⟨areaIndex (0,5,7),true,(86761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 2, 24, 193, 195, 183, 27],⟨areaIndex (3,7,9),true,(123437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[6, 180, 23, 30, 196, 184, 28],⟨areaIndex (3,8,9),true,(101049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[37, 6, 191, 195, 33, 24],⟨areaIndex (2,5,7),true,(16501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[9, 180, 20, 182, 222, 140, 17],⟨areaIndex (0,2,8),true,(164609/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[10, 181, 21, 183, 16, 142, 209],⟨areaIndex (1,2,8),true,(90497/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(90497/500000)⟩, ⟨areaIndex (0,2,8),true,(164609/500000)⟩, ⟨areaIndex (2,5,7),true,(16501/125000)⟩,
   ⟨areaIndex (3,8,9),true,(101049/500000)⟩, ⟨areaIndex (3,7,9),true,(123437/1000000)⟩, ⟨areaIndex (0,5,7),true,(86761/500000)⟩,
   ⟨areaIndex (5,7,8),true,(51339/500000)⟩, ⟨areaIndex (4,5,7),true,(364067/1000000)⟩, ⟨areaIndex (3,7,8),true,(87757/500000)⟩,
   ⟨areaIndex (4,7,8),true,(37639/250000)⟩, ⟨areaIndex (2,4,5),false,(175851/200000)⟩, ⟨areaIndex (4,5,9),false,(78691/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 182, 22, 184, 10, 30],⟨areaIndex (2,4,8),false,(300879/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[12, 183, 23, 185, 37, 16],⟨areaIndex (2,5,8),true,(9901/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[13, 184, 24, 186, 15, 14],⟨areaIndex (2,8,9),false,(60713/125000)⟩⟩, .regular ⟨.polynomial 26,[197, 9],⟨areaIndex (2,3,5),true,(10977/15625)⟩⟩,
   .regular ⟨.polynomial 27,[198, 10],⟨areaIndex (2,4,5),true,(10977/15625)⟩⟩, .regular ⟨.polynomial 29,[207, 199, 13],⟨areaIndex (2,3,8),true,(180757/500000)⟩⟩,
   .regular ⟨.polynomial 30,[204, 200, 15],⟨areaIndex (2,4,8),true,(84139/250000)⟩⟩, .regular ⟨.polynomial 31,[9, 200, 28],⟨areaIndex (2,5,9),true,(370523/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[195, 11, 190],⟨areaIndex (3,5,9),true,(194049/500000)⟩⟩, .regular ⟨.polynomial 33,[233, 203, 10, 207, 8],⟨areaIndex (0,2,7),true,(139481/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 2, 210, 5, 151],⟨areaIndex (2,4,9),true,(1517/12500)⟩⟩, .regular ⟨.polynomial 5,[6, 205, 209, 9, 10],⟨areaIndex (2,5,7),true,(2079/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(2079/15625)⟩, ⟨areaIndex (2,4,9),true,(1517/12500)⟩, ⟨areaIndex (0,2,7),true,(139481/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(194049/500000)⟩, ⟨areaIndex (2,5,9),true,(370523/1000000)⟩, ⟨areaIndex (2,4,8),true,(84139/250000)⟩,
   ⟨areaIndex (2,3,8),true,(180757/500000)⟩, ⟨areaIndex (2,4,5),true,(10977/15625)⟩, ⟨areaIndex (2,3,5),true,(10977/15625)⟩,
   ⟨areaIndex (2,8,9),false,(60713/125000)⟩, ⟨areaIndex (2,5,8),true,(9901/62500)⟩, ⟨areaIndex (2,4,8),false,(300879/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[7, 200, 1, 203, 23],⟨areaIndex (2,3,4),true,(7607/62500)⟩⟩, .regular ⟨.polynomial 34,[8, 195, 5, 197, 24],⟨areaIndex (2,5,8),true,(158521/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 228, 5, 4, 214, 19, 26],⟨areaIndex (0,3,7),true,(216317/1000000)⟩⟩, .regular ⟨.polynomial 11,[236, 1, 204, 157, 233, 11, 25],⟨areaIndex (0,3,8),true,(25071/200000)⟩⟩,
   .regular ⟨.polynomial 13,[225, 4, 156, 159, 223, 11, 157],⟨areaIndex (1,4,7),true,(25733/200000)⟩⟩, .regular ⟨.polynomial 35,[222, 18, 231, 17, 37, 211, 14],⟨areaIndex (0,1,7),true,(163777/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 11, 10, 207, 218, 202, 159],⟨areaIndex (4,8,9),true,(191537/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 233, 37, 212, 161, 23, 197],⟨areaIndex (5,7,9),true,(36533/250000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 234, 225],⟨areaIndex (0,1,9),true,(349777/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 235, 214],⟨areaIndex (0,2,9),true,(325481/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 237, 209],⟨areaIndex (0,3,5),true,(62271/200000)⟩⟩, .regular ⟨.polynomial 40,[234, 6, 221],⟨areaIndex (1,2,4),true,(62933/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(62933/200000)⟩, ⟨areaIndex (0,3,5),true,(62271/200000)⟩, ⟨areaIndex (0,2,9),true,(325481/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(349777/1000000)⟩, ⟨areaIndex (5,7,9),true,(36533/250000)⟩, ⟨areaIndex (4,8,9),true,(191537/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(163777/1000000)⟩, ⟨areaIndex (1,4,7),true,(25733/200000)⟩, ⟨areaIndex (0,3,8),true,(25071/200000)⟩,
   ⟨areaIndex (0,3,7),true,(216317/1000000)⟩, ⟨areaIndex (2,5,8),true,(158521/1000000)⟩, ⟨areaIndex (2,3,4),true,(7607/62500)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[165, 10, 211],⟨areaIndex (2,3,8),false,(655479/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 218, 5],⟨areaIndex (2,5,9),true,(93047/250000)⟩⟩,
   .regular ⟨.polynomial 20,[210, 7, 208],⟨areaIndex (4,5,9),true,(377537/1000000)⟩⟩, .regular ⟨.polynomial 21,[22],⟨areaIndex (2,4,9),false,(4648/15625)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,5,9),false,(622463/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (4,5,9),false,(156953/250000)⟩⟩,
   .regular ⟨.polynomial 43,[17],⟨areaIndex (2,4,5),false,(54893/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[209, 233, 16, 21, 249, 24, 220],⟨areaIndex (4,7,8),true,(152833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[208, 225, 246, 22, 16, 26, 35],⟨areaIndex (3,7,8),true,(44603/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[209, 226, 247, 23, 252, 28, 6],⟨areaIndex (4,5,7),true,(22831/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[210, 227, 248, 24, 249, 20, 216],⟨areaIndex (5,7,8),true,(6431/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[10, 2, 229, 237, 177, 12, 250],⟨areaIndex (0,5,7),true,(87303/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(87303/500000)⟩, ⟨areaIndex (5,7,8),true,(6431/62500)⟩, ⟨areaIndex (4,5,7),true,(22831/62500)⟩,
   ⟨areaIndex (3,7,8),true,(44603/250000)⟩, ⟨areaIndex (4,7,8),true,(152833/1000000)⟩, ⟨areaIndex (2,4,5),false,(54893/62500)⟩,
   ⟨areaIndex (4,5,9),false,(156953/250000)⟩, ⟨areaIndex (2,5,9),false,(622463/1000000)⟩, ⟨areaIndex (2,4,9),false,(4648/15625)⟩,
   ⟨areaIndex (4,5,9),true,(377537/1000000)⟩, ⟨areaIndex (2,5,9),true,(93047/250000)⟩, ⟨areaIndex (2,3,8),false,(655479/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 2, 24, 234, 236, 224, 27],⟨areaIndex (3,7,9),true,(124247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[6, 221, 23, 30, 237, 225, 28],⟨areaIndex (3,8,9),true,(644/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[37, 6, 232, 236, 33, 24],⟨areaIndex (2,5,7),true,(8317/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[9, 221, 20, 223, 263, 181, 17],⟨areaIndex (0,2,8),true,(329481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[10, 222, 21, 224, 16, 183, 250],⟨areaIndex (1,2,8),true,(91291/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 223, 22, 225, 10, 30],⟨areaIndex (2,4,8),false,(600103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[12, 224, 23, 226, 37, 16],⟨areaIndex (2,5,8),true,(159201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[13, 225, 24, 227, 15, 14],⟨areaIndex (2,8,9),false,(241057/500000)⟩⟩,
   .regular ⟨.polynomial 26,[238, 9],⟨areaIndex (2,3,5),true,(351373/500000)⟩⟩, .regular ⟨.polynomial 27,[239, 10],⟨areaIndex (2,4,5),true,(351373/500000)⟩⟩,
   .regular ⟨.polynomial 29,[248, 240, 13],⟨areaIndex (2,3,8),true,(91103/250000)⟩⟩, .regular ⟨.polynomial 30,[245, 241, 15],⟨areaIndex (2,4,8),true,(338833/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(338833/1000000)⟩, ⟨areaIndex (2,3,8),true,(91103/250000)⟩, ⟨areaIndex (2,4,5),true,(351373/500000)⟩,
   ⟨areaIndex (2,3,5),true,(351373/500000)⟩, ⟨areaIndex (2,8,9),false,(241057/500000)⟩, ⟨areaIndex (2,5,8),true,(159201/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(600103/1000000)⟩, ⟨areaIndex (1,2,8),true,(91291/500000)⟩, ⟨areaIndex (0,2,8),true,(329481/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(8317/62500)⟩, ⟨areaIndex (3,8,9),true,(644/3125)⟩, ⟨areaIndex (3,7,9),true,(124247/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[9, 241, 28],⟨areaIndex (2,5,9),true,(93051/250000)⟩⟩, .regular ⟨.polynomial 32,[236, 11, 231],⟨areaIndex (3,5,9),true,(4901/12500)⟩⟩,
   .regular ⟨.polynomial 33,[274, 244, 10, 248, 8],⟨areaIndex (0,2,7),true,(139907/1000000)⟩⟩, .regular ⟨.polynomial 4,[38, 2, 251, 5, 192],⟨areaIndex (2,4,9),true,(122003/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 246, 250, 9, 10],⟨areaIndex (2,5,7),true,(66789/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 241, 1, 244, 23],⟨areaIndex (2,3,4),true,(30543/250000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 236, 5, 238, 24],⟨areaIndex (2,5,8),true,(39809/250000)⟩⟩, .regular ⟨.polynomial 8,[10, 269, 5, 4, 255, 19, 26],⟨areaIndex (0,3,7),true,(219207/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[277, 1, 245, 198, 274, 11, 25],⟨areaIndex (0,3,8),true,(62807/500000)⟩⟩, .regular ⟨.polynomial 13,[266, 4, 197, 200, 264, 11, 198],⟨areaIndex (1,4,7),true,(128781/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[263, 18, 272, 17, 37, 252, 14],⟨areaIndex (0,1,7),true,(166249/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 11, 10, 248, 259, 243, 200],⟨areaIndex (4,8,9),true,(194171/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(194171/1000000)⟩, ⟨areaIndex (0,1,7),true,(166249/1000000)⟩, ⟨areaIndex (1,4,7),true,(128781/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(62807/500000)⟩, ⟨areaIndex (0,3,7),true,(219207/1000000)⟩, ⟨areaIndex (2,5,8),true,(39809/250000)⟩,
   ⟨areaIndex (2,3,4),true,(30543/250000)⟩, ⟨areaIndex (2,5,7),true,(66789/500000)⟩, ⟨areaIndex (2,4,9),true,(122003/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(139907/1000000)⟩, ⟨areaIndex (3,5,9),true,(4901/12500)⟩, ⟨areaIndex (2,5,9),true,(93051/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 37,[15, 274, 37, 253, 202, 23, 238],⟨areaIndex (5,7,9),true,(73237/500000)⟩⟩, .regular ⟨.polynomial 38,[2, 275, 266],⟨areaIndex (0,1,9),true,(352249/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 276, 255],⟨areaIndex (0,2,9),true,(325907/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 278, 250],⟨areaIndex (0,3,5),true,(155807/500000)⟩⟩,
   .regular ⟨.polynomial 40,[275, 6, 262],⟨areaIndex (1,2,4),true,(314781/1000000)⟩⟩, .regular ⟨.polynomial 41,[206, 10, 252],⟨areaIndex (2,3,8),false,(163691/250000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 259, 5],⟨areaIndex (2,5,9),true,(93263/250000)⟩⟩, .regular ⟨.polynomial 20,[251, 7, 249],⟨areaIndex (4,5,9),true,(380171/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[22],⟨areaIndex (2,4,9),false,(148627/500000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,5,9),false,(619829/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (4,5,9),false,(156737/250000)⟩⟩, .regular ⟨.polynomial 43,[17],⟨areaIndex (2,4,5),false,(219457/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(219457/250000)⟩, ⟨areaIndex (4,5,9),false,(156737/250000)⟩, ⟨areaIndex (2,5,9),false,(619829/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(148627/500000)⟩, ⟨areaIndex (4,5,9),true,(380171/1000000)⟩, ⟨areaIndex (2,5,9),true,(93263/250000)⟩,
   ⟨areaIndex (2,3,8),false,(163691/250000)⟩, ⟨areaIndex (1,2,4),true,(314781/1000000)⟩, ⟨areaIndex (0,3,5),true,(155807/500000)⟩,
   ⟨areaIndex (0,2,9),true,(325907/1000000)⟩, ⟨areaIndex (0,1,9),true,(352249/1000000)⟩, ⟨areaIndex (5,7,9),true,(73237/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[250, 274, 16, 21, 290, 24, 261],⟨areaIndex (4,7,8),true,(154199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[249, 266, 287, 22, 16, 26, 35],⟨areaIndex (3,7,8),true,(179969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[250, 267, 288, 23, 293, 28, 6],⟨areaIndex (4,5,7),true,(91499/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[251, 268, 289, 24, 290, 20, 257],⟨areaIndex (5,7,8),true,(25751/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[10, 2, 270, 278, 218, 12, 291],⟨areaIndex (0,5,7),true,(7007/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 2, 24, 275, 277, 265, 27],⟨areaIndex (3,7,9),true,(24937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[6, 262, 23, 30, 278, 266, 28],⟨areaIndex (3,8,9),true,(208441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[37, 6, 273, 277, 33, 24],⟨areaIndex (2,5,7),true,(8349/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[9, 262, 20, 264, 304, 222, 17],⟨areaIndex (0,2,8),true,(329613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[10, 263, 21, 265, 16, 224, 291],⟨areaIndex (1,2,8),true,(11469/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 264, 22, 266, 10, 30],⟨areaIndex (2,4,8),false,(599301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[12, 265, 23, 267, 37, 16],⟨areaIndex (2,5,8),true,(159581/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(159581/1000000)⟩, ⟨areaIndex (2,4,8),false,(599301/1000000)⟩, ⟨areaIndex (1,2,8),true,(11469/62500)⟩,
   ⟨areaIndex (0,2,8),true,(329613/1000000)⟩, ⟨areaIndex (2,5,7),true,(8349/62500)⟩, ⟨areaIndex (3,8,9),true,(208441/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(24937/200000)⟩, ⟨areaIndex (0,5,7),true,(7007/40000)⟩, ⟨areaIndex (5,7,8),true,(25751/250000)⟩,
   ⟨areaIndex (4,5,7),true,(91499/250000)⟩, ⟨areaIndex (3,7,8),true,(179969/1000000)⟩, ⟨areaIndex (4,7,8),true,(154199/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[13, 266, 24, 268, 15, 14],⟨areaIndex (2,8,9),false,(96007/200000)⟩⟩, .regular ⟨.polynomial 26,[279, 9],⟨areaIndex (2,3,5),true,(351427/500000)⟩⟩,
   .regular ⟨.polynomial 27,[280, 10],⟨areaIndex (2,4,5),true,(351427/500000)⟩⟩, .regular ⟨.polynomial 30,[285, 281, 14],⟨areaIndex (2,4,8),true,(340199/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 281, 27],⟨areaIndex (2,5,9),true,(186529/500000)⟩⟩, .regular ⟨.polynomial 32,[276, 10, 271],⟨areaIndex (3,5,9),true,(394441/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[314, 284, 9, 288, 7],⟨areaIndex (0,2,7),true,(70057/500000)⟩⟩, .regular ⟨.polynomial 44,[37, 11, 5, 289, 19],⟨areaIndex (2,3,7),true,(46527/500000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 3, 292, 5, 233],⟨areaIndex (2,4,9),true,(61159/500000)⟩⟩, .regular ⟨.polynomial 5,[6, 287, 291, 9, 10],⟨areaIndex (2,5,7),true,(133833/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 282, 1, 285, 23],⟨areaIndex (2,3,4),true,(30601/250000)⟩⟩, .regular ⟨.polynomial 34,[8, 277, 6, 279, 24],⟨areaIndex (2,5,8),true,(79799/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(79799/500000)⟩, ⟨areaIndex (2,3,4),true,(30601/250000)⟩, ⟨areaIndex (2,5,7),true,(133833/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(61159/500000)⟩, ⟨areaIndex (2,3,7),true,(46527/500000)⟩, ⟨areaIndex (0,2,7),true,(70057/500000)⟩,
   ⟨areaIndex (3,5,9),true,(394441/1000000)⟩, ⟨areaIndex (2,5,9),true,(186529/500000)⟩, ⟨areaIndex (2,4,8),true,(340199/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(351427/500000)⟩, ⟨areaIndex (2,3,5),true,(351427/500000)⟩, ⟨areaIndex (2,8,9),false,(96007/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 8,[10, 310, 6, 5, 296, 19, 26],⟨areaIndex (0,3,7),true,(44181/200000)⟩⟩, .regular ⟨.polynomial 11,[318, 1, 286, 239, 315, 11, 25],⟨areaIndex (0,3,8),true,(6287/50000)⟩⟩,
   .regular ⟨.polynomial 13,[307, 4, 238, 241, 305, 11, 239],⟨areaIndex (1,4,7),true,(64419/500000)⟩⟩, .regular ⟨.polynomial 35,[304, 18, 313, 17, 37, 293, 14],⟨areaIndex (0,1,7),true,(41913/250000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 12, 11, 289, 300, 284, 241],⟨areaIndex (4,8,9),true,(39147/200000)⟩⟩, .regular ⟨.polynomial 37,[15, 315, 37, 294, 243, 23, 279],⟨areaIndex (5,7,9),true,(36663/250000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 316, 307],⟨areaIndex (0,1,9),true,(88413/250000)⟩⟩, .regular ⟨.polynomial 39,[12, 317, 296],⟨areaIndex (0,2,9),true,(163057/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 319, 291],⟨areaIndex (0,3,5),true,(15587/50000)⟩⟩, .regular ⟨.polynomial 45,[316, 312, 13],⟨areaIndex (1,2,3),true,(139527/500000)⟩⟩,
   .regular ⟨.polynomial 40,[317, 7, 304],⟨areaIndex (1,2,4),true,(157419/500000)⟩⟩, .regular ⟨.polynomial 41,[248, 11, 294],⟨areaIndex (2,3,8),false,(327201/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(327201/500000)⟩, ⟨areaIndex (1,2,4),true,(157419/500000)⟩, ⟨areaIndex (1,2,3),true,(139527/500000)⟩,
   ⟨areaIndex (0,3,5),true,(15587/50000)⟩, ⟨areaIndex (0,2,9),true,(163057/500000)⟩, ⟨areaIndex (0,1,9),true,(88413/250000)⟩,
   ⟨areaIndex (5,7,9),true,(36663/250000)⟩, ⟨areaIndex (4,8,9),true,(39147/200000)⟩, ⟨areaIndex (0,1,7),true,(41913/250000)⟩,
   ⟨areaIndex (1,4,7),true,(64419/500000)⟩, ⟨areaIndex (0,3,8),true,(6287/50000)⟩, ⟨areaIndex (0,3,7),true,(44181/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[16, 302, 34],⟨areaIndex (2,3,8),true,(366023/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 302, 7],⟨areaIndex (2,5,9),true,(74697/200000)⟩⟩,
   .regular ⟨.polynomial 20,[294, 9, 292],⟨areaIndex (4,5,9),true,(76347/200000)⟩⟩, .regular ⟨.polynomial 21,[24],⟨areaIndex (2,4,9),false,(148573/500000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,5,9),false,(123653/200000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (4,5,9),false,(125303/200000)⟩⟩,
   .regular ⟨.polynomial 23,[8],⟨areaIndex (1,2,5),true,(139527/500000)⟩⟩, .regular ⟨.polynomial 43,[20],⟨areaIndex (2,4,5),false,(219399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[294, 24, 19, 25, 334, 28, 305],⟨areaIndex (4,7,8),true,(19377/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[293, 310, 331, 26, 19, 8, 38],⟨areaIndex (3,7,8),true,(36171/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[294, 311, 332, 27, 337, 31, 7],⟨areaIndex (4,5,7),true,(183201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[295, 312, 333, 28, 334, 23, 301],⟨areaIndex (5,7,8),true,(103059/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(103059/1000000)⟩, ⟨areaIndex (4,5,7),true,(183201/500000)⟩, ⟨areaIndex (3,7,8),true,(36171/200000)⟩,
   ⟨areaIndex (4,7,8),true,(19377/125000)⟩, ⟨areaIndex (2,4,5),false,(219399/250000)⟩, ⟨areaIndex (1,2,5),true,(139527/500000)⟩,
   ⟨areaIndex (4,5,9),false,(125303/200000)⟩, ⟨areaIndex (2,5,9),false,(123653/200000)⟩, ⟨areaIndex (2,4,9),false,(148573/500000)⟩,
   ⟨areaIndex (4,5,9),true,(76347/200000)⟩, ⟨areaIndex (2,5,9),true,(74697/200000)⟩, ⟨areaIndex (2,3,8),true,(366023/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 2, 314, 28, 262, 15, 335],⟨areaIndex (0,5,7),true,(17549/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 2, 27, 319, 321, 309, 31],⟨areaIndex (3,7,9),true,(7809/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[6, 306, 26, 34, 322, 310, 32],⟨areaIndex (3,8,9),true,(209853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[40, 6, 317, 321, 36, 27],⟨areaIndex (2,5,7),true,(26767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[10, 306, 23, 308, 348, 266, 20],⟨areaIndex (0,2,8),true,(329679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[11, 307, 24, 309, 18, 10, 335],⟨areaIndex (1,2,8),true,(23007/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[12, 308, 25, 310, 10, 33],⟨areaIndex (2,4,8),false,(598899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[13, 309, 26, 311, 40, 17],⟨areaIndex (2,5,8),true,(159771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[14, 310, 27, 312, 16, 15],⟨areaIndex (2,8,9),false,(478823/1000000)⟩⟩, .regular ⟨.polynomial 26,[323, 9],⟨areaIndex (2,3,5),true,(702909/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[324, 10],⟨areaIndex (2,4,5),true,(702909/1000000)⟩⟩, .regular ⟨.polynomial 30,[329, 325, 14],⟨areaIndex (2,4,8),true,(42627/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(42627/125000)⟩, ⟨areaIndex (2,4,5),true,(702909/1000000)⟩, ⟨areaIndex (2,3,5),true,(702909/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(478823/1000000)⟩, ⟨areaIndex (2,5,8),true,(159771/1000000)⟩, ⟨areaIndex (2,4,8),false,(598899/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(23007/125000)⟩, ⟨areaIndex (0,2,8),true,(329679/1000000)⟩, ⟨areaIndex (2,5,7),true,(26767/200000)⟩,
   ⟨areaIndex (3,8,9),true,(209853/1000000)⟩, ⟨areaIndex (3,7,9),true,(7809/62500)⟩, ⟨areaIndex (0,5,7),true,(17549/100000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[8, 325, 30],⟨areaIndex (2,5,9),true,(373487/1000000)⟩⟩, .regular ⟨.polynomial 32,[320, 10, 315],⟨areaIndex (3,5,9),true,(395853/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[358, 328, 9, 332, 7],⟨areaIndex (0,2,7),true,(140219/1000000)⟩⟩, .regular ⟨.polynomial 44,[40, 11, 5, 333, 19],⟨areaIndex (2,3,7),true,(18631/200000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 3, 336, 5, 277],⟨areaIndex (2,4,9),true,(122477/1000000)⟩⟩, .regular ⟨.polynomial 5,[6, 331, 335, 9, 10],⟨areaIndex (2,5,7),true,(133961/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 326, 1, 329, 24],⟨areaIndex (2,3,4),true,(3063/25000)⟩⟩, .regular ⟨.polynomial 34,[8, 321, 6, 323, 25],⟨areaIndex (2,5,8),true,(7989/50000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 354, 6, 5, 340, 19, 27],⟨areaIndex (0,3,7),true,(110953/500000)⟩⟩, .regular ⟨.polynomial 11,[362, 1, 330, 283, 359, 11, 25],⟨areaIndex (0,3,8),true,(31451/250000)⟩⟩,
   .regular ⟨.polynomial 13,[351, 4, 282, 27, 349, 11, 283],⟨areaIndex (1,4,7),true,(128873/1000000)⟩⟩, .regular ⟨.polynomial 35,[348, 18, 357, 17, 40, 337, 14],⟨areaIndex (0,1,7),true,(168469/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(168469/1000000)⟩, ⟨areaIndex (1,4,7),true,(128873/1000000)⟩, ⟨areaIndex (0,3,8),true,(31451/250000)⟩,
   ⟨areaIndex (0,3,7),true,(110953/500000)⟩, ⟨areaIndex (2,5,8),true,(7989/50000)⟩, ⟨areaIndex (2,3,4),true,(3063/25000)⟩,
   ⟨areaIndex (2,5,7),true,(133961/1000000)⟩, ⟨areaIndex (2,4,9),true,(122477/1000000)⟩, ⟨areaIndex (2,3,7),true,(18631/200000)⟩,
   ⟨areaIndex (0,2,7),true,(140219/1000000)⟩, ⟨areaIndex (3,5,9),true,(395853/1000000)⟩, ⟨areaIndex (2,5,9),true,(373487/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[10, 12, 11, 333, 344, 328, 285],⟨areaIndex (4,8,9),true,(39333/200000)⟩⟩, .regular ⟨.polynomial 37,[15, 359, 40, 338, 287, 23, 323],⟨areaIndex (5,7,9),true,(146753/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 360, 351],⟨areaIndex (0,1,9),true,(354469/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 361, 340],⟨areaIndex (0,2,9),true,(326219/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 363, 335],⟨areaIndex (0,3,5),true,(77951/250000)⟩⟩, .regular ⟨.polynomial 45,[360, 356, 13],⟨areaIndex (1,2,3),true,(55831/200000)⟩⟩,
   .regular ⟨.polynomial 40,[361, 7, 348],⟨areaIndex (1,2,4),true,(314873/1000000)⟩⟩, .regular ⟨.polynomial 41,[292, 11, 338],⟨areaIndex (2,3,8),false,(32711/50000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 346, 34],⟨areaIndex (2,3,8),true,(36701/100000)⟩⟩, .regular ⟨.polynomial 18,[15, 346, 7],⟨areaIndex (2,5,9),true,(186857/500000)⟩⟩,
   .regular ⟨.polynomial 20,[338, 9, 336],⟨areaIndex (4,5,9),true,(76533/200000)⟩⟩, .regular ⟨.polynomial 21,[24],⟨areaIndex (2,4,9),false,(297091/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(297091/1000000)⟩, ⟨areaIndex (4,5,9),true,(76533/200000)⟩, ⟨areaIndex (2,5,9),true,(186857/500000)⟩,
   ⟨areaIndex (2,3,8),true,(36701/100000)⟩, ⟨areaIndex (2,3,8),false,(32711/50000)⟩, ⟨areaIndex (1,2,4),true,(314873/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(55831/200000)⟩, ⟨areaIndex (0,3,5),true,(77951/250000)⟩, ⟨areaIndex (0,2,9),true,(326219/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(354469/1000000)⟩, ⟨areaIndex (5,7,9),true,(146753/1000000)⟩, ⟨areaIndex (4,8,9),true,(39333/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 22,[1],⟨areaIndex (2,5,9),false,(123467/200000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (4,5,9),false,(313143/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8],⟨areaIndex (1,2,5),true,(55831/200000)⟩⟩, .regular ⟨.polynomial 43,[20],⟨areaIndex (2,4,5),false,(21937/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[338, 24, 19, 25, 378, 28, 349],⟨areaIndex (4,7,8),true,(155503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[337, 354, 375, 26, 19, 8, 38],⟨areaIndex (3,7,8),true,(181379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[338, 355, 376, 27, 381, 31, 7],⟨areaIndex (4,5,7),true,(4583/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[339, 356, 377, 28, 378, 23, 345],⟨areaIndex (5,7,8),true,(103087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[12, 2, 358, 28, 306, 15, 379],⟨areaIndex (0,5,7),true,(175671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[5, 2, 27, 363, 365, 353, 31],⟨areaIndex (3,7,9),true,(125097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[6, 350, 26, 34, 366, 354, 32],⟨areaIndex (3,8,9),true,(105349/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[40, 6, 361, 365, 36, 27],⟨areaIndex (2,5,7),true,(66981/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(66981/500000)⟩, ⟨areaIndex (3,8,9),true,(105349/500000)⟩, ⟨areaIndex (3,7,9),true,(125097/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(175671/1000000)⟩, ⟨areaIndex (5,7,8),true,(103087/1000000)⟩, ⟨areaIndex (4,5,7),true,(4583/12500)⟩,
   ⟨areaIndex (3,7,8),true,(181379/1000000)⟩, ⟨areaIndex (4,7,8),true,(155503/1000000)⟩, ⟨areaIndex (2,4,5),false,(21937/25000)⟩,
   ⟨areaIndex (1,2,5),true,(55831/200000)⟩, ⟨areaIndex (4,5,9),false,(313143/500000)⟩, ⟨areaIndex (2,5,9),false,(123467/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[10, 350, 23, 352, 392, 310, 20],⟨areaIndex (0,2,8),true,(329713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[11, 351, 24, 353, 18, 10, 379],⟨areaIndex (1,2,8),true,(92201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[12, 352, 25, 354, 10, 33],⟨areaIndex (2,4,8),false,(149673/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[13, 353, 26, 355, 40, 17],⟨areaIndex (2,5,8),true,(2498/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[14, 354, 27, 356, 16, 15],⟨areaIndex (2,8,9),false,(47811/100000)⟩⟩, .regular ⟨.polynomial 26,[367, 9],⟨areaIndex (2,3,5),true,(702937/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[368, 10],⟨areaIndex (2,4,5),true,(702937/1000000)⟩⟩, .regular ⟨.polynomial 30,[373, 369, 14],⟨areaIndex (2,4,8),true,(341503/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 369, 30],⟨areaIndex (2,5,9),true,(74743/200000)⟩⟩, .regular ⟨.polynomial 32,[364, 10, 359],⟨areaIndex (3,5,9),true,(198349/500000)⟩⟩,
   .regular ⟨.polynomial 33,[402, 372, 9, 376, 7],⟨areaIndex (0,2,7),true,(8767/62500)⟩⟩, .regular ⟨.polynomial 44,[40, 11, 5, 377, 19],⟨areaIndex (2,3,7),true,(18641/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(18641/200000)⟩, ⟨areaIndex (0,2,7),true,(8767/62500)⟩, ⟨areaIndex (3,5,9),true,(198349/500000)⟩,
   ⟨areaIndex (2,5,9),true,(74743/200000)⟩, ⟨areaIndex (2,4,8),true,(341503/1000000)⟩, ⟨areaIndex (2,4,5),true,(702937/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702937/1000000)⟩, ⟨areaIndex (2,8,9),false,(47811/100000)⟩, ⟨areaIndex (2,5,8),true,(2498/15625)⟩,
   ⟨areaIndex (2,4,8),false,(149673/250000)⟩, ⟨areaIndex (1,2,8),true,(92201/500000)⟩, ⟨areaIndex (0,2,8),true,(329713/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 4,[41, 3, 380, 5, 321],⟨areaIndex (2,4,9),true,(61279/500000)⟩⟩, .regular ⟨.polynomial 5,[6, 375, 379, 9, 10],⟨areaIndex (2,5,7),true,(134027/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 370, 1, 373, 24],⟨areaIndex (2,3,4),true,(122581/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 365, 6, 367, 25],⟨areaIndex (2,5,8),true,(39969/250000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 398, 6, 5, 384, 19, 27],⟨areaIndex (0,3,7),true,(111249/500000)⟩⟩, .regular ⟨.polynomial 11,[406, 1, 374, 327, 403, 11, 25],⟨areaIndex (0,3,8),true,(125837/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[395, 4, 326, 27, 393, 11, 327],⟨areaIndex (1,4,7),true,(1289/10000)⟩⟩, .regular ⟨.polynomial 35,[392, 18, 401, 17, 40, 381, 14],⟨areaIndex (0,1,7),true,(168953/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 12, 11, 377, 388, 372, 329],⟨areaIndex (4,8,9),true,(197219/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 403, 40, 382, 331, 23, 367],⟨areaIndex (5,7,9),true,(146811/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 404, 395],⟨areaIndex (0,1,9),true,(354953/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 405, 384],⟨areaIndex (0,2,9),true,(5098/15625)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(5098/15625)⟩, ⟨areaIndex (0,1,9),true,(354953/1000000)⟩, ⟨areaIndex (5,7,9),true,(146811/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(197219/1000000)⟩, ⟨areaIndex (0,1,7),true,(168953/1000000)⟩, ⟨areaIndex (1,4,7),true,(1289/10000)⟩,
   ⟨areaIndex (0,3,8),true,(125837/1000000)⟩, ⟨areaIndex (0,3,7),true,(111249/500000)⟩, ⟨areaIndex (2,5,8),true,(39969/250000)⟩,
   ⟨areaIndex (2,3,4),true,(122581/1000000)⟩, ⟨areaIndex (2,5,7),true,(134027/1000000)⟩, ⟨areaIndex (2,4,9),true,(61279/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 16,[6, 407, 379],⟨areaIndex (0,3,5),true,(311837/1000000)⟩⟩, .regular ⟨.polynomial 45,[404, 400, 13],⟨areaIndex (1,2,3),true,(55841/200000)⟩⟩,
   .regular ⟨.polynomial 40,[405, 7, 392],⟨areaIndex (1,2,4),true,(3149/10000)⟩⟩, .regular ⟨.polynomial 18,[13, 388, 5],⟨areaIndex (2,5,9),true,(186919/500000)⟩⟩,
   .regular ⟨.polynomial 20,[380, 7, 378],⟨areaIndex (4,5,9),true,(383219/1000000)⟩⟩, .regular ⟨.polynomial 21,[22],⟨areaIndex (2,4,9),false,(297063/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,5,9),false,(616781/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (4,5,9),false,(313081/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(55841/200000)⟩⟩, .regular ⟨.polynomial 43,[18],⟨areaIndex (2,4,5),false,(877419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[380, 22, 17, 23, 420, 26, 391],⟨areaIndex (4,7,8),true,(9737/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[379, 396, 417, 24, 422, 28, 6],⟨areaIndex (4,5,7),true,(366779/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(366779/1000000)⟩, ⟨areaIndex (4,7,8),true,(9737/62500)⟩, ⟨areaIndex (2,4,5),false,(877419/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(55841/200000)⟩, ⟨areaIndex (4,5,9),false,(313081/500000)⟩, ⟨areaIndex (2,5,9),false,(616781/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(297063/1000000)⟩, ⟨areaIndex (4,5,9),true,(383219/1000000)⟩, ⟨areaIndex (2,5,9),true,(186919/500000)⟩,
   ⟨areaIndex (1,2,4),true,(3149/10000)⟩, ⟨areaIndex (1,2,3),true,(55841/200000)⟩, ⟨areaIndex (0,3,5),true,(311837/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[380, 397, 418, 25, 419, 20, 386],⟨areaIndex (5,7,8),true,(103101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 1, 23, 403, 405, 393, 27],⟨areaIndex (3,7,9),true,(125189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[4, 390, 22, 30, 406, 394, 28],⟨areaIndex (3,8,9),true,(211203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[36, 4, 401, 405, 32, 23],⟨areaIndex (2,5,7),true,(33507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[8, 390, 19, 392, 432, 350, 16],⟨areaIndex (0,2,8),true,(329731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[9, 391, 20, 393, 14, 8, 419],⟨areaIndex (1,2,8),true,(36921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[10, 392, 21, 394, 8, 29],⟨areaIndex (2,4,8),false,(598581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[11, 393, 22, 395, 36, 15],⟨areaIndex (2,5,8),true,(79963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[12, 394, 23, 396, 14, 13],⟨areaIndex (2,8,9),false,(477689/1000000)⟩⟩, .regular ⟨.polynomial 26,[407, 8],⟨areaIndex (2,3,5),true,(702951/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[408, 9],⟨areaIndex (2,4,5),true,(702951/1000000)⟩⟩, .regular ⟨.polynomial 47,[422, 420, 9],⟨areaIndex (1,3,9),true,(311189/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(311189/1000000)⟩, ⟨areaIndex (2,4,5),true,(702951/1000000)⟩, ⟨areaIndex (2,3,5),true,(702951/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(477689/1000000)⟩, ⟨areaIndex (2,5,8),true,(79963/500000)⟩, ⟨areaIndex (2,4,8),false,(598581/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(36921/200000)⟩, ⟨areaIndex (0,2,8),true,(329731/1000000)⟩, ⟨areaIndex (2,5,7),true,(33507/250000)⟩,
   ⟨areaIndex (3,8,9),true,(211203/1000000)⟩, ⟨areaIndex (3,7,9),true,(125189/1000000)⟩, ⟨areaIndex (5,7,8),true,(103101/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 30,[414, 410, 13],⟨areaIndex (2,4,8),true,(10681/31250)⟩⟩, .regular ⟨.polynomial 31,[9, 410, 27],⟨areaIndex (2,5,9),true,(373839/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[405, 11, 400],⟨areaIndex (3,5,9),true,(397203/1000000)⟩⟩, .regular ⟨.polynomial 33,[443, 413, 10, 417, 8],⟨areaIndex (0,2,7),true,(140301/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 414, 418, 8, 9],⟨areaIndex (2,5,7),true,(67031/500000)⟩⟩, .regular ⟨.polynomial 35,[426, 12, 435, 11, 30, 415, 8],⟨areaIndex (0,1,7),true,(169239/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 5, 4, 411, 422, 406, 363],⟨areaIndex (4,8,9),true,(49387/250000)⟩⟩, .regular ⟨.polynomial 37,[9, 437, 30, 416, 365, 17, 401],⟨areaIndex (5,7,9),true,(29369/200000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 438, 429],⟨areaIndex (0,1,9),true,(355239/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 439, 418],⟨areaIndex (0,2,9),true,(326301/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 419, 2],⟨areaIndex (2,5,9),true,(373907/1000000)⟩⟩, .regular ⟨.polynomial 22,[0],⟨areaIndex (4,5,9),false,(626093/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(626093/1000000)⟩, ⟨areaIndex (2,5,9),true,(373907/1000000)⟩, ⟨areaIndex (0,2,9),true,(326301/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(355239/1000000)⟩, ⟨areaIndex (5,7,9),true,(29369/200000)⟩, ⟨areaIndex (4,8,9),true,(49387/250000)⟩,
   ⟨areaIndex (0,1,7),true,(169239/1000000)⟩, ⟨areaIndex (2,5,7),true,(67031/500000)⟩, ⟨areaIndex (0,2,7),true,(140301/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(397203/1000000)⟩, ⟨areaIndex (2,5,9),true,(373839/1000000)⟩, ⟨areaIndex (2,4,8),true,(10681/31250)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 43,[13],⟨areaIndex (2,3,4),false,(297049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[1, 411, 6, 413, 453, 371, 3],⟨areaIndex (0,2,8),true,(329741/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(329741/1000000)⟩, ⟨areaIndex (2,3,4),false,(297049/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(355239/1000000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(329741/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(311189/1000000)⟩, ⟨areaIndex (2,3,4),false,(297049/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(10681/31250)⟩, ⟨areaIndex (3,5,9),true,(397203/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmmStage0
