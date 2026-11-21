module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(648549/1000000)), ((21139/200000),(589857/1000000)), ((702827/1000000),(881577/1000000)), ((112923/200000),(907/1000)), ((702827/1000000),(881577/1000000)), ((112923/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((290933/1000000),(687737/1000000)), ((215731/1000000),(26173/40000)), ((21133/200000),(6701/12500)), ((111841/250000),(223627/250000)), ((168927/200000),(1)), ((119863/1000000),(594051/1000000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(160317189/200000000)⟩, ⟨areaIndex (2,5,9),false,(714688082177/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(297173/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(233915863701/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(934637089/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(297173/1000000)⟩, ⟨areaIndex (1,8,9),false,(79998079847/100000000000)⟩, ⟨areaIndex (1,5,9),false,(191418644089/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(205682741771/250000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(305123167077/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(19476292857/25000000000)⟩, ⟨areaIndex (0,1,3),false,(800998131507/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(702827/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(11297/100000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(123606542773/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(702827/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (160317189/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (714688082177/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (297173/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (233915863701/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (934637089/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (297173/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (79998079847/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191418644089/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (205682741771/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (305123167077/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19476292857/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (800998131507/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (702827/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (11297/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (123606542773/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (702827/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 2 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 2 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 2 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 5 0 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 1 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 8 1 4 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 5 2 4 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 1 2 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 2 3 4 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 7 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 7 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 2 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 5 9 2 3 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 7 9 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,1,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def terms55 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,4,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (0,4,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 7 2 4 5 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 9 2 4 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,4,5,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (4,5,7,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,3,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 7 8 0 2 4 5

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,7,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 46, 23],⟨areaIndex (1,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 37, 24],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 60, 65, 63, 17],⟨areaIndex (0,2,5),true,(58603/500000)⟩⟩, .regular ⟨.polynomial 3,[67, 51, 66, 56, 18],⟨areaIndex (1,2,5),true,(24083/250000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 41, 65, 55, 17],⟨areaIndex (1,2,4),true,(60641/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 46, 56, 47, 6],⟨areaIndex (1,2,3),true,(102843/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 41, 47, 46, 11],⟨areaIndex (2,4,9),true,(26321/250000)⟩⟩, .regular ⟨.polynomial 7,[47, 41, 46, 43, 5],⟨areaIndex (2,5,7),true,(106403/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 32, 55, 48, 18],⟨areaIndex (2,4,7),true,(56263/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 37, 2, 38, 15],⟨areaIndex (4,8,9),true,(120261/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 28, 55, 36, 10],⟨areaIndex (1,5,8),true,(112887/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 29, 46, 37, 11],⟨areaIndex (2,5,8),true,(112887/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(112887/1000000)⟩, ⟨areaIndex (1,5,8),true,(112887/1000000)⟩, ⟨areaIndex (4,8,9),true,(120261/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(56263/500000)⟩, ⟨areaIndex (2,5,7),true,(106403/1000000)⟩, ⟨areaIndex (2,4,9),true,(26321/250000)⟩,
   ⟨areaIndex (1,2,3),true,(102843/1000000)⟩, ⟨areaIndex (1,2,4),true,(60641/500000)⟩, ⟨areaIndex (1,2,5),true,(24083/250000)⟩,
   ⟨areaIndex (0,2,5),true,(58603/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 2, 44, 40, 14],⟨areaIndex (3,8,9),true,(31237/250000)⟩⟩, .regular ⟨.polynomial 13,[55, 60, 40, 8, 5, 63, 23],⟨areaIndex (2,3,7),true,(64581/500000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 9, 49, 64, 55, 62, 19],⟨areaIndex (1,4,9),true,(148709/1000000)⟩⟩, .regular ⟨.polynomial 15,[35, 10, 49, 63, 3, 62, 14],⟨areaIndex (2,5,7),true,(62049/500000)⟩⟩,
   .regular ⟨.polynomial 16,[76, 0, 46, 13, 75, 56, 21],⟨areaIndex (0,4,7),true,(12251/125000)⟩⟩, .regular ⟨.polynomial 17,[67, 1, 47, 13, 64, 59, 20],⟨areaIndex (1,3,7),true,(103863/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 52, 42, 70, 65, 6, 16],⟨areaIndex (1,5,7),true,(29037/200000)⟩⟩, .regular ⟨.polynomial 19,[57, 44, 51, 50, 12, 45, 24],⟨areaIndex (4,8,9),true,(60761/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 40, 68, 54, 16, 42, 23],⟨areaIndex (1,7,8),true,(12021/125000)⟩⟩, .regular ⟨.polynomial 21,[64, 38, 49, 55, 62, 43, 23],⟨areaIndex (3,7,8),true,(23817/250000)⟩⟩,
   .regular ⟨.polynomial 22,[84, 81, 4],⟨areaIndex (0,1,3),true,(289863/1000000)⟩⟩, .regular ⟨.polynomial 23,[33, 12, 46],⟨areaIndex (1,4,8),false,(67569/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(67569/100000)⟩, ⟨areaIndex (0,1,3),true,(289863/1000000)⟩, ⟨areaIndex (3,7,8),true,(23817/250000)⟩,
   ⟨areaIndex (1,7,8),true,(12021/125000)⟩, ⟨areaIndex (4,8,9),true,(60761/500000)⟩, ⟨areaIndex (1,5,7),true,(29037/200000)⟩,
   ⟨areaIndex (1,3,7),true,(103863/1000000)⟩, ⟨areaIndex (0,4,7),true,(12251/125000)⟩, ⟨areaIndex (2,5,7),true,(62049/500000)⟩,
   ⟨areaIndex (1,4,9),true,(148709/1000000)⟩, ⟨areaIndex (2,3,7),true,(64581/500000)⟩, ⟨areaIndex (3,8,9),true,(31237/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[71, 3, 46],⟨areaIndex (1,4,8),true,(35271/125000)⟩⟩, .regular ⟨.polynomial 25,[11, 59, 3],⟨areaIndex (2,3,8),true,(31743/100000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 60, 48],⟨areaIndex (2,4,8),true,(149263/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 60, 46],⟨areaIndex (2,5,9),true,(155049/500000)⟩⟩,
   .regular ⟨.polynomial 28,[54, 6, 48],⟨areaIndex (3,5,7),true,(70317/250000)⟩⟩, .regular ⟨.polynomial 29,[55, 16, 47],⟨areaIndex (3,5,9),true,(77737/250000)⟩⟩,
   .regular ⟨.polynomial 30,[53, 10, 48],⟨areaIndex (4,5,9),true,(153761/500000)⟩⟩, .regular ⟨.polynomial 31,[0],⟨areaIndex (2,5,9),false,(346239/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(344951/500000)⟩⟩, .regular ⟨.polynomial 32,[27],⟨areaIndex (1,2,5),true,(102843/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[92],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 34,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(102843/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(344951/500000)⟩, ⟨areaIndex (2,5,9),false,(346239/500000)⟩, ⟨areaIndex (4,5,9),true,(153761/500000)⟩,
   ⟨areaIndex (3,5,9),true,(77737/250000)⟩, ⟨areaIndex (3,5,7),true,(70317/250000)⟩, ⟨areaIndex (2,5,9),true,(155049/500000)⟩,
   ⟨areaIndex (2,4,8),true,(149263/500000)⟩, ⟨areaIndex (2,3,8),true,(31743/100000)⟩, ⟨areaIndex (1,4,8),true,(35271/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[78],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[53, 19, 96, 99, 94, 12, 66],⟨areaIndex (4,7,8),true,(114963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[50, 61, 94, 95, 97, 68, 9],⟨areaIndex (3,7,8),true,(23113/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[50, 60, 93, 22, 103, 34, 90],⟨areaIndex (1,2,7),true,(23997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[50, 64, 21, 87, 34, 83, 82],⟨areaIndex (2,3,7),true,(167771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[17, 3, 20, 88, 92, 34, 73],⟨areaIndex (2,7,9),true,(30087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[49, 59, 86, 21, 92, 71, 70],⟨areaIndex (3,4,7),true,(99109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 69, 31, 17, 107, 20, 106],⟨areaIndex (0,1,8),true,(117501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 70, 32, 18, 8],⟨areaIndex (2,3,8),false,(701113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 71, 33, 19, 88, 48],⟨areaIndex (2,4,8),false,(333361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[10, 72, 34, 20, 50, 14],⟨areaIndex (2,8,9),false,(564401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 8, 81, 6, 111, 24, 3],⟨areaIndex (0,1,7),true,(7811/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(7811/62500)⟩, ⟨areaIndex (2,8,9),false,(564401/1000000)⟩, ⟨areaIndex (2,4,8),false,(333361/500000)⟩,
   ⟨areaIndex (2,3,8),false,(701113/1000000)⟩, ⟨areaIndex (0,1,8),true,(117501/1000000)⟩, ⟨areaIndex (3,4,7),true,(99109/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(30087/250000)⟩, ⟨areaIndex (2,3,7),true,(167771/1000000)⟩, ⟨areaIndex (1,2,7),true,(23997/250000)⟩,
   ⟨areaIndex (3,7,8),true,(23113/200000)⟩, ⟨areaIndex (4,7,8),true,(114963/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[51, 72, 32, 39, 89, 76, 18],⟨areaIndex (3,7,9),true,(120819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[52, 72, 37, 22, 90, 77, 19],⟨areaIndex (3,8,9),true,(166803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[4, 12, 84, 41, 16, 98, 39],⟨areaIndex (1,5,7),true,(186997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 68, 9, 85, 16, 107, 106],⟨areaIndex (0,5,7),true,(19287/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[19, 70, 32, 75, 62, 37],⟨areaIndex (1,4,8),false,(124771/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[20, 71, 33, 76, 56, 46],⟨areaIndex (2,4,8),false,(629709/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[33, 74],⟨areaIndex (1,3,5),true,(348009/500000)⟩⟩, .regular ⟨.polynomial 36,[34, 75],⟨areaIndex (1,4,5),true,(348009/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 110, 75],⟨areaIndex (0,5,9),true,(42537/125000)⟩⟩, .regular ⟨.polynomial 38,[6, 101, 76],⟨areaIndex (1,5,9),true,(372997/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 92, 19],⟨areaIndex (2,3,8),true,(23521/62500)⟩⟩, .regular ⟨.polynomial 40,[50, 93, 21],⟨areaIndex (2,4,8),true,(320489/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(320489/1000000)⟩, ⟨areaIndex (2,3,8),true,(23521/62500)⟩, ⟨areaIndex (1,5,9),true,(372997/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(42537/125000)⟩, ⟨areaIndex (1,4,5),true,(348009/500000)⟩, ⟨areaIndex (1,3,5),true,(348009/500000)⟩,
   ⟨areaIndex (2,4,8),false,(629709/1000000)⟩, ⟨areaIndex (1,4,8),false,(124771/200000)⟩, ⟨areaIndex (0,5,7),true,(19287/125000)⟩,
   ⟨areaIndex (1,5,7),true,(186997/1000000)⟩, ⟨areaIndex (3,8,9),true,(166803/1000000)⟩, ⟨areaIndex (3,7,9),true,(120819/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[44, 18, 79],⟨areaIndex (2,5,9),true,(168723/500000)⟩⟩, .regular ⟨.polynomial 42,[95, 19, 78],⟨areaIndex (2,8,9),true,(76587/250000)⟩⟩,
   .regular ⟨.polynomial 43,[88, 12, 80],⟨areaIndex (3,5,9),true,(352803/1000000)⟩⟩, .regular ⟨.polynomial 44,[86, 25, 83],⟨areaIndex (4,5,7),true,(300963/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[128, 104, 29, 59, 78],⟨areaIndex (1,2,5),true,(56263/500000)⟩⟩, .regular ⟨.polynomial 4,[129, 58, 126, 116, 78],⟨areaIndex (1,2,4),true,(61577/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 107, 117, 108, 34],⟨areaIndex (1,2,3),true,(27079/250000)⟩⟩, .regular ⟨.polynomial 46,[0, 4, 12, 108, 31],⟨areaIndex (1,3,9),true,(113499/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 4, 115, 108, 78],⟨areaIndex (2,4,7),true,(58093/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 87, 11, 92, 36],⟨areaIndex (1,5,8),true,(28821/200000)⟩⟩,
   .regular ⟨.polynomial 48,[110, 88, 9, 93, 37],⟨areaIndex (2,5,8),true,(14023/100000)⟩⟩, .regular ⟨.polynomial 14,[8, 5, 10, 121, 112, 15, 35],⟨areaIndex (1,4,9),true,(173423/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(173423/1000000)⟩, ⟨areaIndex (2,5,8),true,(14023/100000)⟩, ⟨areaIndex (1,5,8),true,(28821/200000)⟩,
   ⟨areaIndex (2,4,7),true,(58093/500000)⟩, ⟨areaIndex (1,3,9),true,(113499/1000000)⟩, ⟨areaIndex (1,2,3),true,(27079/250000)⟩,
   ⟨areaIndex (1,2,4),true,(61577/500000)⟩, ⟨areaIndex (1,2,5),true,(56263/500000)⟩, ⟨areaIndex (4,5,7),true,(300963/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(352803/1000000)⟩, ⟨areaIndex (2,8,9),true,(76587/250000)⟩, ⟨areaIndex (2,5,9),true,(168723/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[92, 6, 106, 16, 1, 119, 19],⟨areaIndex (2,5,7),true,(143021/1000000)⟩⟩, .regular ⟨.polynomial 49,[116, 22, 104, 33, 115, 120, 76],⟨areaIndex (1,3,7),true,(108457/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 34, 13, 0, 115, 23, 38],⟨areaIndex (1,7,9),true,(48431/500000)⟩⟩, .regular ⟨.polynomial 16,[135, 2, 32, 40, 134, 115, 39],⟨areaIndex (0,4,7),true,(61021/500000)⟩⟩,
   .regular ⟨.polynomial 17,[126, 3, 33, 11, 123, 118, 79],⟨areaIndex (1,3,7),true,(4379/40000)⟩⟩, .regular ⟨.polynomial 51,[14, 17, 16, 106, 118, 100, 41],⟨areaIndex (4,8,9),true,(168799/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[37, 96, 112, 15, 19, 97, 46],⟨areaIndex (3,7,8),true,(24091/200000)⟩⟩, .regular ⟨.polynomial 20,[13, 99, 23, 113, 14, 41, 82],⟨areaIndex (1,7,8),true,(10109/100000)⟩⟩,
   .regular ⟨.polynomial 53,[123, 99, 111, 38, 120, 31, 44],⟨areaIndex (4,7,9),true,(14763/125000)⟩⟩, .regular ⟨.polynomial 54,[33, 5, 128],⟨areaIndex (0,1,4),true,(170009/500000)⟩⟩,
   .regular ⟨.polynomial 24,[129, 2, 44],⟨areaIndex (1,4,8),true,(309053/1000000)⟩⟩, .regular ⟨.polynomial 25,[42, 117, 4],⟨areaIndex (2,3,8),true,(190613/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(190613/500000)⟩, ⟨areaIndex (1,4,8),true,(309053/1000000)⟩, ⟨areaIndex (0,1,4),true,(170009/500000)⟩,
   ⟨areaIndex (4,7,9),true,(14763/125000)⟩, ⟨areaIndex (1,7,8),true,(10109/100000)⟩, ⟨areaIndex (3,7,8),true,(24091/200000)⟩,
   ⟨areaIndex (4,8,9),true,(168799/1000000)⟩, ⟨areaIndex (1,3,7),true,(4379/40000)⟩, ⟨areaIndex (0,4,7),true,(61021/500000)⟩,
   ⟨areaIndex (1,7,9),true,(48431/500000)⟩, ⟨areaIndex (1,3,7),true,(108457/1000000)⟩, ⟨areaIndex (2,5,7),true,(143021/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[15, 118, 46],⟨areaIndex (2,4,8),true,(324149/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 43, 104],⟨areaIndex (2,5,9),true,(356369/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[109, 8, 104],⟨areaIndex (4,5,9),true,(354799/1000000)⟩⟩, .regular ⟨.polynomial 31,[0],⟨areaIndex (2,5,9),false,(645201/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (4,5,9),false,(643631/1000000)⟩⟩, .support 55 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [27, 35] ⟨areaIndex (2,4,9),true,(4711/40000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[106, 13, 149, 42, 147, 7, 119],⟨areaIndex (4,7,8),true,(29521/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[102, 10, 145, 15, 155, 25, 142],⟨areaIndex (1,2,7),true,(48093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[102, 28, 41, 139, 25, 135, 134],⟨areaIndex (2,3,7),true,(34449/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[103, 29, 42, 140, 25, 121, 30],⟨areaIndex (3,7,9),true,(25481/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[41, 3, 14, 141, 145, 4, 32],⟨areaIndex (2,7,9),true,(128819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[59, 121, 24, 11, 99, 7],⟨areaIndex (2,8,9),false,(515457/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(515457/1000000)⟩, ⟨areaIndex (2,7,9),true,(128819/1000000)⟩, ⟨areaIndex (3,7,9),true,(25481/200000)⟩,
   ⟨areaIndex (2,3,7),true,(34449/200000)⟩, ⟨areaIndex (1,2,7),true,(48093/500000)⟩, ⟨areaIndex (4,7,8),true,(29521/250000)⟩,
   ⟨areaIndex (2,4,9),true,(4711/40000)⟩, ⟨areaIndex (4,5,9),false,(643631/1000000)⟩, ⟨areaIndex (2,5,9),false,(645201/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(354799/1000000)⟩, ⟨areaIndex (2,5,9),true,(356369/1000000)⟩, ⟨areaIndex (2,4,8),true,(324149/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[60, 122, 25, 12, 98, 124, 7],⟨areaIndex (4,8,9),false,(247109/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[100, 120, 26, 12, 161, 15, 160],⟨areaIndex (0,1,8),true,(33073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[101, 121, 27, 13, 139, 126, 35],⟨areaIndex (3,8,9),true,(188527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[45, 8, 133, 30, 163, 17, 1],⟨areaIndex (0,1,7),true,(136731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[46, 9, 134, 31, 35, 44, 30],⟨areaIndex (1,5,7),true,(102263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 118, 6, 135, 66, 157, 44],⟨areaIndex (0,5,7),true,(21397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,9, true⟩,[6, 119, 7, 136, 153, 109],⟨areaIndex (1,7,9),false,(494533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[7, 120, 8, 137, 105, 6],⟨areaIndex (4,7,9),false,(369499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[15, 122, 26, 127, 114, 32],⟨areaIndex (1,4,8),false,(150439/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, true⟩,[16, 123, 27, 128, 114, 113],⟨areaIndex (1,8,9),false,(399693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[17, 124, 28, 129, 109, 16],⟨areaIndex (2,4,8),false,(609797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[18, 125, 29, 130, 18],⟨areaIndex (4,8,9),false,(457631/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(457631/1000000)⟩, ⟨areaIndex (2,4,8),false,(609797/1000000)⟩, ⟨areaIndex (1,8,9),false,(399693/500000)⟩,
   ⟨areaIndex (1,4,8),false,(150439/250000)⟩, ⟨areaIndex (4,7,9),false,(369499/1000000)⟩, ⟨areaIndex (1,7,9),false,(494533/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(21397/125000)⟩, ⟨areaIndex (1,5,7),true,(102263/500000)⟩, ⟨areaIndex (0,1,7),true,(136731/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(188527/1000000)⟩, ⟨areaIndex (0,1,8),true,(33073/250000)⟩, ⟨areaIndex (4,8,9),false,(247109/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[28, 128],⟨areaIndex (1,3,5),true,(35047/50000)⟩⟩, .regular ⟨.polynomial 36,[29, 129],⟨areaIndex (1,4,5),true,(35047/50000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 164, 129],⟨areaIndex (0,5,9),true,(44647/125000)⟩⟩, .regular ⟨.polynomial 38,[10, 36, 130],⟨areaIndex (1,5,9),true,(98597/250000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 146, 33],⟨areaIndex (2,3,8),true,(3857/10000)⟩⟩, .regular ⟨.polynomial 40,[44, 147, 22],⟨areaIndex (2,4,8),true,(32727/100000)⟩⟩,
   .regular ⟨.polynomial 41,[41, 19, 133],⟨areaIndex (2,5,9),true,(9121/25000)⟩⟩, .regular ⟨.polynomial 42,[149, 20, 132],⟨areaIndex (2,8,9),true,(314819/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[142, 17, 134],⟨areaIndex (3,5,9),true,(374527/1000000)⟩⟩, .regular ⟨.polynomial 44,[140, 26, 137],⟨areaIndex (4,5,7),true,(76021/250000)⟩⟩,
   .regular ⟨.polynomial 45,[182, 158, 83, 52, 132],⟨areaIndex (1,2,5),true,(56559/500000)⟩⟩, .regular ⟨.polynomial 4,[183, 29, 180, 170, 132],⟨areaIndex (1,2,4),true,(125057/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(125057/1000000)⟩, ⟨areaIndex (1,2,5),true,(56559/500000)⟩, ⟨areaIndex (4,5,7),true,(76021/250000)⟩,
   ⟨areaIndex (3,5,9),true,(374527/1000000)⟩, ⟨areaIndex (2,8,9),true,(314819/1000000)⟩, ⟨areaIndex (2,5,9),true,(9121/25000)⟩,
   ⟨areaIndex (2,4,8),true,(32727/100000)⟩, ⟨areaIndex (2,3,8),true,(3857/10000)⟩, ⟨areaIndex (1,5,9),true,(98597/250000)⟩,
   ⟨areaIndex (0,5,9),true,(44647/125000)⟩, ⟨areaIndex (1,4,5),true,(35047/50000)⟩, ⟨areaIndex (1,3,5),true,(35047/50000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[1, 161, 171, 162, 32],⟨areaIndex (1,2,3),true,(58169/500000)⟩⟩, .regular ⟨.polynomial 6,[164, 6, 162, 161, 85],⟨areaIndex (2,4,9),true,(1197/10000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 5, 13, 163, 86],⟨areaIndex (1,3,9),true,(11991/100000)⟩⟩, .regular ⟨.polynomial 56,[184, 152, 180, 166, 16],⟨areaIndex (0,3,4),true,(1957/15625)⟩⟩,
   .regular ⟨.polynomial 8,[4, 6, 171, 164, 134],⟨areaIndex (2,4,7),true,(117279/1000000)⟩⟩, .regular ⟨.polynomial 57,[165, 153, 3, 156, 36],⟨areaIndex (2,3,4),true,(118849/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 144, 14, 149, 37],⟨areaIndex (1,5,8),true,(79133/500000)⟩⟩, .regular ⟨.polynomial 48,[167, 145, 12, 150, 38],⟨areaIndex (2,5,8),true,(15427/100000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 8, 13, 178, 169, 18, 92],⟨areaIndex (1,4,9),true,(182059/1000000)⟩⟩, .regular ⟨.polynomial 15,[149, 9, 163, 19, 1, 176, 24],⟨areaIndex (2,5,7),true,(75749/500000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 29, 161, 38, 172, 177, 133],⟨areaIndex (1,3,7),true,(110931/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 39, 16, 0, 172, 30, 95],⟨areaIndex (1,7,9),true,(105311/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(105311/1000000)⟩, ⟨areaIndex (1,3,7),true,(110931/1000000)⟩, ⟨areaIndex (2,5,7),true,(75749/500000)⟩,
   ⟨areaIndex (1,4,9),true,(182059/1000000)⟩, ⟨areaIndex (2,5,8),true,(15427/100000)⟩, ⟨areaIndex (1,5,8),true,(79133/500000)⟩,
   ⟨areaIndex (2,3,4),true,(118849/1000000)⟩, ⟨areaIndex (2,4,7),true,(117279/1000000)⟩, ⟨areaIndex (0,3,4),true,(1957/15625)⟩,
   ⟨areaIndex (1,3,9),true,(11991/100000)⟩, ⟨areaIndex (2,4,9),true,(1197/10000)⟩, ⟨areaIndex (1,2,3),true,(58169/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 16,[8, 2, 89, 97, 191, 172, 96],⟨areaIndex (0,4,7),true,(7717/62500)⟩⟩, .regular ⟨.polynomial 17,[183, 3, 90, 14, 180, 175, 136],⟨areaIndex (1,3,7),true,(55471/500000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 20, 19, 163, 175, 157, 98],⟨areaIndex (4,8,9),true,(45521/250000)⟩⟩, .regular ⟨.polynomial 52,[42, 153, 169, 18, 22, 154, 47],⟨areaIndex (3,7,8),true,(134407/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 156, 26, 170, 17, 45, 139],⟨areaIndex (1,7,8),true,(6393/62500)⟩⟩, .regular ⟨.polynomial 53,[11, 156, 168, 42, 177, 43, 101],⟨areaIndex (4,7,9),true,(124119/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[185, 1, 47],⟨areaIndex (1,4,8),true,(78343/250000)⟩⟩, .regular ⟨.polynomial 58,[186, 36, 35],⟨areaIndex (1,4,9),false,(96379/125000)⟩⟩,
   .regular ⟨.polynomial 25,[47, 174, 4],⟨areaIndex (2,3,8),true,(99913/250000)⟩⟩, .regular ⟨.polynomial 26,[16, 175, 50],⟨areaIndex (2,4,8),true,(328363/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 47, 161],⟨areaIndex (2,5,9),true,(373317/1000000)⟩⟩, .regular ⟨.polynomial 30,[166, 8, 161],⟨areaIndex (4,5,9),true,(92021/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(92021/250000)⟩, ⟨areaIndex (2,5,9),true,(373317/1000000)⟩, ⟨areaIndex (2,4,8),true,(328363/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(99913/250000)⟩, ⟨areaIndex (1,4,9),false,(96379/125000)⟩, ⟨areaIndex (1,4,8),true,(78343/250000)⟩,
   ⟨areaIndex (4,7,9),true,(124119/1000000)⟩, ⟨areaIndex (1,7,8),true,(6393/62500)⟩, ⟨areaIndex (3,7,8),true,(134407/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(45521/250000)⟩, ⟨areaIndex (1,3,7),true,(55471/500000)⟩, ⟨areaIndex (0,4,7),true,(7717/62500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 59,[22],⟨areaIndex (2,4,5),false,(8803/10000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(157979/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (4,5,9),false,(626683/1000000)⟩⟩, .support 55 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [31, 40] ⟨areaIndex (2,4,9),true,(127159/1000000)⟩,
   .regular ⟨.polynomial 32,[27],⟨areaIndex (1,2,5),true,(58169/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[165, 15, 208, 49, 206, 10, 178],⟨areaIndex (4,7,8),true,(59293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[161, 12, 204, 17, 214, 30, 201],⟨areaIndex (1,2,7),true,(96387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[161, 33, 50, 198, 30, 25, 193],⟨areaIndex (2,3,7),true,(177859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[162, 34, 51, 199, 29, 180, 35],⟨areaIndex (3,7,9),true,(131981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[48, 3, 16, 200, 204, 5, 37],⟨areaIndex (2,7,9),true,(4159/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[48, 171, 22, 17, 204, 183, 182],⟨areaIndex (3,4,7),true,(99113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[119, 181, 27, 14, 159, 9],⟨areaIndex (2,8,9),false,(499427/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(499427/1000000)⟩, ⟨areaIndex (3,4,7),true,(99113/1000000)⟩, ⟨areaIndex (2,7,9),true,(4159/31250)⟩,
   ⟨areaIndex (3,7,9),true,(131981/1000000)⟩, ⟨areaIndex (2,3,7),true,(177859/1000000)⟩, ⟨areaIndex (1,2,7),true,(96387/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(59293/500000)⟩, ⟨areaIndex (1,2,5),true,(58169/500000)⟩, ⟨areaIndex (2,4,9),true,(127159/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(626683/1000000)⟩, ⟨areaIndex (2,5,9),false,(157979/250000)⟩, ⟨areaIndex (2,4,5),false,(8803/10000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 179, 28, 14, 197, 184, 39],⟨areaIndex (3,8,9),true,(198013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[50, 7, 191, 32, 8, 47, 30],⟨areaIndex (1,5,7),true,(213559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 175, 4, 192, 123, 214, 47],⟨areaIndex (0,5,7),true,(44207/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,9, true⟩,[3, 176, 5, 193, 210, 53],⟨areaIndex (1,7,9),false,(121089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[4, 177, 6, 194, 162, 52],⟨areaIndex (4,7,9),false,(68507/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[14, 179, 26, 184, 219, 50],⟨areaIndex (0,5,8),true,(11801/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[15, 180, 27, 185, 172, 33],⟨areaIndex (1,4,8),false,(592907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, true⟩,[16, 181, 28, 186, 23, 171],⟨areaIndex (1,8,9),false,(787449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[17, 182, 29, 187, 19, 16],⟨areaIndex (2,4,8),false,(150039/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[18, 183, 30, 188, 167, 19],⟨areaIndex (2,8,9),false,(30529/62500)⟩⟩,
   .regular ⟨.polynomial 35,[29, 186],⟨areaIndex (1,3,5),true,(351069/500000)⟩⟩, .regular ⟨.polynomial 36,[30, 187],⟨areaIndex (1,4,5),true,(351069/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(351069/500000)⟩, ⟨areaIndex (1,3,5),true,(351069/500000)⟩, ⟨areaIndex (2,8,9),false,(30529/62500)⟩,
   ⟨areaIndex (2,4,8),false,(150039/250000)⟩, ⟨areaIndex (1,8,9),false,(787449/1000000)⟩, ⟨areaIndex (1,4,8),false,(592907/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(11801/125000)⟩, ⟨areaIndex (4,7,9),false,(68507/200000)⟩, ⟨areaIndex (1,7,9),false,(121089/250000)⟩,
   ⟨areaIndex (0,5,7),true,(44207/250000)⟩, ⟨areaIndex (1,5,7),true,(213559/1000000)⟩, ⟨areaIndex (3,8,9),true,(198013/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 60,[225, 6, 191],⟨areaIndex (0,4,5),true,(35051/125000)⟩⟩, .regular ⟨.polynomial 37,[10, 223, 188],⟨areaIndex (0,5,9),true,(90707/250000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 38, 189],⟨areaIndex (1,5,9),true,(41187/100000)⟩⟩, .regular ⟨.polynomial 39,[19, 205, 35],⟨areaIndex (2,3,8),true,(202633/500000)⟩⟩,
   .regular ⟨.polynomial 40,[47, 206, 22],⟨areaIndex (2,4,8),true,(65773/200000)⟩⟩, .regular ⟨.polynomial 41,[43, 19, 192],⟨areaIndex (2,5,9),true,(188793/500000)⟩⟩,
   .regular ⟨.polynomial 42,[208, 20, 191],⟨areaIndex (2,8,9),true,(19943/62500)⟩⟩, .regular ⟨.polynomial 43,[201, 18, 193],⟨areaIndex (3,5,9),true,(384013/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[199, 26, 196],⟨areaIndex (4,5,7),true,(152293/500000)⟩⟩, .regular ⟨.polynomial 5,[28, 218, 228, 219, 31],⟨areaIndex (1,2,3),true,(59629/500000)⟩⟩,
   .regular ⟨.polynomial 61,[29, 30, 229, 218, 32],⟨areaIndex (1,2,4),true,(63423/500000)⟩⟩, .regular ⟨.polynomial 46,[1, 3, 12, 220, 143],⟨areaIndex (1,3,9),true,(61243/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(61243/500000)⟩, ⟨areaIndex (1,2,4),true,(63423/500000)⟩, ⟨areaIndex (1,2,3),true,(59629/500000)⟩,
   ⟨areaIndex (4,5,7),true,(152293/500000)⟩, ⟨areaIndex (3,5,9),true,(384013/1000000)⟩, ⟨areaIndex (2,8,9),true,(19943/62500)⟩,
   ⟨areaIndex (2,5,9),true,(188793/500000)⟩, ⟨areaIndex (2,4,8),true,(65773/200000)⟩, ⟨areaIndex (2,3,8),true,(202633/500000)⟩,
   ⟨areaIndex (1,5,9),true,(41187/100000)⟩, ⟨areaIndex (0,5,9),true,(90707/250000)⟩, ⟨areaIndex (0,4,5),true,(35051/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 56,[241, 209, 237, 54, 15],⟨areaIndex (0,3,4),true,(63663/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 4, 228, 221, 191],⟨areaIndex (2,4,7),true,(7373/62500)⟩⟩,
   .regular ⟨.polynomial 57,[222, 210, 34, 213, 35],⟨areaIndex (2,3,4),true,(12317/100000)⟩⟩, .regular ⟨.polynomial 62,[14, 201, 13, 206, 36],⟨areaIndex (0,5,8),true,(2983/31250)⟩⟩,
   .regular ⟨.polynomial 47,[16, 202, 13, 207, 37],⟨areaIndex (1,5,8),true,(165319/1000000)⟩⟩, .regular ⟨.polynomial 48,[225, 203, 11, 208, 38],⟨areaIndex (2,5,8),true,(160333/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 7, 12, 236, 227, 18, 150],⟨areaIndex (1,4,9),true,(186293/1000000)⟩⟩, .regular ⟨.polynomial 15,[207, 8, 221, 19, 1, 234, 24],⟨areaIndex (2,5,7),true,(77589/500000)⟩⟩,
   .regular ⟨.polynomial 63,[44, 37, 14, 235, 40, 30, 43],⟨areaIndex (1,7,9),true,(111041/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 1, 34, 154, 248, 229, 153],⟨areaIndex (0,4,7),true,(7771/62500)⟩⟩,
   .regular ⟨.polynomial 51,[14, 17, 16, 219, 231, 213, 154],⟨areaIndex (4,8,9),true,(187489/1000000)⟩⟩, .regular ⟨.polynomial 52,[39, 209, 225, 15, 19, 210, 45],⟨areaIndex (3,7,8),true,(28467/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(28467/200000)⟩, ⟨areaIndex (4,8,9),true,(187489/1000000)⟩, ⟨areaIndex (0,4,7),true,(7771/62500)⟩,
   ⟨areaIndex (1,7,9),true,(111041/1000000)⟩, ⟨areaIndex (2,5,7),true,(77589/500000)⟩, ⟨areaIndex (1,4,9),true,(186293/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(160333/1000000)⟩, ⟨areaIndex (1,5,8),true,(165319/1000000)⟩, ⟨areaIndex (0,5,8),true,(2983/31250)⟩,
   ⟨areaIndex (2,3,4),true,(12317/100000)⟩, ⟨areaIndex (2,4,7),true,(7373/62500)⟩, ⟨areaIndex (0,3,4),true,(63663/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 64,[10, 210, 226, 48, 19, 211, 46],⟨areaIndex (4,7,8),true,(29983/250000)⟩⟩, .regular ⟨.polynomial 20,[14, 213, 25, 227, 44, 0, 48],⟨areaIndex (1,7,8),true,(25857/250000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 213, 225, 40, 234, 41, 158],⟨areaIndex (4,7,9),true,(64273/500000)⟩⟩, .regular ⟨.polynomial 65,[252, 11, 218],⟨areaIndex (0,4,5),true,(17591/62500)⟩⟩,
   .regular ⟨.polynomial 58,[243, 36, 35],⟨areaIndex (1,4,9),false,(733891/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 231, 4],⟨areaIndex (2,4,8),true,(3309/10000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 44, 217],⟨areaIndex (2,5,9),true,(190633/500000)⟩⟩, .regular ⟨.polynomial 66,[222, 6, 219],⟨areaIndex (4,5,7),true,(76483/250000)⟩⟩,
   .regular ⟨.polynomial 30,[223, 9, 218],⟨areaIndex (4,5,9),true,(373489/1000000)⟩⟩, .regular ⟨.polynomial 59,[53],⟨areaIndex (2,4,5),false,(872841/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(626511/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(309367/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(309367/500000)⟩, ⟨areaIndex (2,5,9),false,(626511/1000000)⟩, ⟨areaIndex (2,4,5),false,(872841/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(373489/1000000)⟩, ⟨areaIndex (4,5,7),true,(76483/250000)⟩, ⟨areaIndex (2,5,9),true,(190633/500000)⟩,
   ⟨areaIndex (2,4,8),true,(3309/10000)⟩, ⟨areaIndex (1,4,9),false,(733891/1000000)⟩, ⟨areaIndex (0,4,5),true,(17591/62500)⟩,
   ⟨areaIndex (4,7,9),true,(64273/500000)⟩, ⟨areaIndex (1,7,8),true,(25857/250000)⟩, ⟨areaIndex (4,7,8),true,(29983/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.support 55 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [29, 39] ⟨areaIndex (2,4,9),true,(13189/100000)⟩, .regular ⟨.polynomial 32,[27],⟨areaIndex (1,2,5),true,(59629/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (0,2,5),true,(17591/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[218, 12, 261, 17, 271, 28, 258],⟨areaIndex (1,2,7),true,(1509/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[218, 8, 50, 255, 30, 25, 250],⟨areaIndex (2,3,7),true,(45209/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[219, 9, 51, 256, 30, 249],⟨areaIndex (2,4,7),true,(59081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[220, 10, 52, 257, 30, 238, 34],⟨areaIndex (3,7,9),true,(33483/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[48, 18, 17, 258, 262, 6, 36],⟨areaIndex (2,7,9),true,(67623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[48, 229, 23, 18, 262, 241, 240],⟨areaIndex (3,4,7),true,(49603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 236, 27, 15, 254, 241, 37],⟨areaIndex (3,8,9),true,(8133/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[49, 21, 248, 4, 8, 46, 29],⟨areaIndex (1,5,7),true,(218649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[49, 232, 3, 249, 8, 31, 45],⟨areaIndex (0,5,7),true,(90887/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(90887/500000)⟩, ⟨areaIndex (1,5,7),true,(218649/1000000)⟩, ⟨areaIndex (3,8,9),true,(8133/40000)⟩,
   ⟨areaIndex (3,4,7),true,(49603/500000)⟩, ⟨areaIndex (2,7,9),true,(67623/500000)⟩, ⟨areaIndex (3,7,9),true,(33483/250000)⟩,
   ⟨areaIndex (2,4,7),true,(59081/500000)⟩, ⟨areaIndex (2,3,7),true,(45209/250000)⟩, ⟨areaIndex (1,2,7),true,(1509/15625)⟩,
   ⟨areaIndex (0,2,5),true,(17591/62500)⟩, ⟨areaIndex (1,2,5),true,(59629/500000)⟩, ⟨areaIndex (2,4,9),true,(13189/100000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 234, 25, 239, 20, 46],⟨areaIndex (0,5,8),true,(2421/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 235, 26, 240, 227, 30],⟨areaIndex (1,4,8),false,(294281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, true⟩,[14, 236, 27, 241, 21, 226],⟨areaIndex (1,8,9),false,(779687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[15, 237, 28, 242, 17, 14],⟨areaIndex (2,4,8),false,(590629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[16, 238, 29, 243, 222, 17],⟨areaIndex (2,8,9),false,(482841/1000000)⟩⟩, .regular ⟨.polynomial 35,[27, 241],⟨areaIndex (1,3,5),true,(351639/500000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 242],⟨areaIndex (1,4,5),true,(351639/500000)⟩⟩, .regular ⟨.polynomial 60,[280, 6, 246],⟨areaIndex (0,4,5),true,(7071/25000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 278, 243],⟨areaIndex (0,5,9),true,(183887/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 36, 244],⟨areaIndex (1,5,9),true,(42269/100000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 260, 34],⟨areaIndex (2,3,8),true,(416171/1000000)⟩⟩, .regular ⟨.polynomial 40,[17, 261, 34],⟨areaIndex (2,4,8),true,(165547/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(165547/500000)⟩, ⟨areaIndex (2,3,8),true,(416171/1000000)⟩, ⟨areaIndex (1,5,9),true,(42269/100000)⟩,
   ⟨areaIndex (0,5,9),true,(183887/500000)⟩, ⟨areaIndex (0,4,5),true,(7071/25000)⟩, ⟨areaIndex (1,4,5),true,(351639/500000)⟩,
   ⟨areaIndex (1,3,5),true,(351639/500000)⟩, ⟨areaIndex (2,8,9),false,(482841/1000000)⟩, ⟨areaIndex (2,4,8),false,(590629/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(779687/1000000)⟩, ⟨areaIndex (1,4,8),false,(294281/500000)⟩, ⟨areaIndex (0,5,8),true,(2421/25000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[40, 16, 247],⟨areaIndex (2,5,9),true,(5991/15625)⟩⟩, .regular ⟨.polynomial 42,[263, 17, 246],⟨areaIndex (2,8,9),true,(160623/500000)⟩⟩,
   .regular ⟨.polynomial 43,[256, 16, 248],⟨areaIndex (3,5,9),true,(15573/40000)⟩⟩, .regular ⟨.polynomial 5,[25, 272, 282, 273, 28],⟨areaIndex (1,2,3),true,(1509/12500)⟩⟩,
   .regular ⟨.polynomial 61,[26, 27, 283, 272, 29],⟨areaIndex (1,2,4),true,(64717/500000)⟩⟩, .regular ⟨.polynomial 46,[1, 2, 11, 274, 197],⟨areaIndex (1,3,9),true,(123929/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[295, 263, 291, 51, 14],⟨areaIndex (0,3,4),true,(6503/50000)⟩⟩, .regular ⟨.polynomial 8,[2, 35, 282, 275, 245],⟨areaIndex (2,4,7),true,(5953/50000)⟩⟩,
   .regular ⟨.polynomial 57,[276, 264, 31, 267, 32],⟨areaIndex (2,3,4),true,(125463/1000000)⟩⟩, .regular ⟨.polynomial 62,[13, 255, 12, 260, 33],⟨areaIndex (0,5,8),true,(97791/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 256, 12, 261, 34],⟨areaIndex (1,5,8),true,(4231/25000)⟩⟩, .regular ⟨.polynomial 48,[279, 257, 10, 262, 35],⟨areaIndex (2,5,8),true,(163271/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(163271/1000000)⟩, ⟨areaIndex (1,5,8),true,(4231/25000)⟩, ⟨areaIndex (0,5,8),true,(97791/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(125463/1000000)⟩, ⟨areaIndex (2,4,7),true,(5953/50000)⟩, ⟨areaIndex (0,3,4),true,(6503/50000)⟩,
   ⟨areaIndex (1,3,9),true,(123929/1000000)⟩, ⟨areaIndex (1,2,4),true,(64717/500000)⟩, ⟨areaIndex (1,2,3),true,(1509/12500)⟩,
   ⟨areaIndex (3,5,9),true,(15573/40000)⟩, ⟨areaIndex (2,8,9),true,(160623/500000)⟩, ⟨areaIndex (2,5,9),true,(5991/15625)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 14,[9, 7, 11, 290, 281, 17, 204],⟨areaIndex (1,4,9),true,(473/2500)⟩⟩, .regular ⟨.polynomial 15,[261, 8, 275, 18, 1, 288, 23],⟨areaIndex (2,5,7),true,(157377/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[41, 34, 13, 289, 37, 27, 40],⟨areaIndex (1,7,9),true,(115217/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 1, 30, 36, 302, 283, 207],⟨areaIndex (0,4,7),true,(125417/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 16, 15, 273, 285, 267, 208],⟨areaIndex (4,8,9),true,(19097/100000)⟩⟩, .regular ⟨.polynomial 52,[36, 263, 279, 14, 18, 264, 42],⟨areaIndex (3,7,8),true,(36603/250000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 264, 280, 45, 18, 265, 43],⟨areaIndex (4,7,8),true,(61131/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 267, 24, 281, 41, 0, 45],⟨areaIndex (1,7,8),true,(105429/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 267, 279, 36, 288, 37, 212],⟨areaIndex (4,7,9),true,(65257/500000)⟩⟩, .regular ⟨.polynomial 65,[306, 11, 272],⟨areaIndex (0,4,5),true,(283791/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 284, 3],⟨areaIndex (2,4,8),true,(167161/500000)⟩⟩, .regular ⟨.polynomial 27,[9, 39, 270],⟨areaIndex (2,5,9),true,(385623/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(385623/1000000)⟩, ⟨areaIndex (2,4,8),true,(167161/500000)⟩, ⟨areaIndex (0,4,5),true,(283791/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(65257/500000)⟩, ⟨areaIndex (1,7,8),true,(105429/1000000)⟩, ⟨areaIndex (4,7,8),true,(61131/500000)⟩,
   ⟨areaIndex (3,7,8),true,(36603/250000)⟩, ⟨areaIndex (4,8,9),true,(19097/100000)⟩, ⟨areaIndex (0,4,7),true,(125417/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(115217/1000000)⟩, ⟨areaIndex (2,5,7),true,(157377/1000000)⟩, ⟨areaIndex (1,4,9),true,(473/2500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 66,[275, 5, 272],⟨areaIndex (4,5,7),true,(154131/500000)⟩⟩, .regular ⟨.polynomial 30,[276, 8, 271],⟨areaIndex (4,5,9),true,(37697/100000)⟩⟩,
   .regular ⟨.polynomial 59,[49],⟨areaIndex (2,4,5),false,(86811/100000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(62303/100000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(614377/1000000)⟩⟩, .support 55 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [27, 37] ⟨areaIndex (2,4,9),true,(67887/500000)⟩,
   .regular ⟨.polynomial 32,[26],⟨areaIndex (1,2,5),true,(1509/12500)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (0,2,5),true,(283791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[271, 11, 314, 16, 324, 27, 311],⟨areaIndex (1,2,7),true,(96849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[271, 8, 46, 308, 29, 24, 303],⟨areaIndex (2,3,7),true,(182373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[272, 9, 47, 309, 29, 302],⟨areaIndex (2,4,7),true,(59701/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[273, 10, 48, 310, 29, 291, 32],⟨areaIndex (3,7,9),true,(5403/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(5403/40000)⟩, ⟨areaIndex (2,4,7),true,(59701/500000)⟩, ⟨areaIndex (2,3,7),true,(182373/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(96849/1000000)⟩, ⟨areaIndex (0,2,5),true,(283791/1000000)⟩, ⟨areaIndex (1,2,5),true,(1509/12500)⟩,
   ⟨areaIndex (2,4,9),true,(67887/500000)⟩, ⟨areaIndex (4,5,9),false,(614377/1000000)⟩, ⟨areaIndex (2,5,9),false,(62303/100000)⟩,
   ⟨areaIndex (2,4,5),false,(86811/100000)⟩, ⟨areaIndex (4,5,9),true,(37697/100000)⟩, ⟨areaIndex (4,5,7),true,(154131/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[46, 17, 16, 311, 315, 6, 34],⟨areaIndex (2,7,9),true,(136727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[46, 282, 22, 17, 315, 294, 293],⟨areaIndex (3,4,7),true,(24817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 289, 26, 15, 307, 294, 35],⟨areaIndex (3,8,9),true,(207119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[47, 20, 301, 4, 8, 44, 28],⟨areaIndex (1,5,7),true,(222257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[47, 285, 3, 302, 8, 30, 43],⟨areaIndex (0,5,7),true,(185617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 287, 24, 292, 19, 44],⟨areaIndex (0,5,8),true,(98629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 288, 25, 293, 280, 29],⟨areaIndex (1,4,8),false,(146511/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 289, 26, 294, 16, 13],⟨areaIndex (2,4,8),false,(584741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[15, 290, 27, 295, 274, 16],⟨areaIndex (2,8,9),false,(95879/200000)⟩⟩, .regular ⟨.polynomial 35,[25, 293],⟨areaIndex (1,3,5),true,(705279/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 294],⟨areaIndex (1,4,5),true,(705279/1000000)⟩⟩, .regular ⟨.polynomial 60,[332, 5, 298],⟨areaIndex (0,4,5),true,(284629/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(284629/1000000)⟩, ⟨areaIndex (1,4,5),true,(705279/1000000)⟩, ⟨areaIndex (1,3,5),true,(705279/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(95879/200000)⟩, ⟨areaIndex (2,4,8),false,(584741/1000000)⟩, ⟨areaIndex (1,4,8),false,(146511/250000)⟩,
   ⟨areaIndex (0,5,8),true,(98629/1000000)⟩, ⟨areaIndex (0,5,7),true,(185617/1000000)⟩, ⟨areaIndex (1,5,7),true,(222257/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(207119/1000000)⟩, ⟨areaIndex (3,4,7),true,(24817/250000)⟩, ⟨areaIndex (2,7,9),true,(136727/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[7, 330, 295],⟨areaIndex (0,5,9),true,(371617/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 34, 296],⟨areaIndex (1,5,9),true,(215237/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 312, 32],⟨areaIndex (2,3,8),true,(84357/200000)⟩⟩, .regular ⟨.polynomial 40,[16, 313, 32],⟨areaIndex (2,4,8),true,(41833/125000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 15, 299],⟨areaIndex (2,5,9),true,(12097/31250)⟩⟩, .regular ⟨.polynomial 42,[315, 16, 298],⟨areaIndex (2,8,9),true,(322727/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[308, 15, 300],⟨areaIndex (3,5,9),true,(393119/1000000)⟩⟩, .regular ⟨.polynomial 5,[24, 324, 334, 325, 27],⟨areaIndex (1,2,3),true,(121613/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 26, 335, 324, 28],⟨areaIndex (1,2,4),true,(131219/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 2, 11, 326, 249],⟨areaIndex (1,3,9),true,(62513/500000)⟩⟩,
   .regular ⟨.polynomial 56,[347, 315, 343, 49, 14],⟨areaIndex (0,3,4),true,(26347/200000)⟩⟩, .regular ⟨.polynomial 8,[2, 34, 334, 327, 297],⟨areaIndex (2,4,7),true,(60013/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(60013/500000)⟩, ⟨areaIndex (0,3,4),true,(26347/200000)⟩, ⟨areaIndex (1,3,9),true,(62513/500000)⟩,
   ⟨areaIndex (1,2,4),true,(131219/1000000)⟩, ⟨areaIndex (1,2,3),true,(121613/1000000)⟩, ⟨areaIndex (3,5,9),true,(393119/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(322727/1000000)⟩, ⟨areaIndex (2,5,9),true,(12097/31250)⟩, ⟨areaIndex (2,4,8),true,(41833/125000)⟩,
   ⟨areaIndex (2,3,8),true,(84357/200000)⟩, ⟨areaIndex (1,5,9),true,(215237/500000)⟩, ⟨areaIndex (0,5,9),true,(371617/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 57,[328, 316, 30, 319, 31],⟨areaIndex (2,3,4),true,(126941/1000000)⟩⟩, .regular ⟨.polynomial 62,[13, 307, 12, 312, 32],⟨areaIndex (0,5,8),true,(99337/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 308, 12, 313, 33],⟨areaIndex (1,5,8),true,(85961/500000)⟩⟩, .regular ⟨.polynomial 48,[331, 309, 10, 314, 34],⟨areaIndex (2,5,8),true,(32997/200000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 7, 11, 342, 333, 17, 256],⟨areaIndex (1,4,9),true,(191311/1000000)⟩⟩, .regular ⟨.polynomial 15,[313, 8, 327, 18, 1, 340, 22],⟨areaIndex (2,5,7),true,(79463/500000)⟩⟩,
   .regular ⟨.polynomial 63,[40, 33, 13, 341, 36, 26, 39],⟨areaIndex (1,7,9),true,(118287/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 1, 29, 35, 354, 335, 259],⟨areaIndex (0,4,7),true,(126207/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 16, 15, 325, 337, 319, 260],⟨areaIndex (4,8,9),true,(4857/25000)⟩⟩, .regular ⟨.polynomial 52,[35, 315, 331, 14, 18, 316, 41],⟨areaIndex (3,7,8),true,(2326/15625)⟩⟩,
   .regular ⟨.polynomial 64,[10, 316, 332, 44, 18, 317, 42],⟨areaIndex (4,7,8),true,(62071/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 319, 24, 333, 40, 0, 44],⟨areaIndex (1,7,8),true,(26719/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(26719/250000)⟩, ⟨areaIndex (4,7,8),true,(62071/500000)⟩, ⟨areaIndex (3,7,8),true,(2326/15625)⟩,
   ⟨areaIndex (4,8,9),true,(4857/25000)⟩, ⟨areaIndex (0,4,7),true,(126207/1000000)⟩, ⟨areaIndex (1,7,9),true,(118287/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(79463/500000)⟩, ⟨areaIndex (1,4,9),true,(191311/1000000)⟩, ⟨areaIndex (2,5,8),true,(32997/200000)⟩,
   ⟨areaIndex (1,5,8),true,(85961/500000)⟩, ⟨areaIndex (0,5,8),true,(99337/1000000)⟩, ⟨areaIndex (2,3,4),true,(126941/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[11, 319, 331, 35, 340, 36, 264],⟨areaIndex (4,7,9),true,(131703/1000000)⟩⟩, .regular ⟨.polynomial 65,[358, 11, 324],⟨areaIndex (0,4,5),true,(285337/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 336, 3],⟨areaIndex (2,4,8),true,(21073/62500)⟩⟩, .regular ⟨.polynomial 27,[9, 38, 322],⟨areaIndex (2,5,9),true,(388653/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[327, 5, 324],⟨areaIndex (4,5,7),true,(155071/500000)⟩⟩, .regular ⟨.polynomial 30,[328, 8, 323],⟨areaIndex (4,5,9),true,(9507/25000)⟩⟩,
   .regular ⟨.polynomial 59,[48],⟨areaIndex (2,4,5),false,(432113/500000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(15493/25000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(611347/1000000)⟩⟩, .support 55 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [27, 37] ⟨areaIndex (2,4,9),true,(69129/500000)⟩,
   .regular ⟨.polynomial 32,[26],⟨areaIndex (1,2,5),true,(121613/1000000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (0,2,5),true,(285337/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(285337/1000000)⟩, ⟨areaIndex (1,2,5),true,(121613/1000000)⟩, ⟨areaIndex (2,4,9),true,(69129/500000)⟩,
   ⟨areaIndex (4,5,9),false,(611347/1000000)⟩, ⟨areaIndex (2,5,9),false,(15493/25000)⟩, ⟨areaIndex (2,4,5),false,(432113/500000)⟩,
   ⟨areaIndex (4,5,9),true,(9507/25000)⟩, ⟨areaIndex (4,5,7),true,(155071/500000)⟩, ⟨areaIndex (2,5,9),true,(388653/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(21073/62500)⟩, ⟨areaIndex (0,4,5),true,(285337/1000000)⟩, ⟨areaIndex (4,7,9),true,(131703/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[323, 11, 366, 16, 376, 27, 363],⟨areaIndex (1,2,7),true,(48519/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[323, 8, 45, 360, 29, 24, 355],⟨areaIndex (2,3,7),true,(91669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[324, 9, 46, 361, 29, 354],⟨areaIndex (2,4,7),true,(60153/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[325, 10, 47, 362, 29, 343, 32],⟨areaIndex (3,7,9),true,(135927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[45, 17, 16, 363, 367, 6, 34],⟨areaIndex (2,7,9),true,(137709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 340, 25, 14, 358, 345, 34],⟨areaIndex (3,8,9),true,(26261/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[46, 19, 352, 3, 7, 43, 27],⟨areaIndex (1,5,7),true,(28099/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[46, 336, 2, 353, 7, 29, 42],⟨areaIndex (0,5,7),true,(2353/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[47, 337, 3, 354, 31, 349, 348],⟨areaIndex (3,4,7),true,(1556/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 339, 24, 344, 19, 44],⟨areaIndex (0,5,8),true,(99937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 340, 25, 345, 332, 29],⟨areaIndex (1,4,8),false,(292129/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 341, 26, 346, 16, 13],⟨areaIndex (2,4,8),false,(580257/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(580257/1000000)⟩, ⟨areaIndex (1,4,8),false,(292129/500000)⟩, ⟨areaIndex (0,5,8),true,(99937/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(1556/15625)⟩, ⟨areaIndex (0,5,7),true,(2353/12500)⟩, ⟨areaIndex (1,5,7),true,(28099/125000)⟩,
   ⟨areaIndex (3,8,9),true,(26261/125000)⟩, ⟨areaIndex (2,7,9),true,(137709/1000000)⟩, ⟨areaIndex (3,7,9),true,(135927/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(60153/500000)⟩, ⟨areaIndex (2,3,7),true,(91669/500000)⟩, ⟨areaIndex (1,2,7),true,(48519/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[15, 342, 27, 347, 326, 16],⟨areaIndex (2,8,9),false,(23819/50000)⟩⟩, .regular ⟨.polynomial 36,[25, 345],⟨areaIndex (1,4,5),true,(353363/500000)⟩⟩,
   .regular ⟨.polynomial 60,[383, 4, 349],⟨areaIndex (0,4,5),true,(285937/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 381, 346],⟨areaIndex (0,5,9),true,(2339/6250)⟩⟩,
   .regular ⟨.polynomial 38,[9, 33, 347],⟨areaIndex (1,5,9),true,(436079/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 363, 31],⟨areaIndex (2,3,8),true,(212601/500000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 364, 31],⟨areaIndex (2,4,8),true,(42181/125000)⟩⟩, .regular ⟨.polynomial 41,[37, 14, 350],⟨areaIndex (2,5,9),true,(77927/200000)⟩⟩,
   .regular ⟨.polynomial 42,[366, 15, 349],⟨areaIndex (2,8,9),true,(323709/1000000)⟩⟩, .regular ⟨.polynomial 43,[359, 15, 351],⟨areaIndex (3,5,9),true,(49511/125000)⟩⟩,
   .regular ⟨.polynomial 5,[23, 375, 385, 376, 26],⟨areaIndex (1,2,3),true,(122397/1000000)⟩⟩, .regular ⟨.polynomial 61,[24, 25, 386, 375, 27],⟨areaIndex (1,2,4),true,(132603/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(132603/1000000)⟩, ⟨areaIndex (1,2,3),true,(122397/1000000)⟩, ⟨areaIndex (3,5,9),true,(49511/125000)⟩,
   ⟨areaIndex (2,8,9),true,(323709/1000000)⟩, ⟨areaIndex (2,5,9),true,(77927/200000)⟩, ⟨areaIndex (2,4,8),true,(42181/125000)⟩,
   ⟨areaIndex (2,3,8),true,(212601/500000)⟩, ⟨areaIndex (1,5,9),true,(436079/1000000)⟩, ⟨areaIndex (0,5,9),true,(2339/6250)⟩,
   ⟨areaIndex (0,4,5),true,(285937/1000000)⟩, ⟨areaIndex (1,4,5),true,(353363/500000)⟩, ⟨areaIndex (2,8,9),false,(23819/50000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 56,[397, 365, 393, 47, 12],⟨areaIndex (0,3,4),true,(13299/100000)⟩⟩, .regular ⟨.polynomial 8,[1, 32, 384, 377, 347],⟨areaIndex (2,4,7),true,(120793/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[378, 366, 28, 369, 29],⟨areaIndex (2,3,4),true,(31987/250000)⟩⟩, .regular ⟨.polynomial 62,[12, 357, 11, 362, 30],⟨areaIndex (0,5,8),true,(25107/250000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 358, 11, 363, 31],⟨areaIndex (1,5,8),true,(173847/1000000)⟩⟩, .regular ⟨.polynomial 48,[381, 359, 9, 364, 32],⟨areaIndex (2,5,8),true,(41547/250000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 6, 10, 392, 383, 16, 306],⟨areaIndex (1,4,9),true,(1929/10000)⟩⟩, .regular ⟨.polynomial 15,[363, 7, 377, 17, 1, 390, 20],⟨areaIndex (2,5,7),true,(80027/500000)⟩⟩,
   .regular ⟨.polynomial 63,[38, 31, 12, 391, 34, 25, 37],⟨areaIndex (1,7,9),true,(120589/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 1, 24, 33, 404, 385, 309],⟨areaIndex (0,4,7),true,(126861/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 15, 14, 375, 387, 369, 310],⟨areaIndex (4,8,9),true,(196851/1000000)⟩⟩, .regular ⟨.polynomial 52,[33, 365, 381, 13, 17, 366, 39],⟨areaIndex (3,7,8),true,(75381/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(75381/500000)⟩, ⟨areaIndex (4,8,9),true,(196851/1000000)⟩, ⟨areaIndex (0,4,7),true,(126861/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(120589/1000000)⟩, ⟨areaIndex (2,5,7),true,(80027/500000)⟩, ⟨areaIndex (1,4,9),true,(1929/10000)⟩,
   ⟨areaIndex (2,5,8),true,(41547/250000)⟩, ⟨areaIndex (1,5,8),true,(173847/1000000)⟩, ⟨areaIndex (0,5,8),true,(25107/250000)⟩,
   ⟨areaIndex (2,3,4),true,(31987/250000)⟩, ⟨areaIndex (2,4,7),true,(120793/1000000)⟩, ⟨areaIndex (0,3,4),true,(13299/100000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 64,[10, 366, 382, 42, 17, 367, 40],⟨areaIndex (4,7,8),true,(62917/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 369, 23, 383, 38, 0, 42],⟨areaIndex (1,7,8),true,(27007/250000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 369, 381, 33, 390, 34, 314],⟨areaIndex (4,7,9),true,(16571/125000)⟩⟩, .regular ⟨.polynomial 65,[408, 11, 374],⟨areaIndex (0,4,5),true,(71607/250000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 386, 3],⟨areaIndex (2,4,8),true,(339627/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 36, 372],⟨areaIndex (2,5,9),true,(390763/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[377, 5, 374],⟨areaIndex (4,5,7),true,(155917/500000)⟩⟩, .regular ⟨.polynomial 30,[378, 8, 373],⟨areaIndex (4,5,9),true,(382851/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[46],⟨areaIndex (2,4,5),false,(430871/500000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(617149/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(609237/1000000)⟩⟩, .support 55 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [26, 35] ⟨areaIndex (2,4,9),true,(140097/1000000)⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(140097/1000000)⟩, ⟨areaIndex (4,5,9),false,(609237/1000000)⟩, ⟨areaIndex (2,5,9),false,(617149/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(430871/500000)⟩, ⟨areaIndex (4,5,9),true,(382851/1000000)⟩, ⟨areaIndex (4,5,7),true,(155917/500000)⟩,
   ⟨areaIndex (2,5,9),true,(390763/1000000)⟩, ⟨areaIndex (2,4,8),true,(339627/1000000)⟩, ⟨areaIndex (0,4,5),true,(71607/250000)⟩,
   ⟨areaIndex (4,7,9),true,(16571/125000)⟩, ⟨areaIndex (1,7,8),true,(27007/250000)⟩, ⟨areaIndex (4,7,8),true,(62917/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[25],⟨areaIndex (1,2,5),true,(122397/1000000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (0,2,5),true,(71607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[373, 11, 416, 16, 426, 26, 413],⟨areaIndex (1,2,7),true,(3037/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[373, 8, 44, 410, 28, 24, 405],⟨areaIndex (2,3,7),true,(11507/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[374, 9, 45, 411, 28, 404],⟨areaIndex (2,4,7),true,(121047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[42, 16, 15, 412, 416, 5, 32],⟨areaIndex (2,7,9),true,(138431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 389, 24, 13, 407, 394, 32],⟨areaIndex (3,8,9),true,(53113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[43, 18, 401, 2, 6, 41, 26],⟨areaIndex (1,5,7),true,(113391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[43, 385, 2, 402, 6, 28, 40],⟨areaIndex (0,5,7),true,(190193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[10, 387, 22, 392, 17, 41],⟨areaIndex (0,5,8),true,(2017/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[11, 388, 23, 393, 380, 27],⟨areaIndex (1,4,8),false,(291493/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[12, 389, 24, 394, 14, 11],⟨areaIndex (2,4,8),false,(577267/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(577267/1000000)⟩, ⟨areaIndex (1,4,8),false,(291493/500000)⟩, ⟨areaIndex (0,5,8),true,(2017/20000)⟩,
   ⟨areaIndex (0,5,7),true,(190193/1000000)⟩, ⟨areaIndex (1,5,7),true,(113391/500000)⟩, ⟨areaIndex (3,8,9),true,(53113/250000)⟩,
   ⟨areaIndex (2,7,9),true,(138431/1000000)⟩, ⟨areaIndex (2,4,7),true,(121047/1000000)⟩, ⟨areaIndex (2,3,7),true,(11507/62500)⟩,
   ⟨areaIndex (1,2,7),true,(3037/31250)⟩, ⟨areaIndex (0,2,5),true,(71607/250000)⟩, ⟨areaIndex (1,2,5),true,(122397/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[13, 390, 25, 395, 374, 14],⟨areaIndex (2,8,9),false,(474097/1000000)⟩⟩, .regular ⟨.polynomial 36,[23, 393],⟨areaIndex (1,4,5),true,(353939/500000)⟩⟩,
   .regular ⟨.polynomial 60,[431, 4, 397],⟨areaIndex (0,4,5),true,(5737/20000)⟩⟩, .regular ⟨.polynomial 37,[6, 429, 394],⟨areaIndex (0,5,9),true,(376193/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 31, 395],⟨areaIndex (1,5,9),true,(440371/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 411, 29],⟨areaIndex (2,3,8),true,(213937/500000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 412, 29],⟨areaIndex (2,4,8),true,(339881/1000000)⟩⟩, .regular ⟨.polynomial 41,[35, 13, 398],⟨areaIndex (2,5,9),true,(78297/200000)⟩⟩,
   .regular ⟨.polynomial 42,[414, 14, 397],⟨areaIndex (2,8,9),true,(324431/1000000)⟩⟩, .regular ⟨.polynomial 43,[407, 14, 399],⟨areaIndex (3,5,9),true,(99613/250000)⟩⟩,
   .regular ⟨.polynomial 5,[21, 423, 433, 424, 24],⟨areaIndex (1,2,3),true,(4921/40000)⟩⟩, .regular ⟨.polynomial 61,[22, 23, 434, 423, 25],⟨areaIndex (1,2,4),true,(2089/15625)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(2089/15625)⟩, ⟨areaIndex (1,2,3),true,(4921/40000)⟩, ⟨areaIndex (3,5,9),true,(99613/250000)⟩,
   ⟨areaIndex (2,8,9),true,(324431/1000000)⟩, ⟨areaIndex (2,5,9),true,(78297/200000)⟩, ⟨areaIndex (2,4,8),true,(339881/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(213937/500000)⟩, ⟨areaIndex (1,5,9),true,(440371/1000000)⟩, ⟨areaIndex (0,5,9),true,(376193/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(5737/20000)⟩, ⟨areaIndex (1,4,5),true,(353939/500000)⟩, ⟨areaIndex (2,8,9),false,(474097/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 8,[0, 29, 431, 424, 394],⟨areaIndex (2,4,7),true,(60717/500000)⟩⟩, .regular ⟨.polynomial 57,[425, 413, 25, 416, 26],⟨areaIndex (2,3,4),true,(4021/31250)⟩⟩,
   .regular ⟨.polynomial 62,[11, 404, 10, 409, 27],⟨areaIndex (0,5,8),true,(101213/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 405, 10, 410, 28],⟨areaIndex (1,5,8),true,(2191/12500)⟩⟩,
   .regular ⟨.polynomial 48,[428, 406, 8, 411, 29],⟨areaIndex (2,5,8),true,(83523/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 5, 9, 439, 430, 15, 353],⟨areaIndex (1,4,9),true,(194141/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[410, 6, 424, 16, 1, 437, 19],⟨areaIndex (2,5,7),true,(80449/500000)⟩⟩, .regular ⟨.polynomial 63,[35, 28, 11, 438, 31, 23, 34],⟨areaIndex (1,7,9),true,(61147/500000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 13, 12, 421, 433, 415, 356],⟨areaIndex (4,8,9),true,(198989/1000000)⟩⟩, .regular ⟨.polynomial 52,[29, 411, 427, 11, 15, 412, 35],⟨areaIndex (3,7,8),true,(30453/200000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 412, 428, 38, 15, 413, 36],⟨areaIndex (4,7,8),true,(127209/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 415, 21, 429, 34, 0, 38],⟨areaIndex (1,7,8),true,(108891/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(108891/1000000)⟩, ⟨areaIndex (4,7,8),true,(127209/1000000)⟩, ⟨areaIndex (3,7,8),true,(30453/200000)⟩,
   ⟨areaIndex (4,8,9),true,(198989/1000000)⟩, ⟨areaIndex (1,7,9),true,(61147/500000)⟩, ⟨areaIndex (2,5,7),true,(80449/500000)⟩,
   ⟨areaIndex (1,4,9),true,(194141/1000000)⟩, ⟨areaIndex (2,5,8),true,(83523/500000)⟩, ⟨areaIndex (1,5,8),true,(2191/12500)⟩,
   ⟨areaIndex (0,5,8),true,(101213/1000000)⟩, ⟨areaIndex (2,3,4),true,(4021/31250)⟩, ⟨areaIndex (2,4,7),true,(60717/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 65,[453, 9, 419],⟨areaIndex (0,4,5),true,(287213/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 431, 2],⟨areaIndex (2,4,8),true,(341643/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 32, 417],⟨areaIndex (2,5,9),true,(392329/1000000)⟩⟩, .regular ⟨.polynomial 66,[422, 4, 419],⟨areaIndex (4,5,7),true,(313209/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[423, 7, 418],⟨areaIndex (4,5,9),true,(384989/1000000)⟩⟩, .regular ⟨.polynomial 59,[41],⟨areaIndex (2,4,5),false,(859903/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(615011/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(607671/1000000)⟩⟩,
   .support 55 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 32] ⟨areaIndex (2,4,9),true,(70679/500000)⟩, .regular ⟨.polynomial 32,[22],⟨areaIndex (1,2,5),true,(4921/40000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (0,2,5),true,(287213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[417, 7, 39, 454, 24, 21, 449],⟨areaIndex (2,3,7),true,(184711/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(184711/1000000)⟩, ⟨areaIndex (0,2,5),true,(287213/1000000)⟩, ⟨areaIndex (1,2,5),true,(4921/40000)⟩,
   ⟨areaIndex (2,4,9),true,(70679/500000)⟩, ⟨areaIndex (4,5,9),false,(607671/1000000)⟩, ⟨areaIndex (2,5,9),false,(615011/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(859903/1000000)⟩, ⟨areaIndex (4,5,9),true,(384989/1000000)⟩, ⟨areaIndex (4,5,7),true,(313209/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(392329/1000000)⟩, ⟨areaIndex (2,4,8),true,(341643/1000000)⟩, ⟨areaIndex (0,4,5),true,(287213/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[418, 8, 40, 455, 24, 448],⟨areaIndex (2,4,7),true,(121643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[38, 14, 13, 456, 460, 4, 28],⟨areaIndex (2,7,9),true,(138951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 433, 21, 12, 451, 438, 28],⟨areaIndex (3,8,9),true,(214357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[39, 16, 445, 2, 5, 37, 23],⟨areaIndex (1,5,7),true,(114129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[39, 429, 2, 446, 5, 25, 36],⟨areaIndex (0,5,7),true,(191639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[9, 431, 20, 436, 16, 37],⟨areaIndex (0,5,8),true,(101529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[10, 432, 21, 437, 424, 24],⟨areaIndex (1,4,8),false,(582027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 433, 22, 438, 13, 10],⟨areaIndex (2,4,8),false,(115013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[12, 434, 23, 439, 418, 13],⟨areaIndex (2,8,9),false,(94449/200000)⟩⟩, .regular ⟨.polynomial 36,[21, 437],⟨areaIndex (1,4,5),true,(708741/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[475, 4, 441],⟨areaIndex (0,4,5),true,(287529/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 473, 438],⟨areaIndex (0,5,9),true,(377639/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(377639/1000000)⟩, ⟨areaIndex (0,4,5),true,(287529/1000000)⟩, ⟨areaIndex (1,4,5),true,(708741/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(94449/200000)⟩, ⟨areaIndex (2,4,8),false,(115013/200000)⟩, ⟨areaIndex (1,4,8),false,(582027/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(101529/1000000)⟩, ⟨areaIndex (0,5,7),true,(191639/1000000)⟩, ⟨areaIndex (1,5,7),true,(114129/500000)⟩,
   ⟨areaIndex (3,8,9),true,(214357/1000000)⟩, ⟨areaIndex (2,7,9),true,(138951/1000000)⟩, ⟨areaIndex (2,4,7),true,(121643/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 38,[8, 28, 439],⟨areaIndex (1,5,9),true,(13861/31250)⟩⟩, .regular ⟨.polynomial 39,[13, 455, 27],⟨areaIndex (2,3,8),true,(53747/125000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 456, 27],⟨areaIndex (2,4,8),true,(85463/250000)⟩⟩, .regular ⟨.polynomial 41,[32, 13, 442],⟨areaIndex (2,5,9),true,(392849/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[458, 14, 441],⟨areaIndex (2,8,9),true,(324951/1000000)⟩⟩, .regular ⟨.polynomial 43,[451, 14, 443],⟨areaIndex (3,5,9),true,(400357/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[20, 467, 477, 468, 23],⟨areaIndex (1,2,3),true,(123547/1000000)⟩⟩, .regular ⟨.polynomial 61,[21, 22, 478, 467, 24],⟨areaIndex (1,2,4),true,(33639/250000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 28, 475, 468, 438],⟨areaIndex (2,4,7),true,(30487/250000)⟩⟩, .regular ⟨.polynomial 57,[469, 457, 24, 460, 25],⟨areaIndex (2,3,4),true,(32299/250000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 448, 10, 453, 26],⟨areaIndex (0,5,8),true,(101799/1000000)⟩⟩, .regular ⟨.polynomial 48,[471, 449, 7, 454, 27],⟨areaIndex (2,5,8),true,(33537/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(33537/200000)⟩, ⟨areaIndex (0,5,8),true,(101799/1000000)⟩, ⟨areaIndex (2,3,4),true,(32299/250000)⟩,
   ⟨areaIndex (2,4,7),true,(30487/250000)⟩, ⟨areaIndex (1,2,4),true,(33639/250000)⟩, ⟨areaIndex (1,2,3),true,(123547/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(400357/1000000)⟩, ⟨areaIndex (2,8,9),true,(324951/1000000)⟩, ⟨areaIndex (2,5,9),true,(392849/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(85463/250000)⟩, ⟨areaIndex (2,3,8),true,(53747/125000)⟩, ⟨areaIndex (1,5,9),true,(13861/31250)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 67,[483, 6, 11, 473, 29],⟨areaIndex (1,3,9),true,(127613/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 5, 9, 483, 474, 15, 397],⟨areaIndex (1,4,9),true,(48777/250000)⟩⟩,
   .regular ⟨.polynomial 15,[454, 6, 468, 16, 2, 481, 19],⟨areaIndex (2,5,7),true,(161541/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 12, 11, 464, 476, 458, 399],⟨areaIndex (4,8,9),true,(200713/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[28, 454, 470, 10, 14, 455, 33],⟨areaIndex (3,7,8),true,(153491/1000000)⟩⟩, .regular ⟨.polynomial 64,[8, 455, 471, 36, 14, 456, 34],⟨areaIndex (4,7,8),true,(128351/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 458, 20, 472, 32, 0, 36],⟨areaIndex (1,7,8),true,(109567/1000000)⟩⟩, .regular ⟨.polynomial 65,[496, 8, 462],⟨areaIndex (0,4,5),true,(287799/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 474, 2],⟨areaIndex (2,4,8),true,(343299/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 31, 460],⟨areaIndex (2,5,9),true,(98373/250000)⟩⟩,
   .regular ⟨.polynomial 66,[465, 4, 462],⟨areaIndex (4,5,7),true,(314351/1000000)⟩⟩, .regular ⟨.polynomial 30,[466, 7, 461],⟨areaIndex (4,5,9),true,(386713/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(386713/1000000)⟩, ⟨areaIndex (4,5,7),true,(314351/1000000)⟩, ⟨areaIndex (2,5,9),true,(98373/250000)⟩,
   ⟨areaIndex (2,4,8),true,(343299/1000000)⟩, ⟨areaIndex (0,4,5),true,(287799/1000000)⟩, ⟨areaIndex (1,7,8),true,(109567/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(128351/1000000)⟩, ⟨areaIndex (3,7,8),true,(153491/1000000)⟩, ⟨areaIndex (4,8,9),true,(200713/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(161541/1000000)⟩, ⟨areaIndex (1,4,9),true,(48777/250000)⟩, ⟨areaIndex (1,3,9),true,(127613/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 59,[39],⟨areaIndex (2,4,5),false,(429321/500000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(613287/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(151627/250000)⟩⟩, .support 55 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [22, 31] ⟨areaIndex (2,4,9),true,(35571/250000)⟩,
   .regular ⟨.polynomial 32,[21],⟨areaIndex (1,2,5),true,(123547/1000000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (0,2,5),true,(287799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[460, 7, 38, 497, 23, 20, 492],⟨areaIndex (2,3,7),true,(46297/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[461, 8, 39, 498, 23, 491],⟨areaIndex (2,4,7),true,(61061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[462, 9, 40, 499, 19, 480, 26],⟨areaIndex (3,7,9),true,(68883/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[38, 15, 14, 500, 504, 5, 28],⟨areaIndex (2,7,9),true,(6967/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 477, 22, 13, 495, 482, 28],⟨areaIndex (3,8,9),true,(107943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[38, 472, 1, 489, 5, 24, 35],⟨areaIndex (0,5,7),true,(192749/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(192749/1000000)⟩, ⟨areaIndex (3,8,9),true,(107943/500000)⟩, ⟨areaIndex (2,7,9),true,(6967/50000)⟩,
   ⟨areaIndex (3,7,9),true,(68883/500000)⟩, ⟨areaIndex (2,4,7),true,(61061/500000)⟩, ⟨areaIndex (2,3,7),true,(46297/250000)⟩,
   ⟨areaIndex (0,2,5),true,(287799/1000000)⟩, ⟨areaIndex (1,2,5),true,(123547/1000000)⟩, ⟨areaIndex (2,4,9),true,(35571/250000)⟩,
   ⟨areaIndex (4,5,9),false,(151627/250000)⟩, ⟨areaIndex (2,5,9),false,(613287/1000000)⟩, ⟨areaIndex (2,4,5),false,(429321/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[9, 474, 20, 479, 16, 36],⟨areaIndex (0,5,8),true,(25509/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[10, 475, 21, 480, 467, 23],⟨areaIndex (1,4,8),false,(72663/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 476, 22, 481, 13, 10],⟨areaIndex (2,4,8),false,(286751/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[12, 477, 23, 482, 461, 13],⟨areaIndex (2,8,9),false,(58847/125000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 480],⟨areaIndex (1,4,5),true,(709417/1000000)⟩⟩, .regular ⟨.polynomial 68,[520, 515, 8],⟨areaIndex (0,3,9),true,(161883/500000)⟩⟩,
   .regular ⟨.polynomial 60,[519, 5, 485],⟨areaIndex (0,4,5),true,(72009/250000)⟩⟩, .regular ⟨.polynomial 37,[7, 517, 482],⟨areaIndex (0,5,9),true,(378749/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 498, 27],⟨areaIndex (2,3,8),true,(431679/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 499, 27],⟨areaIndex (2,4,8),true,(343473/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[31, 12, 485],⟨areaIndex (2,5,9),true,(393881/1000000)⟩⟩, .regular ⟨.polynomial 42,[501, 13, 484],⟨areaIndex (2,8,9),true,(16267/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(16267/50000)⟩, ⟨areaIndex (2,5,9),true,(393881/1000000)⟩, ⟨areaIndex (2,4,8),true,(343473/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(431679/1000000)⟩, ⟨areaIndex (0,5,9),true,(378749/1000000)⟩, ⟨areaIndex (0,4,5),true,(72009/250000)⟩,
   ⟨areaIndex (0,3,9),true,(161883/500000)⟩, ⟨areaIndex (1,4,5),true,(709417/1000000)⟩, ⟨areaIndex (2,8,9),false,(58847/125000)⟩,
   ⟨areaIndex (2,4,8),false,(286751/500000)⟩, ⟨areaIndex (1,4,8),false,(72663/125000)⟩, ⟨areaIndex (0,5,8),true,(25509/250000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 43,[494, 13, 486],⟨areaIndex (3,5,9),true,(200943/500000)⟩⟩, .regular ⟨.polynomial 61,[20, 21, 520, 509, 23],⟨areaIndex (1,2,4),true,(135241/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 27, 517, 510, 480],⟨areaIndex (2,4,7),true,(122367/1000000)⟩⟩, .regular ⟨.polynomial 62,[8, 489, 7, 494, 24],⟨areaIndex (0,5,8),true,(51121/500000)⟩⟩,
   .regular ⟨.polynomial 48,[512, 490, 5, 495, 25],⟨areaIndex (2,5,8),true,(33633/200000)⟩⟩, .regular ⟨.polynomial 15,[493, 3, 507, 12, 0, 520, 15],⟨areaIndex (2,5,7),true,(40509/250000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 8, 7, 503, 515, 497, 438],⟨areaIndex (4,8,9),true,(202113/1000000)⟩⟩, .regular ⟨.polynomial 52,[24, 493, 509, 6, 10, 494, 29],⟨areaIndex (3,7,8),true,(30897/200000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 494, 510, 32, 10, 495, 30],⟨areaIndex (4,7,8),true,(64641/500000)⟩⟩, .regular ⟨.polynomial 69,[538, 497, 14, 511, 27, 0, 32],⟨areaIndex (0,7,8),true,(150653/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 498, 17, 512, 29, 1, 33],⟨areaIndex (1,7,8),true,(110087/1000000)⟩⟩, .regular ⟨.polynomial 65,[536, 7, 502],⟨areaIndex (0,4,5),true,(144121/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(144121/500000)⟩, ⟨areaIndex (1,7,8),true,(110087/1000000)⟩, ⟨areaIndex (0,7,8),true,(150653/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(64641/500000)⟩, ⟨areaIndex (3,7,8),true,(30897/200000)⟩, ⟨areaIndex (4,8,9),true,(202113/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(40509/250000)⟩, ⟨areaIndex (2,5,8),true,(33633/200000)⟩, ⟨areaIndex (0,5,8),true,(51121/500000)⟩,
   ⟨areaIndex (2,4,7),true,(122367/1000000)⟩, ⟨areaIndex (1,2,4),true,(135241/1000000)⟩, ⟨areaIndex (3,5,9),true,(200943/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 70,[2, 534, 497],⟨areaIndex (0,8,9),true,(336653/1000000)⟩⟩, .regular ⟨.polynomial 24,[528, 2, 4],⟨areaIndex (1,4,8),true,(332369/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[31, 516, 6],⟨areaIndex (2,3,8),true,(432673/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 29, 502],⟨areaIndex (2,5,9),true,(49297/125000)⟩⟩,
   .regular ⟨.polynomial 28,[510, 8, 504],⟨areaIndex (3,5,7),true,(68097/200000)⟩⟩, .regular ⟨.polynomial 66,[508, 8, 505],⟨areaIndex (4,5,7),true,(157641/500000)⟩⟩,
   .regular ⟨.polynomial 59,[38],⟨areaIndex (2,4,5),false,(214429/250000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (4,5,9),false,(75703/125000)⟩⟩,
   .support 55 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 29] ⟨areaIndex (2,4,9),true,(142951/1000000)⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[31, 12, 10, 536, 540, 0, 21],⟨areaIndex (2,7,9),true,(13963/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[30, 507, 0, 524, 31, 1],⟨areaIndex (2,4,7),false,(318677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[3, 509, 16, 514, 11, 27],⟨areaIndex (0,5,8),true,(102423/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(102423/1000000)⟩, ⟨areaIndex (2,4,7),false,(318677/1000000)⟩, ⟨areaIndex (2,7,9),true,(13963/100000)⟩,
   ⟨areaIndex (2,4,9),true,(142951/1000000)⟩, ⟨areaIndex (4,5,9),false,(75703/125000)⟩, ⟨areaIndex (2,4,5),false,(214429/250000)⟩,
   ⟨areaIndex (4,5,7),true,(157641/500000)⟩, ⟨areaIndex (3,5,7),true,(68097/200000)⟩, ⟨areaIndex (2,5,9),true,(49297/125000)⟩,
   ⟨areaIndex (2,3,8),true,(432673/1000000)⟩, ⟨areaIndex (1,4,8),true,(332369/1000000)⟩, ⟨areaIndex (0,8,9),true,(336653/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[4, 510, 17, 515, 5, 3],⟨areaIndex (2,4,8),false,(286171/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(286171/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(161883/500000)⟩,
   ⟨areaIndex (0,5,8),true,(102423/1000000)⟩, ⟨areaIndex (0,5,9),true,(378749/1000000)⟩, ⟨areaIndex (0,8,9),true,(336653/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(709417/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(332369/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(432673/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(318677/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(286171/500000)⟩, ⟨areaIndex (2,4,9),true,(142951/1000000)⟩, ⟨areaIndex (2,5,7),true,(40509/250000)⟩,
   ⟨areaIndex (2,5,9),true,(49297/125000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,5,7),true,(68097/200000)⟩,
   ⟨areaIndex (3,5,9),true,(200943/500000)⟩, ⟨areaIndex (4,5,7),true,(157641/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),false,(75703/125000)⟩]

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
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmppmStage0
