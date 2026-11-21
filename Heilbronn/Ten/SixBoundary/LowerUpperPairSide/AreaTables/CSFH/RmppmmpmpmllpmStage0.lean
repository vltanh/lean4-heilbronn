module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLLpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(118799/250000)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((171753/500000),(1165687/2000000)), ((644667/1000000),(1)), ((21133/200000),(323581/500000)), ((119863/1000000),(560531/1000000)), ((514651/1000000),(429103/500000)), ((47859/250000),(606293/1000000)), ((8261/62500),(185757/500000)), ((627749/1000000),(420219/500000)), ((746931/1000000),(1)), ((119863/1000000),(137507/250000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (1,4,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(330605800087/500000000000)⟩, ⟨areaIndex (3,5,9),false,(810672417/1000000000)⟩, ⟨areaIndex (2,8,9),false,(76291764679/125000000000)⟩,
   ⟨areaIndex (2,5,9),false,(47257086007/62500000000)⟩, ⟨areaIndex (2,4,9),false,(70896932243/125000000000)⟩, ⟨areaIndex (2,4,5),false,(1377986741511/2000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(319016843/500000000)⟩, ⟨areaIndex (1,8,9),false,(748433813487/1000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(47622010473/50000000000)⟩, ⟨areaIndex (1,5,8),false,(35464909441/100000000000)⟩, ⟨areaIndex (1,4,9),false,(865800260107/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(750177027529/1000000000000)⟩,
   ⟨areaIndex (1,2,8),false,(163020179079/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,8,9),false,(28823/40000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(1025964259119/2000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(171753/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(598947447487/2000000000000)⟩,
   ⟨areaIndex (1,8,9),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(279/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(867871399/2000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(136564922663/500000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(55959818049/125000000000)⟩,
   ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(134199739893/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (330605800087/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (810672417/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (76291764679/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (47257086007/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (70896932243/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (1377986741511/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (319016843/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (748433813487/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47622010473/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (35464909441/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (865800260107/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (1165687/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (750177027529/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (163020179079/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (28823/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (1025964259119/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (171753/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (598947447487/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (867871399/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (136564922663/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (55959818049/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (47923032599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (134199739893/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,8,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,5,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,6,7,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,6⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,1,4,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 3 2 4 5 6

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 5 0 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 0 5 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 1 3 4 6

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 7 1 4 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 4 1 7 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 5 0 2 4 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 7 2 3 5 6

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 6 8 2 3 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 0 1 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 8 9 0 1 4 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 8 9 2 3 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,2,5,6)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,2,4,6)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,4,6,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,5,6,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (4,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,6,8)]), ((-1),[(5,6,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,2,5) 6

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,8) 6

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,5,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (1,2,8) 6

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,4,7) 6

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,7,8) 6

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 4 2 3 6 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 1 4 3 5 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 1 6 0 4 5 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 7 1 4 5 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 9 2 3 4 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,4,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,2,5,6)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,3,8,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def terms69 : SignedPoly := [((1),[(4,5,7),(4,5,6)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,6,7)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 6) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms70 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation71 : Relation := .fan (1,4,5) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (4,5,7) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 1 4 3 6 8 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨1,3,6,8,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (1,5,6,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,5,7) 6

def clause80 : Clause := [(relation80.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   clause69_holds S hs,
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 49, 22],⟨areaIndex (1,7,8),false,(281217/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 34, 24],⟨areaIndex (3,8,9),false,(624673/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[83, 50, 78, 65, 17],⟨areaIndex (0,1,9),true,(56121/500000)⟩⟩, .regular ⟨.polynomial 3,[64, 59, 63, 60, 17],⟨areaIndex (1,5,6),true,(120623/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 52, 62, 59, 15],⟨areaIndex (1,3,8),true,(188899/500000)⟩⟩, .regular ⟨.polynomial 5,[57, 53, 56, 54, 4],⟨areaIndex (1,6,9),true,(32533/250000)⟩⟩,
   .regular ⟨.polynomial 6,[80, 36, 76, 48, 11],⟨areaIndex (0,4,7),true,(218941/1000000)⟩⟩, .regular ⟨.polynomial 7,[62, 35, 61, 36, 19],⟨areaIndex (4,8,9),true,(77627/500000)⟩⟩,
   .regular ⟨.polynomial 8,[86, 39, 78, 4, 20],⟨areaIndex (0,5,6),true,(51129/500000)⟩⟩, .regular ⟨.polynomial 9,[87, 37, 79, 62, 21],⟨areaIndex (0,5,9),true,(376727/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[56, 41, 51, 46, 15],⟨areaIndex (3,5,6),true,(14679/50000)⟩⟩, .regular ⟨.polynomial 11,[57, 34, 51, 44, 12],⟨areaIndex (2,5,8),true,(55811/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(55811/500000)⟩, ⟨areaIndex (3,5,6),true,(14679/50000)⟩, ⟨areaIndex (0,5,9),true,(376727/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(51129/500000)⟩, ⟨areaIndex (4,8,9),true,(77627/500000)⟩, ⟨areaIndex (0,4,7),true,(218941/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(32533/250000)⟩, ⟨areaIndex (1,3,8),true,(188899/500000)⟩, ⟨areaIndex (1,5,6),true,(120623/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(56121/500000)⟩, ⟨areaIndex (3,8,9),false,(624673/1000000)⟩, ⟨areaIndex (1,7,8),false,(281217/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[88, 4, 81, 60, 30],⟨areaIndex (1,4,8),true,(109607/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 38, 63, 46, 23],⟨areaIndex (3,7,8),true,(21529/125000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 37, 62, 47, 12],⟨areaIndex (1,5,8),true,(159567/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 38, 63, 48, 25],⟨areaIndex (3,8,9),true,(140529/500000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 41, 66, 45, 26],⟨areaIndex (4,7,8),true,(6369/62500)⟩⟩, .regular ⟨.polynomial 16,[4, 40, 65, 46, 27],⟨areaIndex (4,8,9),true,(21073/100000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 40, 85, 66, 36],⟨areaIndex (1,7,9),true,(13007/125000)⟩⟩, .regular ⟨.polynomial 18,[73, 41, 0, 1, 27],⟨areaIndex (4,7,9),true,(57767/500000)⟩⟩,
   .regular ⟨.polynomial 19,[63, 80, 51, 86, 61, 82, 33],⟨areaIndex (2,4,6),true,(151633/1000000)⟩⟩, .regular ⟨.polynomial 20,[92, 6, 56, 99, 90, 82, 33],⟨areaIndex (0,3,8),true,(200351/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[46, 96, 89, 65, 12, 64, 26],⟨areaIndex (0,5,7),true,(95751/500000)⟩⟩, .regular ⟨.polynomial 22,[85, 64, 79, 69, 83, 66, 39],⟨areaIndex (3,4,6),true,(44093/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(44093/250000)⟩, ⟨areaIndex (0,5,7),true,(95751/500000)⟩, ⟨areaIndex (0,3,8),true,(200351/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(151633/1000000)⟩, ⟨areaIndex (4,7,9),true,(57767/500000)⟩, ⟨areaIndex (1,7,9),true,(13007/125000)⟩,
   ⟨areaIndex (4,8,9),true,(21073/100000)⟩, ⟨areaIndex (4,7,8),true,(6369/62500)⟩, ⟨areaIndex (3,8,9),true,(140529/500000)⟩,
   ⟨areaIndex (1,5,8),true,(159567/1000000)⟩, ⟨areaIndex (3,7,8),true,(21529/125000)⟩, ⟨areaIndex (1,4,8),true,(109607/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[11, 61, 6, 88, 72, 66, 35],⟨areaIndex (2,7,8),true,(21791/200000)⟩⟩, .regular ⟨.polynomial 24,[75, 59, 47, 87, 6, 60, 33],⟨areaIndex (3,4,7),true,(50759/500000)⟩⟩,
   .regular ⟨.polynomial 25,[100, 59, 95, 72, 98, 62, 47],⟨areaIndex (2,4,8),true,(37529/250000)⟩⟩, .regular ⟨.polynomial 26,[16, 69, 68, 1, 72, 57, 33],⟨areaIndex (4,6,7),true,(120667/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[75, 54, 64, 66, 74, 55, 33],⟨areaIndex (3,6,8),true,(146651/1000000)⟩⟩, .regular ⟨.polynomial 28,[108, 54, 99, 79, 107, 12, 41],⟨areaIndex (0,7,8),true,(171227/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[109, 53, 100, 78, 108, 12, 42],⟨areaIndex (0,8,9),true,(387247/1000000)⟩⟩, .regular ⟨.polynomial 30,[78, 53, 73, 15, 75, 13, 33],⟨areaIndex (3,4,7),true,(15071/125000)⟩⟩,
   .regular ⟨.polynomial 31,[105, 23, 73],⟨areaIndex (0,2,5),true,(144129/500000)⟩⟩, .regular ⟨.polynomial 32,[11, 101, 66],⟨areaIndex (0,3,5),true,(386351/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 101, 58],⟨areaIndex (0,5,9),true,(188751/500000)⟩⟩, .regular ⟨.polynomial 34,[100, 91, 14],⟨areaIndex (1,2,4),true,(337633/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(337633/1000000)⟩, ⟨areaIndex (0,5,9),true,(188751/500000)⟩, ⟨areaIndex (0,3,5),true,(386351/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(144129/500000)⟩, ⟨areaIndex (3,4,7),true,(15071/125000)⟩, ⟨areaIndex (0,8,9),true,(387247/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(171227/1000000)⟩, ⟨areaIndex (3,6,8),true,(146651/1000000)⟩, ⟨areaIndex (4,6,7),true,(120667/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(37529/250000)⟩, ⟨areaIndex (3,4,7),true,(50759/500000)⟩, ⟨areaIndex (2,7,8),true,(21791/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[95, 17, 68],⟨areaIndex (1,3,9),true,(36257/125000)⟩⟩, .regular ⟨.polynomial 36,[24, 22, 66],⟨areaIndex (1,4,5),true,(181087/500000)⟩⟩,
   .regular ⟨.polynomial 37,[94, 90, 10],⟨areaIndex (1,4,7),true,(306667/1000000)⟩⟩, .regular ⟨.polynomial 38,[83, 81, 7],⟨areaIndex (2,3,4),true,(38321/125000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 28, 69],⟨areaIndex (2,4,5),true,(177369/500000)⟩⟩, .regular ⟨.polynomial 40,[83, 78, 21],⟨areaIndex (2,4,9),true,(150767/500000)⟩⟩,
   .regular ⟨.polynomial 41,[75, 13, 68],⟨areaIndex (3,5,6),true,(332651/1000000)⟩⟩, .regular ⟨.polynomial 42,[76, 29, 68],⟨areaIndex (3,5,7),true,(44779/125000)⟩⟩,
   .regular ⟨.polynomial 43,[77, 28, 67],⟨areaIndex (3,5,9),true,(233529/500000)⟩⟩, .regular ⟨.polynomial 44,[74, 28, 70],⟨areaIndex (4,5,7),true,(8997/31250)⟩⟩,
   .regular ⟨.polynomial 45,[75, 28, 69],⟨areaIndex (4,5,9),true,(39673/100000)⟩⟩, .regular ⟨.polynomial 46,[83],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,5,9),true,(39673/100000)⟩, ⟨areaIndex (4,5,7),true,(8997/31250)⟩,
   ⟨areaIndex (3,5,9),true,(233529/500000)⟩, ⟨areaIndex (3,5,7),true,(44779/125000)⟩, ⟨areaIndex (3,5,6),true,(332651/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(150767/500000)⟩, ⟨areaIndex (2,4,5),true,(177369/500000)⟩, ⟨areaIndex (2,3,4),true,(38321/125000)⟩,
   ⟨areaIndex (1,4,7),true,(306667/1000000)⟩, ⟨areaIndex (1,4,5),true,(181087/500000)⟩, ⟨areaIndex (1,3,9),true,(36257/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[94],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[69, 78, 117, 118, 126, 105, 45],⟨areaIndex (1,6,8),true,(98007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[70, 79, 118, 119, 125, 10, 96],⟨areaIndex (2,3,8),true,(97683/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[70, 31, 118, 44, 132, 15, 114],⟨areaIndex (1,2,7),true,(118849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,5, false⟩,[70, 74, 119, 22, 130, 62, 61],⟨areaIndex (1,5,7),false,(740359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[71, 75, 120, 23, 129, 61],⟨areaIndex (1,7,8),false,(13581/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[70, 95, 50, 119, 15, 96, 8],⟨areaIndex (4,6,7),true,(35493/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[71, 96, 51, 120, 109, 13, 8],⟨areaIndex (4,6,9),true,(179993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[72, 97, 52, 121, 106, 31, 81],⟨areaIndex (6,7,8),true,(4711/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[71, 33, 113, 117, 135, 23, 127],⟨areaIndex (0,5,6),true,(6097/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[72, 34, 114, 118, 70, 9],⟨areaIndex (4,5,6),false,(119067/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[70, 3, 53, 115, 135, 128, 28],⟨areaIndex (0,6,8),true,(62303/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(62303/500000)⟩, ⟨areaIndex (4,5,6),false,(119067/250000)⟩, ⟨areaIndex (0,5,6),true,(6097/40000)⟩,
   ⟨areaIndex (6,7,8),true,(4711/40000)⟩, ⟨areaIndex (4,6,9),true,(179993/500000)⟩, ⟨areaIndex (4,6,7),true,(35493/250000)⟩,
   ⟨areaIndex (1,7,8),false,(13581/25000)⟩, ⟨areaIndex (1,5,7),false,(740359/1000000)⟩, ⟨areaIndex (1,2,7),true,(118849/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(97683/250000)⟩, ⟨areaIndex (1,6,8),true,(98007/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[71, 40, 41, 21, 136, 129, 29],⟨areaIndex (0,7,8),true,(98611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,8), 6,1,9, false⟩,[7, 4, 11, 113, 42, 109],⟨areaIndex (1,6,9),true,(68791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[70, 84, 43, 112, 124, 97, 96],⟨areaIndex (3,4,7),true,(33841/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[70, 0, 105, 107, 144, 143, 142],⟨areaIndex (0,1,7),true,(110411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[71, 1, 106, 108, 110, 23],⟨areaIndex (2,5,7),true,(4777/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[72, 2, 107, 109, 17, 101],⟨areaIndex (3,5,7),false,(157259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[73, 3, 108, 110, 107, 23, 97],⟨areaIndex (5,6,7),true,(155043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[71, 47, 104, 109, 34, 137, 32],⟨areaIndex (0,5,7),true,(297037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 93, 54, 101, 148, 146, 4],⟨areaIndex (0,1,8),true,(107143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[3, 94, 55, 102, 35, 1],⟨areaIndex (0,5,8),true,(20207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[4, 95, 56, 103, 83, 129],⟨areaIndex (1,3,8),false,(683637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 96, 57, 104, 117, 6],⟨areaIndex (2,5,8),true,(31301/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(31301/250000)⟩, ⟨areaIndex (1,3,8),false,(683637/1000000)⟩, ⟨areaIndex (0,5,8),true,(20207/200000)⟩,
   ⟨areaIndex (0,1,8),true,(107143/1000000)⟩, ⟨areaIndex (0,5,7),true,(297037/1000000)⟩, ⟨areaIndex (5,6,7),true,(155043/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(157259/250000)⟩, ⟨areaIndex (2,5,7),true,(4777/31250)⟩, ⟨areaIndex (0,1,7),true,(110411/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(33841/250000)⟩, ⟨areaIndex (1,6,9),true,(68791/500000)⟩, ⟨areaIndex (0,7,8),true,(98611/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[6, 97, 58, 105, 117, 113, 111],⟨areaIndex (2,6,8),true,(120499/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 99],⟨areaIndex (1,3,5),true,(697857/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 99],⟨areaIndex (2,3,5),true,(141761/200000)⟩⟩, .regular ⟨.polynomial 49,[148, 17, 116],⟨areaIndex (0,2,5),true,(13537/40000)⟩⟩,
   .regular ⟨.polynomial 50,[149, 16, 3],⟨areaIndex (0,2,8),true,(67621/200000)⟩⟩, .regular ⟨.polynomial 51,[146, 7, 106],⟨areaIndex (0,4,5),true,(57407/200000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 145, 102],⟨areaIndex (0,5,9),true,(483037/1000000)⟩⟩, .regular ⟨.polynomial 53,[144, 29, 6],⟨areaIndex (1,2,8),true,(155753/500000)⟩⟩,
   .regular ⟨.polynomial 54,[136, 132, 25],⟨areaIndex (1,4,7),true,(81993/250000)⟩⟩, .regular ⟨.polynomial 55,[133, 31, 24],⟨areaIndex (1,7,8),true,(154391/500000)⟩⟩,
   .regular ⟨.polynomial 56,[126, 124, 19],⟨areaIndex (2,3,4),true,(80341/250000)⟩⟩, .regular ⟨.polynomial 57,[56, 11, 112],⟨areaIndex (2,4,5),true,(1151/3125)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(1151/3125)⟩, ⟨areaIndex (2,3,4),true,(80341/250000)⟩, ⟨areaIndex (1,7,8),true,(154391/500000)⟩,
   ⟨areaIndex (1,4,7),true,(81993/250000)⟩, ⟨areaIndex (1,2,8),true,(155753/500000)⟩, ⟨areaIndex (0,5,9),true,(483037/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(57407/200000)⟩, ⟨areaIndex (0,2,8),true,(67621/200000)⟩, ⟨areaIndex (0,2,5),true,(13537/40000)⟩,
   ⟨areaIndex (2,3,5),true,(141761/200000)⟩, ⟨areaIndex (1,3,5),true,(697857/1000000)⟩, ⟨areaIndex (2,6,8),true,(120499/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[165, 132, 15, 147, 99],⟨areaIndex (0,1,9),true,(114259/1000000)⟩⟩, .regular ⟨.polynomial 4,[147, 133, 48, 72, 96],⟨areaIndex (1,3,8),true,(7691/20000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 128, 130, 2, 93],⟨areaIndex (2,5,7),true,(78501/500000)⟩⟩, .regular ⟨.polynomial 59,[9, 110, 8, 116, 87],⟨areaIndex (0,5,8),true,(108311/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 113, 1, 121, 22],⟨areaIndex (2,5,8),true,(25601/200000)⟩⟩, .regular ⟨.polynomial 12,[20, 71, 158, 137, 107],⟨areaIndex (1,4,8),true,(120903/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 113, 138, 123, 88],⟨areaIndex (1,5,8),true,(40143/250000)⟩⟩, .regular ⟨.polynomial 14,[5, 114, 139, 124, 101],⟨areaIndex (3,8,9),true,(282829/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 117, 10, 121, 102],⟨areaIndex (4,7,8),true,(28169/250000)⟩⟩, .regular ⟨.polynomial 16,[3, 116, 141, 122, 103],⟨areaIndex (4,8,9),true,(53423/250000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 116, 161, 142, 112],⟨areaIndex (1,7,9),true,(26079/250000)⟩⟩, .regular ⟨.polynomial 18,[149, 117, 0, 1, 103],⟨areaIndex (4,7,9),true,(5801/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(5801/50000)⟩, ⟨areaIndex (1,7,9),true,(26079/250000)⟩, ⟨areaIndex (4,8,9),true,(53423/250000)⟩,
   ⟨areaIndex (4,7,8),true,(28169/250000)⟩, ⟨areaIndex (3,8,9),true,(282829/1000000)⟩, ⟨areaIndex (1,5,8),true,(40143/250000)⟩,
   ⟨areaIndex (1,4,8),true,(120903/1000000)⟩, ⟨areaIndex (2,5,8),true,(25601/200000)⟩, ⟨areaIndex (0,5,8),true,(108311/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(78501/500000)⟩, ⟨areaIndex (1,3,8),true,(7691/20000)⟩, ⟨areaIndex (0,1,9),true,(114259/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[141, 6, 23, 158, 45, 152, 113],⟨areaIndex (3,6,8),true,(78851/500000)⟩⟩, .regular ⟨.polynomial 62,[53, 7, 122, 159, 130, 16, 109],⟨areaIndex (3,7,8),true,(97941/500000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 36, 51, 175, 19, 154, 117],⟨areaIndex (1,5,6),true,(137829/1000000)⟩⟩, .regular ⟨.polynomial 64,[61, 136, 52, 47, 152, 141, 110],⟨areaIndex (2,5,7),true,(41977/250000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 137, 6, 48, 148, 142, 111],⟨areaIndex (2,7,8),true,(58433/500000)⟩⟩, .regular ⟨.polynomial 25,[175, 134, 170, 26, 24, 137, 122],⟨areaIndex (2,4,8),true,(78963/500000)⟩⟩,
   .regular ⟨.polynomial 65,[19, 126, 144, 57, 146, 55, 105],⟨areaIndex (3,4,7),true,(14577/100000)⟩⟩, .regular ⟨.polynomial 29,[182, 126, 25, 151, 181, 9, 115],⟨areaIndex (0,8,9),true,(397287/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[173, 16, 133],⟨areaIndex (0,4,5),true,(294311/1000000)⟩⟩, .regular ⟨.polynomial 67,[170, 6, 146],⟨areaIndex (1,2,5),true,(323829/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[35, 154, 14],⟨areaIndex (1,3,9),true,(36649/125000)⟩⟩, .regular ⟨.polynomial 36,[17, 16, 136],⟨areaIndex (1,4,5),true,(14979/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(14979/40000)⟩, ⟨areaIndex (1,3,9),true,(36649/125000)⟩, ⟨areaIndex (1,2,5),true,(323829/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(294311/1000000)⟩, ⟨areaIndex (0,8,9),true,(397287/1000000)⟩, ⟨areaIndex (3,4,7),true,(14577/100000)⟩,
   ⟨areaIndex (2,4,8),true,(78963/500000)⟩, ⟨areaIndex (2,7,8),true,(58433/500000)⟩, ⟨areaIndex (2,5,7),true,(41977/250000)⟩,
   ⟨areaIndex (1,5,6),true,(137829/1000000)⟩, ⟨areaIndex (3,7,8),true,(97941/500000)⟩, ⟨areaIndex (3,6,8),true,(78851/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[152, 150, 5],⟨areaIndex (2,3,4),true,(33177/100000)⟩⟩, .regular ⟨.polynomial 39,[7, 20, 138],⟨areaIndex (2,4,5),true,(378931/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[152, 147, 14],⟨areaIndex (2,4,9),true,(15101/50000)⟩⟩, .regular ⟨.polynomial 41,[144, 14, 137],⟨areaIndex (3,5,6),true,(171851/500000)⟩⟩,
   .regular ⟨.polynomial 42,[145, 14, 137],⟨areaIndex (3,5,7),true,(190941/500000)⟩⟩, .regular ⟨.polynomial 43,[146, 21, 136],⟨areaIndex (3,5,9),true,(468829/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[143, 21, 139],⟨areaIndex (4,5,7),true,(74669/250000)⟩⟩, .regular ⟨.polynomial 45,[144, 21, 138],⟨areaIndex (4,5,9),true,(99923/250000)⟩⟩,
   .support 69 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 57] ⟨areaIndex (4,6,7),true,(19953/125000)⟩, .regular ⟨.polynomial 46,[42],⟨areaIndex (3,4,5),false,(58239/200000)⟩⟩,
   .regular ⟨.polynomial 70,[9],⟨areaIndex (2,4,5),false,(66823/100000)⟩⟩, .regular ⟨.polynomial 70,[9],⟨areaIndex (2,3,4),false,(621069/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(621069/1000000)⟩, ⟨areaIndex (2,4,5),false,(66823/100000)⟩, ⟨areaIndex (3,4,5),false,(58239/200000)⟩,
   ⟨areaIndex (4,6,7),true,(19953/125000)⟩, ⟨areaIndex (4,5,9),true,(99923/250000)⟩, ⟨areaIndex (4,5,7),true,(74669/250000)⟩,
   ⟨areaIndex (3,5,9),true,(468829/1000000)⟩, ⟨areaIndex (3,5,7),true,(190941/500000)⟩, ⟨areaIndex (3,5,6),true,(171851/500000)⟩,
   ⟨areaIndex (2,4,9),true,(15101/50000)⟩, ⟨areaIndex (2,4,5),true,(378931/1000000)⟩, ⟨areaIndex (2,3,4),true,(33177/100000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[140, 149, 32, 189, 197, 176, 21],⟨areaIndex (1,6,8),true,(101127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[139, 143, 188, 60, 202, 41, 184],⟨areaIndex (1,2,7),true,(121201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[140, 144, 189, 61, 53, 130],⟨areaIndex (1,7,8),false,(108283/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[139, 164, 24, 188, 177, 12, 7],⟨areaIndex (4,6,9),true,(360711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,8, false⟩,[140, 165, 25, 189, 42, 23, 149],⟨areaIndex (6,7,8),true,(3847/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,4, false⟩,[140, 52, 4, 190, 187, 16, 160],⟨areaIndex (3,4,6),true,(193031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[140, 0, 182, 186, 138, 8],⟨areaIndex (4,5,6),false,(474433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[56, 30, 6, 187, 20, 175],⟨areaIndex (1,6,9),true,(6889/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[140, 157, 37, 38, 47, 13],⟨areaIndex (4,7,8),true,(7143/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[140, 5, 1, 185, 207, 24, 50],⟨areaIndex (0,5,6),true,(166931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[141, 6, 2, 186, 61, 199, 26],⟨areaIndex (0,6,8),true,(131577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[142, 35, 36, 50, 62, 200, 27],⟨areaIndex (0,7,8),true,(210161/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(210161/1000000)⟩, ⟨areaIndex (0,6,8),true,(131577/1000000)⟩, ⟨areaIndex (0,5,6),true,(166931/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(7143/62500)⟩, ⟨areaIndex (1,6,9),true,(6889/50000)⟩, ⟨areaIndex (4,5,6),false,(474433/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(193031/1000000)⟩, ⟨areaIndex (6,7,8),true,(3847/31250)⟩, ⟨areaIndex (4,6,9),true,(360711/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(108283/200000)⟩, ⟨areaIndex (1,2,7),true,(121201/1000000)⟩, ⟨areaIndex (1,6,8),true,(101127/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,3,9, true⟩,[79, 65, 184, 33, 25, 18, 164],⟨areaIndex (3,6,9),true,(182133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[80, 66, 185, 34, 181, 156, 155],⟨areaIndex (6,8,9),true,(109429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,8), 6,1,9, false⟩,[11, 9, 13, 186, 39, 182],⟨areaIndex (1,6,9),true,(69347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[15, 32, 177, 179, 216, 215, 214],⟨areaIndex (0,1,7),true,(55443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[16, 33, 178, 180, 88, 172],⟨areaIndex (3,5,7),false,(621443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[17, 34, 179, 181, 18, 19],⟨areaIndex (4,5,7),false,(511711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[18, 35, 180, 182, 179, 26, 169],⟨areaIndex (5,6,7),true,(19799/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[91, 26, 39, 183, 30, 175],⟨areaIndex (3,4,7),true,(149223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[144, 44, 177, 182, 64, 35, 61],⟨areaIndex (0,5,7),true,(8357/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[145, 45, 178, 183, 35, 33, 194],⟨areaIndex (1,5,7),true,(39283/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 167, 44, 175, 222, 220, 6],⟨areaIndex (0,1,8),true,(107387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[6, 168, 45, 176, 156, 202],⟨areaIndex (1,3,8),false,(169973/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(169973/250000)⟩, ⟨areaIndex (0,1,8),true,(107387/1000000)⟩, ⟨areaIndex (1,5,7),true,(39283/100000)⟩,
   ⟨areaIndex (0,5,7),true,(8357/25000)⟩, ⟨areaIndex (3,4,7),true,(149223/1000000)⟩, ⟨areaIndex (5,6,7),true,(19799/125000)⟩,
   ⟨areaIndex (4,5,7),false,(511711/1000000)⟩, ⟨areaIndex (3,5,7),false,(621443/1000000)⟩, ⟨areaIndex (0,1,7),true,(55443/500000)⟩,
   ⟨areaIndex (1,6,9),true,(69347/500000)⟩, ⟨areaIndex (6,8,9),true,(109429/500000)⟩, ⟨areaIndex (3,6,9),true,(182133/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 169, 46, 177, 70, 2],⟨areaIndex (1,5,8),true,(163223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[8, 170, 47, 178, 190, 186, 184],⟨areaIndex (2,6,8),true,(24167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 171, 17, 175, 41, 5],⟨areaIndex (0,5,8),true,(57121/500000)⟩⟩, .regular ⟨.polynomial 47,[26, 173],⟨areaIndex (1,3,5),true,(700977/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[47, 173],⟨areaIndex (2,3,5),true,(179179/250000)⟩⟩, .regular ⟨.polynomial 49,[222, 19, 190],⟨areaIndex (0,2,5),true,(352931/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[223, 19, 4],⟨areaIndex (0,2,8),true,(86353/250000)⟩⟩, .regular ⟨.polynomial 51,[220, 4, 180],⟨areaIndex (0,4,5),true,(150121/500000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 219, 176],⟨areaIndex (0,5,9),true,(13007/25000)⟩⟩, .regular ⟨.polynomial 53,[218, 32, 7],⟨areaIndex (1,2,8),true,(157481/500000)⟩⟩,
   .regular ⟨.polynomial 71,[64, 9, 183],⟨areaIndex (1,4,5),true,(188563/500000)⟩⟩, .regular ⟨.polynomial 54,[211, 207, 38],⟨areaIndex (1,4,7),true,(43203/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(43203/125000)⟩, ⟨areaIndex (1,4,5),true,(188563/500000)⟩, ⟨areaIndex (1,2,8),true,(157481/500000)⟩,
   ⟨areaIndex (0,5,9),true,(13007/25000)⟩, ⟨areaIndex (0,4,5),true,(150121/500000)⟩, ⟨areaIndex (0,2,8),true,(86353/250000)⟩,
   ⟨areaIndex (0,2,5),true,(352931/1000000)⟩, ⟨areaIndex (2,3,5),true,(179179/250000)⟩, ⟨areaIndex (1,3,5),true,(700977/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(57121/500000)⟩, ⟨areaIndex (2,6,8),true,(24167/200000)⟩, ⟨areaIndex (1,5,8),true,(163223/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 56,[200, 198, 16],⟨areaIndex (2,3,4),true,(335223/1000000)⟩⟩, .regular ⟨.polynomial 72,[186, 28, 182],⟨areaIndex (4,5,7),true,(4692/15625)⟩⟩,
   .regular ⟨.polynomial 2,[239, 206, 15, 221, 173],⟨areaIndex (0,1,9),true,(57147/500000)⟩⟩, .regular ⟨.polynomial 4,[221, 207, 52, 69, 170],⟨areaIndex (1,3,8),true,(97193/250000)⟩⟩,
   .regular ⟨.polynomial 73,[3, 47, 204, 196, 112],⟨areaIndex (3,4,7),true,(150677/1000000)⟩⟩, .regular ⟨.polynomial 74,[5, 190, 71, 3, 173],⟨areaIndex (4,7,8),true,(117439/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 185, 9, 191, 162],⟨areaIndex (0,5,8),true,(115407/1000000)⟩⟩, .regular ⟨.polynomial 75,[15, 188, 21, 196, 26],⟨areaIndex (1,5,8),true,(16369/100000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 189, 64, 197, 27],⟨areaIndex (2,5,8),true,(26477/200000)⟩⟩, .regular ⟨.polynomial 12,[22, 71, 234, 213, 183],⟨areaIndex (1,4,8),true,(15177/125000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 189, 214, 199, 176],⟨areaIndex (3,8,9),true,(8873/31250)⟩⟩, .regular ⟨.polynomial 16,[1, 190, 215, 196, 177],⟨areaIndex (4,8,9),true,(213827/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(213827/1000000)⟩, ⟨areaIndex (3,8,9),true,(8873/31250)⟩, ⟨areaIndex (1,4,8),true,(15177/125000)⟩,
   ⟨areaIndex (2,5,8),true,(26477/200000)⟩, ⟨areaIndex (1,5,8),true,(16369/100000)⟩, ⟨areaIndex (0,5,8),true,(115407/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(117439/1000000)⟩, ⟨areaIndex (3,4,7),true,(150677/1000000)⟩, ⟨areaIndex (1,3,8),true,(97193/250000)⟩,
   ⟨areaIndex (0,1,9),true,(57147/500000)⟩, ⟨areaIndex (4,5,7),true,(4692/15625)⟩, ⟨areaIndex (2,3,4),true,(335223/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 17,[9, 190, 235, 216, 186],⟨areaIndex (1,7,9),true,(104321/1000000)⟩⟩, .regular ⟨.polynomial 18,[223, 191, 0, 1, 177],⟨areaIndex (4,7,9),true,(2901/25000)⟩⟩,
   .regular ⟨.polynomial 62,[57, 4, 195, 232, 203, 14, 182],⟨areaIndex (3,7,8),true,(10197/50000)⟩⟩, .regular ⟨.polynomial 76,[37, 233, 4, 227, 38, 5, 182],⟨areaIndex (3,6,8),true,(165731/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 37, 56, 249, 19, 228, 191],⟨areaIndex (1,5,6),true,(72261/500000)⟩⟩, .regular ⟨.polynomial 64,[18, 210, 57, 51, 226, 215, 184],⟨areaIndex (2,5,7),true,(85503/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 211, 6, 52, 222, 216, 185],⟨areaIndex (2,7,8),true,(117521/1000000)⟩⟩, .regular ⟨.polynomial 25,[249, 208, 244, 26, 24, 211, 196],⟨areaIndex (2,4,8),true,(79767/500000)⟩⟩,
   .regular ⟨.polynomial 29,[255, 199, 24, 224, 254, 8, 188],⟨areaIndex (0,8,9),true,(206517/500000)⟩⟩, .regular ⟨.polynomial 66,[246, 14, 206],⟨areaIndex (0,4,5),true,(301407/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[243, 5, 219],⟨areaIndex (1,2,5),true,(165261/500000)⟩⟩, .regular ⟨.polynomial 68,[35, 227, 12],⟨areaIndex (1,3,9),true,(74511/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(74511/250000)⟩, ⟨areaIndex (1,2,5),true,(165261/500000)⟩, ⟨areaIndex (0,4,5),true,(301407/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(206517/500000)⟩, ⟨areaIndex (2,4,8),true,(79767/500000)⟩, ⟨areaIndex (2,7,8),true,(117521/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(85503/500000)⟩, ⟨areaIndex (1,5,6),true,(72261/500000)⟩, ⟨areaIndex (3,6,8),true,(165731/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(10197/50000)⟩, ⟨areaIndex (4,7,9),true,(2901/25000)⟩, ⟨areaIndex (1,7,9),true,(104321/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[14, 16, 209],⟨areaIndex (1,4,5),true,(189053/500000)⟩⟩, .regular ⟨.polynomial 38,[225, 223, 20],⟨areaIndex (2,3,4),true,(336677/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 17, 211],⟨areaIndex (2,4,5),true,(384919/1000000)⟩⟩, .regular ⟨.polynomial 40,[225, 220, 13],⟨areaIndex (2,4,9),true,(7551/25000)⟩⟩,
   .regular ⟨.polynomial 41,[217, 12, 210],⟨areaIndex (3,5,6),true,(351731/1000000)⟩⟩, .regular ⟨.polynomial 42,[218, 14, 210],⟨areaIndex (3,5,7),true,(19497/50000)⟩⟩,
   .regular ⟨.polynomial 43,[219, 19, 209],⟨areaIndex (3,5,9),true,(29371/62500)⟩⟩, .regular ⟨.polynomial 44,[216, 25, 212],⟨areaIndex (4,5,7),true,(303439/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[217, 20, 211],⟨areaIndex (4,5,9),true,(399827/1000000)⟩⟩, .support 69 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 62] ⟨areaIndex (4,6,7),true,(81357/500000)⟩,
   .regular ⟨.polynomial 46,[41],⟨areaIndex (3,4,5),false,(70821/250000)⟩⟩, .regular ⟨.polynomial 70,[9],⟨areaIndex (2,4,5),false,(663323/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(663323/1000000)⟩, ⟨areaIndex (3,4,5),false,(70821/250000)⟩, ⟨areaIndex (4,6,7),true,(81357/500000)⟩,
   ⟨areaIndex (4,5,9),true,(399827/1000000)⟩, ⟨areaIndex (4,5,7),true,(303439/1000000)⟩, ⟨areaIndex (3,5,9),true,(29371/62500)⟩,
   ⟨areaIndex (3,5,7),true,(19497/50000)⟩, ⟨areaIndex (3,5,6),true,(351731/1000000)⟩, ⟨areaIndex (2,4,9),true,(7551/25000)⟩,
   ⟨areaIndex (2,4,5),true,(384919/1000000)⟩, ⟨areaIndex (2,3,4),true,(336677/1000000)⟩, ⟨areaIndex (1,4,5),true,(189053/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 70,[9],⟨areaIndex (2,3,4),false,(615081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[213, 222, 30, 262, 270, 249, 20],⟨areaIndex (1,6,8),true,(5117/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[212, 216, 261, 62, 275, 40, 257],⟨areaIndex (1,2,7),true,(121647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[211, 236, 22, 260, 249, 11, 6],⟨areaIndex (4,6,9),true,(180371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,4, false⟩,[211, 50, 2, 261, 258, 14, 231],⟨areaIndex (3,4,6),true,(194421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[211, 0, 253, 257, 209, 6],⟨areaIndex (4,5,6),false,(118363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[54, 26, 4, 258, 18, 246],⟨areaIndex (1,6,9),true,(8737/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[211, 228, 35, 33, 43, 11],⟨areaIndex (4,7,8),true,(2959/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[211, 4, 1, 256, 278, 22, 47],⟨areaIndex (0,5,6),true,(34509/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[212, 5, 2, 257, 58, 270, 24],⟨areaIndex (0,6,8),true,(13337/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[213, 32, 33, 46, 59, 271, 25],⟨areaIndex (0,7,8),true,(55671/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,9, true⟩,[150, 64, 255, 30, 23, 16, 235],⟨areaIndex (3,6,9),true,(36843/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(36843/200000)⟩, ⟨areaIndex (0,7,8),true,(55671/250000)⟩, ⟨areaIndex (0,6,8),true,(13337/100000)⟩,
   ⟨areaIndex (0,5,6),true,(34509/200000)⟩, ⟨areaIndex (4,7,8),true,(2959/25000)⟩, ⟨areaIndex (1,6,9),true,(8737/62500)⟩,
   ⟨areaIndex (4,5,6),false,(118363/250000)⟩, ⟨areaIndex (3,4,6),true,(194421/1000000)⟩, ⟨areaIndex (4,6,9),true,(180371/500000)⟩,
   ⟨areaIndex (1,2,7),true,(121647/1000000)⟩, ⟨areaIndex (1,6,8),true,(5117/50000)⟩, ⟨areaIndex (2,3,4),false,(615081/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[151, 65, 256, 31, 252, 227, 226],⟨areaIndex (6,8,9),true,(221577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 44, 247, 249, 286, 285, 284],⟨areaIndex (0,1,7),true,(111061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 45, 248, 250, 158, 242],⟨areaIndex (3,5,7),false,(618663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 46, 249, 251, 15, 16],⟨areaIndex (4,5,7),false,(15799/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[15, 47, 250, 252, 249, 23, 239],⟨areaIndex (5,6,7),true,(160243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[161, 23, 35, 253, 27, 245],⟨areaIndex (3,4,7),true,(3857/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[214, 40, 247, 252, 60, 32, 57],⟨areaIndex (0,5,7),true,(347837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[215, 41, 248, 253, 32, 30, 264],⟨areaIndex (1,5,7),true,(99481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 237, 41, 245, 292, 290, 6],⟨areaIndex (0,1,8),true,(53739/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[6, 238, 42, 246, 226, 272],⟨areaIndex (1,3,8),false,(339249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 239, 43, 247, 66, 2],⟨areaIndex (1,5,8),true,(165191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[8, 240, 44, 248, 260, 256, 254],⟨areaIndex (2,6,8),true,(378/3125)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(378/3125)⟩, ⟨areaIndex (1,5,8),true,(165191/1000000)⟩, ⟨areaIndex (1,3,8),false,(339249/500000)⟩,
   ⟨areaIndex (0,1,8),true,(53739/500000)⟩, ⟨areaIndex (1,5,7),true,(99481/250000)⟩, ⟨areaIndex (0,5,7),true,(347837/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3857/25000)⟩, ⟨areaIndex (5,6,7),true,(160243/1000000)⟩, ⟨areaIndex (4,5,7),false,(15799/31250)⟩,
   ⟨areaIndex (3,5,7),false,(618663/1000000)⟩, ⟨areaIndex (0,1,7),true,(111061/1000000)⟩, ⟨areaIndex (6,8,9),true,(221577/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 241, 16, 245, 38, 5],⟨areaIndex (0,5,8),true,(119429/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 243],⟨areaIndex (1,3,5),true,(70219/100000)⟩⟩,
   .regular ⟨.polynomial 48,[43, 243],⟨areaIndex (2,3,5),true,(717371/1000000)⟩⟩, .regular ⟨.polynomial 49,[292, 18, 260],⟨areaIndex (0,2,5),true,(71709/200000)⟩⟩,
   .regular ⟨.polynomial 50,[293, 18, 4],⟨areaIndex (0,2,8),true,(34733/100000)⟩⟩, .regular ⟨.polynomial 51,[290, 4, 250],⟨areaIndex (0,4,5),true,(305429/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 289, 246],⟨areaIndex (0,5,9),true,(533837/1000000)⟩⟩, .regular ⟨.polynomial 53,[288, 29, 7],⟨areaIndex (1,2,8),true,(3163/10000)⟩⟩,
   .regular ⟨.polynomial 71,[58, 9, 253],⟨areaIndex (1,4,5),true,(379607/1000000)⟩⟩, .regular ⟨.polynomial 54,[281, 277, 35],⟨areaIndex (1,4,7),true,(174357/500000)⟩⟩,
   .regular ⟨.polynomial 56,[270, 268, 16],⟨areaIndex (2,3,4),true,(8507/25000)⟩⟩, .regular ⟨.polynomial 72,[256, 27, 252],⟨areaIndex (4,5,7),true,(7609/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(7609/25000)⟩, ⟨areaIndex (2,3,4),true,(8507/25000)⟩, ⟨areaIndex (1,4,7),true,(174357/500000)⟩,
   ⟨areaIndex (1,4,5),true,(379607/1000000)⟩, ⟨areaIndex (1,2,8),true,(3163/10000)⟩, ⟨areaIndex (0,5,9),true,(533837/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(305429/1000000)⟩, ⟨areaIndex (0,2,8),true,(34733/100000)⟩, ⟨areaIndex (0,2,5),true,(71709/200000)⟩,
   ⟨areaIndex (2,3,5),true,(717371/1000000)⟩, ⟨areaIndex (1,3,5),true,(70219/100000)⟩, ⟨areaIndex (0,5,8),true,(119429/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 2,[309, 276, 15, 291, 243],⟨areaIndex (0,1,9),true,(114307/1000000)⟩⟩, .regular ⟨.polynomial 4,[291, 277, 49, 63, 240],⟨areaIndex (1,3,8),true,(194813/500000)⟩⟩,
   .regular ⟨.polynomial 77,[290, 278, 50, 36, 16],⟨areaIndex (1,6,9),true,(140079/1000000)⟩⟩, .regular ⟨.polynomial 73,[4, 45, 275, 267, 183],⟨areaIndex (3,4,7),true,(155829/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[6, 261, 66, 4, 244],⟨areaIndex (4,7,8),true,(29761/250000)⟩⟩, .regular ⟨.polynomial 78,[11, 258, 22, 262, 25],⟨areaIndex (0,5,8),true,(120169/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[16, 259, 22, 267, 27],⟨areaIndex (1,5,8),true,(165373/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 260, 61, 268, 28],⟨areaIndex (2,5,8),true,(16693/125000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 68, 305, 284, 254],⟨areaIndex (1,4,8),true,(121463/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 260, 285, 270, 247],⟨areaIndex (3,8,9),true,(888/3125)⟩⟩,
   .regular ⟨.polynomial 16,[1, 261, 286, 267, 248],⟨areaIndex (4,8,9),true,(213839/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 261, 306, 287, 257],⟨areaIndex (1,7,9),true,(104323/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(104323/1000000)⟩, ⟨areaIndex (4,8,9),true,(213839/1000000)⟩, ⟨areaIndex (3,8,9),true,(888/3125)⟩,
   ⟨areaIndex (1,4,8),true,(121463/1000000)⟩, ⟨areaIndex (2,5,8),true,(16693/125000)⟩, ⟨areaIndex (1,5,8),true,(165373/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(120169/1000000)⟩, ⟨areaIndex (4,7,8),true,(29761/250000)⟩, ⟨areaIndex (3,4,7),true,(155829/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(140079/1000000)⟩, ⟨areaIndex (1,3,8),true,(194813/500000)⟩, ⟨areaIndex (0,1,9),true,(114307/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 18,[294, 262, 0, 1, 248],⟨areaIndex (4,7,9),true,(58021/500000)⟩⟩, .regular ⟨.polynomial 62,[55, 4, 266, 303, 274, 15, 253],⟨areaIndex (3,7,8),true,(3221/15625)⟩⟩,
   .regular ⟨.polynomial 76,[37, 304, 4, 298, 38, 5, 253],⟨areaIndex (3,6,8),true,(8371/50000)⟩⟩, .regular ⟨.polynomial 63,[21, 12, 54, 320, 20, 299, 262],⟨areaIndex (1,5,6),true,(73633/500000)⟩⟩,
   .regular ⟨.polynomial 64,[19, 281, 55, 49, 297, 286, 255],⟨areaIndex (2,5,7),true,(85749/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 282, 6, 50, 293, 287, 256],⟨areaIndex (2,7,8),true,(117637/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[320, 279, 315, 27, 25, 282, 267],⟨areaIndex (2,4,8),true,(79903/500000)⟩⟩, .regular ⟨.polynomial 29,[326, 270, 25, 295, 325, 8, 259],⟨areaIndex (0,8,9),true,(104803/250000)⟩⟩,
   .regular ⟨.polynomial 66,[317, 14, 277],⟨areaIndex (0,4,5),true,(306169/1000000)⟩⟩, .regular ⟨.polynomial 68,[35, 297, 11],⟨areaIndex (1,3,9),true,(149831/500000)⟩⟩,
   .regular ⟨.polynomial 79,[6, 302, 41],⟨areaIndex (1,5,7),true,(400509/1000000)⟩⟩, .regular ⟨.polynomial 38,[295, 293, 19],⟨areaIndex (2,3,4),true,(341829/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(341829/1000000)⟩, ⟨areaIndex (1,5,7),true,(400509/1000000)⟩, ⟨areaIndex (1,3,9),true,(149831/500000)⟩,
   ⟨areaIndex (0,4,5),true,(306169/1000000)⟩, ⟨areaIndex (0,8,9),true,(104803/250000)⟩, ⟨areaIndex (2,4,8),true,(79903/500000)⟩,
   ⟨areaIndex (2,7,8),true,(117637/1000000)⟩, ⟨areaIndex (2,5,7),true,(85749/500000)⟩, ⟨areaIndex (1,5,6),true,(73633/500000)⟩,
   ⟨areaIndex (3,6,8),true,(8371/50000)⟩, ⟨areaIndex (3,7,8),true,(3221/15625)⟩, ⟨areaIndex (4,7,9),true,(58021/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[5, 16, 281],⟨areaIndex (2,4,5),true,(7727/20000)⟩⟩, .regular ⟨.polynomial 40,[295, 290, 12],⟨areaIndex (2,4,9),true,(151021/500000)⟩⟩,
   .regular ⟨.polynomial 41,[287, 11, 280],⟨areaIndex (3,5,6),true,(17671/50000)⟩⟩, .regular ⟨.polynomial 42,[288, 13, 280],⟨areaIndex (3,5,7),true,(24509/62500)⟩⟩,
   .regular ⟨.polynomial 43,[289, 18, 279],⟨areaIndex (3,5,9),true,(5877/12500)⟩⟩, .regular ⟨.polynomial 44,[286, 24, 282],⟨areaIndex (4,5,7),true,(76261/250000)⟩⟩,
   .regular ⟨.polynomial 45,[287, 19, 281],⟨areaIndex (4,5,9),true,(399839/1000000)⟩⟩, .support 69 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 61] ⟨areaIndex (4,6,7),true,(163867/1000000)⟩,
   .regular ⟨.polynomial 46,[41],⟨areaIndex (3,4,5),false,(282629/1000000)⟩⟩, .regular ⟨.polynomial 70,[9],⟨areaIndex (2,4,5),false,(658171/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[9],⟨areaIndex (2,3,4),false,(12273/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[283, 292, 29, 332, 340, 319, 19],⟨areaIndex (1,6,8),true,(51419/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(51419/500000)⟩, ⟨areaIndex (2,3,4),false,(12273/20000)⟩, ⟨areaIndex (2,4,5),false,(658171/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(282629/1000000)⟩, ⟨areaIndex (4,6,7),true,(163867/1000000)⟩, ⟨areaIndex (4,5,9),true,(399839/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(76261/250000)⟩, ⟨areaIndex (3,5,9),true,(5877/12500)⟩, ⟨areaIndex (3,5,7),true,(24509/62500)⟩,
   ⟨areaIndex (3,5,6),true,(17671/50000)⟩, ⟨areaIndex (2,4,9),true,(151021/500000)⟩, ⟨areaIndex (2,4,5),true,(7727/20000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[282, 286, 331, 61, 345, 40, 327],⟨areaIndex (1,2,7),true,(121819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[281, 306, 21, 330, 319, 11, 6],⟨areaIndex (4,6,9),true,(72149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,4, false⟩,[281, 50, 2, 331, 328, 14, 301],⟨areaIndex (3,4,6),true,(39097/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[281, 0, 323, 327, 279, 6],⟨areaIndex (4,5,6),false,(473371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[54, 25, 4, 328, 18, 316],⟨areaIndex (1,6,9),true,(140543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[281, 298, 34, 32, 43, 11],⟨areaIndex (4,7,8),true,(29803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[281, 4, 1, 326, 348, 21, 47],⟨areaIndex (0,5,6),true,(34991/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[282, 5, 2, 327, 58, 340, 23],⟨areaIndex (0,6,8),true,(16759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[283, 31, 32, 46, 59, 341, 24],⟨areaIndex (0,7,8),true,(226327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,9, true⟩,[220, 64, 325, 29, 23, 16, 305],⟨areaIndex (3,6,9),true,(92553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[221, 65, 326, 30, 322, 297, 296],⟨areaIndex (6,8,9),true,(5577/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 43, 317, 319, 356, 355, 354],⟨areaIndex (0,1,7),true,(111103/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(111103/1000000)⟩, ⟨areaIndex (6,8,9),true,(5577/25000)⟩, ⟨areaIndex (3,6,9),true,(92553/500000)⟩,
   ⟨areaIndex (0,7,8),true,(226327/1000000)⟩, ⟨areaIndex (0,6,8),true,(16759/125000)⟩, ⟨areaIndex (0,5,6),true,(34991/200000)⟩,
   ⟨areaIndex (4,7,8),true,(29803/250000)⟩, ⟨areaIndex (1,6,9),true,(140543/1000000)⟩, ⟨areaIndex (4,5,6),false,(473371/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(39097/200000)⟩, ⟨areaIndex (4,6,9),true,(72149/200000)⟩, ⟨areaIndex (1,2,7),true,(121819/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 44, 318, 320, 228, 312],⟨areaIndex (3,5,7),false,(61799/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 45, 319, 321, 15, 16],⟨areaIndex (4,5,7),false,(50151/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[15, 46, 320, 322, 319, 23, 309],⟨areaIndex (5,6,7),true,(32131/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[231, 23, 34, 323, 27, 315],⟨areaIndex (3,4,7),true,(78663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[284, 39, 317, 322, 60, 31, 57],⟨areaIndex (0,5,7),true,(70843/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 306, 39, 314, 361, 359, 5],⟨areaIndex (0,1,8),true,(43/400)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[5, 307, 40, 315, 295, 341],⟨areaIndex (1,3,8),false,(339079/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 308, 41, 316, 65, 32],⟨areaIndex (1,5,8),true,(82971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[7, 309, 42, 317, 329, 325, 323],⟨areaIndex (2,6,8),true,(12099/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 310, 15, 314, 36, 4],⟨areaIndex (0,5,8),true,(122461/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 312],⟨areaIndex (1,3,5),true,(21959/31250)⟩⟩, .regular ⟨.polynomial 48,[41, 312],⟨areaIndex (2,3,5),true,(717487/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(717487/1000000)⟩, ⟨areaIndex (1,3,5),true,(21959/31250)⟩, ⟨areaIndex (0,5,8),true,(122461/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(12099/100000)⟩, ⟨areaIndex (1,5,8),true,(82971/500000)⟩, ⟨areaIndex (1,3,8),false,(339079/500000)⟩,
   ⟨areaIndex (0,1,8),true,(43/400)⟩, ⟨areaIndex (0,5,7),true,(70843/200000)⟩, ⟨areaIndex (3,4,7),true,(78663/500000)⟩,
   ⟨areaIndex (5,6,7),true,(32131/200000)⟩, ⟨areaIndex (4,5,7),false,(50151/100000)⟩, ⟨areaIndex (3,5,7),false,(61799/100000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 49,[361, 17, 329],⟨areaIndex (0,2,5),true,(72191/200000)⟩⟩, .regular ⟨.polynomial 50,[362, 17, 4],⟨areaIndex (0,2,8),true,(174031/500000)⟩⟩,
   .regular ⟨.polynomial 51,[359, 4, 319],⟨areaIndex (0,4,5),true,(308461/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 358, 315],⟨areaIndex (0,5,9),true,(108043/200000)⟩⟩,
   .regular ⟨.polynomial 53,[357, 28, 7],⟨areaIndex (1,2,8),true,(79207/250000)⟩⟩, .regular ⟨.polynomial 71,[56, 9, 322],⟨areaIndex (1,4,5),true,(76081/200000)⟩⟩,
   .regular ⟨.polynomial 54,[350, 346, 34],⟨areaIndex (1,4,7),true,(349867/1000000)⟩⟩, .regular ⟨.polynomial 80,[51, 347, 16],⟨areaIndex (1,5,7),true,(400921/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[340, 338, 16],⟨areaIndex (2,3,4),true,(171663/500000)⟩⟩, .regular ⟨.polynomial 72,[326, 27, 322],⟨areaIndex (4,5,7),true,(76303/250000)⟩⟩,
   .regular ⟨.polynomial 4,[360, 346, 48, 61, 309],⟨areaIndex (1,3,8),true,(389869/1000000)⟩⟩, .regular ⟨.polynomial 77,[359, 347, 49, 35, 16],⟨areaIndex (1,6,9),true,(70307/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(70307/500000)⟩, ⟨areaIndex (1,3,8),true,(389869/1000000)⟩, ⟨areaIndex (4,5,7),true,(76303/250000)⟩,
   ⟨areaIndex (2,3,4),true,(171663/500000)⟩, ⟨areaIndex (1,5,7),true,(400921/1000000)⟩, ⟨areaIndex (1,4,7),true,(349867/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(76081/200000)⟩, ⟨areaIndex (1,2,8),true,(79207/250000)⟩, ⟨areaIndex (0,5,9),true,(108043/200000)⟩,
   ⟨areaIndex (0,4,5),true,(308461/1000000)⟩, ⟨areaIndex (0,2,8),true,(174031/500000)⟩, ⟨areaIndex (0,2,5),true,(72191/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 73,[3, 44, 344, 336, 252],⟨areaIndex (3,4,7),true,(157973/1000000)⟩⟩, .regular ⟨.polynomial 74,[6, 330, 64, 3, 313],⟨areaIndex (4,7,8),true,(119431/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[11, 327, 21, 331, 24],⟨areaIndex (0,5,8),true,(61443/500000)⟩⟩, .regular ⟨.polynomial 75,[16, 328, 7, 336, 26],⟨areaIndex (1,5,8),true,(166079/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 329, 59, 337, 27],⟨areaIndex (2,5,8),true,(133781/1000000)⟩⟩, .regular ⟨.polynomial 12,[23, 66, 374, 353, 323],⟨areaIndex (1,4,8),true,(1898/15625)⟩⟩,
   .regular ⟨.polynomial 14,[7, 329, 354, 339, 316],⟨areaIndex (3,8,9),true,(4441/15625)⟩⟩, .regular ⟨.polynomial 16,[1, 330, 355, 336, 317],⟨areaIndex (4,8,9),true,(106921/500000)⟩⟩,
   .regular ⟨.polynomial 18,[362, 330, 68, 0, 316],⟨areaIndex (4,7,9),true,(116043/1000000)⟩⟩, .regular ⟨.polynomial 62,[53, 3, 334, 371, 342, 14, 321],⟨areaIndex (3,7,8),true,(206793/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[35, 372, 3, 366, 36, 4, 321],⟨areaIndex (3,6,8),true,(168307/1000000)⟩⟩, .regular ⟨.polynomial 63,[20, 11, 52, 388, 19, 367, 330],⟨areaIndex (1,5,6),true,(37153/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(37153/250000)⟩, ⟨areaIndex (3,6,8),true,(168307/1000000)⟩, ⟨areaIndex (3,7,8),true,(206793/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(116043/1000000)⟩, ⟨areaIndex (4,8,9),true,(106921/500000)⟩, ⟨areaIndex (3,8,9),true,(4441/15625)⟩,
   ⟨areaIndex (1,4,8),true,(1898/15625)⟩, ⟨areaIndex (2,5,8),true,(133781/1000000)⟩, ⟨areaIndex (1,5,8),true,(166079/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(61443/500000)⟩, ⟨areaIndex (4,7,8),true,(119431/1000000)⟩, ⟨areaIndex (3,4,7),true,(157973/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 64,[18, 349, 53, 47, 365, 354, 323],⟨areaIndex (2,5,7),true,(34333/200000)⟩⟩, .regular ⟨.polynomial 23,[7, 350, 5, 48, 361, 355, 324],⟨areaIndex (2,7,8),true,(117681/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[388, 347, 383, 26, 24, 350, 335],⟨areaIndex (2,4,8),true,(31979/200000)⟩⟩, .regular ⟨.polynomial 29,[394, 338, 24, 363, 393, 7, 327],⟨areaIndex (0,8,9),true,(422823/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[385, 13, 345],⟨areaIndex (0,4,5),true,(154443/500000)⟩⟩, .regular ⟨.polynomial 68,[34, 365, 10],⟨areaIndex (1,3,9),true,(150033/500000)⟩⟩,
   .regular ⟨.polynomial 79,[6, 370, 39],⟨areaIndex (1,5,7),true,(402267/1000000)⟩⟩, .regular ⟨.polynomial 38,[363, 361, 18],⟨areaIndex (2,3,4),true,(343973/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 15, 349],⟨areaIndex (2,4,5),true,(96669/250000)⟩⟩, .regular ⟨.polynomial 40,[363, 358, 12],⟨areaIndex (2,4,9),true,(302043/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[355, 11, 348],⟨areaIndex (3,5,6),true,(354307/1000000)⟩⟩, .regular ⟨.polynomial 42,[356, 13, 348],⟨areaIndex (3,5,7),true,(392793/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(392793/1000000)⟩, ⟨areaIndex (3,5,6),true,(354307/1000000)⟩, ⟨areaIndex (2,4,9),true,(302043/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(96669/250000)⟩, ⟨areaIndex (2,3,4),true,(343973/1000000)⟩, ⟨areaIndex (1,5,7),true,(402267/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(150033/500000)⟩, ⟨areaIndex (0,4,5),true,(154443/500000)⟩, ⟨areaIndex (0,8,9),true,(422823/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(31979/200000)⟩, ⟨areaIndex (2,7,8),true,(117681/1000000)⟩, ⟨areaIndex (2,5,7),true,(34333/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[357, 17, 347],⟨areaIndex (3,5,9),true,(29389/62500)⟩⟩, .regular ⟨.polynomial 44,[354, 23, 350],⟨areaIndex (4,5,7),true,(305431/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[355, 18, 349],⟨areaIndex (4,5,9),true,(199921/500000)⟩⟩, .support 69 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [1, 59] ⟨areaIndex (4,6,7),true,(164099/1000000)⟩,
   .regular ⟨.polynomial 46,[40],⟨areaIndex (3,4,5),false,(282513/1000000)⟩⟩, .regular ⟨.polynomial 70,[9],⟨areaIndex (2,4,5),false,(656027/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[9],⟨areaIndex (2,3,4),false,(153331/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[351, 360, 28, 400, 408, 387, 19],⟨areaIndex (1,6,8),true,(51541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[350, 354, 399, 59, 413, 39, 395],⟨areaIndex (1,2,7),true,(3809/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,9, true⟩,[349, 374, 21, 398, 387, 11, 6],⟨areaIndex (4,6,9),true,(180373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,4, false⟩,[349, 49, 2, 399, 396, 14, 369],⟨areaIndex (3,4,6),true,(48983/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[349, 0, 391, 395, 347, 6],⟨areaIndex (4,5,6),false,(118339/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(118339/250000)⟩, ⟨areaIndex (3,4,6),true,(48983/250000)⟩, ⟨areaIndex (4,6,9),true,(180373/500000)⟩,
   ⟨areaIndex (1,2,7),true,(3809/31250)⟩, ⟨areaIndex (1,6,8),true,(51541/500000)⟩, ⟨areaIndex (2,3,4),false,(153331/250000)⟩,
   ⟨areaIndex (2,4,5),false,(656027/1000000)⟩, ⟨areaIndex (3,4,5),false,(282513/1000000)⟩, ⟨areaIndex (4,6,7),true,(164099/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(199921/500000)⟩, ⟨areaIndex (4,5,7),true,(305431/1000000)⟩, ⟨areaIndex (3,5,9),true,(29389/62500)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[53, 25, 4, 396, 18, 384],⟨areaIndex (1,6,9),true,(140783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[349, 366, 33, 31, 42, 11],⟨areaIndex (4,7,8),true,(119481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[349, 4, 1, 394, 416, 21, 46],⟨areaIndex (0,5,6),true,(176141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[350, 5, 2, 395, 57, 408, 23],⟨areaIndex (0,6,8),true,(134469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[351, 31, 100, 45, 58, 409, 24],⟨areaIndex (0,7,8),true,(228223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,9, true⟩,[288, 62, 393, 29, 23, 16, 373],⟨areaIndex (3,6,9),true,(185317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[289, 63, 394, 30, 390, 365, 364],⟨areaIndex (6,8,9),true,(111707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 42, 385, 387, 424, 423, 422],⟨areaIndex (0,1,7),true,(13889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 43, 386, 388, 296, 380],⟨areaIndex (3,5,7),false,(617837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 44, 387, 389, 15, 16],⟨areaIndex (4,5,7),false,(99983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[15, 45, 388, 390, 387, 23, 377],⟨areaIndex (5,6,7),true,(80413/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[299, 23, 34, 391, 27, 383],⟨areaIndex (3,4,7),true,(158499/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(158499/1000000)⟩, ⟨areaIndex (5,6,7),true,(80413/500000)⟩, ⟨areaIndex (4,5,7),false,(99983/200000)⟩,
   ⟨areaIndex (3,5,7),false,(617837/1000000)⟩, ⟨areaIndex (0,1,7),true,(13889/125000)⟩, ⟨areaIndex (6,8,9),true,(111707/500000)⟩,
   ⟨areaIndex (3,6,9),true,(185317/1000000)⟩, ⟨areaIndex (0,7,8),true,(228223/1000000)⟩, ⟨areaIndex (0,6,8),true,(134469/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(176141/1000000)⟩, ⟨areaIndex (4,7,8),true,(119481/1000000)⟩, ⟨areaIndex (1,6,9),true,(140783/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[352, 39, 385, 390, 59, 31, 56],⟨areaIndex (0,5,7),true,(35747/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 374, 39, 382, 429, 427, 5],⟨areaIndex (0,1,8),true,(21501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[5, 375, 40, 383, 363, 409],⟨areaIndex (1,3,8),false,(678081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 376, 41, 384, 64, 32],⟨areaIndex (1,5,8),true,(166323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[7, 377, 42, 385, 397, 393, 391],⟨areaIndex (2,6,8),true,(120997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 378, 15, 382, 36, 4],⟨areaIndex (0,5,8),true,(123963/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 380],⟨areaIndex (1,3,5),true,(175733/250000)⟩⟩, .regular ⟨.polynomial 48,[41, 380],⟨areaIndex (2,3,5),true,(717531/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[429, 17, 397],⟨areaIndex (0,2,5),true,(362141/1000000)⟩⟩, .regular ⟨.polynomial 50,[430, 17, 4],⟨areaIndex (0,2,8),true,(174233/500000)⟩⟩,
   .regular ⟨.polynomial 51,[427, 4, 387],⟨areaIndex (0,4,5),true,(309963/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 426, 383],⟨areaIndex (0,5,9),true,(54347/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(54347/100000)⟩, ⟨areaIndex (0,4,5),true,(309963/1000000)⟩, ⟨areaIndex (0,2,8),true,(174233/500000)⟩,
   ⟨areaIndex (0,2,5),true,(362141/1000000)⟩, ⟨areaIndex (2,3,5),true,(717531/1000000)⟩, ⟨areaIndex (1,3,5),true,(175733/250000)⟩,
   ⟨areaIndex (0,5,8),true,(123963/1000000)⟩, ⟨areaIndex (2,6,8),true,(120997/1000000)⟩, ⟨areaIndex (1,5,8),true,(166323/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(678081/1000000)⟩, ⟨areaIndex (0,1,8),true,(21501/200000)⟩, ⟨areaIndex (0,5,7),true,(35747/100000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 53,[425, 28, 7],⟨areaIndex (1,2,8),true,(317079/1000000)⟩⟩, .regular ⟨.polynomial 71,[55, 9, 390],⟨areaIndex (1,4,5),true,(76159/200000)⟩⟩,
   .regular ⟨.polynomial 54,[418, 414, 34],⟨areaIndex (1,4,7),true,(350099/1000000)⟩⟩, .regular ⟨.polynomial 80,[51, 415, 16],⟨areaIndex (1,5,7),true,(201219/500000)⟩⟩,
   .regular ⟨.polynomial 56,[408, 406, 16],⟨areaIndex (2,3,4),true,(344499/1000000)⟩⟩, .regular ⟨.polynomial 72,[394, 27, 390],⟨areaIndex (4,5,7),true,(305481/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[428, 414, 48, 60, 377],⟨areaIndex (1,3,8),true,(389929/1000000)⟩⟩, .regular ⟨.polynomial 77,[427, 415, 49, 35, 16],⟨areaIndex (1,6,9),true,(140799/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[3, 44, 412, 404, 320],⟨areaIndex (3,4,7),true,(158727/1000000)⟩⟩, .regular ⟨.polynomial 74,[6, 398, 63, 3, 381],⟨areaIndex (4,7,8),true,(14941/125000)⟩⟩,
   .regular ⟨.polynomial 78,[11, 395, 21, 399, 24],⟨areaIndex (0,5,8),true,(124163/1000000)⟩⟩, .regular ⟨.polynomial 75,[16, 396, 7, 404, 26],⟨areaIndex (1,5,8),true,(33277/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(33277/200000)⟩, ⟨areaIndex (0,5,8),true,(124163/1000000)⟩, ⟨areaIndex (4,7,8),true,(14941/125000)⟩,
   ⟨areaIndex (3,4,7),true,(158727/1000000)⟩, ⟨areaIndex (1,6,9),true,(140799/1000000)⟩, ⟨areaIndex (1,3,8),true,(389929/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(305481/1000000)⟩, ⟨areaIndex (2,3,4),true,(344499/1000000)⟩, ⟨areaIndex (1,5,7),true,(201219/500000)⟩,
   ⟨areaIndex (1,4,7),true,(350099/1000000)⟩, ⟨areaIndex (1,4,5),true,(76159/200000)⟩, ⟨areaIndex (1,2,8),true,(317079/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 60,[16, 397, 59, 405, 27],⟨areaIndex (2,5,8),true,(66923/500000)⟩⟩, .regular ⟨.polynomial 12,[23, 65, 442, 421, 391],⟨areaIndex (1,4,8),true,(121473/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 397, 422, 407, 384],⟨areaIndex (3,8,9),true,(284239/1000000)⟩⟩, .regular ⟨.polynomial 62,[51, 1, 400, 437, 408, 12, 387],⟨areaIndex (3,7,8),true,(103483/500000)⟩⟩,
   .regular ⟨.polynomial 76,[33, 438, 1, 432, 34, 2, 387],⟨areaIndex (3,6,8),true,(84253/500000)⟩⟩, .regular ⟨.polynomial 63,[18, 9, 50, 454, 17, 433, 396],⟨areaIndex (1,5,6),true,(149261/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 415, 51, 45, 431, 420, 389],⟨areaIndex (2,5,7),true,(171739/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 416, 71, 46, 427, 421, 390],⟨areaIndex (2,7,8),true,(58849/500000)⟩⟩,
   .regular ⟨.polynomial 25,[454, 413, 449, 24, 22, 416, 401],⟨areaIndex (2,4,8),true,(159943/1000000)⟩⟩, .regular ⟨.polynomial 29,[460, 404, 22, 429, 459, 73, 393],⟨areaIndex (0,8,9),true,(424611/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[451, 11, 411],⟨areaIndex (0,4,5),true,(310163/1000000)⟩⟩, .regular ⟨.polynomial 68,[32, 431, 8],⟨areaIndex (1,3,9),true,(150079/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(150079/500000)⟩, ⟨areaIndex (0,4,5),true,(310163/1000000)⟩, ⟨areaIndex (0,8,9),true,(424611/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(159943/1000000)⟩, ⟨areaIndex (2,7,8),true,(58849/500000)⟩, ⟨areaIndex (2,5,7),true,(171739/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(149261/1000000)⟩, ⟨areaIndex (3,6,8),true,(84253/500000)⟩, ⟨areaIndex (3,7,8),true,(103483/500000)⟩,
   ⟨areaIndex (3,8,9),true,(284239/1000000)⟩, ⟨areaIndex (1,4,8),true,(121473/1000000)⟩, ⟨areaIndex (2,5,8),true,(66923/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 79,[6, 436, 37],⟨areaIndex (1,5,7),true,(403087/1000000)⟩⟩, .regular ⟨.polynomial 38,[429, 427, 16],⟨areaIndex (2,3,4),true,(344727/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 13, 415],⟨areaIndex (2,4,5),true,(386789/1000000)⟩⟩, .regular ⟨.polynomial 41,[420, 10, 413],⟨areaIndex (3,5,6),true,(177253/500000)⟩⟩,
   .regular ⟨.polynomial 42,[421, 12, 413],⟨areaIndex (3,5,7),true,(196483/500000)⟩⟩, .regular ⟨.polynomial 43,[422, 14, 412],⟨areaIndex (3,5,9),true,(470239/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[419, 20, 415],⟨areaIndex (4,5,7),true,(38191/125000)⟩⟩, .support 69 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [0, 55] ⟨areaIndex (4,6,7),true,(41039/250000)⟩,
   .regular ⟨.polynomial 46,[36],⟨areaIndex (3,4,5),false,(282469/1000000)⟩⟩, .regular ⟨.polynomial 70,[7],⟨areaIndex (2,4,5),false,(655273/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[7],⟨areaIndex (2,3,4),false,(613211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[415, 424, 24, 464, 472, 451, 17],⟨areaIndex (1,6,8),true,(103199/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(103199/1000000)⟩, ⟨areaIndex (2,3,4),false,(613211/1000000)⟩, ⟨areaIndex (2,4,5),false,(655273/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(282469/1000000)⟩, ⟨areaIndex (4,6,7),true,(41039/250000)⟩, ⟨areaIndex (4,5,7),true,(38191/125000)⟩,
   ⟨areaIndex (3,5,9),true,(470239/1000000)⟩, ⟨areaIndex (3,5,7),true,(196483/500000)⟩, ⟨areaIndex (3,5,6),true,(177253/500000)⟩,
   ⟨areaIndex (2,4,5),true,(386789/1000000)⟩, ⟨areaIndex (2,3,4),true,(344727/1000000)⟩, ⟨areaIndex (1,5,7),true,(403087/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[414, 418, 463, 55, 477, 35, 459],⟨areaIndex (1,2,7),true,(381/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,4, false⟩,[412, 44, 1, 462, 459, 11, 432],⟨areaIndex (3,4,6),true,(1961/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[412, 0, 454, 458, 410, 5],⟨areaIndex (4,5,6),false,(473351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[48, 22, 3, 459, 15, 447],⟨areaIndex (1,6,9),true,(28173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[412, 429, 28, 26, 37, 9],⟨areaIndex (4,7,8),true,(119539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[412, 67, 1, 457, 479, 18, 41],⟨areaIndex (0,5,6),true,(176719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[413, 68, 2, 458, 52, 471, 20],⟨areaIndex (0,6,8),true,(134663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[414, 94, 163, 40, 53, 472, 21],⟨areaIndex (0,7,8),true,(45807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,3,9, true⟩,[351, 57, 456, 26, 20, 14, 436],⟨areaIndex (3,6,9),true,(185387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[352, 58, 457, 27, 453, 428, 427],⟨areaIndex (6,8,9),true,(223553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 37, 448, 450, 487, 486, 485],⟨areaIndex (0,1,7),true,(27779/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 38, 449, 451, 359, 443],⟨areaIndex (3,5,7),false,(77223/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(77223/125000)⟩, ⟨areaIndex (0,1,7),true,(27779/250000)⟩, ⟨areaIndex (6,8,9),true,(223553/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(185387/1000000)⟩, ⟨areaIndex (0,7,8),true,(45807/200000)⟩, ⟨areaIndex (0,6,8),true,(134663/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(176719/1000000)⟩, ⟨areaIndex (4,7,8),true,(119539/1000000)⟩, ⟨areaIndex (1,6,9),true,(28173/200000)⟩,
   ⟨areaIndex (4,5,6),false,(473351/1000000)⟩, ⟨areaIndex (3,4,6),true,(1961/10000)⟩, ⟨areaIndex (1,2,7),true,(381/3125)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 39, 450, 452, 14, 15],⟨areaIndex (4,5,7),false,(99871/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[14, 40, 451, 453, 450, 21, 440],⟨areaIndex (5,6,7),true,(160869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[362, 21, 31, 454, 24, 446],⟨areaIndex (3,4,7),true,(158891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[415, 102, 448, 453, 54, 28, 51],⟨areaIndex (0,5,7),true,(359053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 437, 36, 445, 492, 490, 5],⟨areaIndex (0,1,8),true,(107507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[5, 438, 37, 446, 426, 472],⟨areaIndex (1,3,8),false,(339027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 439, 38, 447, 59, 29],⟨areaIndex (1,5,8),true,(166497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[7, 440, 39, 448, 460, 456, 454],⟨areaIndex (2,6,8),true,(121/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 441, 15, 445, 33, 4],⟨areaIndex (0,5,8),true,(62317/500000)⟩⟩, .regular ⟨.polynomial 47,[21, 443],⟨areaIndex (1,3,5),true,(703049/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[38, 443],⟨areaIndex (2,3,5),true,(179387/250000)⟩⟩, .regular ⟨.polynomial 49,[492, 17, 460],⟨areaIndex (0,2,5),true,(362719/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(362719/1000000)⟩, ⟨areaIndex (2,3,5),true,(179387/250000)⟩, ⟨areaIndex (1,3,5),true,(703049/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(62317/500000)⟩, ⟨areaIndex (2,6,8),true,(121/1000)⟩, ⟨areaIndex (1,5,8),true,(166497/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(339027/500000)⟩, ⟨areaIndex (0,1,8),true,(107507/1000000)⟩, ⟨areaIndex (0,5,7),true,(359053/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(158891/1000000)⟩, ⟨areaIndex (5,6,7),true,(160869/1000000)⟩, ⟨areaIndex (4,5,7),false,(99871/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 50,[493, 17, 4],⟨areaIndex (0,2,8),true,(348663/1000000)⟩⟩, .regular ⟨.polynomial 51,[490, 4, 450],⟨areaIndex (0,4,5),true,(155317/500000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 489, 446],⟨areaIndex (0,5,9),true,(545053/1000000)⟩⟩, .regular ⟨.polynomial 53,[488, 27, 7],⟨areaIndex (1,2,8),true,(317199/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[50, 9, 453],⟨areaIndex (1,4,5),true,(38097/100000)⟩⟩, .regular ⟨.polynomial 54,[481, 477, 33],⟨areaIndex (1,4,7),true,(87539/250000)⟩⟩,
   .regular ⟨.polynomial 80,[48, 478, 16],⟨areaIndex (1,5,7),true,(40313/100000)⟩⟩, .regular ⟨.polynomial 56,[471, 469, 16],⟨areaIndex (2,3,4),true,(344891/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[457, 27, 453],⟨areaIndex (4,5,7),true,(305539/1000000)⟩⟩, .regular ⟨.polynomial 4,[491, 477, 45, 55, 440],⟨areaIndex (1,3,8),true,(194971/500000)⟩⟩,
   .regular ⟨.polynomial 77,[490, 478, 46, 34, 16],⟨areaIndex (1,6,9),true,(14087/100000)⟩⟩, .regular ⟨.polynomial 73,[3, 42, 475, 467, 383],⟨areaIndex (3,4,7),true,(79481/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(79481/500000)⟩, ⟨areaIndex (1,6,9),true,(14087/100000)⟩, ⟨areaIndex (1,3,8),true,(194971/500000)⟩,
   ⟨areaIndex (4,5,7),true,(305539/1000000)⟩, ⟨areaIndex (2,3,4),true,(344891/1000000)⟩, ⟨areaIndex (1,5,7),true,(40313/100000)⟩,
   ⟨areaIndex (1,4,7),true,(87539/250000)⟩, ⟨areaIndex (1,4,5),true,(38097/100000)⟩, ⟨areaIndex (1,2,8),true,(317199/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(545053/1000000)⟩, ⟨areaIndex (0,4,5),true,(155317/500000)⟩, ⟨areaIndex (0,2,8),true,(348663/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 74,[6, 461, 58, 3, 444],⟨areaIndex (4,7,8),true,(2391/20000)⟩⟩, .regular ⟨.polynomial 78,[11, 458, 21, 462, 24],⟨areaIndex (0,5,8),true,(62361/500000)⟩⟩,
   .regular ⟨.polynomial 75,[16, 459, 7, 467, 26],⟨areaIndex (1,5,8),true,(83261/500000)⟩⟩, .regular ⟨.polynomial 60,[16, 460, 56, 468, 27],⟨areaIndex (2,5,8),true,(133871/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 128, 505, 484, 454],⟨areaIndex (1,4,8),true,(60737/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 460, 485, 470, 447],⟨areaIndex (3,8,9),true,(284243/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[49, 1, 463, 500, 471, 12, 450],⟨areaIndex (3,7,8),true,(51753/250000)⟩⟩, .regular ⟨.polynomial 76,[33, 501, 1, 495, 34, 2, 450],⟨areaIndex (3,6,8),true,(84293/500000)⟩⟩,
   .regular ⟨.polynomial 63,[18, 9, 113, 517, 17, 496, 459],⟨areaIndex (1,5,6),true,(149561/1000000)⟩⟩, .regular ⟨.polynomial 64,[16, 478, 114, 44, 494, 483, 452],⟨areaIndex (2,5,7),true,(42943/250000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 479, 134, 45, 490, 484, 453],⟨areaIndex (2,7,8),true,(58853/500000)⟩⟩, .regular ⟨.polynomial 25,[517, 476, 512, 24, 22, 479, 464],⟨areaIndex (2,4,8),true,(31993/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(31993/200000)⟩, ⟨areaIndex (2,7,8),true,(58853/500000)⟩, ⟨areaIndex (2,5,7),true,(42943/250000)⟩,
   ⟨areaIndex (1,5,6),true,(149561/1000000)⟩, ⟨areaIndex (3,6,8),true,(84293/500000)⟩, ⟨areaIndex (3,7,8),true,(51753/250000)⟩,
   ⟨areaIndex (3,8,9),true,(284243/1000000)⟩, ⟨areaIndex (1,4,8),true,(60737/500000)⟩, ⟨areaIndex (2,5,8),true,(133871/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(83261/500000)⟩, ⟨areaIndex (0,5,8),true,(62361/500000)⟩, ⟨areaIndex (4,7,8),true,(2391/20000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 29,[523, 467, 22, 492, 522, 136, 456],⟨areaIndex (0,8,9),true,(42541/100000)⟩⟩, .regular ⟨.polynomial 66,[514, 11, 474],⟨areaIndex (0,4,5),true,(155361/500000)⟩⟩,
   .regular ⟨.polynomial 68,[32, 494, 8],⟨areaIndex (1,3,9),true,(300189/1000000)⟩⟩, .regular ⟨.polynomial 79,[6, 499, 37],⟨areaIndex (1,5,7),true,(40343/100000)⟩⟩,
   .regular ⟨.polynomial 38,[492, 490, 16],⟨areaIndex (2,3,4),true,(172481/500000)⟩⟩, .regular ⟨.polynomial 39,[5, 13, 478],⟨areaIndex (2,4,5),true,(96709/250000)⟩⟩,
   .regular ⟨.polynomial 41,[483, 10, 476],⟨areaIndex (3,5,6),true,(177293/500000)⟩⟩, .regular ⟨.polynomial 42,[484, 12, 476],⟨areaIndex (3,5,7),true,(98253/250000)⟩⟩,
   .regular ⟨.polynomial 43,[485, 14, 475],⟨areaIndex (3,5,9),true,(470243/1000000)⟩⟩, .regular ⟨.polynomial 44,[482, 20, 478],⟨areaIndex (4,5,7),true,(6111/20000)⟩⟩,
   .support 69 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [0, 55] ⟨areaIndex (4,6,7),true,(164169/1000000)⟩, .regular ⟨.polynomial 46,[36],⟨areaIndex (3,4,5),false,(70613/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(70613/250000)⟩, ⟨areaIndex (4,6,7),true,(164169/1000000)⟩, ⟨areaIndex (4,5,7),true,(6111/20000)⟩,
   ⟨areaIndex (3,5,9),true,(470243/1000000)⟩, ⟨areaIndex (3,5,7),true,(98253/250000)⟩, ⟨areaIndex (3,5,6),true,(177293/500000)⟩,
   ⟨areaIndex (2,4,5),true,(96709/250000)⟩, ⟨areaIndex (2,3,4),true,(172481/500000)⟩, ⟨areaIndex (1,5,7),true,(40343/100000)⟩,
   ⟨areaIndex (1,3,9),true,(300189/1000000)⟩, ⟨areaIndex (0,4,5),true,(155361/500000)⟩, ⟨areaIndex (0,8,9),true,(42541/100000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 70,[7],⟨areaIndex (2,4,5),false,(327519/500000)⟩⟩, .regular ⟨.polynomial 70,[7],⟨areaIndex (2,3,4),false,(153291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[478, 487, 24, 527, 535, 514, 17],⟨areaIndex (1,6,8),true,(51627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[477, 481, 526, 55, 540, 35, 522],⟨areaIndex (1,2,7),true,(24387/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,4, false⟩,[475, 44, 1, 525, 522, 11, 495],⟨areaIndex (3,4,6),true,(196161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[475, 0, 517, 521, 473, 5],⟨areaIndex (4,5,6),false,(473349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[48, 22, 3, 522, 15, 510],⟨areaIndex (1,6,9),true,(140899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[475, 492, 28, 26, 37, 9],⟨areaIndex (4,7,8),true,(119553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[475, 130, 1, 520, 542, 18, 41],⟨areaIndex (0,5,6),true,(176989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[476, 131, 2, 521, 52, 534, 20],⟨areaIndex (0,6,8),true,(539/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[477, 157, 226, 40, 53, 535, 21],⟨areaIndex (0,7,8),true,(229381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,9, true⟩,[414, 57, 519, 26, 20, 14, 499],⟨areaIndex (3,6,9),true,(92703/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(92703/500000)⟩, ⟨areaIndex (0,7,8),true,(229381/1000000)⟩, ⟨areaIndex (0,6,8),true,(539/4000)⟩,
   ⟨areaIndex (0,5,6),true,(176989/1000000)⟩, ⟨areaIndex (4,7,8),true,(119553/1000000)⟩, ⟨areaIndex (1,6,9),true,(140899/1000000)⟩,
   ⟨areaIndex (4,5,6),false,(473349/1000000)⟩, ⟨areaIndex (3,4,6),true,(196161/1000000)⟩, ⟨areaIndex (1,2,7),true,(24387/200000)⟩,
   ⟨areaIndex (1,6,8),true,(51627/500000)⟩, ⟨areaIndex (2,3,4),false,(153291/250000)⟩, ⟨areaIndex (2,4,5),false,(327519/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[415, 58, 520, 27, 516, 491, 490],⟨areaIndex (6,8,9),true,(55897/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 37, 511, 513, 421, 505],⟨areaIndex (3,5,7),false,(617761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 38, 512, 514, 13, 14],⟨areaIndex (4,5,7),false,(62397/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[13, 39, 513, 515, 512, 20, 502],⟨areaIndex (5,6,7),true,(80443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[424, 20, 30, 516, 23, 508],⟨areaIndex (3,4,7),true,(159011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[477, 164, 510, 515, 53, 27, 50],⟨areaIndex (0,5,7),true,(359783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[4, 499, 35, 507, 487, 533],⟨areaIndex (1,3,8),false,(678043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 500, 36, 508, 57, 27],⟨areaIndex (1,5,8),true,(166573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[6, 501, 37, 509, 521, 517, 515],⟨areaIndex (2,6,8),true,(121001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 502, 13, 506, 31, 3],⟨areaIndex (0,5,8),true,(124919/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 504],⟨areaIndex (1,3,5),true,(10986/15625)⟩⟩, .regular ⟨.polynomial 48,[36, 504],⟨areaIndex (2,3,5),true,(179389/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(179389/250000)⟩, ⟨areaIndex (1,3,5),true,(10986/15625)⟩, ⟨areaIndex (0,5,8),true,(124919/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(121001/1000000)⟩, ⟨areaIndex (1,5,8),true,(166573/1000000)⟩, ⟨areaIndex (1,3,8),false,(678043/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(359783/1000000)⟩, ⟨areaIndex (3,4,7),true,(159011/1000000)⟩, ⟨areaIndex (5,6,7),true,(80443/500000)⟩,
   ⟨areaIndex (4,5,7),false,(62397/125000)⟩, ⟨areaIndex (3,5,7),false,(617761/1000000)⟩, ⟨areaIndex (6,8,9),true,(55897/250000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 49,[553, 15, 521],⟨areaIndex (0,2,5),true,(362989/1000000)⟩⟩, .regular ⟨.polynomial 50,[554, 15, 4],⟨areaIndex (0,2,8),true,(348751/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[551, 4, 511],⟨areaIndex (0,4,5),true,(310919/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 550, 507],⟨areaIndex (0,5,9),true,(545783/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[549, 25, 7],⟨areaIndex (1,2,8),true,(63451/200000)⟩⟩, .regular ⟨.polynomial 71,[48, 9, 514],⟨areaIndex (1,4,5),true,(381047/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[542, 538, 31],⟨areaIndex (1,4,7),true,(350169/1000000)⟩⟩, .regular ⟨.polynomial 56,[531, 529, 14],⟨areaIndex (2,3,4),true,(345011/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[517, 24, 513],⟨areaIndex (4,5,7),true,(305553/1000000)⟩⟩, .regular ⟨.polynomial 4,[551, 537, 42, 52, 500],⟨areaIndex (1,3,8),true,(389947/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[550, 538, 43, 31, 15],⟨areaIndex (1,6,9),true,(70451/500000)⟩⟩, .regular ⟨.polynomial 73,[3, 39, 535, 527, 443],⟨areaIndex (3,4,7),true,(19879/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(19879/125000)⟩, ⟨areaIndex (1,6,9),true,(70451/500000)⟩, ⟨areaIndex (1,3,8),true,(389947/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(305553/1000000)⟩, ⟨areaIndex (2,3,4),true,(345011/1000000)⟩, ⟨areaIndex (1,4,7),true,(350169/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(381047/1000000)⟩, ⟨areaIndex (1,2,8),true,(63451/200000)⟩, ⟨areaIndex (0,5,9),true,(545783/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(310919/1000000)⟩, ⟨areaIndex (0,2,8),true,(348751/1000000)⟩, ⟨areaIndex (0,2,5),true,(362989/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 74,[5, 521, 55, 3, 504],⟨areaIndex (4,7,8),true,(29889/250000)⟩⟩, .regular ⟨.polynomial 78,[10, 518, 19, 522, 22],⟨areaIndex (0,5,8),true,(31239/250000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 519, 52, 527, 24],⟨areaIndex (2,5,8),true,(66941/500000)⟩⟩, .regular ⟨.polynomial 14,[5, 518, 543, 528, 505],⟨areaIndex (3,8,9),true,(71061/250000)⟩⟩,
   .regular ⟨.polynomial 62,[44, 59, 521, 558, 529, 9, 508],⟨areaIndex (3,7,8),true,(207023/1000000)⟩⟩, .regular ⟨.polynomial 76,[28, 559, 1, 553, 29, 60, 508],⟨areaIndex (3,6,8),true,(84303/500000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 7, 171, 575, 14, 554, 517],⟨areaIndex (1,5,6),true,(29939/200000)⟩⟩, .regular ⟨.polynomial 64,[13, 536, 172, 39, 552, 541, 510],⟨areaIndex (2,5,7),true,(42947/250000)⟩⟩,
   .regular ⟨.polynomial 23,[63, 537, 192, 40, 548, 542, 511],⟨areaIndex (2,7,8),true,(11771/100000)⟩⟩, .regular ⟨.polynomial 25,[575, 534, 570, 21, 19, 537, 522],⟨areaIndex (2,4,8),true,(6399/40000)⟩⟩,
   .regular ⟨.polynomial 29,[581, 525, 19, 550, 580, 194, 514],⟨areaIndex (0,8,9),true,(1703/4000)⟩⟩, .regular ⟨.polynomial 66,[572, 9, 532],⟨areaIndex (0,4,5),true,(77739/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(77739/250000)⟩, ⟨areaIndex (0,8,9),true,(1703/4000)⟩, ⟨areaIndex (2,4,8),true,(6399/40000)⟩,
   ⟨areaIndex (2,7,8),true,(11771/100000)⟩, ⟨areaIndex (2,5,7),true,(42947/250000)⟩, ⟨areaIndex (1,5,6),true,(29939/200000)⟩,
   ⟨areaIndex (3,6,8),true,(84303/500000)⟩, ⟨areaIndex (3,7,8),true,(207023/1000000)⟩, ⟨areaIndex (3,8,9),true,(71061/250000)⟩,
   ⟨areaIndex (2,5,8),true,(66941/500000)⟩, ⟨areaIndex (0,5,8),true,(31239/250000)⟩, ⟨areaIndex (4,7,8),true,(29889/250000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 68,[29, 552, 8],⟨areaIndex (1,3,9),true,(300201/1000000)⟩⟩, .regular ⟨.polynomial 79,[6, 557, 33],⟨areaIndex (1,5,7),true,(403581/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[550, 548, 14],⟨areaIndex (2,3,4),true,(43129/125000)⟩⟩, .regular ⟨.polynomial 39,[5, 12, 536],⟨areaIndex (2,4,5),true,(386857/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[541, 10, 534],⟨areaIndex (3,5,6),true,(177303/500000)⟩⟩, .regular ⟨.polynomial 42,[542, 12, 534],⟨areaIndex (3,5,7),true,(393023/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[543, 14, 533],⟨areaIndex (3,5,9),true,(117561/250000)⟩⟩, .regular ⟨.polynomial 44,[540, 18, 536],⟨areaIndex (4,5,7),true,(76389/250000)⟩⟩,
   .support 69 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [0, 50] ⟨areaIndex (4,6,7),true,(164173/1000000)⟩, .regular ⟨.polynomial 46,[33],⟨areaIndex (3,4,5),false,(70611/250000)⟩⟩,
   .regular ⟨.polynomial 70,[7],⟨areaIndex (2,4,5),false,(81871/125000)⟩⟩, .regular ⟨.polynomial 70,[7],⟨areaIndex (2,3,4),false,(613143/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(613143/1000000)⟩, ⟨areaIndex (2,4,5),false,(81871/125000)⟩, ⟨areaIndex (3,4,5),false,(70611/250000)⟩,
   ⟨areaIndex (4,6,7),true,(164173/1000000)⟩, ⟨areaIndex (4,5,7),true,(76389/250000)⟩, ⟨areaIndex (3,5,9),true,(117561/250000)⟩,
   ⟨areaIndex (3,5,7),true,(393023/1000000)⟩, ⟨areaIndex (3,5,6),true,(177303/500000)⟩, ⟨areaIndex (2,4,5),true,(386857/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(43129/125000)⟩, ⟨areaIndex (1,5,7),true,(403581/1000000)⟩, ⟨areaIndex (1,3,9),true,(300201/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[536, 545, 22, 585, 593, 572, 17],⟨areaIndex (1,6,8),true,(51639/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[535, 539, 584, 50, 598, 32, 580],⟨areaIndex (1,2,7),true,(121943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,4, false⟩,[533, 41, 1, 583, 580, 11, 553],⟨areaIndex (3,4,6),true,(196181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,4,5, true⟩,[533, 0, 575, 579, 531, 5],⟨areaIndex (4,5,6),false,(118337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[45, 22, 3, 580, 15, 568],⟨areaIndex (1,6,9),true,(70457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[532, 187, 0, 577, 599, 17, 37],⟨areaIndex (0,5,6),true,(177109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[533, 188, 1, 578, 109, 591, 19],⟨areaIndex (0,6,8),true,(67393/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,9, true⟩,[470, 51, 575, 24, 18, 12, 555],⟨areaIndex (3,6,9),true,(185413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[471, 52, 576, 25, 572, 547, 546],⟨areaIndex (6,8,9),true,(111801/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 33, 567, 569, 606, 605, 604],⟨areaIndex (0,1,7),true,(55559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 34, 568, 570, 478, 562],⟨areaIndex (3,5,7),false,(617751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 35, 569, 571, 12, 13],⟨areaIndex (4,5,7),false,(499121/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(499121/1000000)⟩, ⟨areaIndex (3,5,7),false,(617751/1000000)⟩, ⟨areaIndex (0,1,7),true,(55559/500000)⟩,
   ⟨areaIndex (6,8,9),true,(111801/500000)⟩, ⟨areaIndex (3,6,9),true,(185413/1000000)⟩, ⟨areaIndex (0,6,8),true,(67393/500000)⟩,
   ⟨areaIndex (0,5,6),true,(177109/1000000)⟩, ⟨areaIndex (1,6,9),true,(70457/500000)⟩, ⟨areaIndex (4,5,6),false,(118337/250000)⟩,
   ⟨areaIndex (3,4,6),true,(196181/1000000)⟩, ⟨areaIndex (1,2,7),true,(121943/1000000)⟩, ⟨areaIndex (1,6,8),true,(51639/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[12, 36, 570, 572, 569, 19, 559],⟨areaIndex (5,6,7),true,(160891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[481, 19, 29, 573, 22, 565],⟨areaIndex (3,4,7),true,(31809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[534, 221, 567, 572, 49, 26, 46],⟨areaIndex (0,5,7),true,(180053/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 556, 34, 564, 611, 609, 5],⟨areaIndex (0,1,8),true,(26877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[5, 557, 35, 565, 545, 591],⟨areaIndex (1,3,8),false,(339019/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 558, 36, 566, 54, 27],⟨areaIndex (1,5,8),true,(166607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 559, 37, 567, 54, 34],⟨areaIndex (2,5,8),true,(133887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 560, 42, 564, 31, 4],⟨areaIndex (0,5,8),true,(125037/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[35, 561],⟨areaIndex (2,3,5),true,(17939/25000)⟩⟩, .regular ⟨.polynomial 49,[610, 15, 578],⟨areaIndex (0,2,5),true,(363109/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[611, 15, 61],⟨areaIndex (0,2,8),true,(348787/1000000)⟩⟩, .regular ⟨.polynomial 51,[608, 3, 568],⟨areaIndex (0,4,5),true,(311037/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(311037/1000000)⟩, ⟨areaIndex (0,2,8),true,(348787/1000000)⟩, ⟨areaIndex (0,2,5),true,(363109/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(17939/25000)⟩, ⟨areaIndex (0,5,8),true,(125037/1000000)⟩, ⟨areaIndex (2,5,8),true,(133887/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(166607/1000000)⟩, ⟨areaIndex (1,3,8),false,(339019/500000)⟩, ⟨areaIndex (0,1,8),true,(26877/250000)⟩,
   ⟨areaIndex (0,5,7),true,(180053/500000)⟩, ⟨areaIndex (3,4,7),true,(31809/200000)⟩, ⟨areaIndex (5,6,7),true,(160891/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 52,[9, 607, 564],⟨areaIndex (0,5,9),true,(273053/500000)⟩⟩, .regular ⟨.polynomial 71,[104, 7, 570],⟨areaIndex (1,4,5),true,(381081/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[598, 594, 29],⟨areaIndex (1,4,7),true,(350173/1000000)⟩⟩, .regular ⟨.polynomial 56,[587, 585, 13],⟨areaIndex (2,3,4),true,(69009/200000)⟩⟩,
   .regular ⟨.polynomial 4,[606, 592, 39, 107, 555],⟨areaIndex (1,3,8),true,(389949/1000000)⟩⟩, .regular ⟨.polynomial 77,[605, 593, 40, 28, 12],⟨areaIndex (1,6,9),true,(28183/200000)⟩⟩,
   .regular ⟨.polynomial 73,[2, 36, 590, 582, 498],⟨areaIndex (3,4,7),true,(159051/1000000)⟩⟩, .regular ⟨.polynomial 74,[4, 576, 110, 35, 559],⟨areaIndex (4,7,8),true,(119557/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[8, 573, 17, 577, 20],⟨areaIndex (0,5,8),true,(31263/250000)⟩⟩, .regular ⟨.polynomial 14,[4, 572, 597, 582, 559],⟨areaIndex (3,8,9),true,(56849/200000)⟩⟩,
   .regular ⟨.polynomial 62,[40, 113, 575, 612, 583, 7, 562],⟨areaIndex (3,7,8),true,(103513/500000)⟩⟩, .regular ⟨.polynomial 76,[26, 613, 1, 607, 27, 114, 562],⟨areaIndex (3,6,8),true,(84307/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(84307/500000)⟩, ⟨areaIndex (3,7,8),true,(103513/500000)⟩, ⟨areaIndex (3,8,9),true,(56849/200000)⟩,
   ⟨areaIndex (0,5,8),true,(31263/250000)⟩, ⟨areaIndex (4,7,8),true,(119557/1000000)⟩, ⟨areaIndex (3,4,7),true,(159051/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(28183/200000)⟩, ⟨areaIndex (1,3,8),true,(389949/1000000)⟩, ⟨areaIndex (2,3,4),true,(69009/200000)⟩,
   ⟨areaIndex (1,4,7),true,(350173/1000000)⟩, ⟨areaIndex (1,4,5),true,(381081/1000000)⟩, ⟨areaIndex (0,5,9),true,(273053/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 63,[12, 6, 225, 629, 11, 608, 571],⟨areaIndex (1,5,6),true,(18719/125000)⟩⟩, .regular ⟨.polynomial 64,[11, 590, 226, 35, 606, 595, 564],⟨areaIndex (2,5,7),true,(34359/200000)⟩⟩,
   .regular ⟨.polynomial 23,[117, 591, 246, 36, 602, 596, 565],⟨areaIndex (2,7,8),true,(7357/62500)⟩⟩, .regular ⟨.polynomial 25,[629, 588, 624, 18, 16, 591, 576],⟨areaIndex (2,4,8),true,(7999/50000)⟩⟩,
   .regular ⟨.polynomial 29,[635, 579, 16, 604, 634, 248, 568],⟨areaIndex (0,8,9),true,(42589/100000)⟩⟩, .regular ⟨.polynomial 66,[626, 8, 586],⟨areaIndex (0,4,5),true,(77763/250000)⟩⟩,
   .regular ⟨.polynomial 68,[25, 606, 8],⟨areaIndex (1,3,9),true,(300207/1000000)⟩⟩, .regular ⟨.polynomial 38,[603, 601, 12],⟨areaIndex (2,3,4),true,(345051/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 25, 589],⟨areaIndex (2,4,5),true,(386867/1000000)⟩⟩, .regular ⟨.polynomial 41,[594, 9, 587],⟨areaIndex (3,5,6),true,(177307/500000)⟩⟩,
   .regular ⟨.polynomial 42,[595, 11, 587],⟨areaIndex (3,5,7),true,(196513/500000)⟩⟩, .regular ⟨.polynomial 43,[596, 13, 586],⟨areaIndex (3,5,9),true,(94049/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(94049/200000)⟩, ⟨areaIndex (3,5,7),true,(196513/500000)⟩, ⟨areaIndex (3,5,6),true,(177307/500000)⟩,
   ⟨areaIndex (2,4,5),true,(386867/1000000)⟩, ⟨areaIndex (2,3,4),true,(345051/1000000)⟩, ⟨areaIndex (1,3,9),true,(300207/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(77763/250000)⟩, ⟨areaIndex (0,8,9),true,(42589/100000)⟩, ⟨areaIndex (2,4,8),true,(7999/50000)⟩,
   ⟨areaIndex (2,7,8),true,(7357/62500)⟩, ⟨areaIndex (2,5,7),true,(34359/200000)⟩, ⟨areaIndex (1,5,6),true,(18719/125000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 44,[593, 16, 589],⟨areaIndex (4,5,7),true,(305557/1000000)⟩⟩, .support 69 ⟨areaIndex (4,5,7), areaIndex (4,5,6), areaIndex (4,6,7), (1023/1000)⟩ [0, 45] ⟨areaIndex (4,6,7),true,(82087/500000)⟩,
   .regular ⟨.polynomial 46,[29],⟨areaIndex (3,4,5),false,(7061/25000)⟩⟩, .regular ⟨.polynomial 70,[7],⟨areaIndex (2,4,5),false,(654949/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[7],⟨areaIndex (2,3,4),false,(613133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[589, 598, 20, 638, 646, 625, 16],⟨areaIndex (1,6,8),true,(12911/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[37, 18, 0, 630, 11, 618],⟨areaIndex (1,6,9),true,(3523/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[582, 237, 0, 627, 649, 13, 30],⟨areaIndex (0,5,6),true,(177161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 6,0,8, true⟩,[583, 238, 1, 628, 40, 641, 15],⟨areaIndex (0,6,8),true,(67401/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,9, true⟩,[520, 44, 625, 20, 14, 9, 605],⟨areaIndex (3,6,9),true,(23177/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,8,9, true⟩,[521, 45, 626, 21, 622, 597, 596],⟨areaIndex (6,8,9),true,(111803/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 28, 617, 619, 527, 611],⟨areaIndex (3,5,7),false,(617747/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(617747/1000000)⟩, ⟨areaIndex (6,8,9),true,(111803/500000)⟩, ⟨areaIndex (3,6,9),true,(23177/125000)⟩,
   ⟨areaIndex (0,6,8),true,(67401/500000)⟩, ⟨areaIndex (0,5,6),true,(177161/1000000)⟩, ⟨areaIndex (1,6,9),true,(3523/25000)⟩,
   ⟨areaIndex (1,6,8),true,(12911/125000)⟩, ⟨areaIndex (2,3,4),false,(613133/1000000)⟩, ⟨areaIndex (2,4,5),false,(654949/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(7061/25000)⟩, ⟨areaIndex (4,6,7),true,(82087/500000)⟩, ⟨areaIndex (4,5,7),true,(305557/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 29, 618, 620, 8, 9],⟨areaIndex (4,5,7),false,(99821/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[8, 30, 619, 621, 618, 15, 608],⟨areaIndex (5,6,7),true,(80447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[530, 15, 24, 622, 18, 614],⟨areaIndex (3,4,7),true,(31811/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[583, 270, 616, 621, 41, 21, 38],⟨areaIndex (0,5,7),true,(90061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[4, 605, 29, 613, 593, 639],⟨areaIndex (1,3,8),false,(135607/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 606, 33, 610, 23, 1],⟨areaIndex (0,5,8),true,(31271/250000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 608],⟨areaIndex (1,3,5),true,(351569/500000)⟩⟩, .regular ⟨.polynomial 48,[28, 608],⟨areaIndex (2,3,5),true,(358781/500000)⟩⟩,
   .regular ⟨.polynomial 49,[657, 12, 625],⟨areaIndex (0,2,5),true,(363161/1000000)⟩⟩, .regular ⟨.polynomial 50,[658, 12, 108],⟨areaIndex (0,2,8),true,(348803/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[655, 4, 615],⟨areaIndex (0,4,5),true,(77771/250000)⟩⟩, .regular ⟨.polynomial 52,[7, 654, 611],⟨areaIndex (0,5,9),true,(136561/250000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(136561/250000)⟩, ⟨areaIndex (0,4,5),true,(77771/250000)⟩, ⟨areaIndex (0,2,8),true,(348803/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(363161/1000000)⟩, ⟨areaIndex (2,3,5),true,(358781/500000)⟩, ⟨areaIndex (1,3,5),true,(351569/500000)⟩,
   ⟨areaIndex (0,5,8),true,(31271/250000)⟩, ⟨areaIndex (1,3,8),false,(135607/200000)⟩, ⟨areaIndex (0,5,7),true,(90061/250000)⟩,
   ⟨areaIndex (3,4,7),true,(31811/200000)⟩, ⟨areaIndex (5,6,7),true,(80447/500000)⟩, ⟨areaIndex (4,5,7),false,(99821/200000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 54,[644, 640, 22],⟨areaIndex (1,4,7),true,(175087/500000)⟩⟩, .regular ⟨.polynomial 80,[36, 641, 11],⟨areaIndex (1,5,7),true,(201823/500000)⟩⟩,
   .regular ⟨.polynomial 56,[634, 632, 11],⟨areaIndex (2,3,4),true,(69011/200000)⟩⟩, .regular ⟨.polynomial 77,[651, 639, 32, 21, 10],⟨areaIndex (1,6,9),true,(140921/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[1, 29, 636, 628, 544],⟨areaIndex (3,4,7),true,(9941/62500)⟩⟩, .regular ⟨.polynomial 78,[6, 618, 13, 622, 16],⟨areaIndex (0,5,8),true,(12509/100000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 619, 4, 627, 18],⟨areaIndex (1,5,8),true,(166623/1000000)⟩⟩, .regular ⟨.polynomial 60,[11, 620, 41, 628, 19],⟨areaIndex (2,5,8),true,(13389/100000)⟩⟩,
   .regular ⟨.polynomial 62,[33, 159, 621, 658, 629, 7, 608],⟨areaIndex (3,7,8),true,(207027/1000000)⟩⟩, .regular ⟨.polynomial 76,[22, 659, 47, 653, 23, 160, 608],⟨areaIndex (3,6,8),true,(21077/125000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 6, 271, 675, 10, 654, 617],⟨areaIndex (1,5,6),true,(9361/62500)⟩⟩, .regular ⟨.polynomial 25,[673, 632, 668, 15, 13, 635, 620],⟨areaIndex (2,4,8),true,(159981/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(159981/1000000)⟩, ⟨areaIndex (1,5,6),true,(9361/62500)⟩, ⟨areaIndex (3,6,8),true,(21077/125000)⟩,
   ⟨areaIndex (3,7,8),true,(207027/1000000)⟩, ⟨areaIndex (2,5,8),true,(13389/100000)⟩, ⟨areaIndex (1,5,8),true,(166623/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(12509/100000)⟩, ⟨areaIndex (3,4,7),true,(9941/62500)⟩, ⟨areaIndex (1,6,9),true,(140921/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(69011/200000)⟩, ⟨areaIndex (1,5,7),true,(201823/500000)⟩, ⟨areaIndex (1,4,7),true,(175087/500000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 66,[669, 6, 629],⟨areaIndex (0,4,5),true,(31109/100000)⟩⟩, .regular ⟨.polynomial 68,[20, 649, 51],⟨areaIndex (1,3,9),true,(30021/100000)⟩⟩,
   .regular ⟨.polynomial 36,[165, 7, 631],⟨areaIndex (1,4,5),true,(381097/1000000)⟩⟩, .regular ⟨.polynomial 79,[4, 655, 25],⟨areaIndex (1,5,7),true,(40367/100000)⟩⟩,
   .regular ⟨.polynomial 38,[648, 646, 11],⟨areaIndex (2,3,4),true,(10783/31250)⟩⟩, .regular ⟨.polynomial 39,[5, 9, 634],⟨areaIndex (2,4,5),true,(386871/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[639, 9, 631],⟨areaIndex (3,5,7),true,(393027/1000000)⟩⟩, .regular ⟨.polynomial 46,[23],⟨areaIndex (3,4,5),false,(141219/500000)⟩⟩,
   .regular ⟨.polynomial 70,[3],⟨areaIndex (2,4,5),false,(20467/31250)⟩⟩, .regular ⟨.polynomial 70,[3],⟨areaIndex (2,3,4),false,(613129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,6, false⟩,[630, 639, 16, 679, 687, 666, 11],⟨areaIndex (1,6,8),true,(103293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 6,1,9, false⟩,[30, 13, 0, 671, 9, 659],⟨areaIndex (1,6,9),true,(35231/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(35231/250000)⟩, ⟨areaIndex (1,6,8),true,(103293/1000000)⟩, ⟨areaIndex (2,3,4),false,(613129/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(20467/31250)⟩, ⟨areaIndex (3,4,5),false,(141219/500000)⟩, ⟨areaIndex (3,5,7),true,(393027/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(386871/1000000)⟩, ⟨areaIndex (2,3,4),true,(10783/31250)⟩, ⟨areaIndex (1,5,7),true,(40367/100000)⟩,
   ⟨areaIndex (1,4,5),true,(381097/1000000)⟩, ⟨areaIndex (1,3,9),true,(30021/100000)⟩, ⟨areaIndex (0,4,5),true,(31109/100000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 6,0,5, true⟩,[623, 278, 0, 668, 690, 11, 24],⟨areaIndex (0,5,6),true,(177183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 20, 655, 657, 565, 649],⟨areaIndex (3,5,7),false,(123549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 21, 656, 658, 5, 6],⟨areaIndex (4,5,7),false,(4991/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[619, 306, 652, 657, 30, 14, 27],⟨areaIndex (0,5,7),true,(360301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 641, 19, 649, 33, 12],⟨areaIndex (1,5,8),true,(166627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 642, 69, 646, 16, 1],⟨areaIndex (0,5,8),true,(125103/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(125103/1000000)⟩, ⟨areaIndex (1,5,8),true,(166627/1000000)⟩, ⟨areaIndex (0,5,7),true,(360301/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(4991/10000)⟩, ⟨areaIndex (3,5,7),false,(123549/200000)⟩, ⟨areaIndex (0,5,6),true,(177183/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(31109/100000)⟩, ⟨areaIndex (0,5,6),true,(177183/1000000)⟩, ⟨areaIndex (0,5,8),true,(125103/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(136561/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(381097/1000000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(166627/1000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,6,8),true,(103293/1000000)⟩, ⟨areaIndex (1,6,9),true,(35231/250000)⟩, ⟨areaIndex (1,8,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(393027/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(94049/200000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(305557/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(199921/500000)⟩, ⟨areaIndex (4,6,9),true,(180373/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hsub : exported.all (state51.contains) = true := by decide +kernel
  intro e he
  exact hb52 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpmStage0
