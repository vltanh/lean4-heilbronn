module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmpppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((235257/1000000),(341743/500000)), ((121609/1000000),(201211/500000)), ((59211/100000),(35259/40000)), ((617041/1000000),(907/1000)), ((59211/100000),(35259/40000)), ((616951/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((171337/500000),(31539/40000)), ((12239/100000),(269487/500000)), ((121609/1000000),(539683/1000000)), ((1454/3125),(27953/31250)), ((374399/500000),(1)), ((12239/100000),(533161/1000000))]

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
  [⟨areaIndex (3,5,9),false,(403985893/500000000)⟩, ⟨areaIndex (2,5,9),false,(72357995971/100000000000)⟩, ⟨areaIndex (2,4,5),false,(35259/40000)⟩,
   ⟨areaIndex (2,3,5),false,(94493377/100000000)⟩, ⟨areaIndex (1,2,4),false,(379933/500000)⟩, ⟨areaIndex (0,4,5),false,(26964073437/40000000000)⟩,
   ⟨areaIndex (0,3,5),false,(764743/1000000)⟩, ⟨areaIndex (0,2,9),false,(2377908257/4000000000)⟩, ⟨areaIndex (0,2,4),false,(35259/40000)⟩,
   ⟨areaIndex (0,2,3),false,(17610160063/20000000000)⟩, ⟨areaIndex (0,1,9),false,(26608205083/40000000000)⟩, ⟨areaIndex (0,1,4),false,(364924009379/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(193358237727/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(4741/40000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(61696194481/100000000000)⟩, ⟨areaIndex (1,3,4),true,(163076929/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(14628525161/125000000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(155021550257/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(2389839937/20000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(59211/100000)⟩,
   ⟨areaIndex (0,2,3),true,(5766439053/12500000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(35210671307/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (403985893/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (72357995971/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (35259/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (94493377/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (379933/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (26964073437/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (764743/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (2377908257/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (35259/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (17610160063/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (26608205083/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (364924009379/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (193358237727/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (4741/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (61696194481/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (163076929/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (14628525161/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (155021550257/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (2389839937/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (59211/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (5766439053/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (35210671307/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 7 2 3 5 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 9 2 4 7 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 3 5 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 5 0 3 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 0 4 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 1 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 2 4 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (4,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((87761/100000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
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

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,5,9) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 8 0 1 7 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 8 2 3 5 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 0 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,2,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 27, 15],⟨areaIndex (2,4,8),false,(27819/40000)⟩⟩, .regular ⟨.polynomial 1,[63, 52, 61, 57, 12],⟨areaIndex (0,2,5),true,(111/1000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 28, 33, 32, 5],⟨areaIndex (2,4,9),true,(51649/500000)⟩⟩, .regular ⟨.polynomial 3,[33, 28, 32, 30, 2],⟨areaIndex (2,5,7),true,(52619/500000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 21, 56, 35, 7],⟨areaIndex (0,3,9),true,(81833/500000)⟩⟩, .regular ⟨.polynomial 5,[39, 18, 31, 23, 5],⟨areaIndex (2,5,8),true,(22399/200000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 52, 23, 61, 37, 54, 7],⟨areaIndex (0,3,7),true,(13701/100000)⟩⟩, .regular ⟨.polynomial 7,[36, 52, 32, 56, 35, 53, 14],⟨areaIndex (4,7,8),true,(53349/500000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 5, 21, 43, 25, 36, 10],⟨areaIndex (3,8,9),true,(111711/1000000)⟩⟩, .regular ⟨.polynomial 9,[62, 3, 29, 7, 59, 43, 11],⟨areaIndex (0,3,8),true,(100113/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 8, 56, 40, 59, 6, 11],⟨areaIndex (0,4,7),true,(148557/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 7, 32, 54, 49, 41, 14],⟨areaIndex (1,4,7),true,(97983/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(97983/1000000)⟩, ⟨areaIndex (0,4,7),true,(148557/1000000)⟩, ⟨areaIndex (0,3,8),true,(100113/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(111711/1000000)⟩, ⟨areaIndex (4,7,8),true,(53349/500000)⟩, ⟨areaIndex (0,3,7),true,(13701/100000)⟩,
   ⟨areaIndex (2,5,8),true,(22399/200000)⟩, ⟨areaIndex (0,3,9),true,(81833/500000)⟩, ⟨areaIndex (2,5,7),true,(52619/500000)⟩,
   ⟨areaIndex (2,4,9),true,(51649/500000)⟩, ⟨areaIndex (0,2,5),true,(111/1000)⟩, ⟨areaIndex (2,4,8),false,(27819/40000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 29, 35, 34, 9, 30, 15],⟨areaIndex (4,8,9),true,(60001/500000)⟩⟩, .regular ⟨.polynomial 13,[52, 59, 65, 49, 73, 29, 25],⟨areaIndex (5,7,9),true,(23783/200000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 61, 32],⟨areaIndex (0,3,5),true,(286113/1000000)⟩⟩, .regular ⟨.polynomial 15,[44, 40, 7],⟨areaIndex (2,4,8),true,(146349/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 40, 2],⟨areaIndex (2,5,9),true,(317153/1000000)⟩⟩, .regular ⟨.polynomial 17,[35, 8, 30],⟨areaIndex (3,5,9),true,(297711/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[33, 5, 31],⟨areaIndex (4,5,9),true,(153001/500000)⟩⟩, .regular ⟨.polynomial 19,[49],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(346999/500000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (4,5,9),false,(682847/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[44],⟨areaIndex (3,5,9),false,(78461/100000)⟩⟩, .regular ⟨.polynomial 22,[67],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(78461/100000)⟩, ⟨areaIndex (4,5,9),false,(682847/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(346999/500000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(153001/500000)⟩,
   ⟨areaIndex (3,5,9),true,(297711/1000000)⟩, ⟨areaIndex (2,5,9),true,(317153/1000000)⟩, ⟨areaIndex (2,4,8),true,(146349/500000)⟩,
   ⟨areaIndex (0,3,5),true,(286113/1000000)⟩, ⟨areaIndex (5,7,9),true,(23783/200000)⟩, ⟨areaIndex (4,8,9),true,(60001/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[75],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 24,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[36, 62, 72, 85, 79, 66, 45],⟨areaIndex (3,4,7),true,(213/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[35, 56, 16, 82, 22, 58, 46],⟨areaIndex (3,7,9),true,(20091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[35, 52, 74, 83, 13, 62, 10],⟨areaIndex (3,5,7),true,(351737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[36, 53, 75, 84, 80, 59, 10],⟨areaIndex (4,5,7),true,(174073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[37, 54, 76, 85, 80, 14, 17],⟨areaIndex (4,7,8),true,(8029/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[38, 55, 77, 86, 78, 25, 44],⟨areaIndex (5,7,8),true,(95971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[38, 50, 79, 22, 78, 4, 18],⟨areaIndex (7,8,9),true,(97299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[38, 48, 80, 83, 26, 6, 4],⟨areaIndex (3,7,8),true,(72271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[38, 63, 22, 76, 71, 65, 53],⟨areaIndex (3,7,9),true,(28941/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 53, 29, 67, 97, 96, 95],⟨areaIndex (0,1,8),true,(58149/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(58149/500000)⟩, ⟨areaIndex (3,7,9),true,(28941/250000)⟩, ⟨areaIndex (3,7,8),true,(72271/500000)⟩,
   ⟨areaIndex (7,8,9),true,(97299/1000000)⟩, ⟨areaIndex (5,7,8),true,(95971/1000000)⟩, ⟨areaIndex (4,7,8),true,(8029/62500)⟩,
   ⟨areaIndex (4,5,7),true,(174073/500000)⟩, ⟨areaIndex (3,5,7),true,(351737/1000000)⟩, ⟨areaIndex (3,7,9),true,(20091/200000)⟩,
   ⟨areaIndex (3,4,7),true,(213/2000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 54, 30, 68, 10],⟨areaIndex (2,3,8),false,(140401/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 55, 31, 69, 72, 39],⟨areaIndex (2,4,8),false,(333807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 4, 63, 71, 72, 32],⟨areaIndex (2,5,7),true,(13347/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[41, 9, 0, 68, 13, 61],⟨areaIndex (3,5,7),false,(345087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[42, 55, 34, 24, 20, 19],⟨areaIndex (2,8,9),false,(285741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[43, 56, 35, 25, 72, 60, 23],⟨areaIndex (3,8,9),true,(6439/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 11, 67, 71, 72, 36],⟨areaIndex (2,5,7),true,(28069/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[2, 10, 67, 68, 105, 7, 101],⟨areaIndex (0,1,7),true,(6353/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 12, 10, 62, 88, 20, 86],⟨areaIndex (1,2,8),true,(157817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[22, 58, 3, 63, 106, 105, 103],⟨areaIndex (0,1,8),true,(137411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 59, 33, 61, 102, 21, 100],⟨areaIndex (0,2,8),true,(321643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[25, 60, 34, 62, 49, 44],⟨areaIndex (2,4,8),false,(627303/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(627303/1000000)⟩, ⟨areaIndex (0,2,8),true,(321643/1000000)⟩, ⟨areaIndex (0,1,8),true,(137411/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(157817/1000000)⟩, ⟨areaIndex (0,1,7),true,(6353/50000)⟩, ⟨areaIndex (2,5,7),true,(28069/250000)⟩,
   ⟨areaIndex (3,8,9),true,(6439/40000)⟩, ⟨areaIndex (2,8,9),false,(285741/500000)⟩, ⟨areaIndex (3,5,7),false,(345087/500000)⟩,
   ⟨areaIndex (2,5,7),true,(13347/125000)⟩, ⟨areaIndex (2,4,8),false,(333807/500000)⟩, ⟨areaIndex (2,3,8),false,(140401/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[26, 61, 35, 63, 78, 31],⟨areaIndex (2,5,8),true,(137713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[27, 62, 36, 64, 29, 28],⟨areaIndex (2,8,9),false,(546637/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[75, 18],⟨areaIndex (2,3,5),true,(695821/1000000)⟩⟩, .regular ⟨.polynomial 26,[76, 19],⟨areaIndex (2,4,5),true,(695821/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 98, 88],⟨areaIndex (0,1,9),true,(15653/50000)⟩⟩, .regular ⟨.polynomial 28,[82, 78, 22],⟨areaIndex (2,4,8),true,(9827/31250)⟩⟩,
   .regular ⟨.polynomial 29,[11, 78, 40],⟨areaIndex (2,5,9),true,(324191/1000000)⟩⟩, .regular ⟨.polynomial 30,[73, 13, 68],⟨areaIndex (3,5,9),true,(13879/40000)⟩⟩,
   .regular ⟨.polynomial 31,[112, 81, 9, 85, 8],⟨areaIndex (0,2,7),true,(135467/1000000)⟩⟩, .regular ⟨.polynomial 2,[92, 2, 88, 5, 31],⟨areaIndex (2,4,9),true,(113711/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 83, 87, 9, 10],⟨areaIndex (2,5,7),true,(61787/500000)⟩⟩, .regular ⟨.polynomial 32,[7, 72, 4, 74, 37],⟨areaIndex (2,5,8),true,(3473/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(3473/25000)⟩, ⟨areaIndex (2,5,7),true,(61787/500000)⟩, ⟨areaIndex (2,4,9),true,(113711/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(135467/1000000)⟩, ⟨areaIndex (3,5,9),true,(13879/40000)⟩, ⟨areaIndex (2,5,9),true,(324191/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(9827/31250)⟩, ⟨areaIndex (0,1,9),true,(15653/50000)⟩, ⟨areaIndex (2,4,5),true,(695821/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(695821/1000000)⟩, ⟨areaIndex (2,8,9),false,(546637/1000000)⟩, ⟨areaIndex (2,5,8),true,(137713/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[113, 0, 80, 35, 110, 9, 62],⟨areaIndex (0,3,8),true,(1521/12500)⟩⟩, .regular ⟨.polynomial 11,[101, 2, 34, 37, 99, 9, 35],⟨areaIndex (1,4,7),true,(5053/40000)⟩⟩,
   .regular ⟨.polynomial 33,[98, 15, 108, 17, 9, 87, 12],⟨areaIndex (0,1,7),true,(8427/62500)⟩⟩, .regular ⟨.polynomial 34,[7, 9, 8, 83, 94, 78, 37],⟨areaIndex (4,8,9),true,(6523/40000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 110, 49, 88, 39, 29, 73],⟨areaIndex (5,7,9),true,(140393/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 111, 101],⟨areaIndex (0,1,9),true,(5013/15625)⟩⟩,
   .regular ⟨.polynomial 37,[9, 112, 90],⟨areaIndex (0,2,9),true,(321467/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 114, 85],⟨areaIndex (0,3,5),true,(1923/6250)⟩⟩,
   .regular ⟨.polynomial 38,[110, 6, 97],⟨areaIndex (1,2,4),true,(12493/40000)⟩⟩, .regular ⟨.polynomial 16,[10, 93, 4],⟨areaIndex (2,5,9),true,(356967/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[85, 6, 83],⟨areaIndex (4,5,9),true,(13963/40000)⟩⟩, .regular ⟨.polynomial 19,[19],⟨areaIndex (2,4,9),false,(304179/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(304179/1000000)⟩, ⟨areaIndex (4,5,9),true,(13963/40000)⟩, ⟨areaIndex (2,5,9),true,(356967/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(12493/40000)⟩, ⟨areaIndex (0,3,5),true,(1923/6250)⟩, ⟨areaIndex (0,2,9),true,(321467/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(5013/15625)⟩, ⟨areaIndex (5,7,9),true,(140393/1000000)⟩, ⟨areaIndex (4,8,9),true,(6523/40000)⟩,
   ⟨areaIndex (0,1,7),true,(8427/62500)⟩, ⟨areaIndex (1,4,7),true,(5053/40000)⟩, ⟨areaIndex (0,3,8),true,(1521/12500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(26037/40000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (4,5,9),false,(643033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[81, 98, 120, 17, 125, 22, 3],⟨areaIndex (4,5,7),true,(14407/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[82, 99, 121, 18, 125, 21, 11],⟨areaIndex (4,7,8),true,(71807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[83, 100, 122, 19, 123, 16, 89],⟨areaIndex (5,7,8),true,(100183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[83, 95, 124, 16, 123, 42, 12],⟨areaIndex (7,8,9),true,(103309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[80, 3, 19, 107, 109, 97, 22],⟨areaIndex (3,7,9),true,(23959/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[81, 94, 19, 25, 7, 6],⟨areaIndex (2,8,9),false,(527603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[82, 95, 20, 26, 111, 99, 24],⟨areaIndex (3,8,9),true,(45901/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[33, 5, 106, 110, 29, 21],⟨areaIndex (2,5,7),true,(123753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[2, 4, 106, 107, 144, 36, 16],⟨areaIndex (0,1,7),true,(140987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[9, 96, 19, 98, 139, 58, 16],⟨areaIndex (0,2,8),true,(165213/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(165213/500000)⟩, ⟨areaIndex (0,1,7),true,(140987/1000000)⟩, ⟨areaIndex (2,5,7),true,(123753/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(45901/250000)⟩, ⟨areaIndex (2,8,9),false,(527603/1000000)⟩, ⟨areaIndex (3,7,9),true,(23959/200000)⟩,
   ⟨areaIndex (7,8,9),true,(103309/1000000)⟩, ⟨areaIndex (5,7,8),true,(100183/1000000)⟩, ⟨areaIndex (4,7,8),true,(71807/500000)⟩,
   ⟨areaIndex (4,5,7),true,(14407/40000)⟩, ⟨areaIndex (4,5,9),false,(643033/1000000)⟩, ⟨areaIndex (2,5,9),false,(26037/40000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[10, 97, 20, 99, 15, 60, 125],⟨areaIndex (1,2,8),true,(17189/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 98, 21, 100, 87, 27],⟨areaIndex (2,4,8),false,(610059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[12, 99, 22, 101, 34, 16],⟨areaIndex (2,5,8),true,(152261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[13, 100, 23, 102, 15, 14],⟨areaIndex (2,8,9),false,(101327/200000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 11],⟨areaIndex (2,3,5),true,(700033/1000000)⟩⟩, .regular ⟨.polynomial 26,[114, 12],⟨areaIndex (2,4,5),true,(700033/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 136, 126],⟨areaIndex (0,1,9),true,(326987/1000000)⟩⟩, .regular ⟨.polynomial 28,[120, 116, 15],⟨areaIndex (2,4,8),true,(164807/500000)⟩⟩,
   .regular ⟨.polynomial 29,[10, 116, 27],⟨areaIndex (2,5,9),true,(178573/500000)⟩⟩, .regular ⟨.polynomial 30,[111, 12, 106],⟨areaIndex (3,5,9),true,(92401/250000)⟩⟩,
   .regular ⟨.polynomial 31,[150, 119, 10, 123, 8],⟨areaIndex (0,2,7),true,(28127/200000)⟩⟩, .regular ⟨.polynomial 2,[130, 2, 126, 5, 69],⟨areaIndex (2,4,9),true,(118449/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(118449/1000000)⟩, ⟨areaIndex (0,2,7),true,(28127/200000)⟩, ⟨areaIndex (3,5,9),true,(92401/250000)⟩,
   ⟨areaIndex (2,5,9),true,(178573/500000)⟩, ⟨areaIndex (2,4,8),true,(164807/500000)⟩, ⟨areaIndex (0,1,9),true,(326987/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(700033/1000000)⟩, ⟨areaIndex (2,3,5),true,(700033/1000000)⟩, ⟨areaIndex (2,8,9),false,(101327/200000)⟩,
   ⟨areaIndex (2,5,8),true,(152261/1000000)⟩, ⟨areaIndex (2,4,8),false,(610059/1000000)⟩, ⟨areaIndex (1,2,8),true,(17189/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[6, 121, 125, 9, 10],⟨areaIndex (2,5,7),true,(129927/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 110, 4, 112, 23],⟨areaIndex (2,5,8),true,(2389/15625)⟩⟩,
   .regular ⟨.polynomial 9,[151, 0, 118, 73, 148, 9, 100],⟨areaIndex (0,3,8),true,(124019/1000000)⟩⟩, .regular ⟨.polynomial 11,[139, 2, 72, 75, 137, 9, 73],⟨areaIndex (1,4,7),true,(127899/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[136, 16, 146, 15, 9, 125, 12],⟨areaIndex (0,1,7),true,(15223/100000)⟩⟩, .regular ⟨.polynomial 34,[7, 9, 8, 121, 132, 116, 75],⟨areaIndex (4,8,9),true,(90237/500000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 148, 34, 126, 77, 23, 111],⟨areaIndex (5,7,9),true,(72197/500000)⟩⟩, .regular ⟨.polynomial 36,[2, 149, 139],⟨areaIndex (0,1,9),true,(33823/100000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 150, 128],⟨areaIndex (0,2,9),true,(65327/200000)⟩⟩, .regular ⟨.polynomial 14,[6, 152, 123],⟨areaIndex (0,3,5),true,(310019/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[148, 6, 135],⟨areaIndex (1,2,4),true,(313899/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 131, 4],⟨areaIndex (2,5,9),true,(367321/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(367321/1000000)⟩, ⟨areaIndex (1,2,4),true,(313899/1000000)⟩, ⟨areaIndex (0,3,5),true,(310019/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(65327/200000)⟩, ⟨areaIndex (0,1,9),true,(33823/100000)⟩, ⟨areaIndex (5,7,9),true,(72197/500000)⟩,
   ⟨areaIndex (4,8,9),true,(90237/500000)⟩, ⟨areaIndex (0,1,7),true,(15223/100000)⟩, ⟨areaIndex (1,4,7),true,(127899/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(124019/1000000)⟩, ⟨areaIndex (2,5,8),true,(2389/15625)⟩, ⟨areaIndex (2,5,7),true,(129927/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 18,[123, 6, 121],⟨areaIndex (4,5,9),true,(183237/500000)⟩⟩, .regular ⟨.polynomial 19,[19],⟨areaIndex (2,4,9),false,(299967/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(316763/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (4,5,9),false,(632679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[119, 136, 158, 17, 163, 22, 3],⟨areaIndex (4,5,7),true,(9139/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[120, 137, 159, 18, 163, 21, 11],⟨areaIndex (4,7,8),true,(150709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[121, 138, 160, 19, 161, 16, 127],⟨areaIndex (5,7,8),true,(10237/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[117, 2, 18, 144, 146, 134, 21],⟨areaIndex (3,7,9),true,(122183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[118, 131, 18, 24, 147, 135, 22],⟨areaIndex (3,8,9),true,(196431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[31, 3, 142, 146, 27, 19],⟨areaIndex (2,5,7),true,(16253/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[6, 131, 16, 133, 174, 93, 13],⟨areaIndex (0,2,8),true,(332027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[7, 132, 17, 134, 12, 95, 160],⟨areaIndex (1,2,8),true,(5579/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(5579/31250)⟩, ⟨areaIndex (0,2,8),true,(332027/1000000)⟩, ⟨areaIndex (2,5,7),true,(16253/125000)⟩,
   ⟨areaIndex (3,8,9),true,(196431/1000000)⟩, ⟨areaIndex (3,7,9),true,(122183/1000000)⟩, ⟨areaIndex (5,7,8),true,(10237/100000)⟩,
   ⟨areaIndex (4,7,8),true,(150709/1000000)⟩, ⟨areaIndex (4,5,7),true,(9139/25000)⟩, ⟨areaIndex (4,5,9),false,(632679/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(316763/500000)⟩, ⟨areaIndex (2,4,9),false,(299967/1000000)⟩, ⟨areaIndex (4,5,9),true,(183237/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[8, 133, 18, 135, 122, 24],⟨areaIndex (2,4,8),false,(604921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[9, 134, 19, 136, 31, 13],⟨areaIndex (2,5,8),true,(78447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[10, 135, 20, 137, 12, 11],⟨areaIndex (2,8,9),false,(491371/1000000)⟩⟩, .regular ⟨.polynomial 25,[148, 8],⟨areaIndex (2,3,5),true,(35111/50000)⟩⟩,
   .regular ⟨.polynomial 26,[149, 9],⟨areaIndex (2,4,5),true,(35111/50000)⟩⟩, .regular ⟨.polynomial 28,[154, 150, 11],⟨areaIndex (2,4,8),true,(336709/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 150, 23],⟨areaIndex (2,5,9),true,(183709/500000)⟩⟩, .regular ⟨.polynomial 30,[145, 10, 140],⟨areaIndex (3,5,9),true,(382431/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[184, 153, 9, 157, 7],⟨areaIndex (0,2,7),true,(5683/40000)⟩⟩, .regular ⟨.polynomial 2,[164, 2, 160, 4, 103],⟨areaIndex (2,4,9),true,(7501/62500)⟩⟩,
   .regular ⟨.polynomial 3,[5, 155, 159, 8, 9],⟨areaIndex (2,5,7),true,(132079/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 150, 1, 153, 19],⟨areaIndex (2,3,4),true,(120863/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(120863/1000000)⟩, ⟨areaIndex (2,5,7),true,(132079/1000000)⟩, ⟨areaIndex (2,4,9),true,(7501/62500)⟩,
   ⟨areaIndex (0,2,7),true,(5683/40000)⟩, ⟨areaIndex (3,5,9),true,(382431/1000000)⟩, ⟨areaIndex (2,5,9),true,(183709/500000)⟩,
   ⟨areaIndex (2,4,8),true,(336709/1000000)⟩, ⟨areaIndex (2,4,5),true,(35111/50000)⟩, ⟨areaIndex (2,3,5),true,(35111/50000)⟩,
   ⟨areaIndex (2,8,9),false,(491371/1000000)⟩, ⟨areaIndex (2,5,8),true,(78447/500000)⟩, ⟨areaIndex (2,4,8),false,(604921/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[7, 145, 5, 147, 20],⟨areaIndex (2,5,8),true,(15723/100000)⟩⟩, .regular ⟨.polynomial 9,[186, 0, 153, 108, 183, 9, 135],⟨areaIndex (0,3,8),true,(124837/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[174, 3, 107, 110, 172, 9, 108],⟨areaIndex (1,4,7),true,(12851/100000)⟩⟩, .regular ⟨.polynomial 33,[171, 16, 181, 15, 31, 160, 12],⟨areaIndex (0,1,7),true,(80323/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 10, 9, 156, 167, 151, 110],⟨areaIndex (4,8,9),true,(9459/50000)⟩⟩, .regular ⟨.polynomial 35,[13, 183, 31, 161, 112, 21, 146],⟨areaIndex (5,7,9),true,(36407/250000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 184, 174],⟨areaIndex (0,1,9),true,(173323/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 185, 163],⟨areaIndex (0,2,9),true,(13123/40000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 187, 158],⟨areaIndex (0,3,5),true,(310837/1000000)⟩⟩, .regular ⟨.polynomial 38,[183, 6, 170],⟨areaIndex (1,2,4),true,(31451/100000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 166, 4],⟨areaIndex (2,5,9),true,(370707/1000000)⟩⟩, .regular ⟨.polynomial 18,[158, 6, 156],⟨areaIndex (4,5,9),true,(18759/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(18759/50000)⟩, ⟨areaIndex (2,5,9),true,(370707/1000000)⟩, ⟨areaIndex (1,2,4),true,(31451/100000)⟩,
   ⟨areaIndex (0,3,5),true,(310837/1000000)⟩, ⟨areaIndex (0,2,9),true,(13123/40000)⟩, ⟨areaIndex (0,1,9),true,(173323/500000)⟩,
   ⟨areaIndex (5,7,9),true,(36407/250000)⟩, ⟨areaIndex (4,8,9),true,(9459/50000)⟩, ⟨areaIndex (0,1,7),true,(80323/500000)⟩,
   ⟨areaIndex (1,4,7),true,(12851/100000)⟩, ⟨areaIndex (0,3,8),true,(124837/1000000)⟩, ⟨areaIndex (2,5,8),true,(15723/100000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[19],⟨areaIndex (2,4,9),false,(14889/50000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(31241/50000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (4,5,9),false,(629293/1000000)⟩⟩, .regular ⟨.polynomial 40,[15],⟨areaIndex (2,4,5),false,(879137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[155, 172, 194, 19, 199, 23, 4],⟨areaIndex (4,5,7),true,(184097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[156, 173, 195, 20, 199, 23, 12],⟨areaIndex (4,7,8),true,(2408/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[157, 174, 196, 21, 197, 17, 163],⟨areaIndex (5,7,8),true,(12881/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 2, 20, 180, 182, 170, 23],⟨areaIndex (3,7,9),true,(123617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[4, 167, 19, 26, 183, 171, 24],⟨areaIndex (3,8,9),true,(203851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[32, 3, 178, 182, 28, 20],⟨areaIndex (2,5,7),true,(132131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[7, 167, 17, 169, 210, 129, 14],⟨areaIndex (0,2,8),true,(13301/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[8, 168, 18, 170, 13, 131, 196],⟨areaIndex (1,2,8),true,(181651/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(181651/1000000)⟩, ⟨areaIndex (0,2,8),true,(13301/40000)⟩, ⟨areaIndex (2,5,7),true,(132131/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(203851/1000000)⟩, ⟨areaIndex (3,7,9),true,(123617/1000000)⟩, ⟨areaIndex (5,7,8),true,(12881/125000)⟩,
   ⟨areaIndex (4,7,8),true,(2408/15625)⟩, ⟨areaIndex (4,5,7),true,(184097/500000)⟩, ⟨areaIndex (2,4,5),false,(879137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(629293/1000000)⟩, ⟨areaIndex (2,5,9),false,(31241/50000)⟩, ⟨areaIndex (2,4,9),false,(14889/50000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[9, 169, 19, 171, 8, 26],⟨areaIndex (2,4,8),false,(120311/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[10, 170, 20, 172, 32, 14],⟨areaIndex (2,5,8),true,(79281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[11, 171, 21, 173, 13, 12],⟨areaIndex (2,8,9),false,(9683/20000)⟩⟩, .regular ⟨.polynomial 25,[184, 8],⟨areaIndex (2,3,5),true,(351449/500000)⟩⟩,
   .regular ⟨.polynomial 26,[185, 9],⟨areaIndex (2,4,5),true,(351449/500000)⟩⟩, .regular ⟨.polynomial 28,[190, 186, 11],⟨areaIndex (2,4,8),true,(21257/62500)⟩⟩,
   .regular ⟨.polynomial 29,[8, 186, 24],⟨areaIndex (2,5,9),true,(370759/1000000)⟩⟩, .regular ⟨.polynomial 30,[181, 10, 176],⟨areaIndex (3,5,9),true,(389851/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[220, 189, 9, 193, 7],⟨areaIndex (0,2,7),true,(142947/1000000)⟩⟩, .regular ⟨.polynomial 2,[33, 2, 196, 4, 139],⟨areaIndex (2,4,9),true,(60739/500000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 191, 195, 8, 9],⟨areaIndex (2,5,7),true,(133181/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 186, 1, 189, 20],⟨areaIndex (2,3,4),true,(12183/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(12183/100000)⟩, ⟨areaIndex (2,5,7),true,(133181/1000000)⟩, ⟨areaIndex (2,4,9),true,(60739/500000)⟩,
   ⟨areaIndex (0,2,7),true,(142947/1000000)⟩, ⟨areaIndex (3,5,9),true,(389851/1000000)⟩, ⟨areaIndex (2,5,9),true,(370759/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(21257/62500)⟩, ⟨areaIndex (2,4,5),true,(351449/500000)⟩, ⟨areaIndex (2,3,5),true,(351449/500000)⟩,
   ⟨areaIndex (2,8,9),false,(9683/20000)⟩, ⟨areaIndex (2,5,8),true,(79281/500000)⟩, ⟨areaIndex (2,4,8),false,(120311/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[7, 181, 5, 183, 21],⟨areaIndex (2,5,8),true,(15867/100000)⟩⟩, .regular ⟨.polynomial 9,[222, 0, 189, 144, 219, 9, 21],⟨areaIndex (0,3,8),true,(125437/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[210, 3, 143, 146, 208, 9, 144],⟨areaIndex (1,4,7),true,(64389/500000)⟩⟩, .regular ⟨.polynomial 33,[207, 16, 217, 15, 32, 196, 12],⟨areaIndex (0,1,7),true,(82677/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 10, 9, 192, 203, 187, 146],⟨areaIndex (4,8,9),true,(9687/50000)⟩⟩, .regular ⟨.polynomial 35,[13, 219, 32, 197, 148, 21, 182],⟨areaIndex (5,7,9),true,(146241/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 220, 210],⟨areaIndex (0,1,9),true,(175677/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 221, 199],⟨areaIndex (0,2,9),true,(328947/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 223, 194],⟨areaIndex (0,3,5),true,(311437/1000000)⟩⟩, .regular ⟨.polynomial 38,[219, 6, 206],⟨areaIndex (1,2,4),true,(157389/500000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 202, 4],⟨areaIndex (2,5,9),true,(186211/500000)⟩⟩, .regular ⟨.polynomial 18,[194, 6, 192],⟨areaIndex (4,5,9),true,(18987/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(18987/50000)⟩, ⟨areaIndex (2,5,9),true,(186211/500000)⟩, ⟨areaIndex (1,2,4),true,(157389/500000)⟩,
   ⟨areaIndex (0,3,5),true,(311437/1000000)⟩, ⟨areaIndex (0,2,9),true,(328947/1000000)⟩, ⟨areaIndex (0,1,9),true,(175677/500000)⟩,
   ⟨areaIndex (5,7,9),true,(146241/1000000)⟩, ⟨areaIndex (4,8,9),true,(9687/50000)⟩, ⟨areaIndex (0,1,7),true,(82677/500000)⟩,
   ⟨areaIndex (1,4,7),true,(64389/500000)⟩, ⟨areaIndex (0,3,8),true,(125437/1000000)⟩, ⟨areaIndex (2,5,8),true,(15867/100000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[19],⟨areaIndex (2,4,9),false,(148551/500000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(31013/50000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (4,5,9),false,(313789/500000)⟩⟩, .regular ⟨.polynomial 40,[15],⟨areaIndex (2,4,5),false,(87817/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[191, 208, 230, 19, 235, 23, 4],⟨areaIndex (4,5,7),true,(184769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[192, 209, 231, 20, 235, 23, 12],⟨areaIndex (4,7,8),true,(155881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[193, 210, 232, 21, 233, 17, 199],⟨areaIndex (5,7,8),true,(103273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 2, 20, 216, 218, 206, 23],⟨areaIndex (3,7,9),true,(124437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[4, 203, 19, 26, 219, 207, 24],⟨areaIndex (3,8,9),true,(207969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[32, 3, 214, 218, 28, 20],⟨areaIndex (2,5,7),true,(133197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[7, 203, 17, 205, 246, 165, 14],⟨areaIndex (0,2,8),true,(208/625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[8, 204, 18, 206, 13, 167, 232],⟨areaIndex (1,2,8),true,(36657/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(36657/200000)⟩, ⟨areaIndex (0,2,8),true,(208/625)⟩, ⟨areaIndex (2,5,7),true,(133197/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(207969/1000000)⟩, ⟨areaIndex (3,7,9),true,(124437/1000000)⟩, ⟨areaIndex (5,7,8),true,(103273/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(155881/1000000)⟩, ⟨areaIndex (4,5,7),true,(184769/500000)⟩, ⟨areaIndex (2,4,5),false,(87817/100000)⟩,
   ⟨areaIndex (4,5,9),false,(313789/500000)⟩, ⟨areaIndex (2,5,9),false,(31013/50000)⟩, ⟨areaIndex (2,4,9),false,(148551/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[9, 205, 19, 207, 8, 26],⟨areaIndex (2,4,8),false,(599899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[10, 206, 20, 208, 32, 14],⟨areaIndex (2,5,8),true,(3187/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[11, 207, 21, 209, 13, 12],⟨areaIndex (2,8,9),false,(480457/1000000)⟩⟩, .regular ⟨.polynomial 25,[220, 8],⟨areaIndex (2,3,5),true,(703123/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[221, 9],⟨areaIndex (2,4,5),true,(703123/1000000)⟩⟩, .regular ⟨.polynomial 28,[226, 222, 11],⟨areaIndex (2,4,8),true,(341881/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 222, 24],⟨areaIndex (2,5,9),true,(186219/500000)⟩⟩, .regular ⟨.polynomial 30,[217, 10, 212],⟨areaIndex (3,5,9),true,(393969/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[256, 225, 9, 229, 7],⟨areaIndex (0,2,7),true,(28677/200000)⟩⟩, .regular ⟨.polynomial 2,[33, 2, 232, 4, 175],⟨areaIndex (2,4,9),true,(122121/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 227, 231, 8, 9],⟨areaIndex (2,5,7),true,(26741/200000)⟩⟩, .regular ⟨.polynomial 39,[6, 222, 1, 225, 20],⟨areaIndex (2,3,4),true,(122291/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(122291/1000000)⟩, ⟨areaIndex (2,5,7),true,(26741/200000)⟩, ⟨areaIndex (2,4,9),true,(122121/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(28677/200000)⟩, ⟨areaIndex (3,5,9),true,(393969/1000000)⟩, ⟨areaIndex (2,5,9),true,(186219/500000)⟩,
   ⟨areaIndex (2,4,8),true,(341881/1000000)⟩, ⟨areaIndex (2,4,5),true,(703123/1000000)⟩, ⟨areaIndex (2,3,5),true,(703123/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(480457/1000000)⟩, ⟨areaIndex (2,5,8),true,(3187/20000)⟩, ⟨areaIndex (2,4,8),false,(599899/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[7, 217, 5, 219, 21],⟨areaIndex (2,5,8),true,(79693/500000)⟩⟩, .regular ⟨.polynomial 9,[258, 0, 225, 180, 255, 9, 21],⟨areaIndex (0,3,8),true,(1964/15625)⟩⟩,
   .regular ⟨.polynomial 11,[246, 3, 179, 182, 244, 9, 180],⟨areaIndex (1,4,7),true,(25779/200000)⟩⟩, .regular ⟨.polynomial 33,[243, 16, 253, 15, 32, 232, 12],⟨areaIndex (0,1,7),true,(83953/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 10, 9, 228, 239, 223, 182],⟨areaIndex (4,8,9),true,(7849/40000)⟩⟩, .regular ⟨.polynomial 35,[13, 255, 32, 233, 184, 21, 218],⟨areaIndex (5,7,9),true,(36647/250000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 256, 246],⟨areaIndex (0,1,9),true,(176953/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 257, 235],⟨areaIndex (0,2,9),true,(65877/200000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 259, 230],⟨areaIndex (0,3,5),true,(19481/62500)⟩⟩, .regular ⟨.polynomial 38,[255, 6, 242],⟨areaIndex (1,2,4),true,(62979/200000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 238, 4],⟨areaIndex (2,5,9),true,(373293/1000000)⟩⟩, .regular ⟨.polynomial 18,[230, 6, 228],⟨areaIndex (4,5,9),true,(15289/40000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(15289/40000)⟩, ⟨areaIndex (2,5,9),true,(373293/1000000)⟩, ⟨areaIndex (1,2,4),true,(62979/200000)⟩,
   ⟨areaIndex (0,3,5),true,(19481/62500)⟩, ⟨areaIndex (0,2,9),true,(65877/200000)⟩, ⟨areaIndex (0,1,9),true,(176953/500000)⟩,
   ⟨areaIndex (5,7,9),true,(36647/250000)⟩, ⟨areaIndex (4,8,9),true,(7849/40000)⟩, ⟨areaIndex (0,1,7),true,(83953/500000)⟩,
   ⟨areaIndex (1,4,7),true,(25779/200000)⟩, ⟨areaIndex (0,3,8),true,(1964/15625)⟩, ⟨areaIndex (2,5,8),true,(79693/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[19],⟨areaIndex (2,4,9),false,(296877/1000000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(24711/40000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (4,5,9),false,(626707/1000000)⟩⟩, .regular ⟨.polynomial 40,[15],⟨areaIndex (2,4,5),false,(877709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[227, 244, 266, 19, 271, 23, 4],⟨areaIndex (4,5,7),true,(370247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[228, 245, 267, 20, 271, 23, 12],⟨areaIndex (4,7,8),true,(4901/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[229, 246, 268, 21, 269, 17, 235],⟨areaIndex (5,7,8),true,(20677/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 2, 20, 252, 254, 242, 23],⟨areaIndex (3,7,9),true,(124889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[4, 239, 19, 26, 255, 243, 24],⟨areaIndex (3,8,9),true,(26279/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[32, 3, 250, 254, 28, 20],⟨areaIndex (2,5,7),true,(133711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[7, 239, 17, 241, 282, 201, 14],⟨areaIndex (0,2,8),true,(16647/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[8, 240, 18, 242, 13, 203, 268],⟨areaIndex (1,2,8),true,(36833/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(36833/200000)⟩, ⟨areaIndex (0,2,8),true,(16647/50000)⟩, ⟨areaIndex (2,5,7),true,(133711/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(26279/125000)⟩, ⟨areaIndex (3,7,9),true,(124889/1000000)⟩, ⟨areaIndex (5,7,8),true,(20677/200000)⟩,
   ⟨areaIndex (4,7,8),true,(4901/31250)⟩, ⟨areaIndex (4,5,7),true,(370247/1000000)⟩, ⟨areaIndex (2,4,5),false,(877709/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(626707/1000000)⟩, ⟨areaIndex (2,5,9),false,(24711/40000)⟩, ⟨areaIndex (2,4,9),false,(296877/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[9, 241, 19, 243, 8, 26],⟨areaIndex (2,4,8),false,(599093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[10, 242, 20, 244, 32, 14],⟨areaIndex (2,5,8),true,(79867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[11, 243, 21, 245, 13, 12],⟨areaIndex (2,8,9),false,(478481/1000000)⟩⟩, .regular ⟨.polynomial 25,[256, 8],⟨areaIndex (2,3,5),true,(140647/200000)⟩⟩,
   .regular ⟨.polynomial 26,[257, 9],⟨areaIndex (2,4,5),true,(140647/200000)⟩⟩, .regular ⟨.polynomial 28,[262, 258, 11],⟨areaIndex (2,4,8),true,(21427/62500)⟩⟩,
   .regular ⟨.polynomial 29,[8, 258, 24],⟨areaIndex (2,5,9),true,(373299/1000000)⟩⟩, .regular ⟨.polynomial 30,[253, 10, 248],⟨areaIndex (3,5,9),true,(49529/125000)⟩⟩,
   .regular ⟨.polynomial 31,[292, 261, 9, 265, 7],⟨areaIndex (0,2,7),true,(143599/1000000)⟩⟩, .regular ⟨.polynomial 41,[33, 11, 5, 266, 17],⟨areaIndex (2,3,7),true,(93143/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 3, 269, 5, 212],⟨areaIndex (2,4,9),true,(61219/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 264, 268, 9, 10],⟨areaIndex (2,5,7),true,(66981/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(66981/500000)⟩, ⟨areaIndex (2,4,9),true,(61219/500000)⟩, ⟨areaIndex (2,3,7),true,(93143/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(143599/1000000)⟩, ⟨areaIndex (3,5,9),true,(49529/125000)⟩, ⟨areaIndex (2,5,9),true,(373299/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(21427/62500)⟩, ⟨areaIndex (2,4,5),true,(140647/200000)⟩, ⟨areaIndex (2,3,5),true,(140647/200000)⟩,
   ⟨areaIndex (2,8,9),false,(478481/1000000)⟩, ⟨areaIndex (2,5,8),true,(79867/500000)⟩, ⟨areaIndex (2,4,8),false,(599093/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[7, 259, 1, 262, 21],⟨areaIndex (2,3,4),true,(4901/40000)⟩⟩, .regular ⟨.polynomial 32,[8, 254, 6, 256, 22],⟨areaIndex (2,5,8),true,(159751/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[295, 0, 262, 217, 292, 10, 22],⟨areaIndex (0,3,8),true,(125823/1000000)⟩⟩, .regular ⟨.polynomial 11,[283, 3, 216, 219, 281, 10, 217],⟨areaIndex (1,4,7),true,(128953/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[280, 17, 290, 16, 33, 269, 13],⟨areaIndex (0,1,7),true,(84647/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 11, 10, 265, 276, 260, 219],⟨areaIndex (4,8,9),true,(197581/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 292, 33, 270, 221, 22, 255],⟨areaIndex (5,7,9),true,(14677/100000)⟩⟩, .regular ⟨.polynomial 36,[2, 293, 283],⟨areaIndex (0,1,9),true,(177647/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 294, 272],⟨areaIndex (0,2,9),true,(329599/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 296, 267],⟨areaIndex (0,3,5),true,(311823/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[292, 288, 12],⟨areaIndex (1,2,3),true,(279143/1000000)⟩⟩, .regular ⟨.polynomial 38,[293, 7, 280],⟨areaIndex (1,2,4),true,(314953/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(314953/1000000)⟩, ⟨areaIndex (1,2,3),true,(279143/1000000)⟩, ⟨areaIndex (0,3,5),true,(311823/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(329599/1000000)⟩, ⟨areaIndex (0,1,9),true,(177647/500000)⟩, ⟨areaIndex (5,7,9),true,(14677/100000)⟩,
   ⟨areaIndex (4,8,9),true,(197581/1000000)⟩, ⟨areaIndex (0,1,7),true,(84647/500000)⟩, ⟨areaIndex (1,4,7),true,(128953/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(125823/1000000)⟩, ⟨areaIndex (2,5,8),true,(159751/1000000)⟩, ⟨areaIndex (2,3,4),true,(4901/40000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 16,[12, 276, 5],⟨areaIndex (2,5,9),true,(93433/250000)⟩⟩, .regular ⟨.polynomial 18,[268, 7, 266],⟨areaIndex (4,5,9),true,(383581/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[21],⟨areaIndex (2,4,9),false,(59353/200000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(616419/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (4,5,9),false,(156567/250000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(279143/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17],⟨areaIndex (2,4,5),false,(35099/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[266, 283, 305, 22, 310, 26, 5],⟨areaIndex (4,5,7),true,(370629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[267, 284, 306, 23, 310, 26, 14],⟨areaIndex (4,7,8),true,(31469/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[268, 285, 307, 24, 308, 19, 274],⟨areaIndex (5,7,8),true,(51721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 2, 22, 291, 293, 281, 26],⟨areaIndex (3,7,9),true,(62569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[4, 278, 21, 29, 294, 282, 27],⟨areaIndex (3,8,9),true,(211473/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(211473/1000000)⟩, ⟨areaIndex (3,7,9),true,(62569/500000)⟩, ⟨areaIndex (5,7,8),true,(51721/500000)⟩,
   ⟨areaIndex (4,7,8),true,(31469/200000)⟩, ⟨areaIndex (4,5,7),true,(370629/1000000)⟩, ⟨areaIndex (2,4,5),false,(35099/40000)⟩,
   ⟨areaIndex (1,2,5),true,(279143/1000000)⟩, ⟨areaIndex (4,5,9),false,(156567/250000)⟩, ⟨areaIndex (2,5,9),false,(616419/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(59353/200000)⟩, ⟨areaIndex (4,5,9),true,(383581/1000000)⟩, ⟨areaIndex (2,5,9),true,(93433/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[35, 3, 289, 293, 31, 22],⟨areaIndex (2,5,7),true,(26793/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[8, 278, 19, 280, 321, 240, 16],⟨areaIndex (0,2,8),true,(33301/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[9, 279, 20, 281, 14, 8, 307],⟨areaIndex (1,2,8),true,(36937/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[10, 280, 21, 282, 8, 28],⟨areaIndex (2,4,8),false,(299343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[11, 281, 22, 283, 35, 15],⟨areaIndex (2,5,8),true,(19991/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[12, 282, 23, 284, 14, 13],⟨areaIndex (2,8,9),false,(238707/500000)⟩⟩,
   .regular ⟨.polynomial 25,[295, 8],⟨areaIndex (2,3,5),true,(175823/250000)⟩⟩, .regular ⟨.polynomial 26,[296, 9],⟨areaIndex (2,4,5),true,(175823/250000)⟩⟩,
   .regular ⟨.polynomial 28,[301, 297, 11],⟨areaIndex (2,4,8),true,(68669/200000)⟩⟩, .regular ⟨.polynomial 29,[8, 297, 26],⟨areaIndex (2,5,9),true,(74747/200000)⟩⟩,
   .regular ⟨.polynomial 30,[292, 10, 287],⟨areaIndex (3,5,9),true,(397473/1000000)⟩⟩, .regular ⟨.polynomial 31,[331, 300, 9, 304, 7],⟨areaIndex (0,2,7),true,(35927/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(35927/250000)⟩, ⟨areaIndex (3,5,9),true,(397473/1000000)⟩, ⟨areaIndex (2,5,9),true,(74747/200000)⟩,
   ⟨areaIndex (2,4,8),true,(68669/200000)⟩, ⟨areaIndex (2,4,5),true,(175823/250000)⟩, ⟨areaIndex (2,3,5),true,(175823/250000)⟩,
   ⟨areaIndex (2,8,9),false,(238707/500000)⟩, ⟨areaIndex (2,5,8),true,(19991/125000)⟩, ⟨areaIndex (2,4,8),false,(299343/500000)⟩,
   ⟨areaIndex (1,2,8),true,(36937/200000)⟩, ⟨areaIndex (0,2,8),true,(33301/100000)⟩, ⟨areaIndex (2,5,7),true,(26793/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[35, 11, 5, 305, 17],⟨areaIndex (2,3,7),true,(18649/200000)⟩⟩, .regular ⟨.polynomial 2,[36, 3, 308, 5, 251],⟨areaIndex (2,4,9),true,(122599/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 303, 307, 9, 10],⟨areaIndex (2,5,7),true,(33523/250000)⟩⟩, .regular ⟨.polynomial 39,[7, 298, 1, 301, 22],⟨areaIndex (2,3,4),true,(122643/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 293, 6, 295, 23],⟨areaIndex (2,5,8),true,(159937/1000000)⟩⟩, .regular ⟨.polynomial 9,[334, 0, 301, 256, 331, 10, 22],⟨areaIndex (0,3,8),true,(1967/15625)⟩⟩,
   .regular ⟨.polynomial 11,[322, 3, 255, 24, 320, 10, 256],⟨areaIndex (1,4,7),true,(128999/1000000)⟩⟩, .regular ⟨.polynomial 33,[319, 17, 329, 16, 35, 308, 13],⟨areaIndex (0,1,7),true,(170057/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 11, 10, 304, 315, 299, 258],⟨areaIndex (4,8,9),true,(2479/12500)⟩⟩, .regular ⟨.polynomial 35,[14, 331, 35, 309, 260, 22, 294],⟨areaIndex (5,7,9),true,(36717/250000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 332, 322],⟨areaIndex (0,1,9),true,(356057/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 333, 311],⟨areaIndex (0,2,9),true,(82427/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(82427/250000)⟩, ⟨areaIndex (0,1,9),true,(356057/1000000)⟩, ⟨areaIndex (5,7,9),true,(36717/250000)⟩,
   ⟨areaIndex (4,8,9),true,(2479/12500)⟩, ⟨areaIndex (0,1,7),true,(170057/1000000)⟩, ⟨areaIndex (1,4,7),true,(128999/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(1967/15625)⟩, ⟨areaIndex (2,5,8),true,(159937/1000000)⟩, ⟨areaIndex (2,3,4),true,(122643/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(33523/250000)⟩, ⟨areaIndex (2,4,9),true,(122599/1000000)⟩, ⟨areaIndex (2,3,7),true,(18649/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 14,[6, 335, 306],⟨areaIndex (0,3,5),true,(19493/62500)⟩⟩, .regular ⟨.polynomial 42,[331, 327, 12],⟨areaIndex (1,2,3),true,(55849/200000)⟩⟩,
   .regular ⟨.polynomial 38,[332, 7, 319],⟨areaIndex (1,2,4),true,(314999/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 315, 5],⟨areaIndex (2,5,9),true,(9349/25000)⟩⟩,
   .regular ⟨.polynomial 18,[307, 7, 305],⟨areaIndex (4,5,9),true,(1201/3125)⟩⟩, .regular ⟨.polynomial 19,[21],⟨areaIndex (2,4,9),false,(74177/250000)⟩⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(1924/3125)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (4,5,9),false,(15651/25000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(55849/200000)⟩⟩, .regular ⟨.polynomial 40,[17],⟨areaIndex (2,4,5),false,(877357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[305, 322, 344, 22, 349, 26, 5],⟨areaIndex (4,5,7),true,(92709/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[306, 323, 345, 23, 349, 26, 14],⟨areaIndex (4,7,8),true,(157623/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(157623/1000000)⟩, ⟨areaIndex (4,5,7),true,(92709/250000)⟩, ⟨areaIndex (2,4,5),false,(877357/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(55849/200000)⟩, ⟨areaIndex (4,5,9),false,(15651/25000)⟩, ⟨areaIndex (2,5,9),false,(1924/3125)⟩,
   ⟨areaIndex (2,4,9),false,(74177/250000)⟩, ⟨areaIndex (4,5,9),true,(1201/3125)⟩, ⟨areaIndex (2,5,9),true,(9349/25000)⟩,
   ⟨areaIndex (1,2,4),true,(314999/1000000)⟩, ⟨areaIndex (1,2,3),true,(55849/200000)⟩, ⟨areaIndex (0,3,5),true,(19493/62500)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[307, 324, 346, 24, 347, 19, 313],⟨areaIndex (5,7,8),true,(103471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 2, 22, 330, 332, 320, 26],⟨areaIndex (3,7,9),true,(62637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[4, 317, 21, 29, 333, 321, 27],⟨areaIndex (3,8,9),true,(26519/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[35, 3, 328, 332, 31, 22],⟨areaIndex (2,5,7),true,(67047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[8, 317, 19, 319, 360, 279, 16],⟨areaIndex (0,2,8),true,(166523/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[9, 318, 20, 320, 14, 8, 346],⟨areaIndex (1,2,8),true,(92489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[10, 319, 21, 321, 8, 28],⟨areaIndex (2,4,8),false,(598477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[11, 320, 22, 322, 35, 15],⟨areaIndex (2,5,8),true,(40007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[12, 321, 23, 323, 14, 13],⟨areaIndex (2,8,9),false,(95367/200000)⟩⟩, .regular ⟨.polynomial 25,[334, 8],⟨areaIndex (2,3,5),true,(703321/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[335, 9],⟨areaIndex (2,4,5),true,(703321/1000000)⟩⟩, .regular ⟨.polynomial 28,[340, 336, 11],⟨areaIndex (2,4,8),true,(343623/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(343623/1000000)⟩, ⟨areaIndex (2,4,5),true,(703321/1000000)⟩, ⟨areaIndex (2,3,5),true,(703321/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(95367/200000)⟩, ⟨areaIndex (2,5,8),true,(40007/250000)⟩, ⟨areaIndex (2,4,8),false,(598477/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(92489/500000)⟩, ⟨areaIndex (0,2,8),true,(166523/500000)⟩, ⟨areaIndex (2,5,7),true,(67047/500000)⟩,
   ⟨areaIndex (3,8,9),true,(26519/125000)⟩, ⟨areaIndex (3,7,9),true,(62637/500000)⟩, ⟨areaIndex (5,7,8),true,(103471/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[8, 336, 26],⟨areaIndex (2,5,9),true,(186981/500000)⟩⟩, .regular ⟨.polynomial 30,[331, 10, 326],⟨areaIndex (3,5,9),true,(49769/125000)⟩⟩,
   .regular ⟨.polynomial 31,[370, 339, 9, 343, 7],⟨areaIndex (0,2,7),true,(35941/250000)⟩⟩, .regular ⟨.polynomial 41,[35, 11, 5, 344, 17],⟨areaIndex (2,3,7),true,(5831/62500)⟩⟩,
   .regular ⟨.polynomial 2,[36, 3, 347, 5, 290],⟨areaIndex (2,4,9),true,(61341/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 342, 346, 9, 10],⟨areaIndex (2,5,7),true,(134159/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 337, 1, 340, 22],⟨areaIndex (2,3,4),true,(24541/200000)⟩⟩, .regular ⟨.polynomial 32,[8, 332, 6, 334, 23],⟨areaIndex (2,5,8),true,(160033/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[373, 0, 340, 295, 370, 10, 22],⟨areaIndex (0,3,8),true,(125921/1000000)⟩⟩, .regular ⟨.polynomial 11,[361, 3, 294, 24, 359, 10, 295],⟨areaIndex (1,4,7),true,(64513/500000)⟩⟩,
   .regular ⟨.polynomial 33,[358, 17, 368, 16, 35, 347, 13],⟨areaIndex (0,1,7),true,(170477/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 11, 10, 343, 354, 338, 297],⟨areaIndex (4,8,9),true,(99361/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(99361/500000)⟩, ⟨areaIndex (0,1,7),true,(170477/1000000)⟩, ⟨areaIndex (1,4,7),true,(64513/500000)⟩,
   ⟨areaIndex (0,3,8),true,(125921/1000000)⟩, ⟨areaIndex (2,5,8),true,(160033/1000000)⟩, ⟨areaIndex (2,3,4),true,(24541/200000)⟩,
   ⟨areaIndex (2,5,7),true,(134159/1000000)⟩, ⟨areaIndex (2,4,9),true,(61341/500000)⟩, ⟨areaIndex (2,3,7),true,(5831/62500)⟩,
   ⟨areaIndex (0,2,7),true,(35941/250000)⟩, ⟨areaIndex (3,5,9),true,(49769/125000)⟩, ⟨areaIndex (2,5,9),true,(186981/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 35,[14, 370, 35, 348, 299, 22, 333],⟨areaIndex (5,7,9),true,(146921/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 371, 361],⟨areaIndex (0,1,9),true,(356477/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 372, 350],⟨areaIndex (0,2,9),true,(82441/250000)⟩⟩, .regular ⟨.polynomial 14,[6, 374, 345],⟨areaIndex (0,3,5),true,(311921/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[370, 366, 12],⟨areaIndex (1,2,3),true,(4364/15625)⟩⟩, .regular ⟨.polynomial 38,[371, 7, 358],⟨areaIndex (1,2,4),true,(157513/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 354, 5],⟨areaIndex (2,5,9),true,(1169/3125)⟩⟩, .regular ⟨.polynomial 18,[346, 7, 344],⟨areaIndex (4,5,9),true,(192361/500000)⟩⟩,
   .regular ⟨.polynomial 19,[21],⟨areaIndex (2,4,9),false,(296679/1000000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,5,9),false,(307639/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (4,5,9),false,(1956/3125)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(4364/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(4364/15625)⟩, ⟨areaIndex (4,5,9),false,(1956/3125)⟩, ⟨areaIndex (2,5,9),false,(307639/500000)⟩,
   ⟨areaIndex (2,4,9),false,(296679/1000000)⟩, ⟨areaIndex (4,5,9),true,(192361/500000)⟩, ⟨areaIndex (2,5,9),true,(1169/3125)⟩,
   ⟨areaIndex (1,2,4),true,(157513/500000)⟩, ⟨areaIndex (1,2,3),true,(4364/15625)⟩, ⟨areaIndex (0,3,5),true,(311921/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(82441/250000)⟩, ⟨areaIndex (0,1,9),true,(356477/1000000)⟩, ⟨areaIndex (5,7,9),true,(146921/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[17],⟨areaIndex (2,4,5),false,(175459/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[344, 361, 383, 22, 388, 26, 5],⟨areaIndex (4,5,7),true,(370947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[345, 362, 384, 23, 388, 26, 14],⟨areaIndex (4,7,8),true,(78887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[346, 363, 385, 24, 386, 19, 352],⟨areaIndex (5,7,8),true,(51743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[3, 2, 22, 369, 371, 359, 26],⟨areaIndex (3,7,9),true,(31337/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[4, 356, 21, 29, 372, 360, 27],⟨areaIndex (3,8,9),true,(212523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[35, 3, 367, 371, 31, 22],⟨areaIndex (2,5,7),true,(1677/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[8, 356, 19, 358, 399, 318, 16],⟨areaIndex (0,2,8),true,(41633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[9, 357, 20, 359, 14, 8, 385],⟨areaIndex (1,2,8),true,(37027/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[10, 358, 21, 360, 8, 28],⟨areaIndex (2,4,8),false,(18699/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[11, 359, 22, 361, 35, 15],⟨areaIndex (2,5,8),true,(160081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[12, 360, 23, 362, 14, 13],⟨areaIndex (2,8,9),false,(238261/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(238261/500000)⟩, ⟨areaIndex (2,5,8),true,(160081/1000000)⟩, ⟨areaIndex (2,4,8),false,(18699/31250)⟩,
   ⟨areaIndex (1,2,8),true,(37027/200000)⟩, ⟨areaIndex (0,2,8),true,(41633/125000)⟩, ⟨areaIndex (2,5,7),true,(1677/12500)⟩,
   ⟨areaIndex (3,8,9),true,(212523/1000000)⟩, ⟨areaIndex (3,7,9),true,(31337/250000)⟩, ⟨areaIndex (5,7,8),true,(51743/500000)⟩,
   ⟨areaIndex (4,7,8),true,(78887/500000)⟩, ⟨areaIndex (4,5,7),true,(370947/1000000)⟩, ⟨areaIndex (2,4,5),false,(175459/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[373, 8],⟨areaIndex (2,3,5),true,(87917/125000)⟩⟩, .regular ⟨.polynomial 26,[374, 9],⟨areaIndex (2,4,5),true,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 28,[379, 375, 11],⟨areaIndex (2,4,8),true,(171887/500000)⟩⟩, .regular ⟨.polynomial 29,[8, 375, 26],⟨areaIndex (2,5,9),true,(374081/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[370, 10, 365],⟨areaIndex (3,5,9),true,(398523/1000000)⟩⟩, .regular ⟨.polynomial 31,[409, 378, 9, 382, 7],⟨areaIndex (0,2,7),true,(143793/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 379, 383, 7, 8],⟨areaIndex (2,5,7),true,(67097/500000)⟩⟩, .regular ⟨.polynomial 33,[391, 11, 401, 10, 29, 380, 7],⟨areaIndex (0,1,7),true,(34141/200000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 5, 4, 376, 387, 371, 330],⟨areaIndex (4,8,9),true,(198941/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 403, 29, 381, 332, 16, 366],⟨areaIndex (5,7,9),true,(2939/20000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 404, 394],⟨areaIndex (0,1,9),true,(71341/200000)⟩⟩, .regular ⟨.polynomial 37,[5, 405, 383],⟨areaIndex (0,2,9),true,(329793/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(329793/1000000)⟩, ⟨areaIndex (0,1,9),true,(71341/200000)⟩, ⟨areaIndex (5,7,9),true,(2939/20000)⟩,
   ⟨areaIndex (4,8,9),true,(198941/1000000)⟩, ⟨areaIndex (0,1,7),true,(34141/200000)⟩, ⟨areaIndex (2,5,7),true,(67097/500000)⟩,
   ⟨areaIndex (0,2,7),true,(143793/1000000)⟩, ⟨areaIndex (3,5,9),true,(398523/1000000)⟩, ⟨areaIndex (2,5,9),true,(374081/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(171887/500000)⟩, ⟨areaIndex (2,4,5),true,(87917/125000)⟩, ⟨areaIndex (2,3,5),true,(87917/125000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 16,[5, 384, 2],⟨areaIndex (2,5,9),true,(5846/15625)⟩⟩, .regular ⟨.polynomial 20,[0],⟨areaIndex (4,5,9),false,(9779/15625)⟩⟩,
   .regular ⟨.polynomial 40,[12],⟨areaIndex (2,3,4),false,(37083/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[1, 376, 6, 378, 419, 338, 3],⟨areaIndex (0,2,8),true,(166537/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(166537/500000)⟩, ⟨areaIndex (2,3,4),false,(37083/125000)⟩, ⟨areaIndex (4,5,9),false,(9779/15625)⟩,
   ⟨areaIndex (2,5,9),true,(5846/15625)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(71341/200000)⟩, ⟨areaIndex (0,2,8),true,(166537/500000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(37083/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(171887/500000)⟩,
   ⟨areaIndex (3,5,9),true,(398523/1000000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmmStage1
