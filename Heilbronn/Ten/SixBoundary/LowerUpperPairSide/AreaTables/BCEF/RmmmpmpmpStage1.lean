module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((74311/500000),(361043/500000)), ((54617/500000),(321463/1000000)), ((74239/125000),(802231/1000000)), ((140849/200000),(907/1000)), ((244743/1000000),(715597/1000000)), ((140849/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((235173/500000),(342001/500000)), ((85453/500000),(4279/12500)), ((415457/1000000),(802231/1000000)), ((475817/1000000),(77743/100000)), ((445997/500000),(1)), ((87351/200000),(157/250))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(24345773/31250000)⟩, ⟨areaIndex (2,4,5),false,(74121943867/100000000000)⟩, ⟨areaIndex (2,3,5),false,(118095773/125000000)⟩,
   ⟨areaIndex (2,3,4),false,(722784283/1000000000)⟩, ⟨areaIndex (1,4,5),false,(715597/1000000)⟩, ⟨areaIndex (1,3,5),false,(494920619/500000000)⟩,
   ⟨areaIndex (1,2,9),false,(108800529/250000000)⟩, ⟨areaIndex (1,2,4),false,(692997/1000000)⟩, ⟨areaIndex (1,2,3),false,(628548279/1000000000)⟩,
   ⟨areaIndex (0,3,9),false,(94049/200000)⟩, ⟨areaIndex (0,2,9),false,(41637949723/62500000000)⟩, ⟨areaIndex (0,2,8),false,(62367844633/100000000000)⟩,
   ⟨areaIndex (0,2,7),false,(13418034179/50000000000)⟩, ⟨areaIndex (0,2,4),false,(197338820413/250000000000)⟩, ⟨areaIndex (0,2,3),false,(435214871567/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(390764504591/500000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(2012032203/12500000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(140849/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(27109708833/50000000000)⟩, ⟨areaIndex (1,4,9),true,(5047107/15625000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(140849/200000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(38374169201/200000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(111830404191/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(72795048171/500000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(16404385239/100000000000)⟩, ⟨areaIndex (0,1,8),true,(24371717221/250000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (24345773/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (74121943867/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (118095773/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (722784283/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (715597/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494920619/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (108800529/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (692997/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (628548279/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (94049/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (41637949723/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (62367844633/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (13418034179/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (197338820413/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (435214871567/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (390764504591/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (2012032203/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (140849/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (27109708833/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (5047107/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (140849/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (38374169201/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (111830404191/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (72795048171/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (16404385239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (24371717221/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 1 2 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 7 0 2 3 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 8 0 2 3 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 9 0 2 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 9 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 9 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 1 3 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 1 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,3,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[(1,2,8),(1,2,9)]), ((-1023/1000),[(1,2,8)]), ((-1023/1000),[(1,8,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 8) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,4,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 4 0 3 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 5 0 1 3 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 1 3 4 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 1 3 7 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 7 8 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 8 1 3 5 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,2,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,2,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,3,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,5,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,2,8) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,2,4) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,2,9) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 9 3 4 5 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (2,5,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 4 8 1 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .six 1 3 2 4 5 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,2,7,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (1,3,4,7)

def clause66 : Clause := [(relation66.index facts false).getD []]

def terms67 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-20164/15625),[(0,1,3)]), ((20164/15625),[(0,1,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   clause67_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[53, 46, 35],⟨areaIndex (0,1,3),true,(141743/500000)⟩⟩, .regular ⟨.polynomial 1,[51, 44, 29],⟨areaIndex (0,2,4),true,(20483/50000)⟩⟩,
   .regular ⟨.polynomial 2,[30, 28, 19],⟨areaIndex (2,4,5),true,(173481/500000)⟩⟩, .regular ⟨.polynomial 3,[59, 50, 58, 54, 18],⟨areaIndex (0,2,5),true,(93651/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 48, 0, 52, 17],⟨areaIndex (0,3,5),true,(49519/500000)⟩⟩, .regular ⟨.polynomial 5,[61, 34, 56, 42, 13],⟨areaIndex (0,2,9),true,(80453/250000)⟩⟩,
   .regular ⟨.polynomial 5,[62, 35, 57, 43, 16],⟨areaIndex (1,2,3),true,(303621/1000000)⟩⟩, .regular ⟨.polynomial 6,[38, 33, 37, 35, 8],⟨areaIndex (2,3,7),true,(61683/500000)⟩⟩,
   .regular ⟨.polynomial 7,[59, 43, 54, 1, 23],⟨areaIndex (2,3,8),true,(59357/500000)⟩⟩, .regular ⟨.polynomial 8,[4, 44, 55, 45, 24],⟨areaIndex (3,5,8),true,(23897/250000)⟩⟩,
   .regular ⟨.polynomial 9,[65, 32, 54, 46, 14],⟨areaIndex (0,3,5),true,(103611/1000000)⟩⟩, .regular ⟨.polynomial 10,[51, 1, 47, 36, 13],⟨areaIndex (1,5,8),true,(28423/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(28423/125000)⟩, ⟨areaIndex (0,3,5),true,(103611/1000000)⟩, ⟨areaIndex (3,5,8),true,(23897/250000)⟩,
   ⟨areaIndex (2,3,8),true,(59357/500000)⟩, ⟨areaIndex (2,3,7),true,(61683/500000)⟩, ⟨areaIndex (1,2,3),true,(303621/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(80453/250000)⟩, ⟨areaIndex (0,3,5),true,(49519/500000)⟩, ⟨areaIndex (0,2,5),true,(93651/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(173481/500000)⟩, ⟨areaIndex (0,2,4),true,(20483/50000)⟩, ⟨areaIndex (0,1,3),true,(141743/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[2, 68, 37, 11, 3, 67, 14],⟨areaIndex (0,1,8),true,(104811/1000000)⟩⟩, .regular ⟨.polynomial 12,[64, 45, 42, 67, 58, 52, 23],⟨areaIndex (1,3,7),true,(148809/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 1, 59, 52, 8, 49, 28],⟨areaIndex (1,8,9),true,(13501/100000)⟩⟩, .regular ⟨.polynomial 14,[65, 0, 39, 67, 64, 47, 21],⟨areaIndex (0,7,8),true,(61763/500000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 48, 42, 50, 44, 49, 22],⟨areaIndex (4,5,7),true,(259033/1000000)⟩⟩, .regular ⟨.polynomial 16,[43, 2, 41, 50, 42, 49, 23],⟨areaIndex (5,7,8),true,(102167/500000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 45, 53, 16, 64, 59, 21],⟨areaIndex (0,1,8),true,(25017/200000)⟩⟩, .regular ⟨.polynomial 18,[49, 51, 55, 42, 59, 38, 27],⟨areaIndex (5,7,9),true,(236789/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 66, 55],⟨areaIndex (0,1,3),true,(62217/200000)⟩⟩, .regular ⟨.polynomial 20,[71, 5, 45],⟨areaIndex (0,2,8),true,(154763/500000)⟩⟩,
   .regular ⟨.polynomial 21,[61, 8, 14],⟨areaIndex (1,2,3),true,(14607/40000)⟩⟩, .regular ⟨.polynomial 22,[14, 50, 44],⟨areaIndex (2,3,4),true,(152357/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(152357/500000)⟩, ⟨areaIndex (1,2,3),true,(14607/40000)⟩, ⟨areaIndex (0,2,8),true,(154763/500000)⟩,
   ⟨areaIndex (0,1,3),true,(62217/200000)⟩, ⟨areaIndex (5,7,9),true,(236789/1000000)⟩, ⟨areaIndex (0,1,8),true,(25017/200000)⟩,
   ⟨areaIndex (5,7,8),true,(102167/500000)⟩, ⟨areaIndex (4,5,7),true,(259033/1000000)⟩, ⟨areaIndex (0,7,8),true,(61763/500000)⟩,
   ⟨areaIndex (1,8,9),true,(13501/100000)⟩, ⟨areaIndex (1,3,7),true,(148809/1000000)⟩, ⟨areaIndex (0,1,8),true,(104811/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[52, 50, 7],⟨areaIndex (2,4,5),true,(445033/1000000)⟩⟩, .regular ⟨.polynomial 24,[51, 49, 7],⟨areaIndex (2,5,8),true,(195167/500000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 46, 8],⟨areaIndex (3,5,7),true,(196461/500000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [65, 33] ⟨areaIndex (1,8,9),true,(40077/250000)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(14607/40000)⟩⟩, .regular ⟨.polynomial 28,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(347643/500000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(554967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[47, 67, 78, 13, 83, 9],⟨areaIndex (2,3,8),true,(126039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[48, 68, 79, 14, 29, 4, 3],⟨areaIndex (2,5,8),false,(31827/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[49, 69, 80, 15, 23, 70],⟨areaIndex (3,5,8),true,(24033/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[49, 2, 81, 13, 79, 10, 57],⟨areaIndex (4,5,8),true,(32653/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(32653/250000)⟩, ⟨areaIndex (3,5,8),true,(24033/250000)⟩, ⟨areaIndex (2,5,8),false,(31827/50000)⟩,
   ⟨areaIndex (2,3,8),true,(126039/1000000)⟩, ⟨areaIndex (2,3,4),false,(554967/1000000)⟩, ⟨areaIndex (2,4,5),false,(347643/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(14607/40000)⟩, ⟨areaIndex (1,8,9),true,(40077/250000)⟩,
   ⟨areaIndex (3,5,7),true,(196461/500000)⟩, ⟨areaIndex (2,5,8),true,(195167/500000)⟩, ⟨areaIndex (2,4,5),true,(445033/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[47, 60, 20, 86, 81, 65, 54],⟨areaIndex (3,7,9),true,(24147/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,7, false⟩,[46, 55, 79, 83, 91, 23, 69],⟨areaIndex (1,7,8),true,(104037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[44, 61, 70, 77, 17, 89, 83],⟨areaIndex (0,3,7),true,(374539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[45, 62, 71, 78, 74, 6, 57],⟨areaIndex (3,7,8),true,(5003/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[45, 5, 28, 75, 72, 3, 20],⟨areaIndex (7,8,9),true,(1411/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 14, 67, 33, 97, 20, 96],⟨areaIndex (0,1,7),true,(115361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 7, 16, 9, 98, 21, 97],⟨areaIndex (0,1,8),true,(93427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[13, 8, 17, 10, 14, 79],⟨areaIndex (1,5,8),true,(341781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[13, 27, 70, 72, 58, 92, 33],⟨areaIndex (0,3,7),false,(151061/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 28, 71, 73, 21, 75],⟨areaIndex (2,3,7),true,(33739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 29, 72, 74, 16, 68],⟨areaIndex (3,5,7),false,(162981/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 29, 71, 73, 18, 85],⟨areaIndex (1,2,7),true,(18823/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(18823/200000)⟩, ⟨areaIndex (3,5,7),false,(162981/250000)⟩, ⟨areaIndex (2,3,7),true,(33739/250000)⟩,
   ⟨areaIndex (0,3,7),false,(151061/250000)⟩, ⟨areaIndex (1,5,8),true,(341781/1000000)⟩, ⟨areaIndex (0,1,8),true,(93427/500000)⟩,
   ⟨areaIndex (0,1,7),true,(115361/1000000)⟩, ⟨areaIndex (7,8,9),true,(1411/12500)⟩, ⟨areaIndex (3,7,8),true,(5003/50000)⟩,
   ⟨areaIndex (0,3,7),true,(374539/1000000)⟩, ⟨areaIndex (1,7,8),true,(104037/1000000)⟩, ⟨areaIndex (3,7,9),true,(24147/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 30, 8, 13, 78, 2],⟨areaIndex (2,3,8),true,(12799/100000)⟩⟩, .regular ⟨.polynomial 30,[73, 9],⟨areaIndex (0,2,3),true,(69991/100000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 96, 85],⟨areaIndex (0,1,3),true,(186427/500000)⟩⟩, .regular ⟨.polynomial 31,[3, 37, 5],⟨areaIndex (1,2,3),true,(9447/25000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 14, 76],⟨areaIndex (1,2,8),true,(18197/62500)⟩⟩, .regular ⟨.polynomial 33,[4, 80, 74],⟨areaIndex (2,3,4),true,(31399/100000)⟩⟩,
   .regular ⟨.polynomial 34,[75, 14, 70],⟨areaIndex (3,4,7),true,(14303/50000)⟩⟩, .regular ⟨.polynomial 35,[20, 15, 37],⟨areaIndex (3,5,7),true,(200263/500000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 80, 3, 82, 22],⟨areaIndex (1,2,7),true,(9589/100000)⟩⟩, .regular ⟨.polynomial 6,[3, 83, 87, 85, 26],⟨areaIndex (2,3,7),true,(34049/250000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 87, 103, 6, 72],⟨areaIndex (1,3,9),true,(160959/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 19, 105, 1, 14],⟨areaIndex (2,3,8),true,(136863/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(136863/1000000)⟩, ⟨areaIndex (1,3,9),true,(160959/1000000)⟩, ⟨areaIndex (2,3,7),true,(34049/250000)⟩,
   ⟨areaIndex (1,2,7),true,(9589/100000)⟩, ⟨areaIndex (3,5,7),true,(200263/500000)⟩, ⟨areaIndex (3,4,7),true,(14303/50000)⟩,
   ⟨areaIndex (2,3,4),true,(31399/100000)⟩, ⟨areaIndex (1,2,8),true,(18197/62500)⟩, ⟨areaIndex (1,2,3),true,(9447/25000)⟩,
   ⟨areaIndex (0,1,3),true,(186427/500000)⟩, ⟨areaIndex (0,2,3),true,(69991/100000)⟩, ⟨areaIndex (2,3,8),true,(12799/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[96, 5, 46, 82, 13],⟨areaIndex (1,3,4),true,(165123/500000)⟩⟩, .regular ⟨.polynomial 40,[116, 36, 105, 32, 65],⟨areaIndex (0,2,5),true,(21059/200000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 84, 106, 92, 31],⟨areaIndex (0,3,5),true,(54141/500000)⟩⟩, .regular ⟨.polynomial 42,[34, 7, 99, 89, 33],⟨areaIndex (1,5,7),true,(233469/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 96, 93, 22, 109, 7, 74],⟨areaIndex (1,3,7),true,(76983/500000)⟩⟩, .regular ⟨.polynomial 15,[40, 97, 91, 99, 93, 98, 71],⟨areaIndex (4,5,7),true,(27999/100000)⟩⟩,
   .regular ⟨.polynomial 16,[92, 38, 90, 99, 40, 98, 72],⟨areaIndex (5,7,8),true,(58383/250000)⟩⟩, .regular ⟨.polynomial 43,[28, 94, 27, 65, 113, 95, 35],⟨areaIndex (0,7,8),true,(15221/100000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 42, 103, 6, 114, 39, 38],⟨areaIndex (0,1,8),true,(2087/10000)⟩⟩, .regular ⟨.polynomial 45,[8, 95, 14, 40, 4, 44, 39],⟨areaIndex (1,4,7),true,(11229/50000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 41, 102, 100, 11, 96, 70],⟨areaIndex (1,3,7),true,(1279/8000)⟩⟩, .regular ⟨.polynomial 47,[30, 42, 43, 97, 103, 45, 71],⟨areaIndex (1,7,8),true,(118643/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(118643/1000000)⟩, ⟨areaIndex (1,3,7),true,(1279/8000)⟩, ⟨areaIndex (1,4,7),true,(11229/50000)⟩,
   ⟨areaIndex (0,1,8),true,(2087/10000)⟩, ⟨areaIndex (0,7,8),true,(15221/100000)⟩, ⟨areaIndex (5,7,8),true,(58383/250000)⟩,
   ⟨areaIndex (4,5,7),true,(27999/100000)⟩, ⟨areaIndex (1,3,7),true,(76983/500000)⟩, ⟨areaIndex (1,5,7),true,(233469/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(54141/500000)⟩, ⟨areaIndex (0,2,5),true,(21059/200000)⟩, ⟨areaIndex (1,3,4),true,(165123/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[108, 88, 8, 93, 1, 36, 25],⟨areaIndex (1,4,8),true,(165799/1000000)⟩⟩, .regular ⟨.polynomial 18,[103, 105, 109, 96, 44, 36, 81],⟨areaIndex (5,7,9),true,(17409/62500)⟩⟩,
   .regular ⟨.polynomial 19,[5, 120, 109],⟨areaIndex (0,1,3),true,(3947/10000)⟩⟩, .regular ⟨.polynomial 20,[125, 7, 99],⟨areaIndex (0,2,8),true,(33821/100000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 5, 18],⟨areaIndex (1,2,3),true,(391961/1000000)⟩⟩, .regular ⟨.polynomial 49,[20, 7, 105],⟨areaIndex (1,2,4),true,(41347/100000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 6, 102],⟨areaIndex (1,2,8),true,(307533/1000000)⟩⟩, .regular ⟨.polynomial 51,[114, 6, 100],⟨areaIndex (1,3,4),true,(351799/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 107, 101],⟨areaIndex (2,3,4),true,(322863/1000000)⟩⟩, .regular ⟨.polynomial 23,[109, 107, 15],⟨areaIndex (2,4,5),true,(46599/100000)⟩⟩,
   .regular ⟨.polynomial 24,[108, 106, 15],⟨areaIndex (2,5,8),true,(104883/250000)⟩⟩, .regular ⟨.polynomial 52,[109, 106, 9],⟨areaIndex (2,5,9),true,(14517/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(14517/31250)⟩, ⟨areaIndex (2,5,8),true,(104883/250000)⟩, ⟨areaIndex (2,4,5),true,(46599/100000)⟩,
   ⟨areaIndex (2,3,4),true,(322863/1000000)⟩, ⟨areaIndex (1,3,4),true,(351799/1000000)⟩, ⟨areaIndex (1,2,8),true,(307533/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(41347/100000)⟩, ⟨areaIndex (1,2,3),true,(391961/1000000)⟩, ⟨areaIndex (0,2,8),true,(33821/100000)⟩,
   ⟨areaIndex (0,1,3),true,(3947/10000)⟩, ⟨areaIndex (5,7,9),true,(17409/62500)⟩, ⟨areaIndex (1,4,8),true,(165799/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[49, 44, 17],⟨areaIndex (3,5,7),true,(107431/250000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [6, 91] ⟨areaIndex (1,8,9),true,(176703/1000000)⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (1,2,5),true,(391961/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(677137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[103, 123, 134, 19, 25, 124],⟨areaIndex (3,5,8),true,(6043/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[103, 29, 135, 13, 133, 7, 111],⟨areaIndex (4,5,8),true,(132851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[96, 113, 122, 33, 21, 14, 132],⟨areaIndex (0,7,8),true,(42531/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[97, 114, 123, 34, 126, 31, 109],⟨areaIndex (3,7,8),true,(102373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[97, 3, 48, 127, 124, 55, 18],⟨areaIndex (7,8,9),true,(120009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[63, 8, 119, 35, 149, 18, 148],⟨areaIndex (0,1,7),true,(24787/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[64, 5, 11, 34, 150, 19, 149],⟨areaIndex (0,1,8),true,(232551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[65, 6, 12, 35, 8, 131],⟨areaIndex (1,5,8),true,(367531/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(367531/1000000)⟩, ⟨areaIndex (0,1,8),true,(232551/1000000)⟩, ⟨areaIndex (0,1,7),true,(24787/200000)⟩,
   ⟨areaIndex (7,8,9),true,(120009/1000000)⟩, ⟨areaIndex (3,7,8),true,(102373/1000000)⟩, ⟨areaIndex (0,7,8),true,(42531/250000)⟩,
   ⟨areaIndex (4,5,8),true,(132851/1000000)⟩, ⟨areaIndex (3,5,8),true,(6043/62500)⟩, ⟨areaIndex (2,4,5),false,(677137/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(391961/1000000)⟩, ⟨areaIndex (1,8,9),true,(176703/1000000)⟩, ⟨areaIndex (3,5,7),true,(107431/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 30, 122, 124, 110, 144, 33],⟨areaIndex (0,3,7),false,(149117/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 31, 123, 125, 19, 10],⟨areaIndex (1,2,7),true,(5531/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 32, 124, 126, 17, 128],⟨areaIndex (2,3,7),true,(70533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 33, 125, 127, 69, 121],⟨areaIndex (3,5,7),false,(645087/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[124, 8],⟨areaIndex (0,2,3),true,(702223/1000000)⟩⟩, .regular ⟨.polynomial 0,[6, 147, 136],⟨areaIndex (0,1,3),true,(418551/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[152, 11, 126],⟨areaIndex (0,2,8),true,(89031/250000)⟩⟩, .regular ⟨.polynomial 31,[5, 32, 4],⟨areaIndex (1,2,3),true,(411561/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 34, 132],⟨areaIndex (1,2,4),true,(2141/5000)⟩⟩, .regular ⟨.polynomial 55,[7, 137, 128],⟨areaIndex (1,2,9),true,(14831/50000)⟩⟩,
   .regular ⟨.polynomial 34,[127, 14, 122],⟨areaIndex (3,4,7),true,(288373/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 15, 40],⟨areaIndex (3,5,7),true,(432593/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(432593/1000000)⟩, ⟨areaIndex (3,4,7),true,(288373/1000000)⟩, ⟨areaIndex (1,2,9),true,(14831/50000)⟩,
   ⟨areaIndex (1,2,4),true,(2141/5000)⟩, ⟨areaIndex (1,2,3),true,(411561/1000000)⟩, ⟨areaIndex (0,2,8),true,(89031/250000)⟩,
   ⟨areaIndex (0,1,3),true,(418551/1000000)⟩, ⟨areaIndex (0,2,3),true,(702223/1000000)⟩, ⟨areaIndex (3,5,7),false,(645087/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(70533/500000)⟩, ⟨areaIndex (1,2,7),true,(5531/50000)⟩, ⟨areaIndex (0,3,7),false,(149117/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 56,[3, 137, 2, 27, 116],⟨areaIndex (2,4,9),true,(215719/1000000)⟩⟩, .regular ⟨.polynomial 57,[4, 135, 22, 137, 21],⟨areaIndex (1,2,7),true,(112643/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[138, 26, 1, 136, 22],⟨areaIndex (2,7,9),true,(93429/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 140, 156, 7, 125],⟨areaIndex (1,3,9),true,(176637/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 20, 158, 13, 15],⟨areaIndex (2,3,8),true,(71259/500000)⟩⟩, .regular ⟨.polynomial 40,[168, 31, 157, 26, 117],⟨areaIndex (0,2,5),true,(223/2000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 136, 158, 144, 26],⟨areaIndex (0,3,5),true,(28009/250000)⟩⟩, .regular ⟨.polynomial 42,[28, 7, 151, 141, 85],⟨areaIndex (1,5,7),true,(51831/200000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 148, 145, 22, 161, 6, 126],⟨areaIndex (1,3,7),true,(81251/500000)⟩⟩, .regular ⟨.polynomial 15,[35, 149, 143, 151, 145, 150, 123],⟨areaIndex (4,5,7),true,(71117/250000)⟩⟩,
   .regular ⟨.polynomial 16,[144, 32, 142, 151, 35, 150, 124],⟨areaIndex (5,7,8),true,(9731/40000)⟩⟩, .regular ⟨.polynomial 59,[141, 151, 1, 7, 12, 152, 19],⟨areaIndex (1,4,9),true,(333677/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(333677/1000000)⟩, ⟨areaIndex (5,7,8),true,(9731/40000)⟩, ⟨areaIndex (4,5,7),true,(71117/250000)⟩,
   ⟨areaIndex (1,3,7),true,(81251/500000)⟩, ⟨areaIndex (1,5,7),true,(51831/200000)⟩, ⟨areaIndex (0,3,5),true,(28009/250000)⟩,
   ⟨areaIndex (0,2,5),true,(223/2000)⟩, ⟨areaIndex (2,3,8),true,(71259/500000)⟩, ⟨areaIndex (1,3,9),true,(176637/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(93429/1000000)⟩, ⟨areaIndex (1,2,7),true,(112643/1000000)⟩, ⟨areaIndex (2,4,9),true,(215719/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[18, 37, 155, 6, 166, 33, 90],⟨areaIndex (0,1,8),true,(245223/1000000)⟩⟩, .regular ⟨.polynomial 45,[41, 147, 14, 34, 4, 39, 91],⟨areaIndex (1,4,7),true,(244181/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[85, 35, 154, 152, 10, 148, 122],⟨areaIndex (1,3,7),true,(82949/500000)⟩⟩, .regular ⟨.polynomial 47,[30, 36, 37, 149, 155, 40, 123],⟨areaIndex (1,7,8),true,(131553/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[160, 140, 8, 145, 1, 34, 24],⟨areaIndex (1,4,8),true,(34611/200000)⟩⟩, .regular ⟨.polynomial 18,[155, 157, 161, 14, 38, 88, 133],⟨areaIndex (5,7,9),true,(28417/100000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 172, 161],⟨areaIndex (0,1,3),true,(431223/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 4, 28],⟨areaIndex (1,2,3),true,(419607/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 6, 156],⟨areaIndex (1,2,4),true,(14057/31250)⟩⟩, .regular ⟨.polynomial 50,[19, 5, 153],⟨areaIndex (1,2,8),true,(84299/250000)⟩⟩,
   .regular ⟨.polynomial 51,[165, 5, 151],⟨areaIndex (1,3,4),true,(71811/200000)⟩⟩, .regular ⟨.polynomial 22,[18, 158, 152],⟨areaIndex (2,3,4),true,(164259/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(164259/500000)⟩, ⟨areaIndex (1,3,4),true,(71811/200000)⟩, ⟨areaIndex (1,2,8),true,(84299/250000)⟩,
   ⟨areaIndex (1,2,4),true,(14057/31250)⟩, ⟨areaIndex (1,2,3),true,(419607/1000000)⟩, ⟨areaIndex (0,1,3),true,(431223/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(28417/100000)⟩, ⟨areaIndex (1,4,8),true,(34611/200000)⟩, ⟨areaIndex (1,7,8),true,(131553/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(82949/500000)⟩, ⟨areaIndex (1,4,7),true,(244181/1000000)⟩, ⟨areaIndex (0,1,8),true,(245223/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[160, 158, 14],⟨areaIndex (2,4,5),true,(117617/250000)⟩⟩, .regular ⟨.polynomial 24,[159, 157, 14],⟨areaIndex (2,5,8),true,(17171/40000)⟩⟩,
   .regular ⟨.polynomial 52,[160, 23, 8],⟨areaIndex (2,5,9),true,(470599/1000000)⟩⟩, .regular ⟨.polynomial 25,[46, 43, 16],⟨areaIndex (3,5,7),true,(13823/31250)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [6, 142] ⟨areaIndex (1,8,9),true,(96873/500000)⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (1,2,5),true,(419607/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(335741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[154, 174, 185, 18, 24, 175],⟨areaIndex (3,5,8),true,(19427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[154, 27, 186, 37, 184, 7, 162],⟨areaIndex (4,5,8),true,(13333/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[147, 30, 173, 31, 20, 38, 183],⟨areaIndex (0,7,8),true,(181907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[148, 31, 174, 32, 177, 29, 160],⟨areaIndex (3,7,8),true,(103581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[148, 3, 47, 178, 175, 106, 17],⟨areaIndex (7,8,9),true,(121259/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(121259/1000000)⟩, ⟨areaIndex (3,7,8),true,(103581/1000000)⟩, ⟨areaIndex (0,7,8),true,(181907/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(13333/100000)⟩, ⟨areaIndex (3,5,8),true,(19427/200000)⟩, ⟨areaIndex (2,4,5),false,(335741/500000)⟩,
   ⟨areaIndex (1,2,5),true,(419607/1000000)⟩, ⟨areaIndex (1,8,9),true,(96873/500000)⟩, ⟨areaIndex (3,5,7),true,(13823/31250)⟩,
   ⟨areaIndex (2,5,9),true,(470599/1000000)⟩, ⟨areaIndex (2,5,8),true,(17171/40000)⟩, ⟨areaIndex (2,4,5),true,(117617/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[114, 8, 170, 45, 200, 17, 199],⟨areaIndex (0,1,7),true,(127679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[115, 5, 11, 32, 201, 18, 200],⟨areaIndex (0,1,8),true,(253077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[116, 6, 12, 33, 8, 182],⟨areaIndex (1,5,8),true,(1513/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 29, 173, 175, 161, 195, 32],⟨areaIndex (0,3,7),false,(593641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 30, 174, 176, 19, 10],⟨areaIndex (1,2,7),true,(24083/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 31, 175, 177, 17, 179],⟨areaIndex (2,3,7),true,(143037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[11, 32, 176, 178, 41, 15],⟨areaIndex (2,7,9),true,(47527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 33, 177, 179, 121, 173],⟨areaIndex (3,5,7),false,(321441/500000)⟩⟩,
   .regular ⟨.polynomial 30,[176, 9],⟨areaIndex (0,2,3),true,(703431/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 199, 188],⟨areaIndex (0,1,3),true,(439077/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[204, 12, 178],⟨areaIndex (0,2,8),true,(367907/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 32, 5],⟨areaIndex (1,2,3),true,(8587/20000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(8587/20000)⟩, ⟨areaIndex (0,2,8),true,(367907/1000000)⟩, ⟨areaIndex (0,1,3),true,(439077/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(703431/1000000)⟩, ⟨areaIndex (3,5,7),false,(321441/500000)⟩, ⟨areaIndex (2,7,9),true,(47527/500000)⟩,
   ⟨areaIndex (2,3,7),true,(143037/1000000)⟩, ⟨areaIndex (1,2,7),true,(24083/200000)⟩, ⟨areaIndex (0,3,7),false,(593641/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1513/4000)⟩, ⟨areaIndex (0,1,8),true,(253077/1000000)⟩, ⟨areaIndex (0,1,7),true,(127679/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[7, 34, 184],⟨areaIndex (1,2,4),true,(114399/250000)⟩⟩, .regular ⟨.polynomial 55,[8, 189, 6],⟨areaIndex (1,2,9),true,(308469/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[184, 7, 32],⟨areaIndex (2,5,9),true,(14757/31250)⟩⟩, .regular ⟨.polynomial 34,[180, 16, 175],⟨areaIndex (3,4,7),true,(289581/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[3, 189, 2, 28, 168],⟨areaIndex (2,4,9),true,(22893/100000)⟩⟩, .regular ⟨.polynomial 57,[4, 187, 23, 189, 22],⟨areaIndex (1,2,7),true,(30373/250000)⟩⟩,
   .regular ⟨.polynomial 58,[190, 3, 1, 188, 23],⟨areaIndex (2,7,9),true,(97109/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 192, 208, 7, 177],⟨areaIndex (1,3,9),true,(46133/250000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 21, 210, 14, 16],⟨areaIndex (2,3,8),true,(29029/200000)⟩⟩, .regular ⟨.polynomial 40,[220, 32, 209, 27, 169],⟨areaIndex (0,2,5),true,(4627/40000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 188, 210, 196, 27],⟨areaIndex (0,3,5),true,(56779/500000)⟩⟩, .regular ⟨.polynomial 12,[14, 199, 196, 22, 212, 5, 177],⟨areaIndex (1,3,7),true,(166899/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(166899/1000000)⟩, ⟨areaIndex (0,3,5),true,(56779/500000)⟩, ⟨areaIndex (0,2,5),true,(4627/40000)⟩,
   ⟨areaIndex (2,3,8),true,(29029/200000)⟩, ⟨areaIndex (1,3,9),true,(46133/250000)⟩, ⟨areaIndex (2,7,9),true,(97109/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30373/250000)⟩, ⟨areaIndex (2,4,9),true,(22893/100000)⟩, ⟨areaIndex (3,4,7),true,(289581/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(14757/31250)⟩, ⟨areaIndex (1,2,9),true,(308469/1000000)⟩, ⟨areaIndex (1,2,4),true,(114399/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[35, 200, 194, 48, 196, 201, 174],⟨areaIndex (4,5,7),true,(35963/125000)⟩⟩, .regular ⟨.polynomial 16,[195, 32, 193, 202, 35, 201, 175],⟨areaIndex (5,7,8),true,(248999/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[192, 202, 1, 6, 10, 203, 18],⟨areaIndex (1,4,9),true,(170131/500000)⟩⟩, .regular ⟨.polynomial 44,[17, 37, 206, 5, 217, 33, 141],⟨areaIndex (0,1,8),true,(32837/125000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 198, 12, 34, 4, 39, 142],⟨areaIndex (1,4,7),true,(257357/1000000)⟩⟩, .regular ⟨.polynomial 46,[136, 35, 205, 203, 9, 199, 173],⟨areaIndex (1,3,7),true,(1369/8000)⟩⟩,
   .regular ⟨.polynomial 47,[30, 36, 37, 200, 206, 40, 174],⟨areaIndex (1,7,8),true,(69841/500000)⟩⟩, .regular ⟨.polynomial 61,[19, 34, 211, 202, 37, 196, 145],⟨areaIndex (1,4,8),true,(3567/20000)⟩⟩,
   .regular ⟨.polynomial 18,[206, 208, 212, 13, 38, 139, 184],⟨areaIndex (5,7,9),true,(73401/250000)⟩⟩, .regular ⟨.polynomial 19,[5, 223, 212],⟨areaIndex (0,1,3),true,(56087/125000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 4, 28],⟨areaIndex (1,2,3),true,(217827/500000)⟩⟩, .regular ⟨.polynomial 49,[17, 6, 207],⟨areaIndex (1,2,4),true,(471849/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(471849/1000000)⟩, ⟨areaIndex (1,2,3),true,(217827/500000)⟩, ⟨areaIndex (0,1,3),true,(56087/125000)⟩,
   ⟨areaIndex (5,7,9),true,(73401/250000)⟩, ⟨areaIndex (1,4,8),true,(3567/20000)⟩, ⟨areaIndex (1,7,8),true,(69841/500000)⟩,
   ⟨areaIndex (1,3,7),true,(1369/8000)⟩, ⟨areaIndex (1,4,7),true,(257357/1000000)⟩, ⟨areaIndex (0,1,8),true,(32837/125000)⟩,
   ⟨areaIndex (1,4,9),true,(170131/500000)⟩, ⟨areaIndex (5,7,8),true,(248999/1000000)⟩, ⟨areaIndex (4,5,7),true,(35963/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 50,[18, 5, 204],⟨areaIndex (1,2,8),true,(177087/500000)⟩⟩, .regular ⟨.polynomial 51,[216, 5, 202],⟨areaIndex (1,3,4),true,(7287/20000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 209, 203],⟨areaIndex (2,3,4),true,(66229/200000)⟩⟩, .regular ⟨.polynomial 23,[211, 209, 14],⟨areaIndex (2,4,5),true,(59213/125000)⟩⟩,
   .regular ⟨.polynomial 24,[210, 208, 14],⟨areaIndex (2,5,8),true,(434999/1000000)⟩⟩, .regular ⟨.polynomial 52,[211, 22, 8],⟨areaIndex (2,5,9),true,(483713/1000000)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [5, 192] ⟨areaIndex (1,8,9),true,(101751/500000)⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(217827/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(133771/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[204, 224, 235, 17, 22, 225],⟨areaIndex (3,5,8),true,(24329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[204, 25, 236, 35, 234, 6, 212],⟨areaIndex (4,5,8),true,(5347/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[197, 28, 223, 29, 19, 36, 233],⟨areaIndex (0,7,8),true,(189611/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(189611/1000000)⟩, ⟨areaIndex (4,5,8),true,(5347/40000)⟩, ⟨areaIndex (3,5,8),true,(24329/250000)⟩,
   ⟨areaIndex (2,4,5),false,(133771/200000)⟩, ⟨areaIndex (1,2,5),true,(217827/500000)⟩, ⟨areaIndex (1,8,9),true,(101751/500000)⟩,
   ⟨areaIndex (2,5,9),true,(483713/1000000)⟩, ⟨areaIndex (2,5,8),true,(434999/1000000)⟩, ⟨areaIndex (2,4,5),true,(59213/125000)⟩,
   ⟨areaIndex (2,3,4),true,(66229/200000)⟩, ⟨areaIndex (1,3,4),true,(7287/20000)⟩, ⟨areaIndex (1,2,8),true,(177087/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[198, 29, 224, 30, 227, 27, 210],⟨areaIndex (3,7,8),true,(104143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[198, 3, 46, 228, 225, 156, 16],⟨areaIndex (7,8,9),true,(61223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[164, 4, 9, 29, 250, 16, 249],⟨areaIndex (0,1,8),true,(32949/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[165, 5, 10, 30, 7, 231],⟨areaIndex (1,5,8),true,(769/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 27, 222, 224, 210, 244, 29],⟨areaIndex (0,3,7),false,(296171/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 28, 223, 225, 17, 9],⟨areaIndex (1,2,7),true,(63091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 29, 224, 226, 15, 228],⟨areaIndex (2,3,7),true,(35991/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[10, 30, 225, 227, 38, 13],⟨areaIndex (2,7,9),true,(6193/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 31, 226, 228, 170, 222],⟨areaIndex (3,5,7),false,(160461/250000)⟩⟩, .regular ⟨.polynomial 30,[225, 8],⟨areaIndex (0,2,3),true,(703993/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 248, 237],⟨areaIndex (0,1,3),true,(56199/125000)⟩⟩, .regular ⟨.polynomial 53,[253, 11, 227],⟨areaIndex (0,2,8),true,(375611/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(375611/1000000)⟩, ⟨areaIndex (0,1,3),true,(56199/125000)⟩, ⟨areaIndex (0,2,3),true,(703993/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(160461/250000)⟩, ⟨areaIndex (2,7,9),true,(6193/62500)⟩, ⟨areaIndex (2,3,7),true,(35991/250000)⟩,
   ⟨areaIndex (1,2,7),true,(63091/500000)⟩, ⟨areaIndex (0,3,7),false,(296171/500000)⟩, ⟨areaIndex (1,5,8),true,(769/2000)⟩,
   ⟨areaIndex (0,1,8),true,(32949/125000)⟩, ⟨areaIndex (7,8,9),true,(61223/500000)⟩, ⟨areaIndex (3,7,8),true,(104143/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[6, 30, 5],⟨areaIndex (1,2,3),true,(441271/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 32, 233],⟨areaIndex (1,2,4),true,(476539/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 238, 6],⟨areaIndex (1,2,9),true,(31827/100000)⟩⟩, .regular ⟨.polynomial 60,[233, 7, 30],⟨areaIndex (2,5,9),true,(121423/250000)⟩⟩,
   .regular ⟨.polynomial 34,[229, 15, 224],⟨areaIndex (3,4,7),true,(290143/1000000)⟩⟩, .regular ⟨.polynomial 56,[3, 238, 2, 26, 217],⟨areaIndex (2,4,9),true,(119093/500000)⟩⟩,
   .regular ⟨.polynomial 57,[4, 236, 22, 238, 21],⟨areaIndex (1,2,7),true,(63417/500000)⟩⟩, .regular ⟨.polynomial 58,[239, 3, 1, 237, 22],⟨areaIndex (2,7,9),true,(2013/20000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 241, 257, 7, 226],⟨areaIndex (1,3,9),true,(189477/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 20, 259, 14, 16],⟨areaIndex (2,3,8),true,(1171/8000)⟩⟩,
   .regular ⟨.polynomial 40,[269, 30, 258, 26, 218],⟨areaIndex (0,2,5),true,(118181/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 237, 259, 245, 26],⟨areaIndex (0,3,5),true,(114353/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(114353/1000000)⟩, ⟨areaIndex (0,2,5),true,(118181/1000000)⟩, ⟨areaIndex (2,3,8),true,(1171/8000)⟩,
   ⟨areaIndex (1,3,9),true,(189477/1000000)⟩, ⟨areaIndex (2,7,9),true,(2013/20000)⟩, ⟨areaIndex (1,2,7),true,(63417/500000)⟩,
   ⟨areaIndex (2,4,9),true,(119093/500000)⟩, ⟨areaIndex (3,4,7),true,(290143/1000000)⟩, ⟨areaIndex (2,5,9),true,(121423/250000)⟩,
   ⟨areaIndex (1,2,9),true,(31827/100000)⟩, ⟨areaIndex (1,2,4),true,(476539/1000000)⟩, ⟨areaIndex (1,2,3),true,(441271/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[32, 248, 242, 45, 244, 249, 222],⟨areaIndex (4,5,7),true,(289803/1000000)⟩⟩, .regular ⟨.polynomial 16,[243, 30, 241, 250, 32, 249, 223],⟨areaIndex (5,7,8),true,(252307/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[240, 250, 1, 5, 9, 251, 17],⟨areaIndex (1,4,9),true,(344123/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 34, 254, 4, 265, 31, 189],⟨areaIndex (0,1,8),true,(272413/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[38, 246, 11, 32, 46, 36, 190],⟨areaIndex (1,4,7),true,(16631/62500)⟩⟩, .regular ⟨.polynomial 46,[184, 33, 253, 251, 8, 247, 221],⟨areaIndex (1,3,7),true,(87101/500000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 34, 35, 248, 254, 37, 222],⟨areaIndex (1,7,8),true,(36173/250000)⟩⟩, .regular ⟨.polynomial 61,[18, 32, 259, 250, 35, 244, 193],⟨areaIndex (1,4,8),true,(36383/200000)⟩⟩,
   .regular ⟨.polynomial 18,[254, 256, 260, 12, 36, 187, 232],⟨areaIndex (5,7,9),true,(150327/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 271, 260],⟨areaIndex (0,1,3),true,(458413/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 4, 27],⟨areaIndex (1,2,3),true,(89/200)⟩⟩, .regular ⟨.polynomial 49,[16, 6, 255],⟨areaIndex (1,2,4),true,(48593/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(48593/100000)⟩, ⟨areaIndex (1,2,3),true,(89/200)⟩, ⟨areaIndex (0,1,3),true,(458413/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(150327/500000)⟩, ⟨areaIndex (1,4,8),true,(36383/200000)⟩, ⟨areaIndex (1,7,8),true,(36173/250000)⟩,
   ⟨areaIndex (1,3,7),true,(87101/500000)⟩, ⟨areaIndex (1,4,7),true,(16631/62500)⟩, ⟨areaIndex (0,1,8),true,(272413/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(344123/1000000)⟩, ⟨areaIndex (5,7,8),true,(252307/1000000)⟩, ⟨areaIndex (4,5,7),true,(289803/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[17, 5, 252],⟨areaIndex (1,2,8),true,(182263/500000)⟩⟩, .regular ⟨.polynomial 51,[264, 5, 250],⟨areaIndex (1,3,4),true,(73583/200000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 257, 251],⟨areaIndex (2,3,4),true,(2659/8000)⟩⟩, .regular ⟨.polynomial 23,[259, 257, 14],⟨areaIndex (2,4,5),true,(475803/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[258, 256, 14],⟨areaIndex (2,5,8),true,(438307/1000000)⟩⟩, .regular ⟨.polynomial 52,[259, 21, 8],⟨areaIndex (2,5,9),true,(15447/31250)⟩⟩,
   .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [5, 240] ⟨areaIndex (1,8,9),true,(4189/20000)⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(89/200)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(5341/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[252, 272, 283, 17, 21, 273],⟨areaIndex (3,5,8),true,(97411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[252, 24, 284, 34, 282, 6, 260],⟨areaIndex (4,5,8),true,(1339/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[42, 46, 47, 285, 253, 251],⟨areaIndex (0,2,8),false,(155717/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(155717/250000)⟩, ⟨areaIndex (4,5,8),true,(1339/10000)⟩, ⟨areaIndex (3,5,8),true,(97411/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(5341/8000)⟩, ⟨areaIndex (1,2,5),true,(89/200)⟩, ⟨areaIndex (1,8,9),true,(4189/20000)⟩,
   ⟨areaIndex (2,5,9),true,(15447/31250)⟩, ⟨areaIndex (2,5,8),true,(438307/1000000)⟩, ⟨areaIndex (2,4,5),true,(475803/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(2659/8000)⟩, ⟨areaIndex (1,3,4),true,(73583/200000)⟩, ⟨areaIndex (1,2,8),true,(182263/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[246, 28, 272, 29, 20, 36, 282],⟨areaIndex (0,7,8),true,(38977/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[247, 29, 273, 30, 276, 27, 259],⟨areaIndex (3,7,8),true,(20881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[247, 4, 46, 277, 274, 205, 17],⟨areaIndex (7,8,9),true,(123283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[213, 5, 10, 29, 7, 279],⟨areaIndex (1,5,8),true,(194059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 27, 270, 272, 258, 292, 28],⟨areaIndex (0,3,7),false,(591719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[8, 28, 271, 273, 17, 9],⟨areaIndex (1,2,7),true,(64839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 29, 272, 274, 15, 276],⟨areaIndex (2,3,7),true,(361/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[10, 30, 273, 275, 37, 13],⟨areaIndex (2,7,9),true,(20407/200000)⟩⟩,
   .regular ⟨.polynomial 30,[272, 6],⟨areaIndex (0,2,3),true,(140851/200000)⟩⟩, .regular ⟨.polynomial 62,[273, 7],⟨areaIndex (2,3,5),true,(140851/200000)⟩⟩,
   .regular ⟨.polynomial 53,[300, 9, 274],⟨areaIndex (0,2,8),true,(76177/200000)⟩⟩, .regular ⟨.polynomial 31,[5, 29, 4],⟨areaIndex (1,2,3),true,(11207/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(11207/25000)⟩, ⟨areaIndex (0,2,8),true,(76177/200000)⟩, ⟨areaIndex (2,3,5),true,(140851/200000)⟩,
   ⟨areaIndex (0,2,3),true,(140851/200000)⟩, ⟨areaIndex (2,7,9),true,(20407/200000)⟩, ⟨areaIndex (2,3,7),true,(361/2500)⟩,
   ⟨areaIndex (1,2,7),true,(64839/500000)⟩, ⟨areaIndex (0,3,7),false,(591719/1000000)⟩, ⟨areaIndex (1,5,8),true,(194059/500000)⟩,
   ⟨areaIndex (7,8,9),true,(123283/1000000)⟩, ⟨areaIndex (3,7,8),true,(20881/200000)⟩, ⟨areaIndex (0,7,8),true,(38977/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 54,[6, 31, 280],⟨areaIndex (1,2,4),true,(244387/500000)⟩⟩, .regular ⟨.polynomial 55,[7, 285, 5],⟨areaIndex (1,2,9),true,(324713/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[280, 6, 29],⟨areaIndex (2,5,9),true,(495689/1000000)⟩⟩, .regular ⟨.polynomial 34,[276, 13, 271],⟨areaIndex (3,4,7),true,(58081/200000)⟩⟩,
   .regular ⟨.polynomial 56,[3, 285, 2, 25, 264],⟨areaIndex (2,4,9),true,(122013/500000)⟩⟩, .regular ⟨.polynomial 57,[4, 283, 21, 285, 20],⟨areaIndex (1,2,7),true,(65037/500000)⟩⟩,
   .regular ⟨.polynomial 6,[27, 284, 8, 286, 21],⟨areaIndex (2,3,7),true,(72201/500000)⟩⟩, .regular ⟨.polynomial 58,[287, 4, 2, 285, 22],⟨areaIndex (2,7,9),true,(51521/500000)⟩⟩,
   .regular ⟨.polynomial 37,[34, 289, 305, 8, 274],⟨areaIndex (1,3,9),true,(96333/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 19, 307, 2, 16],⟨areaIndex (2,3,8),true,(36739/250000)⟩⟩,
   .regular ⟨.polynomial 40,[317, 30, 306, 26, 266],⟨areaIndex (0,2,5),true,(29917/250000)⟩⟩, .regular ⟨.polynomial 41,[0, 285, 307, 13, 26],⟨areaIndex (0,3,5),true,(28693/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(28693/250000)⟩, ⟨areaIndex (0,2,5),true,(29917/250000)⟩, ⟨areaIndex (2,3,8),true,(36739/250000)⟩,
   ⟨areaIndex (1,3,9),true,(96333/500000)⟩, ⟨areaIndex (2,7,9),true,(51521/500000)⟩, ⟨areaIndex (2,3,7),true,(72201/500000)⟩,
   ⟨areaIndex (1,2,7),true,(65037/500000)⟩, ⟨areaIndex (2,4,9),true,(122013/500000)⟩, ⟨areaIndex (3,4,7),true,(58081/200000)⟩,
   ⟨areaIndex (2,5,9),true,(495689/1000000)⟩, ⟨areaIndex (1,2,9),true,(324713/1000000)⟩, ⟨areaIndex (1,2,4),true,(244387/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[32, 296, 290, 45, 292, 297, 270],⟨areaIndex (4,5,7),true,(72769/250000)⟩⟩, .regular ⟨.polynomial 16,[291, 30, 289, 298, 32, 297, 271],⟨areaIndex (5,7,8),true,(50857/200000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 33, 301, 3, 312, 30, 236],⟨areaIndex (0,1,8),true,(139713/500000)⟩⟩, .regular ⟨.polynomial 45,[37, 293, 11, 31, 45, 35, 237],⟨areaIndex (1,4,7),true,(27159/100000)⟩⟩,
   .regular ⟨.polynomial 46,[231, 32, 300, 18, 7, 294, 268],⟨areaIndex (1,3,7),true,(5501/31250)⟩⟩, .regular ⟨.polynomial 47,[26, 33, 34, 295, 301, 36, 269],⟨areaIndex (1,7,8),true,(4617/31250)⟩⟩,
   .regular ⟨.polynomial 61,[18, 31, 306, 297, 34, 291, 240],⟨areaIndex (1,4,8),true,(92009/500000)⟩⟩, .regular ⟨.polynomial 18,[21, 303, 307, 11, 35, 234, 279],⟨areaIndex (5,7,9),true,(305131/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 318, 307],⟨areaIndex (0,1,3),true,(232713/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 4, 14],⟨areaIndex (1,2,3),true,(112627/250000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 6, 302],⟨areaIndex (1,2,4),true,(61833/125000)⟩⟩, .regular ⟨.polynomial 50,[17, 5, 299],⟨areaIndex (1,2,8),true,(185409/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(185409/500000)⟩, ⟨areaIndex (1,2,4),true,(61833/125000)⟩, ⟨areaIndex (1,2,3),true,(112627/250000)⟩,
   ⟨areaIndex (0,1,3),true,(232713/500000)⟩, ⟨areaIndex (5,7,9),true,(305131/1000000)⟩, ⟨areaIndex (1,4,8),true,(92009/500000)⟩,
   ⟨areaIndex (1,7,8),true,(4617/31250)⟩, ⟨areaIndex (1,3,7),true,(5501/31250)⟩, ⟨areaIndex (1,4,7),true,(27159/100000)⟩,
   ⟨areaIndex (0,1,8),true,(139713/500000)⟩, ⟨areaIndex (5,7,8),true,(50857/200000)⟩, ⟨areaIndex (4,5,7),true,(72769/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[311, 5, 297],⟨areaIndex (1,3,4),true,(185009/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 304, 298],⟨areaIndex (2,3,4),true,(83239/250000)⟩⟩,
   .regular ⟨.polynomial 23,[306, 304, 13],⟨areaIndex (2,4,5),true,(119269/250000)⟩⟩, .regular ⟨.polynomial 24,[305, 303, 13],⟨areaIndex (2,5,8),true,(88057/200000)⟩⟩,
   .regular ⟨.polynomial 52,[306, 20, 8],⟨areaIndex (2,5,9),true,(501173/1000000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [5, 287] ⟨areaIndex (1,8,9),true,(42613/200000)⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(112627/250000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(166761/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[299, 319, 330, 17, 20, 320],⟨areaIndex (3,5,8),true,(4873/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[299, 23, 331, 34, 329, 6, 307],⟨areaIndex (4,5,8),true,(33509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[46, 310, 45, 336, 331, 315, 304],⟨areaIndex (3,7,9),true,(120771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[42, 45, 46, 333, 301, 299],⟨areaIndex (0,2,8),false,(311111/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(311111/500000)⟩, ⟨areaIndex (3,7,9),true,(120771/1000000)⟩, ⟨areaIndex (4,5,8),true,(33509/250000)⟩,
   ⟨areaIndex (3,5,8),true,(4873/50000)⟩, ⟨areaIndex (2,4,5),false,(166761/250000)⟩, ⟨areaIndex (1,2,5),true,(112627/250000)⟩,
   ⟨areaIndex (1,8,9),true,(42613/200000)⟩, ⟨areaIndex (2,5,9),true,(501173/1000000)⟩, ⟨areaIndex (2,5,8),true,(88057/200000)⟩,
   ⟨areaIndex (2,4,5),true,(119269/250000)⟩, ⟨areaIndex (2,3,4),true,(83239/250000)⟩, ⟨areaIndex (1,3,4),true,(185009/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[294, 28, 320, 30, 21, 37, 330],⟨areaIndex (0,7,8),true,(99329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[295, 29, 321, 31, 324, 27, 307],⟨areaIndex (3,7,8),true,(10453/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[295, 5, 46, 325, 322, 3, 18],⟨areaIndex (7,8,9),true,(123819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[261, 6, 11, 29, 8, 327],⟨areaIndex (1,5,8),true,(39027/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 27, 318, 320, 306, 340, 28],⟨areaIndex (0,3,7),false,(295709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 28, 319, 321, 18, 10],⟨areaIndex (1,2,7),true,(2059/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 29, 320, 322, 16, 44],⟨areaIndex (2,3,7),true,(144609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[11, 30, 321, 323, 38, 14],⟨areaIndex (2,7,9),true,(12987/125000)⟩⟩,
   .regular ⟨.polynomial 30,[320, 6],⟨areaIndex (0,2,3),true,(35219/50000)⟩⟩, .regular ⟨.polynomial 62,[321, 7],⟨areaIndex (2,3,5),true,(35219/50000)⟩⟩,
   .regular ⟨.polynomial 53,[348, 9, 322],⟨areaIndex (0,2,8),true,(192329/500000)⟩⟩, .regular ⟨.polynomial 31,[5, 30, 4],⟨areaIndex (1,2,3),true,(452417/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(452417/1000000)⟩, ⟨areaIndex (0,2,8),true,(192329/500000)⟩, ⟨areaIndex (2,3,5),true,(35219/50000)⟩,
   ⟨areaIndex (0,2,3),true,(35219/50000)⟩, ⟨areaIndex (2,7,9),true,(12987/125000)⟩, ⟨areaIndex (2,3,7),true,(144609/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2059/15625)⟩, ⟨areaIndex (0,3,7),false,(295709/500000)⟩, ⟨areaIndex (1,5,8),true,(39027/100000)⟩,
   ⟨areaIndex (7,8,9),true,(123819/1000000)⟩, ⟨areaIndex (3,7,8),true,(10453/100000)⟩, ⟨areaIndex (0,7,8),true,(99329/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 54,[6, 32, 328],⟨areaIndex (1,2,4),true,(248183/500000)⟩⟩, .regular ⟨.polynomial 55,[7, 333, 5],⟨areaIndex (1,2,9),true,(10271/31250)⟩⟩,
   .regular ⟨.polynomial 60,[328, 6, 30],⟨areaIndex (2,5,9),true,(502027/1000000)⟩⟩, .regular ⟨.polynomial 34,[324, 13, 319],⟨areaIndex (3,4,7),true,(29053/100000)⟩⟩,
   .regular ⟨.polynomial 56,[3, 333, 2, 26, 312],⟨areaIndex (2,4,9),true,(247547/1000000)⟩⟩, .regular ⟨.polynomial 57,[4, 331, 22, 333, 21],⟨areaIndex (1,2,7),true,(66007/500000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 332, 8, 334, 22],⟨areaIndex (2,3,7),true,(72313/500000)⟩⟩, .regular ⟨.polynomial 58,[335, 4, 2, 333, 23],⟨areaIndex (2,7,9),true,(52253/500000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 337, 353, 8, 322],⟨areaIndex (1,3,9),true,(194741/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 19, 355, 2, 16],⟨areaIndex (2,3,8),true,(147237/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[365, 31, 354, 27, 314],⟨areaIndex (0,2,5),true,(2411/20000)⟩⟩, .regular ⟨.polynomial 41,[0, 333, 355, 13, 27],⟨areaIndex (0,3,5),true,(28753/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(28753/250000)⟩, ⟨areaIndex (0,2,5),true,(2411/20000)⟩, ⟨areaIndex (2,3,8),true,(147237/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(194741/1000000)⟩, ⟨areaIndex (2,7,9),true,(52253/500000)⟩, ⟨areaIndex (2,3,7),true,(72313/500000)⟩,
   ⟨areaIndex (1,2,7),true,(66007/500000)⟩, ⟨areaIndex (2,4,9),true,(247547/1000000)⟩, ⟨areaIndex (3,4,7),true,(29053/100000)⟩,
   ⟨areaIndex (2,5,9),true,(502027/1000000)⟩, ⟨areaIndex (1,2,9),true,(10271/31250)⟩, ⟨areaIndex (1,2,4),true,(248183/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 63,[33, 43, 338, 35, 340, 348, 320],⟨areaIndex (4,5,7),true,(146279/500000)⟩⟩, .regular ⟨.polynomial 16,[339, 31, 337, 346, 33, 345, 319],⟨areaIndex (5,7,8),true,(6387/25000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 34, 349, 3, 360, 31, 284],⟨areaIndex (0,1,8),true,(56897/200000)⟩⟩, .regular ⟨.polynomial 45,[38, 341, 11, 32, 46, 36, 285],⟨areaIndex (1,4,7),true,(137419/500000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 33, 348, 18, 7, 342, 316],⟨areaIndex (1,3,7),true,(177169/1000000)⟩⟩, .regular ⟨.polynomial 47,[26, 34, 35, 343, 349, 37, 317],⟨areaIndex (1,7,8),true,(149593/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 32, 354, 345, 35, 339, 288],⟨areaIndex (1,4,8),true,(185261/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 351, 355, 11, 36, 32, 327],⟨areaIndex (5,7,9),true,(307873/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 366, 355],⟨areaIndex (0,1,3),true,(94097/200000)⟩⟩, .regular ⟨.polynomial 21,[15, 4, 14],⟨areaIndex (1,2,3),true,(453809/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 6, 350],⟨areaIndex (1,2,4),true,(124963/250000)⟩⟩, .regular ⟨.polynomial 50,[17, 5, 347],⟨areaIndex (1,2,8),true,(374607/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(374607/1000000)⟩, ⟨areaIndex (1,2,4),true,(124963/250000)⟩, ⟨areaIndex (1,2,3),true,(453809/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(94097/200000)⟩, ⟨areaIndex (5,7,9),true,(307873/1000000)⟩, ⟨areaIndex (1,4,8),true,(185261/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(149593/1000000)⟩, ⟨areaIndex (1,3,7),true,(177169/1000000)⟩, ⟨areaIndex (1,4,7),true,(137419/500000)⟩,
   ⟨areaIndex (0,1,8),true,(56897/200000)⟩, ⟨areaIndex (5,7,8),true,(6387/25000)⟩, ⟨areaIndex (4,5,7),true,(146279/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[359, 5, 345],⟨areaIndex (1,3,4),true,(371261/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 352, 346],⟨areaIndex (2,3,4),true,(333237/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[354, 352, 13],⟨areaIndex (2,4,5),true,(239279/500000)⟩⟩, .regular ⟨.polynomial 24,[353, 351, 13],⟨areaIndex (2,5,8),true,(11037/25000)⟩⟩,
   .regular ⟨.polynomial 52,[354, 20, 8],⟨areaIndex (2,5,9),true,(505379/1000000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [5, 335] ⟨areaIndex (1,8,9),true,(107621/500000)⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(453809/1000000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(666763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[347, 367, 378, 17, 20, 368],⟨areaIndex (3,5,8),true,(97489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[347, 23, 379, 34, 377, 6, 355],⟨areaIndex (4,5,8),true,(67097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[46, 358, 45, 384, 379, 363, 352],⟨areaIndex (3,7,9),true,(151/1250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[42, 45, 46, 381, 349, 347],⟨areaIndex (0,2,8),false,(77739/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(77739/125000)⟩, ⟨areaIndex (3,7,9),true,(151/1250)⟩, ⟨areaIndex (4,5,8),true,(67097/500000)⟩,
   ⟨areaIndex (3,5,8),true,(97489/1000000)⟩, ⟨areaIndex (2,4,5),false,(666763/1000000)⟩, ⟨areaIndex (1,2,5),true,(453809/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(107621/500000)⟩, ⟨areaIndex (2,5,9),true,(505379/1000000)⟩, ⟨areaIndex (2,5,8),true,(11037/25000)⟩,
   ⟨areaIndex (2,4,5),true,(239279/500000)⟩, ⟨areaIndex (2,3,4),true,(333237/1000000)⟩, ⟨areaIndex (1,3,4),true,(371261/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[342, 28, 368, 30, 21, 37, 378],⟨areaIndex (0,7,8),true,(201307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[343, 29, 369, 31, 372, 27, 355],⟨areaIndex (3,7,8),true,(10459/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[343, 5, 46, 373, 370, 3, 18],⟨areaIndex (7,8,9),true,(124149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[309, 6, 11, 29, 8, 375],⟨areaIndex (1,5,8),true,(391567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 27, 366, 368, 354, 388, 28],⟨areaIndex (0,3,7),false,(591267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 28, 367, 369, 18, 10],⟨areaIndex (1,2,7),true,(16627/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 29, 368, 370, 16, 44],⟨areaIndex (2,3,7),true,(72363/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[11, 30, 369, 371, 38, 14],⟨areaIndex (2,7,9),true,(52509/500000)⟩⟩,
   .regular ⟨.polynomial 30,[368, 6],⟨areaIndex (0,2,3),true,(17611/25000)⟩⟩, .regular ⟨.polynomial 62,[369, 7],⟨areaIndex (2,3,5),true,(17611/25000)⟩⟩,
   .regular ⟨.polynomial 53,[396, 9, 370],⟨areaIndex (0,2,8),true,(387307/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 30, 4],⟨areaIndex (1,2,3),true,(454911/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(454911/1000000)⟩, ⟨areaIndex (0,2,8),true,(387307/1000000)⟩, ⟨areaIndex (2,3,5),true,(17611/25000)⟩,
   ⟨areaIndex (0,2,3),true,(17611/25000)⟩, ⟨areaIndex (2,7,9),true,(52509/500000)⟩, ⟨areaIndex (2,3,7),true,(72363/500000)⟩,
   ⟨areaIndex (1,2,7),true,(16627/125000)⟩, ⟨areaIndex (0,3,7),false,(591267/1000000)⟩, ⟨areaIndex (1,5,8),true,(391567/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(124149/1000000)⟩, ⟨areaIndex (3,7,8),true,(10459/100000)⟩, ⟨areaIndex (0,7,8),true,(201307/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 54,[6, 32, 376],⟨areaIndex (1,2,4),true,(250427/500000)⟩⟩, .regular ⟨.polynomial 55,[7, 381, 5],⟨areaIndex (1,2,9),true,(165517/500000)⟩⟩,
   .regular ⟨.polynomial 60,[376, 6, 30],⟨areaIndex (2,5,9),true,(505891/1000000)⟩⟩, .regular ⟨.polynomial 34,[372, 13, 367],⟨areaIndex (3,4,7),true,(29059/100000)⟩⟩,
   .regular ⟨.polynomial 56,[3, 381, 2, 26, 360],⟨areaIndex (2,4,9),true,(24961/100000)⟩⟩, .regular ⟨.polynomial 57,[4, 379, 22, 381, 21],⟨areaIndex (1,2,7),true,(33289/250000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 380, 8, 382, 22],⟨areaIndex (2,3,7),true,(28947/200000)⟩⟩, .regular ⟨.polynomial 58,[383, 4, 2, 381, 23],⟨areaIndex (2,7,9),true,(105377/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 385, 401, 8, 370],⟨areaIndex (1,3,9),true,(196081/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 19, 403, 2, 16],⟨areaIndex (2,3,8),true,(73687/500000)⟩⟩,
   .regular ⟨.polynomial 40,[413, 31, 402, 27, 362],⟨areaIndex (0,2,5),true,(121171/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 381, 403, 13, 27],⟨areaIndex (0,3,5),true,(28789/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(28789/250000)⟩, ⟨areaIndex (0,2,5),true,(121171/1000000)⟩, ⟨areaIndex (2,3,8),true,(73687/500000)⟩,
   ⟨areaIndex (1,3,9),true,(196081/1000000)⟩, ⟨areaIndex (2,7,9),true,(105377/1000000)⟩, ⟨areaIndex (2,3,7),true,(28947/200000)⟩,
   ⟨areaIndex (1,2,7),true,(33289/250000)⟩, ⟨areaIndex (2,4,9),true,(24961/100000)⟩, ⟨areaIndex (3,4,7),true,(29059/100000)⟩,
   ⟨areaIndex (2,5,9),true,(505891/1000000)⟩, ⟨areaIndex (1,2,9),true,(165517/500000)⟩, ⟨areaIndex (1,2,4),true,(250427/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 63,[33, 43, 386, 35, 388, 396, 368],⟨areaIndex (4,5,7),true,(294023/1000000)⟩⟩, .regular ⟨.polynomial 16,[387, 31, 385, 394, 33, 393, 367],⟨areaIndex (5,7,8),true,(1281/5000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 34, 397, 3, 408, 31, 332],⟨areaIndex (0,1,8),true,(287963/1000000)⟩⟩, .regular ⟨.polynomial 45,[38, 389, 11, 32, 46, 36, 333],⟨areaIndex (1,4,7),true,(13847/50000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 33, 396, 18, 7, 390, 364],⟨areaIndex (1,3,7),true,(35573/200000)⟩⟩, .regular ⟨.polynomial 47,[26, 34, 35, 391, 397, 37, 365],⟨areaIndex (1,7,8),true,(18839/125000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 32, 402, 393, 35, 387, 336],⟨areaIndex (1,4,8),true,(186047/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 399, 403, 11, 36, 32, 375],⟨areaIndex (5,7,9),true,(309513/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 414, 403],⟨areaIndex (0,1,3),true,(473963/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 4, 14],⟨areaIndex (1,2,3),true,(113939/250000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 6, 398],⟨areaIndex (1,2,4),true,(62887/125000)⟩⟩, .regular ⟨.polynomial 50,[17, 5, 395],⟨areaIndex (1,2,8),true,(94217/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(94217/250000)⟩, ⟨areaIndex (1,2,4),true,(62887/125000)⟩, ⟨areaIndex (1,2,3),true,(113939/250000)⟩,
   ⟨areaIndex (0,1,3),true,(473963/1000000)⟩, ⟨areaIndex (5,7,9),true,(309513/1000000)⟩, ⟨areaIndex (1,4,8),true,(186047/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(18839/125000)⟩, ⟨areaIndex (1,3,7),true,(35573/200000)⟩, ⟨areaIndex (1,4,7),true,(13847/50000)⟩,
   ⟨areaIndex (0,1,8),true,(287963/1000000)⟩, ⟨areaIndex (5,7,8),true,(1281/5000)⟩, ⟨areaIndex (4,5,7),true,(294023/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 51,[407, 5, 393],⟨areaIndex (1,3,4),true,(372047/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 400, 394],⟨areaIndex (2,3,4),true,(166687/500000)⟩⟩,
   .regular ⟨.polynomial 23,[402, 400, 13],⟨areaIndex (2,4,5),true,(480023/1000000)⟩⟩, .regular ⟨.polynomial 24,[401, 399, 13],⟨areaIndex (2,5,8),true,(2211/5000)⟩⟩,
   .regular ⟨.polynomial 52,[402, 20, 8],⟨areaIndex (2,5,9),true,(50789/100000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [5, 383] ⟨areaIndex (1,8,9),true,(216541/1000000)⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(113939/250000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(333313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[395, 415, 426, 17, 20, 416],⟨areaIndex (3,5,8),true,(48753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[395, 23, 427, 34, 425, 6, 403],⟨areaIndex (4,5,8),true,(2687/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[46, 406, 45, 432, 427, 411, 400],⟨areaIndex (3,7,9),true,(60407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[42, 45, 46, 429, 397, 395],⟨areaIndex (0,2,8),false,(1943/3125)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(1943/3125)⟩, ⟨areaIndex (3,7,9),true,(60407/500000)⟩, ⟨areaIndex (4,5,8),true,(2687/20000)⟩,
   ⟨areaIndex (3,5,8),true,(48753/500000)⟩, ⟨areaIndex (2,4,5),false,(333313/500000)⟩, ⟨areaIndex (1,2,5),true,(113939/250000)⟩,
   ⟨areaIndex (1,8,9),true,(216541/1000000)⟩, ⟨areaIndex (2,5,9),true,(50789/100000)⟩, ⟨areaIndex (2,5,8),true,(2211/5000)⟩,
   ⟨areaIndex (2,4,5),true,(480023/1000000)⟩, ⟨areaIndex (2,3,4),true,(166687/500000)⟩, ⟨areaIndex (1,3,4),true,(372047/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[390, 28, 416, 30, 21, 37, 426],⟨areaIndex (0,7,8),true,(101549/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[391, 29, 417, 31, 420, 27, 403],⟨areaIndex (3,7,8),true,(104619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[391, 5, 46, 421, 418, 3, 18],⟨areaIndex (7,8,9),true,(24869/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[357, 6, 11, 29, 8, 423],⟨areaIndex (1,5,8),true,(49043/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 27, 414, 416, 402, 436, 28],⟨areaIndex (0,3,7),false,(591189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 28, 415, 417, 18, 10],⟨areaIndex (1,2,7),true,(16721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 29, 416, 418, 16, 44],⟨areaIndex (2,3,7),true,(144783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[11, 30, 417, 419, 38, 14],⟨areaIndex (2,7,9),true,(105677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[12, 31, 418, 420, 12],⟨areaIndex (4,5,7),false,(240313/500000)⟩⟩, .regular ⟨.polynomial 30,[417, 7],⟨areaIndex (0,2,3),true,(704469/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[418, 8],⟨areaIndex (2,3,5),true,(704469/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 30, 4],⟨areaIndex (1,2,3),true,(14263/31250)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(14263/31250)⟩, ⟨areaIndex (2,3,5),true,(704469/1000000)⟩, ⟨areaIndex (0,2,3),true,(704469/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(240313/500000)⟩, ⟨areaIndex (2,7,9),true,(105677/1000000)⟩, ⟨areaIndex (2,3,7),true,(144783/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(16721/125000)⟩, ⟨areaIndex (0,3,7),false,(591189/1000000)⟩, ⟨areaIndex (1,5,8),true,(49043/125000)⟩,
   ⟨areaIndex (7,8,9),true,(24869/200000)⟩, ⟨areaIndex (3,7,8),true,(104619/1000000)⟩, ⟨areaIndex (0,7,8),true,(101549/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 54,[6, 32, 424],⟨areaIndex (1,2,4),true,(125927/250000)⟩⟩, .regular ⟨.polynomial 55,[7, 429, 5],⟨areaIndex (1,2,9),true,(66489/200000)⟩⟩,
   .regular ⟨.polynomial 60,[424, 6, 30],⟨areaIndex (2,5,9),true,(50819/100000)⟩⟩, .regular ⟨.polynomial 34,[420, 13, 415],⟨areaIndex (3,4,7),true,(290619/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 14, 38],⟨areaIndex (3,5,7),true,(18333/40000)⟩⟩, .regular ⟨.polynomial 56,[4, 430, 3, 27, 409],⟨areaIndex (2,4,9),true,(250853/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 428, 23, 430, 22],⟨areaIndex (1,2,7),true,(133853/1000000)⟩⟩, .regular ⟨.polynomial 6,[29, 429, 8, 431, 23],⟨areaIndex (2,3,7),true,(144787/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[432, 5, 2, 430, 24],⟨areaIndex (2,7,9),true,(26473/250000)⟩⟩, .regular ⟨.polynomial 37,[36, 434, 450, 9, 419],⟨areaIndex (1,3,9),true,(39387/200000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 20, 452, 2, 17],⟨areaIndex (2,3,8),true,(147441/1000000)⟩⟩, .regular ⟨.polynomial 40,[462, 32, 451, 28, 411],⟨areaIndex (0,2,5),true,(24323/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(24323/200000)⟩, ⟨areaIndex (2,3,8),true,(147441/1000000)⟩, ⟨areaIndex (1,3,9),true,(39387/200000)⟩,
   ⟨areaIndex (2,7,9),true,(26473/250000)⟩, ⟨areaIndex (2,3,7),true,(144787/1000000)⟩, ⟨areaIndex (1,2,7),true,(133853/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(250853/1000000)⟩, ⟨areaIndex (3,5,7),true,(18333/40000)⟩, ⟨areaIndex (3,4,7),true,(290619/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(50819/100000)⟩, ⟨areaIndex (1,2,9),true,(66489/200000)⟩, ⟨areaIndex (1,2,4),true,(125927/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 41,[0, 430, 452, 13, 28],⟨areaIndex (0,3,5),true,(23049/200000)⟩⟩, .regular ⟨.polynomial 64,[437, 8, 435, 9, 16],⟨areaIndex (2,3,7),true,(72459/500000)⟩⟩,
   .regular ⟨.polynomial 63,[35, 45, 436, 37, 438, 446, 418],⟨areaIndex (4,5,7),true,(295083/1000000)⟩⟩, .regular ⟨.polynomial 16,[437, 33, 435, 444, 35, 443, 417],⟨areaIndex (5,7,8),true,(32079/125000)⟩⟩,
   .regular ⟨.polynomial 44,[43, 36, 447, 4, 458, 33, 382],⟨areaIndex (0,1,8),true,(290277/1000000)⟩⟩, .regular ⟨.polynomial 45,[40, 439, 13, 34, 48, 38, 383],⟨areaIndex (1,4,7),true,(139157/500000)⟩⟩,
   .regular ⟨.polynomial 46,[31, 35, 446, 19, 8, 440, 414],⟨areaIndex (1,3,7),true,(4457/25000)⟩⟩, .regular ⟨.polynomial 47,[28, 36, 37, 441, 447, 39, 415],⟨areaIndex (1,7,8),true,(75689/500000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 34, 452, 443, 37, 437, 386],⟨areaIndex (1,4,8),true,(46637/250000)⟩⟩, .regular ⟨.polynomial 18,[22, 449, 453, 12, 38, 34, 425],⟨areaIndex (5,7,9),true,(310479/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 464, 453],⟨areaIndex (0,1,3),true,(476277/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 4, 9],⟨areaIndex (1,2,3),true,(457051/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(457051/1000000)⟩, ⟨areaIndex (0,1,3),true,(476277/1000000)⟩, ⟨areaIndex (5,7,9),true,(310479/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(46637/250000)⟩, ⟨areaIndex (1,7,8),true,(75689/500000)⟩, ⟨areaIndex (1,3,7),true,(4457/25000)⟩,
   ⟨areaIndex (1,4,7),true,(139157/500000)⟩, ⟨areaIndex (0,1,8),true,(290277/1000000)⟩, ⟨areaIndex (5,7,8),true,(32079/125000)⟩,
   ⟨areaIndex (4,5,7),true,(295083/1000000)⟩, ⟨areaIndex (2,3,7),true,(72459/500000)⟩, ⟨areaIndex (0,3,5),true,(23049/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 49,[17, 6, 448],⟨areaIndex (1,2,4),true,(505167/1000000)⟩⟩, .regular ⟨.polynomial 50,[18, 5, 445],⟨areaIndex (1,2,8),true,(378231/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[457, 5, 443],⟨areaIndex (1,3,4),true,(93137/250000)⟩⟩, .regular ⟨.polynomial 22,[16, 450, 444],⟨areaIndex (2,3,4),true,(333441/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[452, 450, 13],⟨areaIndex (2,4,5),true,(481083/1000000)⟩⟩, .regular ⟨.polynomial 24,[451, 449, 13],⟨areaIndex (2,5,8),true,(55329/125000)⟩⟩,
   .regular ⟨.polynomial 52,[452, 21, 8],⟨areaIndex (2,5,9),true,(509371/1000000)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [5, 433] ⟨areaIndex (1,8,9),true,(54331/250000)⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(457051/1000000)⟩⟩, .regular ⟨.polynomial 28,[34],⟨areaIndex (3,4,5),false,(295531/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(666559/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(518917/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(518917/1000000)⟩, ⟨areaIndex (2,4,5),false,(666559/1000000)⟩, ⟨areaIndex (3,4,5),false,(295531/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(457051/1000000)⟩, ⟨areaIndex (1,8,9),true,(54331/250000)⟩, ⟨areaIndex (2,5,9),true,(509371/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(55329/125000)⟩, ⟨areaIndex (2,4,5),true,(481083/1000000)⟩, ⟨areaIndex (2,3,4),true,(333441/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(93137/250000)⟩, ⟨areaIndex (1,2,8),true,(378231/1000000)⟩, ⟨areaIndex (1,2,4),true,(505167/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[447, 467, 478, 19, 23, 468],⟨areaIndex (3,5,8),true,(97517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[49, 457, 48, 483, 478, 462, 451],⟨areaIndex (3,7,9),true,(120821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[45, 48, 49, 480, 40, 24],⟨areaIndex (2,3,8),true,(73731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[441, 30, 467, 32, 470, 0, 453],⟨areaIndex (3,7,8),true,(52319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[441, 3, 48, 471, 468, 2, 18],⟨areaIndex (7,8,9),true,(6223/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[6, 26, 463, 465, 451, 485, 28],⟨areaIndex (0,3,7),false,(591149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 27, 464, 466, 17, 9],⟨areaIndex (1,2,7),true,(134251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[8, 28, 465, 467, 37, 12],⟨areaIndex (2,7,9),true,(26517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 29, 466, 468, 8, 10],⟨areaIndex (3,4,7),false,(8307/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 30, 467, 469, 10],⟨areaIndex (4,5,7),false,(480559/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[466, 6],⟨areaIndex (0,2,3),true,(88061/125000)⟩⟩, .regular ⟨.polynomial 62,[467, 7],⟨areaIndex (2,3,5),true,(88061/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(88061/125000)⟩, ⟨areaIndex (0,2,3),true,(88061/125000)⟩, ⟨areaIndex (4,5,7),false,(480559/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(8307/20000)⟩, ⟨areaIndex (2,7,9),true,(26517/250000)⟩, ⟨areaIndex (1,2,7),true,(134251/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(591149/1000000)⟩, ⟨areaIndex (7,8,9),true,(6223/50000)⟩, ⟨areaIndex (3,7,8),true,(52319/500000)⟩,
   ⟨areaIndex (2,3,8),true,(73731/500000)⟩, ⟨areaIndex (3,7,9),true,(120821/1000000)⟩, ⟨areaIndex (3,5,8),true,(97517/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 31,[5, 29, 34],⟨areaIndex (1,2,3),true,(457449/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 31, 473],⟨areaIndex (1,2,4),true,(101113/200000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 478, 6],⟨areaIndex (1,2,9),true,(333319/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 474, 468],⟨areaIndex (2,3,4),true,(166731/500000)⟩⟩,
   .regular ⟨.polynomial 60,[474, 8, 30],⟨areaIndex (2,5,9),true,(509547/1000000)⟩⟩, .regular ⟨.polynomial 34,[470, 13, 465],⟨areaIndex (3,4,7),true,(145319/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 14, 38],⟨areaIndex (3,5,7),true,(458787/1000000)⟩⟩, .regular ⟨.polynomial 56,[5, 480, 4, 3, 459],⟨areaIndex (2,4,9),true,(125819/500000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 478, 23, 480, 21],⟨areaIndex (1,2,7),true,(67153/500000)⟩⟩, .regular ⟨.polynomial 58,[481, 4, 1, 479, 22],⟨areaIndex (2,7,9),true,(53101/500000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 483, 499, 9, 468],⟨areaIndex (1,3,9),true,(197513/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 19, 501, 45, 17],⟨areaIndex (2,3,8),true,(73749/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(73749/500000)⟩, ⟨areaIndex (1,3,9),true,(197513/1000000)⟩, ⟨areaIndex (2,7,9),true,(53101/500000)⟩,
   ⟨areaIndex (1,2,7),true,(67153/500000)⟩, ⟨areaIndex (2,4,9),true,(125819/500000)⟩, ⟨areaIndex (3,5,7),true,(458787/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(145319/500000)⟩, ⟨areaIndex (2,5,9),true,(509547/1000000)⟩, ⟨areaIndex (2,3,4),true,(166731/500000)⟩,
   ⟨areaIndex (1,2,9),true,(333319/1000000)⟩, ⟨areaIndex (1,2,4),true,(101113/200000)⟩, ⟨areaIndex (1,2,3),true,(457449/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 40,[511, 31, 500, 27, 460],⟨areaIndex (0,2,5),true,(121921/1000000)⟩⟩, .regular ⟨.polynomial 64,[485, 6, 483, 7, 15],⟨areaIndex (2,3,7),true,(18129/125000)⟩⟩,
   .regular ⟨.polynomial 63,[33, 43, 484, 35, 486, 494, 466],⟨areaIndex (4,5,7),true,(11831/40000)⟩⟩, .regular ⟨.polynomial 16,[485, 31, 483, 492, 33, 491, 465],⟨areaIndex (5,7,8),true,(64223/250000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 34, 495, 3, 506, 31, 430],⟨areaIndex (0,1,8),true,(72949/250000)⟩⟩, .regular ⟨.polynomial 45,[38, 487, 11, 32, 46, 36, 431],⟨areaIndex (1,4,7),true,(139609/500000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 33, 494, 18, 7, 488, 462],⟨areaIndex (1,3,7),true,(44639/250000)⟩⟩, .regular ⟨.polynomial 47,[26, 34, 35, 489, 495, 37, 463],⟨areaIndex (1,7,8),true,(75899/500000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 510, 499],⟨areaIndex (0,1,3),true,(119449/250000)⟩⟩, .regular ⟨.polynomial 21,[12, 2, 7],⟨areaIndex (1,2,3),true,(228947/500000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 4, 494],⟨areaIndex (1,2,4),true,(126631/250000)⟩⟩, .regular ⟨.polynomial 49,[474, 14, 495],⟨areaIndex (1,4,7),false,(465691/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(465691/1000000)⟩, ⟨areaIndex (1,2,4),true,(126631/250000)⟩, ⟨areaIndex (1,2,3),true,(228947/500000)⟩,
   ⟨areaIndex (0,1,3),true,(119449/250000)⟩, ⟨areaIndex (1,7,8),true,(75899/500000)⟩, ⟨areaIndex (1,3,7),true,(44639/250000)⟩,
   ⟨areaIndex (1,4,7),true,(139609/500000)⟩, ⟨areaIndex (0,1,8),true,(72949/250000)⟩, ⟨areaIndex (5,7,8),true,(64223/250000)⟩,
   ⟨areaIndex (4,5,7),true,(11831/40000)⟩, ⟨areaIndex (2,3,7),true,(18129/125000)⟩, ⟨areaIndex (0,2,5),true,(121921/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 50,[15, 4, 492],⟨areaIndex (1,2,8),true,(11847/31250)⟩⟩, .regular ⟨.polynomial 65,[16, 501, 15],⟨areaIndex (1,2,9),true,(83377/250000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 2, 29],⟨areaIndex (1,3,4),false,(140497/200000)⟩⟩, .regular ⟨.polynomial 22,[15, 498, 492],⟨areaIndex (2,3,4),true,(166749/500000)⟩⟩,
   .regular ⟨.polynomial 23,[500, 498, 13],⟨areaIndex (2,4,5),true,(19271/40000)⟩⟩, .regular ⟨.polynomial 24,[499, 497, 13],⟨areaIndex (2,5,8),true,(110723/250000)⟩⟩,
   .regular ⟨.polynomial 27,[8],⟨areaIndex (1,2,5),true,(228947/500000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,5),false,(333251/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,3,4),false,(20729/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[1, 18, 503, 505, 10, 2],⟨areaIndex (1,2,7),true,(134569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[2, 19, 504, 506, 448, 500],⟨areaIndex (3,5,7),false,(160227/250000)⟩⟩, .support 67 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (20164/15625)⟩ [14, 488] ⟨areaIndex (0,1,9),true,(303691/1000000)⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(303691/1000000)⟩, ⟨areaIndex (3,5,7),false,(160227/250000)⟩, ⟨areaIndex (1,2,7),true,(134569/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(20729/40000)⟩, ⟨areaIndex (2,4,5),false,(333251/500000)⟩, ⟨areaIndex (1,2,5),true,(228947/500000)⟩,
   ⟨areaIndex (2,5,8),true,(110723/250000)⟩, ⟨areaIndex (2,4,5),true,(19271/40000)⟩, ⟨areaIndex (2,3,4),true,(166749/500000)⟩,
   ⟨areaIndex (1,3,4),false,(140497/200000)⟩, ⟨areaIndex (1,2,9),true,(83377/250000)⟩, ⟨areaIndex (1,2,8),true,(11847/31250)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(119449/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(303691/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(134569/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(11847/31250)⟩, ⟨areaIndex (1,2,9),true,(83377/250000)⟩, ⟨areaIndex (1,3,4),false,(140497/200000)⟩,
   ⟨areaIndex (1,3,7),true,(44639/250000)⟩, ⟨areaIndex (1,3,9),true,(197513/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(166749/500000)⟩, ⟨areaIndex (2,3,4),false,(20729/40000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(110723/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(145319/500000)⟩, ⟨areaIndex (3,5,7),false,(160227/250000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmpStage1
