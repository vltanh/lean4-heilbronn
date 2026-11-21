module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(72207/125000)), ((25601/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((334831/1000000),(135963/200000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105469/200000),(907/1000)), ((36901/100000),(159251/200000)), ((123501/1000000),(93697/200000)), ((486017/1000000),(863199/1000000)), ((71/100),(1)), ((119863/1000000),(66013/125000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(550549131153/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(6302373813/7812500000)⟩,
   ⟨areaIndex (2,4,9),false,(15746956441/25000000000)⟩, ⟨areaIndex (2,3,9),false,(29044568163/62500000000)⟩, ⟨areaIndex (2,3,5),false,(60119107/62500000)⟩,
   ⟨areaIndex (2,3,4),false,(131642799/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(390496435619/500000000000)⟩, ⟨areaIndex (0,2,9),false,(62725222251/125000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(19750676197/125000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(334831/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (0,5,9),true,(36058273/100000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(8543759231/25000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(57086237/200000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(3485285921/31250000000)⟩,
   ⟨areaIndex (0,2,7),true,(165263751287/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(13001800663/62500000000)⟩, ⟨areaIndex (0,2,4),true,(38673179/100000000)⟩,
   ⟨areaIndex (0,2,3),true,(7535972401/31250000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (550549131153/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (6302373813/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (15746956441/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (29044568163/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (60119107/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (131642799/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (390496435619/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (62725222251/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (835827777/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (19750676197/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (334831/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (36058273/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (8543759231/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (57086237/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (3485285921/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (165263751287/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (13001800663/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (38673179/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7535972401/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,4,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 4 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 4 2 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 9 0 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,5,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,5,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,3,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,5,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,8,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 0 2 4 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 8 0 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,5,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((-1),[(0,2,4),(0,4,7)]), ((-1023/1000),[(0,2,4)]), ((1023/1000),[(0,2,7)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (2,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,5) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,0,3,5,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 4 2 3 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 8 9 0 3 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,3,5,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,3,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hbox hs,
   clause51_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 38, 25],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 33, 17],⟨areaIndex (2,8,9),false,(19397/31250)⟩⟩,
   .regular ⟨.polynomial 2,[3, 30, 20],⟨areaIndex (3,7,9),false,(7291/20000)⟩⟩, .regular ⟨.polynomial 3,[54, 30, 48, 38, 9],⟨areaIndex (0,3,9),true,(71273/500000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 30, 47, 40, 15],⟨areaIndex (2,3,7),true,(98813/1000000)⟩⟩, .regular ⟨.polynomial 5,[49, 29, 48, 30, 4],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 33, 41, 35, 12],⟨areaIndex (3,5,9),true,(76827/250000)⟩⟩, .regular ⟨.polynomial 7,[52, 25, 46, 35, 8],⟨areaIndex (0,4,7),true,(13243/125000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 24, 40, 1, 10],⟨areaIndex (3,5,8),true,(57717/500000)⟩⟩, .regular ⟨.polynomial 9,[29, 5, 25, 54, 28, 51, 20],⟨areaIndex (4,8,9),true,(95309/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 50, 27, 60, 42, 2, 19],⟨areaIndex (2,7,8),true,(119943/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 50, 27, 61, 42, 51, 20],⟨areaIndex (2,8,9),true,(31319/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(31319/200000)⟩, ⟨areaIndex (2,7,8),true,(119943/1000000)⟩, ⟨areaIndex (4,8,9),true,(95309/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(57717/500000)⟩, ⟨areaIndex (0,4,7),true,(13243/125000)⟩, ⟨areaIndex (3,5,9),true,(76827/250000)⟩,
   ⟨areaIndex (3,5,7),true,(105441/1000000)⟩, ⟨areaIndex (2,3,7),true,(98813/1000000)⟩, ⟨areaIndex (0,3,9),true,(71273/500000)⟩,
   ⟨areaIndex (3,7,9),false,(7291/20000)⟩, ⟨areaIndex (2,8,9),false,(19397/31250)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 43, 34, 61, 8, 44, 17],⟨areaIndex (0,8,9),true,(38761/250000)⟩⟩, .regular ⟨.polynomial 13,[63, 4, 53, 49, 60, 42, 24],⟨areaIndex (2,4,8),true,(67919/500000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 32, 45, 42, 49, 35, 14],⟨areaIndex (2,4,7),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 15,[58, 5, 39, 54, 57, 33, 16],⟨areaIndex (0,7,8),true,(60479/500000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 46, 50, 39, 52, 34, 22],⟨areaIndex (5,7,9),true,(31701/200000)⟩⟩, .regular ⟨.polynomial 17,[28, 55, 8],⟨areaIndex (0,3,8),false,(671703/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 2, 42],⟨areaIndex (0,3,8),true,(153479/500000)⟩⟩, .regular ⟨.polynomial 19,[57, 3, 36],⟨areaIndex (0,5,7),true,(153479/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 5, 48],⟨areaIndex (2,3,4),true,(78397/250000)⟩⟩, .regular ⟨.polynomial 21,[53, 10, 38],⟨areaIndex (2,5,7),true,(305943/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 10, 38],⟨areaIndex (2,5,9),true,(68519/200000)⟩⟩, .regular ⟨.polynomial 23,[17, 46, 6],⟨areaIndex (3,5,9),true,(178473/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(178473/500000)⟩, ⟨areaIndex (2,5,9),true,(68519/200000)⟩, ⟨areaIndex (2,5,7),true,(305943/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(78397/250000)⟩, ⟨areaIndex (0,5,7),true,(153479/500000)⟩, ⟨areaIndex (0,3,8),true,(153479/500000)⟩,
   ⟨areaIndex (0,3,8),false,(671703/1000000)⟩, ⟨areaIndex (5,7,9),true,(31701/200000)⟩, ⟨areaIndex (0,7,8),true,(60479/500000)⟩,
   ⟨areaIndex (2,4,7),true,(4871/40000)⟩, ⟨areaIndex (2,4,8),true,(67919/500000)⟩, ⟨areaIndex (0,8,9),true,(38761/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[53],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 25,[66],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 26,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(171603/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[39, 22, 8, 71, 79, 64],⟨areaIndex (2,3,7),true,(102221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[40, 23, 9, 72, 75, 64, 6],⟨areaIndex (2,7,9),true,(119373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[41, 21, 68, 11, 76, 65, 7],⟨areaIndex (2,8,9),true,(180049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[13, 55, 15, 74, 43, 71],⟨areaIndex (0,4,7),false,(275927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[14, 56, 16, 75, 76, 23],⟨areaIndex (3,5,7),true,(112069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[42, 53, 71, 73, 84, 12, 69],⟨areaIndex (2,3,8),true,(322797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[43, 54, 72, 74, 82, 19, 12],⟨areaIndex (2,7,8),true,(3929/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 26, 67, 1, 8],⟨areaIndex (2,3,8),false,(349283/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(349283/500000)⟩, ⟨areaIndex (2,7,8),true,(3929/25000)⟩, ⟨areaIndex (2,3,8),true,(322797/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(112069/1000000)⟩, ⟨areaIndex (0,4,7),false,(275927/500000)⟩, ⟨areaIndex (2,8,9),true,(180049/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(119373/1000000)⟩, ⟨areaIndex (2,3,7),true,(102221/1000000)⟩, ⟨areaIndex (2,4,5),false,(171603/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 60, 1, 7, 70, 65, 56],⟨areaIndex (4,5,7),true,(62597/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 57, 69, 23, 7, 55, 20],⟨areaIndex (7,8,9),true,(3423/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,2, true⟩,[40, 54, 7, 70, 52, 51],⟨areaIndex (0,2,8),false,(654859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[41, 55, 8, 71, 90, 50, 35],⟨areaIndex (0,3,8),false,(158243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[42, 56, 9, 72, 86, 47],⟨areaIndex (0,8,9),false,(133297/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[43, 57, 10, 73, 14, 76],⟨areaIndex (2,3,8),false,(343577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[44, 58, 11, 74, 21, 71, 69],⟨areaIndex (3,4,8),true,(139873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[45, 59, 12, 75, 79, 19],⟨areaIndex (3,5,8),true,(121157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[46, 60, 13, 76, 48, 19],⟨areaIndex (3,8,9),false,(659223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[46, 63, 68, 73, 96, 95, 91],⟨areaIndex (0,2,7),true,(167643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[47, 64, 69, 74, 90, 87, 83],⟨areaIndex (0,5,7),true,(362883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[48, 65, 70, 75, 28, 87, 34],⟨areaIndex (0,7,8),true,(69811/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(69811/500000)⟩, ⟨areaIndex (0,5,7),true,(362883/1000000)⟩, ⟨areaIndex (0,2,7),true,(167643/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(659223/1000000)⟩, ⟨areaIndex (3,5,8),true,(121157/1000000)⟩, ⟨areaIndex (3,4,8),true,(139873/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(343577/500000)⟩, ⟨areaIndex (0,8,9),false,(133297/200000)⟩, ⟨areaIndex (0,3,8),false,(158243/250000)⟩,
   ⟨areaIndex (0,2,8),false,(654859/1000000)⟩, ⟨areaIndex (7,8,9),true,(3423/31250)⟩, ⟨areaIndex (4,5,7),true,(62597/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[49, 66, 71, 76, 84, 82, 25],⟨areaIndex (2,5,7),true,(198407/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[50, 67, 72, 77, 15, 35, 18],⟨areaIndex (2,7,8),true,(174887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[51, 68, 73, 78, 6, 70, 66],⟨areaIndex (5,7,8),true,(24439/250000)⟩⟩, .regular ⟨.polynomial 28,[75, 0],⟨areaIndex (0,3,5),true,(348803/500000)⟩⟩,
   .regular ⟨.polynomial 29,[76, 1],⟨areaIndex (2,3,5),true,(348803/500000)⟩⟩, .regular ⟨.polynomial 30,[96, 5, 77],⟨areaIndex (0,3,8),true,(162811/500000)⟩⟩,
   .regular ⟨.polynomial 1,[86, 23, 70],⟨areaIndex (2,5,9),true,(366049/1000000)⟩⟩, .regular ⟨.polynomial 31,[22, 78, 38],⟨areaIndex (3,5,9),true,(181787/500000)⟩⟩,
   .regular ⟨.polynomial 32,[80, 79, 18],⟨areaIndex (3,8,9),true,(18471/62500)⟩⟩, .regular ⟨.polynomial 4,[108, 24, 100, 4, 68],⟨areaIndex (2,3,7),true,(52209/500000)⟩⟩,
   .regular ⟨.polynomial 33,[109, 2, 6, 93, 31],⟨areaIndex (0,3,9),true,(33639/200000)⟩⟩, .regular ⟨.polynomial 5,[7, 83, 102, 15, 19],⟨areaIndex (3,5,7),true,(120297/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(120297/1000000)⟩, ⟨areaIndex (0,3,9),true,(33639/200000)⟩, ⟨areaIndex (2,3,7),true,(52209/500000)⟩,
   ⟨areaIndex (3,8,9),true,(18471/62500)⟩, ⟨areaIndex (3,5,9),true,(181787/500000)⟩, ⟨areaIndex (2,5,9),true,(366049/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(162811/500000)⟩, ⟨areaIndex (2,3,5),true,(348803/500000)⟩, ⟨areaIndex (0,3,5),true,(348803/500000)⟩,
   ⟨areaIndex (5,7,8),true,(24439/250000)⟩, ⟨areaIndex (2,7,8),true,(174887/1000000)⟩, ⟨areaIndex (2,5,7),true,(198407/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[34, 16, 8, 92, 33],⟨areaIndex (0,5,8),true,(54399/500000)⟩⟩, .regular ⟨.polynomial 8,[8, 77, 93, 5, 63],⟨areaIndex (3,5,8),true,(122337/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 7, 5, 36, 3, 94, 35],⟨areaIndex (0,8,9),true,(23957/100000)⟩⟩, .regular ⟨.polynomial 35,[113, 3, 48, 11, 17, 92, 36],⟨areaIndex (0,4,7),true,(162143/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 82, 9, 92, 99, 27, 39],⟨areaIndex (2,4,7),true,(70231/500000)⟩⟩, .regular ⟨.polynomial 36,[116, 85, 12, 105, 39, 22, 76],⟨areaIndex (2,4,8),true,(143533/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[117, 49, 14, 36, 40, 89, 39],⟨areaIndex (0,7,9),true,(40641/250000)⟩⟩, .regular ⟨.polynomial 16,[96, 37, 101, 90, 14, 85, 73],⟨areaIndex (5,7,9),true,(8137/50000)⟩⟩,
   .regular ⟨.polynomial 38,[111, 4, 96],⟨areaIndex (0,3,4),true,(348143/1000000)⟩⟩, .regular ⟨.polynomial 39,[109, 8, 89],⟨areaIndex (0,4,5),true,(147399/500000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 7, 86],⟨areaIndex (0,5,9),true,(55171/125000)⟩⟩, .regular ⟨.polynomial 41,[13, 21, 95],⟨areaIndex (2,3,8),true,(74461/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(74461/200000)⟩, ⟨areaIndex (0,5,9),true,(55171/125000)⟩, ⟨areaIndex (0,4,5),true,(147399/500000)⟩,
   ⟨areaIndex (0,3,4),true,(348143/1000000)⟩, ⟨areaIndex (5,7,9),true,(8137/50000)⟩, ⟨areaIndex (0,7,9),true,(40641/250000)⟩,
   ⟨areaIndex (2,4,8),true,(143533/1000000)⟩, ⟨areaIndex (2,4,7),true,(70231/500000)⟩, ⟨areaIndex (0,4,7),true,(162143/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(23957/100000)⟩, ⟨areaIndex (3,5,8),true,(122337/1000000)⟩, ⟨areaIndex (0,5,8),true,(54399/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[12, 95, 4],⟨areaIndex (3,5,9),true,(376037/1000000)⟩⟩, .support 42 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [123, 41] ⟨areaIndex (0,2,7),true,(17811/100000)⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(147399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[86, 15, 28, 118, 126, 22],⟨areaIndex (2,3,7),true,(106673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[87, 16, 29, 119, 1, 49],⟨areaIndex (2,5,7),false,(6469/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[88, 17, 30, 120, 123, 112, 22],⟨areaIndex (2,7,9),true,(121851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[89, 16, 17, 24, 124, 113, 23],⟨areaIndex (2,8,9),true,(194019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[39, 103, 31, 122, 94, 40],⟨areaIndex (0,2,7),false,(343217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[40, 104, 32, 123, 92, 120],⟨areaIndex (0,4,7),false,(537833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[41, 105, 33, 124, 29, 19],⟨areaIndex (3,5,7),true,(12047/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[91, 102, 21, 122, 8, 17, 33],⟨areaIndex (2,7,8),true,(186159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[92, 103, 22, 123, 16, 101, 15],⟨areaIndex (7,8,9),true,(28663/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(28663/250000)⟩, ⟨areaIndex (2,7,8),true,(186159/1000000)⟩, ⟨areaIndex (3,5,7),true,(12047/100000)⟩,
   ⟨areaIndex (0,4,7),false,(537833/1000000)⟩, ⟨areaIndex (0,2,7),false,(343217/500000)⟩, ⟨areaIndex (2,8,9),true,(194019/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(121851/1000000)⟩, ⟨areaIndex (2,5,7),false,(6469/10000)⟩, ⟨areaIndex (2,3,7),true,(106673/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(147399/500000)⟩, ⟨areaIndex (0,2,7),true,(17811/100000)⟩, ⟨areaIndex (3,5,9),true,(376037/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[91, 100, 21, 23, 15, 113, 111],⟨areaIndex (3,4,8),true,(17869/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[43, 109, 2, 9, 119, 114, 105],⟨areaIndex (4,5,7),true,(125729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[9, 35, 3, 118, 100, 6],⟨areaIndex (0,2,8),false,(129159/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[89, 103, 8, 119, 138, 98, 28],⟨areaIndex (0,3,8),false,(126003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[90, 104, 9, 120, 35, 15],⟨areaIndex (3,5,8),true,(123773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[90, 107, 112, 117, 37, 19, 18],⟨areaIndex (0,5,7),true,(969/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[91, 108, 113, 118, 36, 130, 27],⟨areaIndex (0,7,8),true,(157053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[92, 109, 114, 119, 19, 25, 12],⟨areaIndex (2,7,8),true,(38141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[93, 110, 115, 120, 3, 112, 108],⟨areaIndex (5,7,8),true,(49099/500000)⟩⟩, .regular ⟨.polynomial 28,[117, 0],⟨areaIndex (0,3,5),true,(10907/15625)⟩⟩,
   .regular ⟨.polynomial 29,[118, 1],⟨areaIndex (2,3,5),true,(10907/15625)⟩⟩, .regular ⟨.polynomial 30,[138, 4, 119],⟨areaIndex (0,3,8),true,(343053/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(343053/1000000)⟩, ⟨areaIndex (2,3,5),true,(10907/15625)⟩, ⟨areaIndex (0,3,5),true,(10907/15625)⟩,
   ⟨areaIndex (5,7,8),true,(49099/500000)⟩, ⟨areaIndex (2,7,8),true,(38141/200000)⟩, ⟨areaIndex (0,7,8),true,(157053/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(969/2500)⟩, ⟨areaIndex (3,5,8),true,(123773/1000000)⟩, ⟨areaIndex (0,3,8),false,(126003/200000)⟩,
   ⟨areaIndex (0,2,8),false,(129159/200000)⟩, ⟨areaIndex (4,5,7),true,(125729/1000000)⟩, ⟨areaIndex (3,4,8),true,(17869/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 1,[128, 17, 112],⟨areaIndex (2,5,9),true,(380019/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 120, 29],⟨areaIndex (3,5,9),true,(37621/100000)⟩⟩,
   .regular ⟨.polynomial 32,[122, 121, 14],⟨areaIndex (3,8,9),true,(75163/250000)⟩⟩, .regular ⟨.polynomial 4,[150, 17, 142, 4, 110],⟨areaIndex (2,3,7),true,(106767/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[151, 2, 6, 135, 73],⟨areaIndex (0,3,9),true,(429/2500)⟩⟩, .regular ⟨.polynomial 5,[7, 125, 144, 12, 13],⟨areaIndex (3,5,7),true,(121313/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[27, 13, 8, 134, 75],⟨areaIndex (0,5,8),true,(27951/250000)⟩⟩, .regular ⟨.polynomial 8,[8, 119, 135, 5, 105],⟨areaIndex (3,5,8),true,(30961/250000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 7, 5, 29, 3, 136, 77],⟨areaIndex (0,8,9),true,(32381/125000)⟩⟩, .regular ⟨.polynomial 35,[155, 3, 40, 11, 31, 134, 78],⟨areaIndex (0,4,7),true,(178091/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 124, 9, 134, 141, 20, 81],⟨areaIndex (2,4,7),true,(35557/250000)⟩⟩, .regular ⟨.polynomial 36,[158, 127, 12, 147, 32, 22, 118],⟨areaIndex (2,4,8),true,(147121/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(147121/1000000)⟩, ⟨areaIndex (2,4,7),true,(35557/250000)⟩, ⟨areaIndex (0,4,7),true,(178091/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(32381/125000)⟩, ⟨areaIndex (3,5,8),true,(30961/250000)⟩, ⟨areaIndex (0,5,8),true,(27951/250000)⟩,
   ⟨areaIndex (3,5,7),true,(121313/1000000)⟩, ⟨areaIndex (0,3,9),true,(429/2500)⟩, ⟨areaIndex (2,3,7),true,(106767/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(75163/250000)⟩, ⟨areaIndex (3,5,9),true,(37621/100000)⟩, ⟨areaIndex (2,5,9),true,(380019/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[159, 40, 14, 30, 33, 131, 81],⟨areaIndex (0,7,9),true,(6691/40000)⟩⟩, .regular ⟨.polynomial 16,[138, 31, 143, 132, 14, 127, 115],⟨areaIndex (5,7,9),true,(163153/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[153, 4, 138],⟨areaIndex (0,3,4),true,(364091/1000000)⟩⟩, .regular ⟨.polynomial 39,[151, 8, 131],⟨areaIndex (0,4,5),true,(74451/250000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 7, 128],⟨areaIndex (0,5,9),true,(115963/250000)⟩⟩, .regular ⟨.polynomial 41,[13, 21, 137],⟨areaIndex (2,3,8),true,(48809/125000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 137, 4],⟨areaIndex (3,5,9),true,(188733/500000)⟩⟩, .support 42 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [165, 34] ⟨areaIndex (0,2,7),true,(183411/1000000)⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(74451/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[128, 15, 27, 160, 0, 90],⟨areaIndex (2,5,7),false,(645099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[129, 16, 28, 161, 164, 153, 21],⟨areaIndex (2,7,9),true,(123327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[130, 15, 16, 23, 165, 154, 22],⟨areaIndex (2,8,9),true,(25609/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(25609/125000)⟩, ⟨areaIndex (2,7,9),true,(123327/1000000)⟩, ⟨areaIndex (2,5,7),false,(645099/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(74451/250000)⟩, ⟨areaIndex (0,2,7),true,(183411/1000000)⟩, ⟨areaIndex (3,5,9),true,(188733/500000)⟩,
   ⟨areaIndex (2,3,8),true,(48809/125000)⟩, ⟨areaIndex (0,5,9),true,(115963/250000)⟩, ⟨areaIndex (0,4,5),true,(74451/250000)⟩,
   ⟨areaIndex (0,3,4),true,(364091/1000000)⟩, ⟨areaIndex (5,7,9),true,(163153/1000000)⟩, ⟨areaIndex (0,7,9),true,(6691/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[32, 144, 29, 163, 135, 33],⟨areaIndex (0,2,7),false,(136879/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[33, 145, 30, 164, 133, 161],⟨areaIndex (0,4,7),false,(134173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[34, 146, 31, 165, 28, 18],⟨areaIndex (3,5,7),true,(30331/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[132, 143, 20, 163, 14, 141, 13],⟨areaIndex (7,8,9),true,(14431/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[131, 140, 19, 21, 13, 153, 151],⟨areaIndex (3,4,8),true,(18159/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[7, 32, 33, 157, 139, 4],⟨areaIndex (0,2,8),false,(322303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[128, 142, 6, 158, 177, 137, 25],⟨areaIndex (0,3,8),false,(629623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[129, 143, 7, 159, 32, 12],⟨areaIndex (3,5,8),true,(123989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[129, 146, 151, 156, 34, 16, 15],⟨areaIndex (0,5,7),true,(393463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[130, 147, 152, 157, 33, 169, 24],⟨areaIndex (0,7,8),true,(20411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[131, 148, 153, 158, 16, 22, 10],⟨areaIndex (2,7,8),true,(197983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[132, 149, 154, 159, 3, 151, 147],⟨areaIndex (5,7,8),true,(49117/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(49117/500000)⟩, ⟨areaIndex (2,7,8),true,(197983/1000000)⟩, ⟨areaIndex (0,7,8),true,(20411/125000)⟩,
   ⟨areaIndex (0,5,7),true,(393463/1000000)⟩, ⟨areaIndex (3,5,8),true,(123989/1000000)⟩, ⟨areaIndex (0,3,8),false,(629623/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(322303/500000)⟩, ⟨areaIndex (3,4,8),true,(18159/125000)⟩, ⟨areaIndex (7,8,9),true,(14431/125000)⟩,
   ⟨areaIndex (3,5,7),true,(30331/250000)⟩, ⟨areaIndex (0,4,7),false,(134173/250000)⟩, ⟨areaIndex (0,2,7),false,(136879/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[156, 0],⟨areaIndex (0,3,5),true,(174521/250000)⟩⟩, .regular ⟨.polynomial 29,[157, 1],⟨areaIndex (2,3,5),true,(174521/250000)⟩⟩,
   .regular ⟨.polynomial 30,[177, 4, 158],⟨areaIndex (0,3,8),true,(43661/125000)⟩⟩, .regular ⟨.polynomial 1,[167, 15, 151],⟨areaIndex (2,5,9),true,(48859/125000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 159, 26],⟨areaIndex (3,5,9),true,(377477/1000000)⟩⟩, .regular ⟨.polynomial 32,[161, 160, 13],⟨areaIndex (3,8,9),true,(37681/125000)⟩⟩,
   .regular ⟨.polynomial 4,[189, 15, 181, 4, 149],⟨areaIndex (2,3,7),true,(21401/200000)⟩⟩, .regular ⟨.polynomial 33,[190, 2, 6, 174, 112],⟨areaIndex (0,3,9),true,(171941/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 164, 183, 12, 13],⟨areaIndex (3,5,7),true,(60713/500000)⟩⟩, .regular ⟨.polynomial 34,[24, 13, 8, 173, 114],⟨areaIndex (0,5,8),true,(112289/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 158, 174, 5, 144],⟨areaIndex (3,5,8),true,(61997/500000)⟩⟩, .regular ⟨.polynomial 12,[8, 7, 5, 26, 3, 175, 116],⟨areaIndex (0,8,9),true,(267133/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(267133/1000000)⟩, ⟨areaIndex (3,5,8),true,(61997/500000)⟩, ⟨areaIndex (0,5,8),true,(112289/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(60713/500000)⟩, ⟨areaIndex (0,3,9),true,(171941/1000000)⟩, ⟨areaIndex (2,3,7),true,(21401/200000)⟩,
   ⟨areaIndex (3,8,9),true,(37681/125000)⟩, ⟨areaIndex (3,5,9),true,(377477/1000000)⟩, ⟨areaIndex (2,5,9),true,(48859/125000)⟩,
   ⟨areaIndex (0,3,8),true,(43661/125000)⟩, ⟨areaIndex (2,3,5),true,(174521/250000)⟩, ⟨areaIndex (0,3,5),true,(174521/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[194, 3, 37, 11, 28, 173, 117],⟨areaIndex (0,4,7),true,(11253/62500)⟩⟩, .regular ⟨.polynomial 14,[11, 163, 9, 173, 180, 59, 120],⟨areaIndex (2,4,7),true,(71757/500000)⟩⟩,
   .regular ⟨.polynomial 36,[197, 166, 12, 186, 29, 21, 157],⟨areaIndex (2,4,8),true,(74199/500000)⟩⟩, .regular ⟨.polynomial 37,[198, 37, 14, 28, 30, 170, 120],⟨areaIndex (0,7,9),true,(84417/500000)⟩⟩,
   .regular ⟨.polynomial 16,[177, 29, 182, 171, 14, 166, 154],⟨areaIndex (5,7,9),true,(163367/1000000)⟩⟩, .regular ⟨.polynomial 38,[192, 4, 177],⟨areaIndex (0,3,4),true,(11439/31250)⟩⟩,
   .regular ⟨.polynomial 39,[190, 8, 170],⟨areaIndex (0,4,5),true,(298289/1000000)⟩⟩, .regular ⟨.polynomial 40,[9, 7, 167],⟨areaIndex (0,5,9),true,(236211/500000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 21, 176],⟨areaIndex (2,3,8),true,(99497/250000)⟩⟩, .regular ⟨.polynomial 23,[12, 176, 4],⟨areaIndex (3,5,9),true,(377793/1000000)⟩⟩,
   .support 42 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [204, 32] ⟨areaIndex (0,2,7),true,(91921/500000)⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(298289/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(298289/1000000)⟩, ⟨areaIndex (0,2,7),true,(91921/500000)⟩, ⟨areaIndex (3,5,9),true,(377793/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(99497/250000)⟩, ⟨areaIndex (0,5,9),true,(236211/500000)⟩, ⟨areaIndex (0,4,5),true,(298289/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(11439/31250)⟩, ⟨areaIndex (5,7,9),true,(163367/1000000)⟩, ⟨areaIndex (0,7,9),true,(84417/500000)⟩,
   ⟨areaIndex (2,4,8),true,(74199/500000)⟩, ⟨areaIndex (2,4,7),true,(71757/500000)⟩, ⟨areaIndex (0,4,7),true,(11253/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[167, 15, 27, 199, 0, 129],⟨areaIndex (2,5,7),false,(644877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[168, 16, 28, 200, 203, 192, 21],⟨areaIndex (2,7,9),true,(62237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[169, 15, 16, 23, 204, 193, 22],⟨areaIndex (2,8,9),true,(52803/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[32, 183, 29, 202, 174, 33],⟨areaIndex (0,2,7),false,(5473/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[33, 184, 30, 203, 172, 200],⟨areaIndex (0,4,7),false,(26827/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[34, 185, 31, 204, 28, 18],⟨areaIndex (3,5,7),true,(121427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[171, 182, 20, 202, 14, 180, 13],⟨areaIndex (7,8,9),true,(28931/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[170, 179, 19, 21, 13, 192, 190],⟨areaIndex (3,4,8),true,(145581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[7, 32, 33, 196, 178, 4],⟨areaIndex (0,2,8),false,(644479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[167, 181, 6, 197, 216, 176, 25],⟨areaIndex (0,3,8),false,(629583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[168, 182, 7, 198, 32, 12],⟨areaIndex (3,5,8),true,(124031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[168, 185, 190, 195, 34, 16, 15],⟨areaIndex (0,5,7),true,(197619/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(197619/500000)⟩, ⟨areaIndex (3,5,8),true,(124031/1000000)⟩, ⟨areaIndex (0,3,8),false,(629583/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(644479/1000000)⟩, ⟨areaIndex (3,4,8),true,(145581/1000000)⟩, ⟨areaIndex (7,8,9),true,(28931/250000)⟩,
   ⟨areaIndex (3,5,7),true,(121427/1000000)⟩, ⟨areaIndex (0,4,7),false,(26827/50000)⟩, ⟨areaIndex (0,2,7),false,(5473/8000)⟩,
   ⟨areaIndex (2,8,9),true,(52803/250000)⟩, ⟨areaIndex (2,7,9),true,(62237/500000)⟩, ⟨areaIndex (2,5,7),false,(644877/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[169, 186, 191, 196, 33, 208, 24],⟨areaIndex (0,7,8),true,(165707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[170, 187, 192, 197, 16, 22, 10],⟨areaIndex (2,7,8),true,(201169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[171, 188, 193, 198, 3, 190, 186],⟨areaIndex (5,7,8),true,(98241/1000000)⟩⟩, .regular ⟨.polynomial 28,[195, 0],⟨areaIndex (0,3,5),true,(698091/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[196, 1],⟨areaIndex (2,3,5),true,(698091/1000000)⟩⟩, .regular ⟨.polynomial 30,[216, 4, 197],⟨areaIndex (0,3,8),true,(351707/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[206, 15, 190],⟨areaIndex (2,5,9),true,(99303/250000)⟩⟩, .regular ⟨.polynomial 31,[13, 198, 26],⟨areaIndex (3,5,9),true,(188897/500000)⟩⟩,
   .regular ⟨.polynomial 32,[200, 199, 13],⟨areaIndex (3,8,9),true,(75431/250000)⟩⟩, .regular ⟨.polynomial 4,[228, 15, 220, 4, 188],⟨areaIndex (2,3,7),true,(53517/500000)⟩⟩,
   .regular ⟨.polynomial 33,[229, 2, 6, 213, 151],⟨areaIndex (0,3,9),true,(86013/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 203, 222, 12, 13],⟨areaIndex (3,5,7),true,(121441/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(121441/1000000)⟩, ⟨areaIndex (0,3,9),true,(86013/500000)⟩, ⟨areaIndex (2,3,7),true,(53517/500000)⟩,
   ⟨areaIndex (3,8,9),true,(75431/250000)⟩, ⟨areaIndex (3,5,9),true,(188897/500000)⟩, ⟨areaIndex (2,5,9),true,(99303/250000)⟩,
   ⟨areaIndex (0,3,8),true,(351707/1000000)⟩, ⟨areaIndex (2,3,5),true,(698091/1000000)⟩, ⟨areaIndex (0,3,5),true,(698091/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(98241/1000000)⟩, ⟨areaIndex (2,7,8),true,(201169/1000000)⟩, ⟨areaIndex (0,7,8),true,(165707/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[24, 13, 8, 212, 153],⟨areaIndex (0,5,8),true,(112369/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 197, 213, 5, 183],⟨areaIndex (3,5,8),true,(1938/15625)⟩⟩,
   .regular ⟨.polynomial 12,[8, 7, 5, 26, 3, 214, 155],⟨areaIndex (0,8,9),true,(135447/500000)⟩⟩, .regular ⟨.polynomial 35,[233, 3, 37, 11, 28, 212, 156],⟨areaIndex (0,4,7),true,(181089/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 202, 9, 212, 219, 98, 159],⟨areaIndex (2,4,7),true,(18033/125000)⟩⟩, .regular ⟨.polynomial 36,[236, 205, 12, 225, 29, 21, 196],⟨areaIndex (2,4,8),true,(18573/125000)⟩⟩,
   .regular ⟨.polynomial 37,[237, 37, 14, 28, 30, 209, 159],⟨areaIndex (0,7,9),true,(5307/31250)⟩⟩, .regular ⟨.polynomial 16,[216, 29, 221, 210, 14, 205, 193],⟨areaIndex (5,7,9),true,(16353/100000)⟩⟩,
   .regular ⟨.polynomial 38,[231, 4, 216],⟨areaIndex (0,3,4),true,(367089/1000000)⟩⟩, .regular ⟨.polynomial 39,[229, 8, 209],⟨areaIndex (0,4,5),true,(298369/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 7, 206],⟨areaIndex (0,5,9),true,(476263/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 21, 215],⟨areaIndex (2,3,8),true,(401203/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(401203/1000000)⟩, ⟨areaIndex (0,5,9),true,(476263/1000000)⟩, ⟨areaIndex (0,4,5),true,(298369/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(367089/1000000)⟩, ⟨areaIndex (5,7,9),true,(16353/100000)⟩, ⟨areaIndex (0,7,9),true,(5307/31250)⟩,
   ⟨areaIndex (2,4,8),true,(18573/125000)⟩, ⟨areaIndex (2,4,7),true,(18033/125000)⟩, ⟨areaIndex (0,4,7),true,(181089/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(135447/500000)⟩, ⟨areaIndex (3,5,8),true,(1938/15625)⟩, ⟨areaIndex (0,5,8),true,(112369/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[12, 215, 4],⟨areaIndex (3,5,9),true,(377971/1000000)⟩⟩, .support 42 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [243, 32] ⟨areaIndex (0,2,7),true,(183899/1000000)⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(298369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[206, 15, 27, 238, 0, 168],⟨areaIndex (2,5,7),false,(322423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[207, 16, 28, 239, 242, 231, 21],⟨areaIndex (2,7,9),true,(15643/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[208, 15, 16, 23, 243, 232, 22],⟨areaIndex (2,8,9),true,(53641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[32, 222, 29, 241, 213, 33],⟨areaIndex (0,2,7),false,(684097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[33, 223, 30, 242, 211, 239],⟨areaIndex (0,4,7),false,(134131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[209, 220, 19, 240, 13, 218, 12],⟨areaIndex (7,8,9),true,(115903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[208, 217, 18, 20, 12, 230, 228],⟨areaIndex (3,4,8),true,(36427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[6, 31, 32, 234, 216, 3],⟨areaIndex (0,2,8),false,(32223/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[205, 219, 5, 235, 254, 214, 24],⟨areaIndex (0,3,8),false,(629573/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(629573/1000000)⟩, ⟨areaIndex (0,2,8),false,(32223/50000)⟩, ⟨areaIndex (3,4,8),true,(36427/250000)⟩,
   ⟨areaIndex (7,8,9),true,(115903/1000000)⟩, ⟨areaIndex (0,4,7),false,(134131/250000)⟩, ⟨areaIndex (0,2,7),false,(684097/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(53641/250000)⟩, ⟨areaIndex (2,7,9),true,(15643/125000)⟩, ⟨areaIndex (2,5,7),false,(322423/500000)⟩,
   ⟨areaIndex (0,2,5),true,(298369/1000000)⟩, ⟨areaIndex (0,2,7),true,(183899/1000000)⟩, ⟨areaIndex (3,5,9),true,(377971/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[206, 220, 6, 236, 31, 11],⟨areaIndex (3,5,8),true,(31013/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[206, 223, 228, 233, 33, 15, 14],⟨areaIndex (0,5,7),true,(395941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[207, 224, 229, 234, 32, 246, 23],⟨areaIndex (0,7,8),true,(166751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[208, 225, 230, 235, 15, 21, 9],⟨areaIndex (2,7,8),true,(101201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[209, 226, 231, 236, 3, 228, 224],⟨areaIndex (5,7,8),true,(19649/200000)⟩⟩, .regular ⟨.polynomial 28,[233, 0],⟨areaIndex (0,3,5),true,(139619/200000)⟩⟩,
   .regular ⟨.polynomial 29,[234, 1],⟨areaIndex (2,3,5),true,(139619/200000)⟩⟩, .regular ⟨.polynomial 30,[254, 4, 235],⟨areaIndex (0,3,8),true,(352751/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[244, 14, 228],⟨areaIndex (2,5,9),true,(100141/250000)⟩⟩, .regular ⟨.polynomial 32,[237, 236, 12],⟨areaIndex (3,8,9),true,(301903/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[265, 34, 257, 3, 225],⟨areaIndex (2,3,7),true,(53519/500000)⟩⟩, .regular ⟨.polynomial 33,[266, 22, 5, 250, 188],⟨areaIndex (0,3,9),true,(172073/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(172073/1000000)⟩, ⟨areaIndex (2,3,7),true,(53519/500000)⟩, ⟨areaIndex (3,8,9),true,(301903/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(100141/250000)⟩, ⟨areaIndex (0,3,8),true,(352751/1000000)⟩, ⟨areaIndex (2,3,5),true,(139619/200000)⟩,
   ⟨areaIndex (0,3,5),true,(139619/200000)⟩, ⟨areaIndex (5,7,8),true,(19649/200000)⟩, ⟨areaIndex (2,7,8),true,(101201/500000)⟩,
   ⟨areaIndex (0,7,8),true,(166751/1000000)⟩, ⟨areaIndex (0,5,7),true,(395941/1000000)⟩, ⟨areaIndex (3,5,8),true,(31013/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 5,[6, 240, 259, 11, 12],⟨areaIndex (3,5,7),true,(60723/500000)⟩⟩, .regular ⟨.polynomial 34,[22, 12, 7, 249, 190],⟨areaIndex (0,5,8),true,(28097/250000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 234, 250, 25, 220],⟨areaIndex (3,5,8),true,(124053/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 6, 5, 24, 3, 251, 192],⟨areaIndex (0,8,9),true,(136373/500000)⟩⟩,
   .regular ⟨.polynomial 35,[270, 3, 35, 10, 26, 249, 193],⟨areaIndex (0,4,7),true,(7267/40000)⟩⟩, .regular ⟨.polynomial 14,[10, 239, 8, 249, 256, 135, 196],⟨areaIndex (2,4,7),true,(144661/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[273, 242, 11, 262, 27, 20, 233],⟨areaIndex (2,4,8),true,(148641/1000000)⟩⟩, .regular ⟨.polynomial 37,[274, 35, 13, 26, 28, 246, 196],⟨areaIndex (0,7,9),true,(21299/125000)⟩⟩,
   .regular ⟨.polynomial 16,[253, 27, 258, 247, 13, 242, 230],⟨areaIndex (5,7,9),true,(1309/8000)⟩⟩, .regular ⟨.polynomial 38,[268, 4, 253],⟨areaIndex (0,3,4),true,(14707/40000)⟩⟩,
   .regular ⟨.polynomial 39,[266, 8, 246],⟨areaIndex (0,4,5),true,(74597/250000)⟩⟩, .regular ⟨.polynomial 40,[9, 7, 243],⟨areaIndex (0,5,9),true,(239067/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(239067/500000)⟩, ⟨areaIndex (0,4,5),true,(74597/250000)⟩, ⟨areaIndex (0,3,4),true,(14707/40000)⟩,
   ⟨areaIndex (5,7,9),true,(1309/8000)⟩, ⟨areaIndex (0,7,9),true,(21299/125000)⟩, ⟨areaIndex (2,4,8),true,(148641/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(144661/1000000)⟩, ⟨areaIndex (0,4,7),true,(7267/40000)⟩, ⟨areaIndex (0,8,9),true,(136373/500000)⟩,
   ⟨areaIndex (3,5,8),true,(124053/1000000)⟩, ⟨areaIndex (0,5,8),true,(28097/250000)⟩, ⟨areaIndex (3,5,7),true,(60723/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[13, 20, 252],⟨areaIndex (2,3,8),true,(10061/25000)⟩⟩, .regular ⟨.polynomial 23,[12, 252, 4],⟨areaIndex (3,5,9),true,(378071/1000000)⟩⟩,
   .support 42 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [280, 30] ⟨areaIndex (0,2,7),true,(36781/200000)⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(74597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[243, 15, 26, 275, 283, 21],⟨areaIndex (2,3,7),true,(107039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[244, 16, 27, 276, 1, 206],⟨areaIndex (2,5,7),false,(161209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[245, 17, 28, 277, 280, 269, 21],⟨areaIndex (2,7,9),true,(62749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[246, 16, 17, 23, 281, 270, 22],⟨areaIndex (2,8,9),true,(54067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[32, 260, 29, 279, 251, 33],⟨areaIndex (0,2,7),false,(171023/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[33, 261, 30, 280, 249, 277],⟨areaIndex (0,4,7),false,(13413/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[34, 262, 31, 281, 28, 19],⟨areaIndex (3,5,7),true,(121447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[248, 259, 21, 279, 15, 257, 14],⟨areaIndex (7,8,9),true,(58003/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(58003/500000)⟩, ⟨areaIndex (3,5,7),true,(121447/1000000)⟩, ⟨areaIndex (0,4,7),false,(13413/25000)⟩,
   ⟨areaIndex (0,2,7),false,(171023/250000)⟩, ⟨areaIndex (2,8,9),true,(54067/250000)⟩, ⟨areaIndex (2,7,9),true,(62749/500000)⟩,
   ⟨areaIndex (2,5,7),false,(161209/250000)⟩, ⟨areaIndex (2,3,7),true,(107039/1000000)⟩, ⟨areaIndex (0,2,5),true,(74597/250000)⟩,
   ⟨areaIndex (0,2,7),true,(36781/200000)⟩, ⟨areaIndex (3,5,9),true,(378071/1000000)⟩, ⟨areaIndex (2,3,8),true,(10061/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[247, 256, 20, 22, 14, 269, 267],⟨areaIndex (3,4,8),true,(72887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[199, 265, 33, 8, 292, 37],⟨areaIndex (0,3,7),false,(20393/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[8, 33, 34, 274, 256, 5],⟨areaIndex (0,2,8),false,(161113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[9, 34, 35, 275, 294, 254, 1],⟨areaIndex (0,3,8),false,(39339/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[246, 260, 8, 276, 33, 14],⟨areaIndex (3,5,8),true,(3877/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[246, 263, 268, 273, 35, 18, 17],⟨areaIndex (0,5,7),true,(39627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[247, 264, 269, 274, 34, 286, 26],⟨areaIndex (0,7,8),true,(4181/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[248, 265, 270, 275, 18, 24, 11],⟨areaIndex (2,7,8),true,(202937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[249, 266, 271, 276, 3, 268, 264],⟨areaIndex (5,7,8),true,(98247/1000000)⟩⟩, .regular ⟨.polynomial 28,[273, 0],⟨areaIndex (0,3,5),true,(698097/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[274, 1],⟨areaIndex (2,3,5),true,(698097/1000000)⟩⟩, .regular ⟨.polynomial 30,[294, 4, 275],⟨areaIndex (0,3,8),true,(8831/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(8831/25000)⟩, ⟨areaIndex (2,3,5),true,(698097/1000000)⟩, ⟨areaIndex (0,3,5),true,(698097/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(98247/1000000)⟩, ⟨areaIndex (2,7,8),true,(202937/1000000)⟩, ⟨areaIndex (0,7,8),true,(4181/25000)⟩,
   ⟨areaIndex (0,5,7),true,(39627/100000)⟩, ⟨areaIndex (3,5,8),true,(3877/31250)⟩, ⟨areaIndex (0,3,8),false,(39339/62500)⟩,
   ⟨areaIndex (0,2,8),false,(161113/250000)⟩, ⟨areaIndex (0,3,7),false,(20393/62500)⟩, ⟨areaIndex (3,4,8),true,(72887/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 1,[284, 16, 268],⟨areaIndex (2,5,9),true,(100567/250000)⟩⟩, .regular ⟨.polynomial 31,[14, 276, 28],⟨areaIndex (3,5,9),true,(47259/125000)⟩⟩,
   .regular ⟨.polynomial 32,[278, 277, 14],⟨areaIndex (3,8,9),true,(151003/500000)⟩⟩, .regular ⟨.polynomial 4,[306, 16, 298, 4, 266],⟨areaIndex (2,3,7),true,(669/6250)⟩⟩,
   .regular ⟨.polynomial 33,[307, 2, 6, 291, 229],⟨areaIndex (0,3,9),true,(1721/10000)⟩⟩, .regular ⟨.polynomial 5,[7, 281, 300, 12, 13],⟨areaIndex (3,5,7),true,(121477/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 13, 8, 290, 231],⟨areaIndex (0,5,8),true,(56197/500000)⟩⟩, .regular ⟨.polynomial 8,[8, 275, 291, 5, 261],⟨areaIndex (3,5,8),true,(24813/200000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 7, 5, 28, 3, 292, 233],⟨areaIndex (0,8,9),true,(68417/250000)⟩⟩, .regular ⟨.polynomial 35,[311, 3, 39, 11, 30, 290, 234],⟨areaIndex (0,4,7),true,(36399/200000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 280, 9, 290, 297, 176, 237],⟨areaIndex (2,4,7),true,(72431/500000)⟩⟩, .regular ⟨.polynomial 36,[314, 283, 12, 303, 31, 22, 274],⟨areaIndex (2,4,8),true,(74333/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(74333/500000)⟩, ⟨areaIndex (2,4,7),true,(72431/500000)⟩, ⟨areaIndex (0,4,7),true,(36399/200000)⟩,
   ⟨areaIndex (0,8,9),true,(68417/250000)⟩, ⟨areaIndex (3,5,8),true,(24813/200000)⟩, ⟨areaIndex (0,5,8),true,(56197/500000)⟩,
   ⟨areaIndex (3,5,7),true,(121477/1000000)⟩, ⟨areaIndex (0,3,9),true,(1721/10000)⟩, ⟨areaIndex (2,3,7),true,(669/6250)⟩,
   ⟨areaIndex (3,8,9),true,(151003/500000)⟩, ⟨areaIndex (3,5,9),true,(47259/125000)⟩, ⟨areaIndex (2,5,9),true,(100567/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[315, 39, 14, 29, 32, 287, 237],⟨areaIndex (0,7,9),true,(42673/250000)⟩⟩, .regular ⟨.polynomial 16,[294, 30, 299, 288, 14, 283, 271],⟨areaIndex (5,7,9),true,(6547/40000)⟩⟩,
   .regular ⟨.polynomial 38,[309, 4, 294],⟨areaIndex (0,3,4),true,(73599/200000)⟩⟩, .regular ⟨.polynomial 39,[307, 8, 287],⟨areaIndex (0,4,5),true,(149197/500000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 7, 284],⟨areaIndex (0,5,9),true,(239531/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 21, 293],⟨areaIndex (2,3,8),true,(402977/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 293, 4],⟨areaIndex (3,5,9),true,(47269/125000)⟩⟩, .support 42 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [321, 33] ⟨areaIndex (0,2,7),true,(183907/1000000)⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(149197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[284, 15, 27, 316, 324, 22],⟨areaIndex (2,3,7),true,(13381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[285, 16, 28, 317, 1, 247],⟨areaIndex (2,5,7),false,(644793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[286, 17, 29, 318, 321, 310, 22],⟨areaIndex (2,7,9),true,(62839/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(62839/500000)⟩, ⟨areaIndex (2,5,7),false,(644793/1000000)⟩, ⟨areaIndex (2,3,7),true,(13381/125000)⟩,
   ⟨areaIndex (0,2,5),true,(149197/500000)⟩, ⟨areaIndex (0,2,7),true,(183907/1000000)⟩, ⟨areaIndex (3,5,9),true,(47269/125000)⟩,
   ⟨areaIndex (2,3,8),true,(402977/1000000)⟩, ⟨areaIndex (0,5,9),true,(239531/500000)⟩, ⟨areaIndex (0,4,5),true,(149197/500000)⟩,
   ⟨areaIndex (0,3,4),true,(73599/200000)⟩, ⟨areaIndex (5,7,9),true,(6547/40000)⟩, ⟨areaIndex (0,7,9),true,(42673/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[287, 16, 17, 24, 322, 311, 23],⟨areaIndex (2,8,9),true,(217123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[33, 301, 30, 320, 292, 34],⟨areaIndex (0,2,7),false,(136811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[34, 302, 31, 321, 290, 318],⟨areaIndex (0,4,7),false,(268231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[288, 299, 20, 319, 14, 297, 13],⟨areaIndex (7,8,9),true,(116061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[287, 296, 19, 21, 13, 309, 307],⟨areaIndex (3,4,8),true,(145809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[239, 305, 33, 7, 332, 37],⟨areaIndex (0,3,7),false,(325713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[7, 33, 34, 314, 296, 4],⟨areaIndex (0,2,8),false,(161109/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[8, 34, 35, 315, 334, 294, 1],⟨areaIndex (0,3,8),false,(629321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[286, 300, 7, 316, 33, 13],⟨areaIndex (3,5,8),true,(62037/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[286, 303, 308, 313, 35, 17, 16],⟨areaIndex (0,5,7),true,(396431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[287, 304, 309, 314, 34, 326, 25],⟨areaIndex (0,7,8),true,(167479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[288, 305, 310, 315, 17, 23, 10],⟨areaIndex (2,7,8),true,(50797/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(50797/250000)⟩, ⟨areaIndex (0,7,8),true,(167479/1000000)⟩, ⟨areaIndex (0,5,7),true,(396431/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(62037/500000)⟩, ⟨areaIndex (0,3,8),false,(629321/1000000)⟩, ⟨areaIndex (0,2,8),false,(161109/250000)⟩,
   ⟨areaIndex (0,3,7),false,(325713/1000000)⟩, ⟨areaIndex (3,4,8),true,(145809/1000000)⟩, ⟨areaIndex (7,8,9),true,(116061/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(268231/500000)⟩, ⟨areaIndex (0,2,7),false,(136811/200000)⟩, ⟨areaIndex (2,8,9),true,(217123/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[289, 306, 311, 316, 3, 308, 304],⟨areaIndex (5,7,8),true,(98249/1000000)⟩⟩, .regular ⟨.polynomial 28,[313, 0],⟨areaIndex (0,3,5),true,(698099/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[314, 1],⟨areaIndex (2,3,5),true,(698099/1000000)⟩⟩, .regular ⟨.polynomial 30,[334, 4, 315],⟨areaIndex (0,3,8),true,(353479/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 4, 316],⟨areaIndex (2,3,8),true,(100809/250000)⟩⟩, .regular ⟨.polynomial 1,[325, 16, 309],⟨areaIndex (2,5,9),true,(403123/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[318, 317, 14],⟨areaIndex (3,8,9),true,(302061/1000000)⟩⟩, .regular ⟨.polynomial 33,[346, 24, 5, 330, 268],⟨areaIndex (0,3,9),true,(86061/500000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 320, 339, 11, 12],⟨areaIndex (3,5,7),true,(121499/1000000)⟩⟩, .regular ⟨.polynomial 34,[24, 12, 7, 329, 270],⟨areaIndex (0,5,8),true,(112399/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 4, 3, 25, 2, 330, 271],⟨areaIndex (0,8,9),true,(27413/100000)⟩⟩, .regular ⟨.polynomial 35,[349, 2, 36, 9, 27, 328, 272],⟨areaIndex (0,4,7),true,(182159/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(182159/1000000)⟩, ⟨areaIndex (0,8,9),true,(27413/100000)⟩, ⟨areaIndex (0,5,8),true,(112399/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(121499/1000000)⟩, ⟨areaIndex (0,3,9),true,(86061/500000)⟩, ⟨areaIndex (3,8,9),true,(302061/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(403123/1000000)⟩, ⟨areaIndex (2,3,8),true,(100809/250000)⟩, ⟨areaIndex (0,3,8),true,(353479/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(698099/1000000)⟩, ⟨areaIndex (0,3,5),true,(698099/1000000)⟩, ⟨areaIndex (5,7,8),true,(98249/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 14,[9, 318, 6, 328, 335, 214, 275],⟨areaIndex (2,4,7),true,(144963/1000000)⟩⟩, .regular ⟨.polynomial 36,[352, 321, 10, 341, 28, 20, 312],⟨areaIndex (2,4,8),true,(3717/25000)⟩⟩,
   .regular ⟨.polynomial 37,[353, 36, 12, 26, 29, 325, 275],⟨areaIndex (0,7,9),true,(34169/200000)⟩⟩, .regular ⟨.polynomial 16,[332, 27, 337, 326, 12, 321, 309],⟨areaIndex (5,7,9),true,(163701/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[347, 4, 332],⟨areaIndex (0,3,4),true,(368159/1000000)⟩⟩, .regular ⟨.polynomial 39,[345, 7, 325],⟨areaIndex (0,4,5),true,(298399/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 7, 322],⟨areaIndex (0,5,9),true,(479529/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 330, 3],⟨areaIndex (3,5,9),true,(1891/5000)⟩⟩,
   .support 42 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [358, 29] ⟨areaIndex (0,2,7),true,(183929/1000000)⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(298399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[321, 13, 24, 353, 361, 19],⟨areaIndex (2,3,7),true,(53527/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[322, 14, 25, 354, 1, 284],⟨areaIndex (2,5,7),false,(322381/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(322381/500000)⟩, ⟨areaIndex (2,3,7),true,(53527/500000)⟩, ⟨areaIndex (0,2,5),true,(298399/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(183929/1000000)⟩, ⟨areaIndex (3,5,9),true,(1891/5000)⟩, ⟨areaIndex (0,5,9),true,(479529/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(298399/1000000)⟩, ⟨areaIndex (0,3,4),true,(368159/1000000)⟩, ⟨areaIndex (5,7,9),true,(163701/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(34169/200000)⟩, ⟨areaIndex (2,4,8),true,(3717/25000)⟩, ⟨areaIndex (2,4,7),true,(144963/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[323, 15, 26, 355, 358, 347, 18],⟨areaIndex (2,7,9),true,(125769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[324, 28, 15, 21, 359, 348, 19],⟨areaIndex (2,8,9),true,(217551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[30, 338, 27, 357, 329, 31],⟨areaIndex (0,2,7),false,(684027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[324, 335, 17, 355, 12, 333, 11],⟨areaIndex (7,8,9),true,(14511/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[323, 332, 17, 18, 11, 345, 343],⟨areaIndex (3,4,8),true,(36457/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[275, 341, 29, 6, 368, 33],⟨areaIndex (0,3,7),false,(20339/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[6, 29, 30, 350, 332, 3],⟨areaIndex (0,2,8),false,(644423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[7, 30, 31, 351, 370, 330, 1],⟨areaIndex (0,3,8),false,(39329/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[322, 336, 6, 352, 29, 12],⟨areaIndex (3,5,8),true,(124079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[322, 339, 344, 349, 31, 15, 14],⟨areaIndex (0,5,7),true,(198257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[323, 340, 345, 350, 30, 362, 23],⟨areaIndex (0,7,8),true,(167597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[324, 341, 346, 351, 30, 21, 9],⟨areaIndex (2,7,8),true,(101657/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(101657/500000)⟩, ⟨areaIndex (0,7,8),true,(167597/1000000)⟩, ⟨areaIndex (0,5,7),true,(198257/500000)⟩,
   ⟨areaIndex (3,5,8),true,(124079/1000000)⟩, ⟨areaIndex (0,3,8),false,(39329/62500)⟩, ⟨areaIndex (0,2,8),false,(644423/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(20339/62500)⟩, ⟨areaIndex (3,4,8),true,(36457/250000)⟩, ⟨areaIndex (7,8,9),true,(14511/125000)⟩,
   ⟨areaIndex (0,2,7),false,(684027/1000000)⟩, ⟨areaIndex (2,8,9),true,(217551/1000000)⟩, ⟨areaIndex (2,7,9),true,(125769/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[367, 1, 348],⟨areaIndex (0,3,8),true,(353597/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 1, 349],⟨areaIndex (2,3,8),true,(50421/125000)⟩⟩,
   .regular ⟨.polynomial 1,[358, 12, 342],⟨areaIndex (2,5,9),true,(403551/1000000)⟩⟩, .regular ⟨.polynomial 32,[351, 350, 11],⟨areaIndex (3,8,9),true,(37761/125000)⟩⟩,
   .regular ⟨.polynomial 33,[379, 20, 38, 363, 301],⟨areaIndex (0,3,9),true,(34427/200000)⟩⟩, .regular ⟨.polynomial 5,[39, 353, 372, 8, 9],⟨areaIndex (3,5,7),true,(121511/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 9, 40, 362, 303],⟨areaIndex (0,5,8),true,(112401/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 4, 3, 21, 2, 363, 304],⟨areaIndex (0,8,9),true,(274361/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[382, 2, 31, 42, 23, 361, 305],⟨areaIndex (0,4,7),true,(45561/250000)⟩⟩, .regular ⟨.polynomial 36,[384, 353, 42, 373, 23, 16, 344],⟨areaIndex (2,4,8),true,(148687/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[385, 30, 44, 21, 24, 357, 307],⟨areaIndex (0,7,9),true,(85461/500000)⟩⟩, .regular ⟨.polynomial 16,[364, 22, 369, 358, 44, 353, 341],⟨areaIndex (5,7,9),true,(81857/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(81857/500000)⟩, ⟨areaIndex (0,7,9),true,(85461/500000)⟩, ⟨areaIndex (2,4,8),true,(148687/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(45561/250000)⟩, ⟨areaIndex (0,8,9),true,(274361/1000000)⟩, ⟨areaIndex (0,5,8),true,(112401/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(121511/1000000)⟩, ⟨areaIndex (0,3,9),true,(34427/200000)⟩, ⟨areaIndex (3,8,9),true,(37761/125000)⟩,
   ⟨areaIndex (2,5,9),true,(403551/1000000)⟩, ⟨areaIndex (2,3,8),true,(50421/125000)⟩, ⟨areaIndex (0,3,8),true,(353597/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[379, 3, 364],⟨areaIndex (0,3,4),true,(92061/250000)⟩⟩, .regular ⟨.polynomial 39,[377, 6, 357],⟨areaIndex (0,4,5),true,(298401/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 6, 354],⟨areaIndex (0,5,9),true,(239881/500000)⟩⟩, .regular ⟨.polynomial 23,[9, 362, 3],⟨areaIndex (3,5,9),true,(15129/40000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (0,2,5),true,(298401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[352, 11, 19, 384, 392, 50],⟨areaIndex (2,3,7),true,(53529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[353, 12, 20, 385, 1, 315],⟨areaIndex (2,5,7),false,(128949/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[354, 13, 21, 386, 389, 378, 16],⟨areaIndex (2,7,9),true,(62907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[355, 23, 13, 19, 390, 379, 17],⟨areaIndex (2,8,9),true,(54441/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[25, 369, 22, 388, 360, 26],⟨areaIndex (0,2,7),false,(171003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[26, 370, 23, 389, 358, 386],⟨areaIndex (0,4,7),false,(1341/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[356, 367, 16, 387, 12, 365, 11],⟨areaIndex (7,8,9),true,(58051/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(58051/500000)⟩, ⟨areaIndex (0,4,7),false,(1341/2500)⟩, ⟨areaIndex (0,2,7),false,(171003/250000)⟩,
   ⟨areaIndex (2,8,9),true,(54441/250000)⟩, ⟨areaIndex (2,7,9),true,(62907/500000)⟩, ⟨areaIndex (2,5,7),false,(128949/200000)⟩,
   ⟨areaIndex (2,3,7),true,(53529/500000)⟩, ⟨areaIndex (0,2,5),true,(298401/1000000)⟩, ⟨areaIndex (3,5,9),true,(15129/40000)⟩,
   ⟨areaIndex (0,5,9),true,(239881/500000)⟩, ⟨areaIndex (0,4,5),true,(298401/1000000)⟩, ⟨areaIndex (0,3,4),true,(92061/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[355, 364, 16, 17, 11, 377, 375],⟨areaIndex (3,4,8),true,(145837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[307, 373, 25, 7, 400, 29],⟨areaIndex (0,3,7),false,(81319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[7, 61, 26, 382, 364, 4],⟨areaIndex (0,2,8),false,(644417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[8, 62, 27, 383, 402, 362, 1],⟨areaIndex (0,3,8),false,(157309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[354, 368, 7, 384, 61, 12],⟨areaIndex (3,5,8),true,(62041/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[354, 371, 376, 381, 63, 15, 14],⟨areaIndex (0,5,7),true,(198277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[355, 372, 377, 382, 29, 394, 22],⟨areaIndex (0,7,8),true,(20957/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[356, 373, 378, 383, 29, 21, 10],⟨areaIndex (2,7,8),true,(12711/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[357, 374, 379, 384, 3, 376, 372],⟨areaIndex (5,7,8),true,(393/4000)⟩⟩, .regular ⟨.polynomial 28,[381, 0],⟨areaIndex (0,3,5),true,(6981/10000)⟩⟩,
   .regular ⟨.polynomial 29,[382, 1],⟨areaIndex (2,3,5),true,(6981/10000)⟩⟩, .regular ⟨.polynomial 44,[370, 402, 5],⟨areaIndex (3,5,7),false,(390583/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(390583/1000000)⟩, ⟨areaIndex (2,3,5),true,(6981/10000)⟩, ⟨areaIndex (0,3,5),true,(6981/10000)⟩,
   ⟨areaIndex (5,7,8),true,(393/4000)⟩, ⟨areaIndex (2,7,8),true,(12711/62500)⟩, ⟨areaIndex (0,7,8),true,(20957/125000)⟩,
   ⟨areaIndex (0,5,7),true,(198277/500000)⟩, ⟨areaIndex (3,5,8),true,(62041/500000)⟩, ⟨areaIndex (0,3,8),false,(157309/250000)⟩,
   ⟨areaIndex (0,2,8),false,(644417/1000000)⟩, ⟨areaIndex (0,3,7),false,(81319/250000)⟩, ⟨areaIndex (3,4,8),true,(145837/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 30,[403, 5, 384],⟨areaIndex (0,3,8),true,(44207/125000)⟩⟩, .regular ⟨.polynomial 43,[19, 5, 385],⟨areaIndex (2,3,8),true,(201717/500000)⟩⟩,
   .regular ⟨.polynomial 1,[394, 17, 378],⟨areaIndex (2,5,9),true,(100941/250000)⟩⟩, .regular ⟨.polynomial 32,[387, 386, 15],⟨areaIndex (3,8,9),true,(151051/500000)⟩⟩,
   .regular ⟨.polynomial 45,[415, 396, 23, 2, 337],⟨areaIndex (0,2,8),true,(31491/200000)⟩⟩, .regular ⟨.polynomial 33,[416, 25, 7, 400, 338],⟨areaIndex (0,3,9),true,(172141/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 390, 409, 13, 14],⟨areaIndex (3,5,7),true,(121517/1000000)⟩⟩, .regular ⟨.polynomial 34,[26, 14, 9, 399, 340],⟨areaIndex (0,5,8),true,(56201/500000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 418, 5, 31, 403, 30, 341],⟨areaIndex (0,4,9),true,(71159/200000)⟩⟩, .regular ⟨.polynomial 12,[8, 6, 5, 28, 3, 401, 342],⟨areaIndex (0,8,9),true,(68619/250000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 388, 7, 398, 405, 284, 345],⟨areaIndex (2,4,7),true,(145039/1000000)⟩⟩, .regular ⟨.polynomial 36,[422, 391, 12, 411, 30, 22, 382],⟨areaIndex (2,4,8),true,(14869/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(14869/100000)⟩, ⟨areaIndex (2,4,7),true,(145039/1000000)⟩, ⟨areaIndex (0,8,9),true,(68619/250000)⟩,
   ⟨areaIndex (0,4,9),true,(71159/200000)⟩, ⟨areaIndex (0,5,8),true,(56201/500000)⟩, ⟨areaIndex (3,5,7),true,(121517/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(172141/1000000)⟩, ⟨areaIndex (0,2,8),true,(31491/200000)⟩, ⟨areaIndex (3,8,9),true,(151051/500000)⟩,
   ⟨areaIndex (2,5,9),true,(100941/250000)⟩, ⟨areaIndex (2,3,8),true,(201717/500000)⟩, ⟨areaIndex (0,3,8),true,(44207/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 16,[401, 28, 406, 395, 13, 390, 378],⟨areaIndex (5,7,9),true,(4093/25000)⟩⟩, .regular ⟨.polynomial 47,[36, 389, 402, 3, 35, 9, 384],⟨areaIndex (4,8,9),true,(170337/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[385, 417, 7],⟨areaIndex (0,5,7),false,(33281/50000)⟩⟩, .regular ⟨.polynomial 39,[415, 7, 395],⟨areaIndex (0,4,5),true,(149201/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 21, 19],⟨areaIndex (0,5,8),false,(199857/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 7, 393],⟨areaIndex (0,5,9),true,(239939/500000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 7, 406],⟨areaIndex (2,3,4),true,(345097/1000000)⟩⟩, .regular ⟨.polynomial 49,[352, 17, 411],⟨areaIndex (3,5,8),false,(205283/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 403, 7],⟨areaIndex (3,5,9),true,(378237/1000000)⟩⟩, .regular ⟨.polynomial 50,[18],⟨areaIndex (4,5,9),false,(149059/250000)⟩⟩,
   .support 42 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [432, 35] ⟨areaIndex (0,2,7),true,(11497/62500)⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (0,2,5),true,(149201/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(149201/500000)⟩, ⟨areaIndex (0,2,7),true,(11497/62500)⟩, ⟨areaIndex (4,5,9),false,(149059/250000)⟩,
   ⟨areaIndex (3,5,9),true,(378237/1000000)⟩, ⟨areaIndex (3,5,8),false,(205283/500000)⟩, ⟨areaIndex (2,3,4),true,(345097/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(239939/500000)⟩, ⟨areaIndex (0,5,8),false,(199857/500000)⟩, ⟨areaIndex (0,4,5),true,(149201/500000)⟩,
   ⟨areaIndex (0,5,7),false,(33281/50000)⟩, ⟨areaIndex (4,8,9),true,(170337/1000000)⟩, ⟨areaIndex (5,7,9),true,(4093/25000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(654903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[396, 18, 31, 428, 436, 26],⟨areaIndex (2,3,7),true,(107059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[397, 19, 32, 429, 2, 359],⟨areaIndex (2,5,7),false,(644737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[398, 20, 33, 430, 433, 422, 24],⟨areaIndex (2,7,9),true,(31459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[399, 35, 20, 27, 434, 423, 25],⟨areaIndex (2,8,9),true,(21787/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, true⟩,[37, 413, 34, 432, 404, 38],⟨areaIndex (0,2,7),false,(171001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,8, true⟩,[38, 414, 35, 433, 22, 10],⟨areaIndex (5,7,8),false,(17037/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[39, 415, 36, 434, 13, 366, 407],⟨areaIndex (5,7,9),false,(14681/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,7, false⟩,[17, 35, 37, 24, 435, 32],⟨areaIndex (3,7,8),false,(126623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[366, 40, 425, 31, 9, 35],⟨areaIndex (0,5,8),true,(112403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, true⟩,[352, 418, 38, 8, 445, 42],⟨areaIndex (0,3,7),false,(325203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[8, 38, 39, 427, 409, 5],⟨areaIndex (0,2,8),false,(644413/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(644413/1000000)⟩, ⟨areaIndex (0,3,7),false,(325203/1000000)⟩, ⟨areaIndex (0,5,8),true,(112403/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(126623/500000)⟩, ⟨areaIndex (5,7,9),false,(14681/31250)⟩, ⟨areaIndex (5,7,8),false,(17037/62500)⟩,
   ⟨areaIndex (0,2,7),false,(171001/250000)⟩, ⟨areaIndex (2,8,9),true,(21787/100000)⟩, ⟨areaIndex (2,7,9),true,(31459/250000)⟩,
   ⟨areaIndex (2,5,7),false,(644737/1000000)⟩, ⟨areaIndex (2,3,7),true,(107059/1000000)⟩, ⟨areaIndex (2,4,5),false,(654903/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[9, 39, 40, 428, 447, 407, 1],⟨areaIndex (0,3,8),false,(629221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[10, 40, 41, 429, 14, 22],⟨areaIndex (0,7,8),false,(27509/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[11, 41, 42, 430, 11],⟨areaIndex (2,5,8),false,(343111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, false⟩,[12, 42, 43, 431, 402, 17, 417],⟨areaIndex (4,8,9),false,(102999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[402, 416, 11, 432, 41, 19],⟨areaIndex (3,5,8),true,(31021/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[402, 419, 424, 429, 43, 25, 23],⟨areaIndex (0,5,7),true,(15863/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[403, 420, 425, 430, 41, 442, 32],⟨areaIndex (0,7,8),true,(33537/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[404, 421, 426, 431, 44, 437, 40],⟨areaIndex (2,5,7),true,(407839/1000000)⟩⟩,
   .support 51 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [41, 19] ⟨areaIndex (2,4,9),true,(198861/1000000)⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(198861/1000000)⟩, ⟨areaIndex (2,5,7),true,(407839/1000000)⟩, ⟨areaIndex (0,7,8),true,(33537/200000)⟩,
   ⟨areaIndex (0,5,7),true,(15863/40000)⟩, ⟨areaIndex (3,5,8),true,(31021/250000)⟩, ⟨areaIndex (4,8,9),false,(102999/200000)⟩,
   ⟨areaIndex (2,5,8),false,(343111/1000000)⟩, ⟨areaIndex (0,7,8),false,(27509/62500)⟩, ⟨areaIndex (0,3,8),false,(629221/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(7535972401/31250000000)⟩, ⟨areaIndex (0,2,4),true,(38673179/100000000)⟩,
   ⟨areaIndex (0,2,5),true,(149201/500000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(31491/200000)⟩,
   ⟨areaIndex (0,2,8),false,(644413/1000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(62725222251/125000000000)⟩,
   ⟨areaIndex (0,3,5),true,(6981/10000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),false,(325203/1000000)⟩, ⟨areaIndex (0,3,8),true,(44207/125000)⟩, ⟨areaIndex (0,3,8),false,(629221/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(172141/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,5),true,(149201/500000)⟩,
   ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(71159/200000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(15863/40000)⟩, ⟨areaIndex (0,5,7),false,(33281/50000)⟩,
   ⟨areaIndex (0,5,8),true,(112403/1000000)⟩, ⟨areaIndex (0,5,8),false,(199857/500000)⟩, ⟨areaIndex (0,7,8),true,(33537/200000)⟩,
   ⟨areaIndex (0,7,8),false,(27509/62500)⟩, ⟨areaIndex (0,8,9),true,(68619/250000)⟩, ⟨areaIndex (0,8,9),false,(133297/200000)⟩,
   ⟨areaIndex (2,3,4),true,(345097/1000000)⟩, ⟨areaIndex (2,3,4),false,(131642799/200000000)⟩, ⟨areaIndex (2,3,5),true,(6981/10000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(29044568163/62500000000)⟩,
   ⟨areaIndex (2,4,5),true,(334831/1000000)⟩, ⟨areaIndex (2,4,5),false,(654903/1000000)⟩, ⟨areaIndex (2,4,7),true,(145039/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(14869/100000)⟩, ⟨areaIndex (2,4,9),true,(198861/1000000)⟩, ⟨areaIndex (2,4,9),false,(15746956441/25000000000)⟩,
   ⟨areaIndex (2,5,7),true,(407839/1000000)⟩, ⟨areaIndex (2,5,7),false,(644737/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),false,(343111/1000000)⟩, ⟨areaIndex (2,5,9),true,(100941/250000)⟩, ⟨areaIndex (2,5,9),false,(6302373813/7812500000)⟩,
   ⟨areaIndex (2,7,9),true,(31459/250000)⟩, ⟨areaIndex (2,8,9),true,(21787/100000)⟩, ⟨areaIndex (2,8,9),false,(19397/31250)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(550549131153/1000000000000)⟩, ⟨areaIndex (3,5,7),true,(121517/1000000)⟩, ⟨areaIndex (3,5,8),true,(31021/250000)⟩,
   ⟨areaIndex (3,5,8),false,(205283/500000)⟩, ⟨areaIndex (3,5,9),true,(378237/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(126623/500000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),false,(7291/20000)⟩, ⟨areaIndex (3,8,9),true,(151051/500000)⟩, ⟨areaIndex (3,8,9),false,(659223/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(125729/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(170337/1000000)⟩, ⟨areaIndex (4,8,9),false,(102999/200000)⟩, ⟨areaIndex (5,7,8),true,(393/4000)⟩,
   ⟨areaIndex (5,7,8),false,(17037/62500)⟩, ⟨areaIndex (5,7,9),true,(4093/25000)⟩, ⟨areaIndex (5,7,9),false,(14681/31250)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmmpStage0
