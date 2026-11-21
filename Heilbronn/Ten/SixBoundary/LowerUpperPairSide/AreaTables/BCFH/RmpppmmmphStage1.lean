module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15037/125000),(588007/1000000)), ((105717/1000000),(516707/1000000)), ((613817/1000000),(871883/1000000)), ((16639/40000),(168949/200000)), ((613817/1000000),(871883/1000000)), ((527187/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((76773/250000),(180529/250000)), ((13331/62500),(309083/500000)), ((437631/1000000),(336089/500000)), ((664213/1000000),(449503/500000)), ((387813/500000),(1)), ((15037/125000),(106829/200000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(142444213049/250000000000)⟩, ⟨areaIndex (2,5,8),false,(678546168463/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(108563/250000)⟩,
   ⟨areaIndex (2,4,5),false,(871883/1000000)⟩, ⟨areaIndex (2,3,5),false,(180940368333/200000000000)⟩, ⟨areaIndex (1,5,9),false,(190150241393/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(196717381433/200000000000)⟩, ⟨areaIndex (1,3,4),false,(273170441/400000000)⟩, ⟨areaIndex (1,2,4),false,(383083/500000)⟩,
   ⟨areaIndex (0,5,9),false,(109963/125000)⟩, ⟨areaIndex (0,4,9),false,(109963/125000)⟩, ⟨areaIndex (0,4,5),false,(95874870329/125000000000)⟩,
   ⟨areaIndex (0,2,5),false,(95874870329/125000000000)⟩, ⟨areaIndex (0,2,4),false,(871883/1000000)⟩, ⟨areaIndex (0,2,3),false,(405926248827/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(107555786951/250000000000)⟩, ⟨areaIndex (2,3,4),true,(128117/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(245199351639/1000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(117430745279/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(304106629719/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(613817/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(301788796743/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(208549247/1250000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (142444213049/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (678546168463/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (108563/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (871883/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (180940368333/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190150241393/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (196717381433/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (273170441/400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (383083/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (109963/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (109963/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (95874870329/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (95874870329/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (871883/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (405926248827/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (107555786951/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (128117/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (245199351639/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (117430745279/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (304106629719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (613817/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (301788796743/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (208549247/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 7 2 3 4 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 4 2 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,4,5,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,5,7,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (4,5,7,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,3) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (0,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,5,8) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 7 0 2 4 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 7 2 3 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 0 3 4 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 7 3 4 5 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 2 3 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 7 2 3 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 5 8 2 3 4 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 9 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,2,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (4,5,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (4,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hbox hs,
   clause12_holds S hbox hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[35, 34, 18],⟨areaIndex (1,4,5),true,(431199/1000000)⟩⟩, .regular ⟨.polynomial 1,[39, 37, 38, 0, 8],⟨areaIndex (1,5,7),true,(61343/500000)⟩⟩,
   .regular ⟨.polynomial 2,[30, 25, 29, 28, 3],⟨areaIndex (2,4,7),true,(13483/125000)⟩⟩, .regular ⟨.polynomial 3,[53, 21, 48, 31, 14],⟨areaIndex (2,4,8),true,(6343/40000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 22, 49, 29, 6],⟨areaIndex (0,5,8),true,(62439/500000)⟩⟩, .regular ⟨.polynomial 5,[37, 49, 27, 54, 33, 52, 9],⟨areaIndex (0,4,7),true,(11319/100000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 41, 29, 5, 31, 42, 14],⟨areaIndex (5,7,8),true,(19499/200000)⟩⟩, .regular ⟨.polynomial 7,[52, 2, 25],⟨areaIndex (0,4,5),true,(155439/500000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 4, 26],⟨areaIndex (2,5,8),false,(155077/250000)⟩⟩, .regular ⟨.polynomial 9,[35, 32, 2],⟨areaIndex (2,5,8),true,(56699/200000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 27, 3],⟨areaIndex (4,5,7),true,(56699/200000)⟩⟩, .regular ⟨.polynomial 11,[39],⟨areaIndex (2,4,9),false,(153/500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(56699/200000)⟩, ⟨areaIndex (2,5,8),true,(56699/200000)⟩,
   ⟨areaIndex (2,5,8),false,(155077/250000)⟩, ⟨areaIndex (0,4,5),true,(155439/500000)⟩, ⟨areaIndex (5,7,8),true,(19499/200000)⟩,
   ⟨areaIndex (0,4,7),true,(11319/100000)⟩, ⟨areaIndex (0,5,8),true,(62439/500000)⟩, ⟨areaIndex (2,4,8),true,(6343/40000)⟩,
   ⟨areaIndex (2,4,7),true,(13483/125000)⟩, ⟨areaIndex (1,5,7),true,(61343/500000)⟩, ⟨areaIndex (1,4,5),true,(431199/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[36],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩, .support 13 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [2, 13] ⟨areaIndex (3,5,7),true,(125597/1000000)⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (0,2,5),true,(155439/500000)⟩⟩, .regular ⟨.polynomial 15,[37],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 16,[44],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[31, 47, 64, 66, 9, 45, 39],⟨areaIndex (4,5,7),true,(330191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[32, 48, 65, 67, 63, 14, 39],⟨areaIndex (4,7,8),true,(100511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[33, 49, 66, 68, 14, 9, 38],⟨areaIndex (5,7,8),true,(118473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[33, 17, 14, 69, 66, 49, 40],⟨areaIndex (3,7,9),true,(11601/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[32, 39, 16, 66, 34, 33],⟨areaIndex (0,2,8),false,(753449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[33, 40, 17, 67, 32, 31],⟨areaIndex (0,8,9),false,(773039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 38, 65, 66, 78, 64, 63],⟨areaIndex (1,2,7),true,(7211/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(7211/62500)⟩, ⟨areaIndex (0,8,9),false,(773039/1000000)⟩, ⟨areaIndex (0,2,8),false,(753449/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(11601/100000)⟩, ⟨areaIndex (5,7,8),true,(118473/1000000)⟩, ⟨areaIndex (4,7,8),true,(100511/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(330191/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(155439/500000)⟩, ⟨areaIndex (3,5,7),true,(125597/1000000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[30, 10, 22, 61, 64, 53, 48],⟨areaIndex (2,7,9),true,(55293/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[30, 41, 58, 23, 64, 47, 45],⟨areaIndex (3,4,7),true,(32347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 12, 52, 56, 81, 80, 78],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[30, 45, 17, 23, 12, 19],⟨areaIndex (0,5,8),true,(67121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[19, 8, 51, 54, 56, 24],⟨areaIndex (2,4,7),true,(63911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[29, 47, 48, 50, 83, 82, 81],⟨areaIndex (0,1,8),true,(135411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[30, 48, 49, 51, 81, 80, 15],⟨areaIndex (0,2,8),true,(177101/500000)⟩⟩, .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [85, 38] ⟨areaIndex (0,1,4),true,(35197/200000)⟩,
   .regular ⟨.polynomial 18,[55, 13],⟨areaIndex (2,4,5),true,(700361/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 80, 70],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[81, 76, 13],⟨areaIndex (0,3,9),true,(30201/100000)⟩⟩, .regular ⟨.polynomial 21,[80, 7, 53],⟨areaIndex (0,4,5),true,(160121/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(160121/500000)⟩, ⟨areaIndex (0,3,9),true,(30201/100000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(700361/1000000)⟩, ⟨areaIndex (0,1,4),true,(35197/200000)⟩, ⟨areaIndex (0,2,8),true,(177101/500000)⟩,
   ⟨areaIndex (0,1,8),true,(135411/1000000)⟩, ⟨areaIndex (2,4,7),true,(63911/500000)⟩, ⟨areaIndex (0,5,8),true,(67121/500000)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (3,4,7),true,(32347/250000)⟩, ⟨areaIndex (2,7,9),true,(55293/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[73, 72, 10],⟨areaIndex (1,3,4),true,(78847/250000)⟩⟩, .regular ⟨.polynomial 23,[63, 60, 17],⟨areaIndex (2,5,8),true,(304473/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[64, 13, 54],⟨areaIndex (2,5,9),true,(148293/500000)⟩⟩, .regular ⟨.polynomial 25,[89, 65, 24, 10, 42],⟨areaIndex (0,2,7),true,(111049/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[72, 1, 69, 7, 24],⟨areaIndex (2,4,9),true,(143039/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 64, 37, 67, 32],⟨areaIndex (2,4,7),true,(16097/125000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 62, 71, 64, 25],⟨areaIndex (3,5,9),true,(53887/250000)⟩⟩, .regular ⟨.polynomial 28,[93, 65, 7, 75, 46],⟨areaIndex (0,3,4),true,(60869/250000)⟩⟩,
   .regular ⟨.polynomial 3,[94, 62, 89, 11, 55],⟨areaIndex (2,4,8),true,(79673/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 65, 4, 67, 32],⟨areaIndex (2,3,4),true,(18211/125000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 64, 10, 8, 49],⟨areaIndex (0,5,8),true,(4531/31250)⟩⟩, .regular ⟨.polynomial 31,[14, 20, 11, 23, 32, 83, 60],⟨areaIndex (1,5,7),true,(169513/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(169513/1000000)⟩, ⟨areaIndex (0,5,8),true,(4531/31250)⟩, ⟨areaIndex (2,3,4),true,(18211/125000)⟩,
   ⟨areaIndex (2,4,8),true,(79673/500000)⟩, ⟨areaIndex (0,3,4),true,(60869/250000)⟩, ⟨areaIndex (3,5,9),true,(53887/250000)⟩,
   ⟨areaIndex (2,4,7),true,(16097/125000)⟩, ⟨areaIndex (2,4,9),true,(143039/1000000)⟩, ⟨areaIndex (0,2,7),true,(111049/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(148293/500000)⟩, ⟨areaIndex (2,5,8),true,(304473/1000000)⟩, ⟨areaIndex (1,3,4),true,(78847/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[68, 24, 7, 85, 77, 84, 31],⟨areaIndex (1,7,9),true,(53401/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 75, 23, 34, 96, 16, 33],⟨areaIndex (0,4,7),true,(44383/250000)⟩⟩,
   .regular ⟨.polynomial 34,[72, 25, 7, 8, 70, 76, 37],⟨areaIndex (2,3,7),true,(46643/500000)⟩⟩, .regular ⟨.polynomial 35,[8, 6, 12, 72, 80, 69, 35],⟨areaIndex (4,8,9),true,(97889/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 68, 72, 78, 81, 34, 40],⟨areaIndex (3,5,7),true,(86447/500000)⟩⟩, .regular ⟨.polynomial 37,[73, 15, 12, 72, 82, 71, 36],⟨areaIndex (5,8,9),true,(164273/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 70, 76, 29, 21, 33, 38],⟨areaIndex (4,7,9),true,(174273/1000000)⟩⟩, .regular ⟨.polynomial 7,[100, 8, 73],⟨areaIndex (0,4,5),true,(20687/62500)⟩⟩,
   .regular ⟨.polynomial 39,[32, 92, 14],⟨areaIndex (1,2,4),true,(5268/15625)⟩⟩, .regular ⟨.polynomial 11,[24],⟨areaIndex (2,4,9),false,(299639/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[19],⟨areaIndex (4,5,9),false,(351707/500000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(20687/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(20687/62500)⟩, ⟨areaIndex (4,5,9),false,(351707/500000)⟩, ⟨areaIndex (2,4,9),false,(299639/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(5268/15625)⟩, ⟨areaIndex (0,4,5),true,(20687/62500)⟩, ⟨areaIndex (4,7,9),true,(174273/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(164273/1000000)⟩, ⟨areaIndex (3,5,7),true,(86447/500000)⟩, ⟨areaIndex (4,8,9),true,(97889/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(46643/500000)⟩, ⟨areaIndex (0,4,7),true,(44383/250000)⟩, ⟨areaIndex (1,7,9),true,(53401/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[14],⟨areaIndex (2,4,5),false,(106789/125000)⟩⟩, .regular ⟨.polynomial 16,[28],⟨areaIndex (2,3,4),false,(299639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[76, 11, 109, 22, 6, 29, 84],⟨areaIndex (4,5,7),true,(166621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[77, 12, 110, 23, 108, 18, 84],⟨areaIndex (4,7,8),true,(503/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[78, 13, 111, 24, 17, 26, 83],⟨areaIndex (5,7,8),true,(61599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[78, 23, 15, 25, 30, 94, 85],⟨areaIndex (3,7,9),true,(12387/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[77, 84, 19, 111, 39, 102, 18],⟨areaIndex (1,7,8),true,(52593/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[78, 85, 20, 112, 32, 87, 24],⟨areaIndex (3,8,9),true,(66601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[78, 13, 110, 18, 123, 11, 108],⟨areaIndex (1,2,7),true,(118811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[77, 27, 105, 0, 39, 38, 114],⟨areaIndex (0,7,8),true,(65917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[76, 17, 22, 107, 110, 99, 31],⟨areaIndex (2,7,9),true,(112249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[76, 87, 22, 23, 34, 93, 91],⟨areaIndex (3,4,7),true,(135647/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(135647/1000000)⟩, ⟨areaIndex (2,7,9),true,(112249/1000000)⟩, ⟨areaIndex (0,7,8),true,(65917/500000)⟩,
   ⟨areaIndex (1,2,7),true,(118811/1000000)⟩, ⟨areaIndex (3,8,9),true,(66601/500000)⟩, ⟨areaIndex (1,7,8),true,(52593/500000)⟩,
   ⟨areaIndex (3,7,9),true,(12387/100000)⟩, ⟨areaIndex (5,7,8),true,(61599/500000)⟩, ⟨areaIndex (4,7,8),true,(503/5000)⟩,
   ⟨areaIndex (4,5,7),true,(166621/500000)⟩, ⟨areaIndex (2,3,4),false,(299639/1000000)⟩, ⟨areaIndex (2,4,5),false,(106789/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[56, 19, 98, 21, 127, 38, 124],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 91, 35, 28, 13, 17],⟨areaIndex (0,5,8),true,(30799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[13, 92, 36, 29, 13],⟨areaIndex (2,5,8),false,(300983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 10, 98, 101, 42, 30],⟨areaIndex (2,4,7),true,(132819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[76, 94, 95, 97, 42, 44, 128],⟨areaIndex (0,1,8),true,(7041/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[77, 95, 96, 98, 128, 127, 17],⟨areaIndex (0,2,8),true,(71497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[78, 96, 97, 99, 12, 23, 94],⟨areaIndex (7,8,9),true,(13913/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[20, 25, 27, 97, 89, 88],⟨areaIndex (0,8,9),false,(763397/1000000)⟩⟩,
   .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [46, 87] ⟨areaIndex (0,1,4),true,(191117/1000000)⟩, .regular ⟨.polynomial 18,[104, 17],⟨areaIndex (2,4,5),true,(14009/20000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 129, 119],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 20,[130, 125, 17],⟨areaIndex (0,3,9),true,(30987/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(30987/100000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (2,4,5),true,(14009/20000)⟩,
   ⟨areaIndex (0,1,4),true,(191117/1000000)⟩, ⟨areaIndex (0,8,9),false,(763397/1000000)⟩, ⟨areaIndex (7,8,9),true,(13913/125000)⟩,
   ⟨areaIndex (0,2,8),true,(71497/200000)⟩, ⟨areaIndex (0,1,8),true,(7041/50000)⟩, ⟨areaIndex (2,4,7),true,(132819/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(300983/500000)⟩, ⟨areaIndex (0,5,8),true,(30799/200000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[129, 10, 102],⟨areaIndex (0,4,5),true,(67999/200000)⟩⟩, .regular ⟨.polynomial 40,[16, 18, 108],⟨areaIndex (1,2,8),true,(316997/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[123, 122, 14],⟨areaIndex (1,3,4),true,(321647/1000000)⟩⟩, .regular ⟨.polynomial 23,[113, 110, 22],⟨areaIndex (2,5,8),true,(154599/500000)⟩⟩,
   .regular ⟨.polynomial 24,[114, 17, 104],⟨areaIndex (2,5,9),true,(298249/1000000)⟩⟩, .regular ⟨.polynomial 25,[139, 115, 29, 13, 28],⟨areaIndex (0,2,7),true,(59139/500000)⟩⟩,
   .regular ⟨.polynomial 26,[44, 1, 119, 8, 74],⟨areaIndex (2,4,9),true,(75307/500000)⟩⟩, .regular ⟨.polynomial 2,[9, 114, 46, 117, 16],⟨areaIndex (2,4,7),true,(132833/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[123, 112, 121, 114, 30],⟨areaIndex (3,5,9),true,(55031/250000)⟩⟩, .regular ⟨.polynomial 28,[143, 115, 8, 47, 32],⟨areaIndex (0,3,4),true,(258439/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[144, 112, 139, 12, 105],⟨areaIndex (2,4,8),true,(159357/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 115, 4, 117, 36],⟨areaIndex (2,3,4),true,(152347/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(152347/1000000)⟩, ⟨areaIndex (2,4,8),true,(159357/1000000)⟩, ⟨areaIndex (0,3,4),true,(258439/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(55031/250000)⟩, ⟨areaIndex (2,4,7),true,(132833/1000000)⟩, ⟨areaIndex (2,4,9),true,(75307/500000)⟩,
   ⟨areaIndex (0,2,7),true,(59139/500000)⟩, ⟨areaIndex (2,5,9),true,(298249/1000000)⟩, ⟨areaIndex (2,5,8),true,(154599/500000)⟩,
   ⟨areaIndex (1,3,4),true,(321647/1000000)⟩, ⟨areaIndex (1,2,8),true,(316997/1000000)⟩, ⟨areaIndex (0,4,5),true,(67999/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[36, 114, 11, 8, 35],⟨areaIndex (0,5,8),true,(39771/250000)⟩⟩, .regular ⟨.polynomial 31,[15, 24, 12, 28, 37, 133, 110],⟨areaIndex (1,5,7),true,(17811/100000)⟩⟩,
   .regular ⟨.polynomial 32,[118, 29, 7, 135, 127, 134, 36],⟨areaIndex (1,7,9),true,(112487/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 125, 27, 39, 146, 17, 83],⟨areaIndex (0,4,7),true,(46489/250000)⟩⟩,
   .regular ⟨.polynomial 34,[122, 29, 7, 8, 120, 126, 41],⟨areaIndex (2,3,7),true,(49193/500000)⟩⟩, .regular ⟨.polynomial 35,[8, 6, 12, 122, 130, 119, 85],⟨areaIndex (4,8,9),true,(49559/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 118, 122, 128, 131, 39, 44],⟨areaIndex (3,5,7),true,(89789/500000)⟩⟩, .regular ⟨.polynomial 37,[123, 15, 12, 122, 132, 121, 41],⟨areaIndex (5,8,9),true,(85789/500000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 120, 126, 33, 22, 38, 88],⟨areaIndex (4,7,9),true,(91713/500000)⟩⟩, .regular ⟨.polynomial 41,[15, 152, 4],⟨areaIndex (0,2,3),true,(9677/31250)⟩⟩,
   .regular ⟨.polynomial 7,[151, 9, 124],⟨areaIndex (0,4,5),true,(86271/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 149, 2],⟨areaIndex (0,4,9),true,(231191/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(231191/500000)⟩, ⟨areaIndex (0,4,5),true,(86271/250000)⟩, ⟨areaIndex (0,2,3),true,(9677/31250)⟩,
   ⟨areaIndex (4,7,9),true,(91713/500000)⟩, ⟨areaIndex (5,8,9),true,(85789/500000)⟩, ⟨areaIndex (3,5,7),true,(89789/500000)⟩,
   ⟨areaIndex (4,8,9),true,(49559/500000)⟩, ⟨areaIndex (2,3,7),true,(49193/500000)⟩, ⟨areaIndex (0,4,7),true,(46489/250000)⟩,
   ⟨areaIndex (1,7,9),true,(112487/1000000)⟩, ⟨areaIndex (1,5,7),true,(17811/100000)⟩, ⟨areaIndex (0,5,8),true,(39771/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[126, 6, 4],⟨areaIndex (4,5,9),true,(22731/62500)⟩⟩, .regular ⟨.polynomial 11,[27],⟨areaIndex (2,4,9),false,(5991/20000)⟩⟩,
   .regular ⟨.polynomial 12,[21],⟨areaIndex (4,5,9),false,(701751/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (0,2,5),true,(86271/250000)⟩⟩,
   .regular ⟨.polynomial 16,[16],⟨areaIndex (2,4,5),false,(847653/1000000)⟩⟩, .regular ⟨.polynomial 16,[31],⟨areaIndex (2,3,4),false,(5991/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[128, 13, 161, 24, 7, 32, 136],⟨areaIndex (4,5,7),true,(167643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[129, 14, 162, 25, 160, 20, 136],⟨areaIndex (4,7,8),true,(100601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[130, 15, 163, 26, 19, 28, 135],⟨areaIndex (5,7,8),true,(62887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[95, 140, 47, 27, 33, 146, 49],⟨areaIndex (3,7,9),true,(126079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[129, 136, 21, 163, 45, 154, 20],⟨areaIndex (1,7,8),true,(106603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[130, 137, 22, 164, 13, 23, 150],⟨areaIndex (2,3,8),true,(102557/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(102557/500000)⟩, ⟨areaIndex (1,7,8),true,(106603/1000000)⟩, ⟨areaIndex (3,7,9),true,(126079/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(62887/500000)⟩, ⟨areaIndex (4,7,8),true,(100601/1000000)⟩, ⟨areaIndex (4,5,7),true,(167643/500000)⟩,
   ⟨areaIndex (2,3,4),false,(5991/20000)⟩, ⟨areaIndex (2,4,5),false,(847653/1000000)⟩, ⟨areaIndex (0,2,5),true,(86271/250000)⟩,
   ⟨areaIndex (4,5,9),false,(701751/1000000)⟩, ⟨areaIndex (2,4,9),false,(5991/20000)⟩, ⟨areaIndex (4,5,9),true,(22731/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[131, 138, 23, 165, 36, 140, 27],⟨areaIndex (3,8,9),true,(134709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[132, 139, 24, 166, 13, 12],⟨areaIndex (4,8,9),true,(100163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 43, 164, 52, 177, 36, 162],⟨areaIndex (1,2,7),true,(3759/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[131, 31, 159, 0, 46, 45, 168],⟨areaIndex (0,7,8),true,(66697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[130, 21, 26, 161, 164, 153, 35],⟨areaIndex (2,7,9),true,(56203/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[130, 141, 26, 27, 38, 147, 145],⟨areaIndex (3,4,7),true,(34343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[110, 23, 152, 25, 181, 43, 178],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 145, 39, 32, 15, 20],⟨areaIndex (0,5,8),true,(20467/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 146, 40, 33, 15],⟨areaIndex (2,5,8),false,(18603/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 12, 152, 155, 160, 9],⟨areaIndex (2,3,7),true,(19851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 13, 153, 156, 48, 35],⟨areaIndex (2,4,7),true,(134323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[131, 149, 150, 152, 48, 50, 183],⟨areaIndex (0,1,8),true,(28759/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(28759/200000)⟩, ⟨areaIndex (2,4,7),true,(134323/1000000)⟩, ⟨areaIndex (2,3,7),true,(19851/200000)⟩,
   ⟨areaIndex (2,5,8),false,(18603/31250)⟩, ⟨areaIndex (0,5,8),true,(20467/125000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩,
   ⟨areaIndex (3,4,7),true,(34343/250000)⟩, ⟨areaIndex (2,7,9),true,(56203/500000)⟩, ⟨areaIndex (0,7,8),true,(66697/500000)⟩,
   ⟨areaIndex (1,2,7),true,(3759/31250)⟩, ⟨areaIndex (4,8,9),true,(100163/1000000)⟩, ⟨areaIndex (3,8,9),true,(134709/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[132, 150, 151, 153, 26, 182, 20],⟨areaIndex (0,2,8),true,(365089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[133, 151, 152, 154, 15, 28, 149],⟨areaIndex (7,8,9),true,(56579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[23, 30, 12, 152, 144, 143],⟨areaIndex (0,8,9),false,(763121/1000000)⟩⟩, .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [52, 142] ⟨areaIndex (0,1,4),true,(19307/100000)⟩,
   .regular ⟨.polynomial 18,[159, 20],⟨areaIndex (2,4,5),true,(700451/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 184, 174],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 20,[185, 180, 20],⟨areaIndex (0,3,9),true,(312079/1000000)⟩⟩, .regular ⟨.polynomial 21,[184, 11, 157],⟨areaIndex (0,4,5),true,(43717/125000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 21, 163],⟨areaIndex (1,2,8),true,(319891/1000000)⟩⟩, .regular ⟨.polynomial 22,[178, 177, 15],⟨areaIndex (1,3,4),true,(80843/250000)⟩⟩,
   .regular ⟨.polynomial 23,[168, 165, 25],⟨areaIndex (2,5,8),true,(155887/500000)⟩⟩, .regular ⟨.polynomial 24,[169, 18, 159],⟨areaIndex (2,5,9),true,(149203/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(149203/500000)⟩, ⟨areaIndex (2,5,8),true,(155887/500000)⟩, ⟨areaIndex (1,3,4),true,(80843/250000)⟩,
   ⟨areaIndex (1,2,8),true,(319891/1000000)⟩, ⟨areaIndex (0,4,5),true,(43717/125000)⟩, ⟨areaIndex (0,3,9),true,(312079/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (2,4,5),true,(700451/1000000)⟩, ⟨areaIndex (0,1,4),true,(19307/100000)⟩,
   ⟨areaIndex (0,8,9),false,(763121/1000000)⟩, ⟨areaIndex (7,8,9),true,(56579/500000)⟩, ⟨areaIndex (0,2,8),true,(365089/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[162, 22, 40],⟨areaIndex (4,5,9),true,(364741/1000000)⟩⟩, .regular ⟨.polynomial 25,[195, 171, 33, 14, 32],⟨areaIndex (0,2,7),true,(30507/250000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 2, 175, 9, 130],⟨areaIndex (2,4,9),true,(76701/500000)⟩⟩, .regular ⟨.polynomial 27,[178, 167, 176, 169, 33],⟨areaIndex (3,5,9),true,(220189/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[198, 170, 8, 52, 35],⟨areaIndex (0,3,4),true,(264891/1000000)⟩⟩, .regular ⟨.polynomial 45,[194, 4, 41, 167, 160],⟨areaIndex (4,8,9),true,(10029/100000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 170, 3, 172, 39],⟨areaIndex (2,3,4),true,(19227/125000)⟩⟩, .regular ⟨.polynomial 30,[39, 169, 11, 8, 38],⟨areaIndex (0,5,8),true,(5203/31250)⟩⟩,
   .regular ⟨.polynomial 31,[15, 25, 12, 29, 40, 188, 165],⟨areaIndex (1,5,7),true,(90927/500000)⟩⟩, .regular ⟨.polynomial 32,[173, 30, 6, 190, 182, 189, 39],⟨areaIndex (1,7,9),true,(28461/250000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 180, 28, 42, 201, 17, 138],⟨areaIndex (0,4,7),true,(38053/200000)⟩⟩, .regular ⟨.polynomial 36,[4, 171, 175, 181, 184, 40, 45],⟨areaIndex (3,5,7),true,(90361/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(90361/500000)⟩, ⟨areaIndex (0,4,7),true,(38053/200000)⟩, ⟨areaIndex (1,7,9),true,(28461/250000)⟩,
   ⟨areaIndex (1,5,7),true,(90927/500000)⟩, ⟨areaIndex (0,5,8),true,(5203/31250)⟩, ⟨areaIndex (2,3,4),true,(19227/125000)⟩,
   ⟨areaIndex (4,8,9),true,(10029/100000)⟩, ⟨areaIndex (0,3,4),true,(264891/1000000)⟩, ⟨areaIndex (3,5,9),true,(220189/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(76701/500000)⟩, ⟨areaIndex (0,2,7),true,(30507/250000)⟩, ⟨areaIndex (4,5,9),true,(364741/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[176, 13, 9, 175, 185, 174, 42],⟨areaIndex (5,8,9),true,(86647/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 173, 179, 32, 20, 39, 141],⟨areaIndex (4,7,9),true,(92911/500000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 205, 28],⟨areaIndex (0,2,3),true,(314283/1000000)⟩⟩, .regular ⟨.polynomial 7,[204, 7, 177],⟨areaIndex (0,4,5),true,(22031/62500)⟩⟩,
   .regular ⟨.polynomial 42,[5, 202, 2],⟨areaIndex (0,4,9),true,(469087/1000000)⟩⟩, .regular ⟨.polynomial 43,[179, 11, 4],⟨areaIndex (4,5,9),true,(45823/125000)⟩⟩,
   .regular ⟨.polynomial 11,[25],⟨areaIndex (2,4,9),false,(299549/1000000)⟩⟩, .regular ⟨.polynomial 12,[19],⟨areaIndex (4,5,9),false,(350797/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (0,2,5),true,(22031/62500)⟩⟩, .regular ⟨.polynomial 16,[14],⟨areaIndex (2,4,5),false,(105773/125000)⟩⟩,
   .regular ⟨.polynomial 16,[29],⟨areaIndex (2,3,4),false,(299549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[181, 37, 214, 21, 7, 30, 189],⟨areaIndex (4,5,7),true,(336263/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(336263/1000000)⟩, ⟨areaIndex (2,3,4),false,(299549/1000000)⟩, ⟨areaIndex (2,4,5),false,(105773/125000)⟩,
   ⟨areaIndex (0,2,5),true,(22031/62500)⟩, ⟨areaIndex (4,5,9),false,(350797/500000)⟩, ⟨areaIndex (2,4,9),false,(299549/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(45823/125000)⟩, ⟨areaIndex (0,4,9),true,(469087/1000000)⟩, ⟨areaIndex (0,4,5),true,(22031/62500)⟩,
   ⟨areaIndex (0,2,3),true,(314283/1000000)⟩, ⟨areaIndex (4,7,9),true,(92911/500000)⟩, ⟨areaIndex (5,8,9),true,(86647/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[182, 38, 215, 22, 16, 25, 187],⟨areaIndex (5,7,8),true,(63523/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[147, 192, 45, 23, 30, 198, 48],⟨areaIndex (3,7,9),true,(31699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[181, 188, 18, 215, 43, 206, 17],⟨areaIndex (1,7,8),true,(53553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[182, 189, 19, 216, 12, 20, 202],⟨areaIndex (2,3,8),true,(206787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[183, 190, 20, 217, 33, 192, 24],⟨areaIndex (3,8,9),true,(26997/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[184, 191, 21, 218, 12, 11],⟨areaIndex (4,8,9),true,(50663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[39, 40, 216, 50, 229, 33, 214],⟨areaIndex (1,2,7),true,(2413/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[183, 44, 211, 0, 43, 42, 220],⟨areaIndex (0,7,8),true,(33733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[182, 20, 23, 213, 216, 205, 32],⟨areaIndex (2,7,9),true,(112421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[182, 193, 23, 24, 35, 199, 197],⟨areaIndex (3,4,7),true,(68903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[162, 22, 204, 48, 233, 40, 230],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 197, 36, 84, 14, 19],⟨areaIndex (0,5,8),true,(168617/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(168617/1000000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩, ⟨areaIndex (3,4,7),true,(68903/500000)⟩,
   ⟨areaIndex (2,7,9),true,(112421/1000000)⟩, ⟨areaIndex (0,7,8),true,(33733/250000)⟩, ⟨areaIndex (1,2,7),true,(2413/20000)⟩,
   ⟨areaIndex (4,8,9),true,(50663/500000)⟩, ⟨areaIndex (3,8,9),true,(26997/200000)⟩, ⟨areaIndex (2,3,8),true,(206787/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(53553/500000)⟩, ⟨areaIndex (3,7,9),true,(31699/250000)⟩, ⟨areaIndex (5,7,8),true,(63523/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 198, 37, 85, 14],⟨areaIndex (2,5,8),false,(593827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 12, 204, 207, 212, 9],⟨areaIndex (2,3,7),true,(49881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 13, 205, 208, 45, 87],⟨areaIndex (2,4,7),true,(26931/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[183, 201, 202, 204, 45, 47, 235],⟨areaIndex (0,1,8),true,(144179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[184, 202, 203, 205, 25, 234, 19],⟨areaIndex (0,2,8),true,(36941/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[185, 203, 204, 206, 15, 27, 201],⟨areaIndex (7,8,9),true,(56833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[22, 29, 12, 204, 196, 195],⟨areaIndex (0,8,9),false,(152619/200000)⟩⟩, .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [49, 194] ⟨areaIndex (0,1,4),true,(193321/1000000)⟩,
   .regular ⟨.polynomial 19,[9, 235, 225],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 20,[236, 231, 19],⟨areaIndex (0,3,9),true,(78199/250000)⟩⟩,
   .regular ⟨.polynomial 21,[235, 10, 208],⟨areaIndex (0,4,5),true,(354617/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 20, 214],⟨areaIndex (1,2,8),true,(80189/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(80189/250000)⟩, ⟨areaIndex (0,4,5),true,(354617/1000000)⟩, ⟨areaIndex (0,3,9),true,(78199/250000)⟩,
   ⟨areaIndex (0,1,3),true,(38317/125000)⟩, ⟨areaIndex (0,1,4),true,(193321/1000000)⟩, ⟨areaIndex (0,8,9),false,(152619/200000)⟩,
   ⟨areaIndex (7,8,9),true,(56833/500000)⟩, ⟨areaIndex (0,2,8),true,(36941/100000)⟩, ⟨areaIndex (0,1,8),true,(144179/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(26931/200000)⟩, ⟨areaIndex (2,3,7),true,(49881/500000)⟩, ⟨areaIndex (2,5,8),false,(593827/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[229, 228, 14],⟨areaIndex (1,3,4),true,(161903/500000)⟩⟩, .regular ⟨.polynomial 23,[219, 216, 24],⟨areaIndex (2,5,8),true,(156523/500000)⟩⟩,
   .regular ⟨.polynomial 24,[220, 17, 210],⟨areaIndex (2,5,9),true,(298421/1000000)⟩⟩, .regular ⟨.polynomial 44,[213, 21, 38],⟨areaIndex (4,5,9),true,(18381/50000)⟩⟩,
   .regular ⟨.polynomial 25,[246, 222, 31, 13, 30],⟨areaIndex (0,2,7),true,(24711/200000)⟩⟩, .regular ⟨.polynomial 26,[46, 2, 226, 60, 181],⟨areaIndex (2,4,9),true,(154013/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[229, 218, 227, 220, 31],⟨areaIndex (3,5,9),true,(22019/100000)⟩⟩, .regular ⟨.polynomial 28,[249, 221, 8, 48, 33],⟨areaIndex (0,3,4),true,(53369/200000)⟩⟩,
   .regular ⟨.polynomial 45,[245, 4, 39, 218, 211],⟨areaIndex (4,8,9),true,(25363/250000)⟩⟩, .regular ⟨.polynomial 29,[64, 221, 3, 223, 37],⟨areaIndex (2,3,4),true,(77047/500000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 220, 11, 8, 36],⟨areaIndex (0,5,8),true,(169931/1000000)⟩⟩, .regular ⟨.polynomial 31,[66, 24, 12, 28, 38, 239, 216],⟨areaIndex (1,5,7),true,(91753/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(91753/500000)⟩, ⟨areaIndex (0,5,8),true,(169931/1000000)⟩, ⟨areaIndex (2,3,4),true,(77047/500000)⟩,
   ⟨areaIndex (4,8,9),true,(25363/250000)⟩, ⟨areaIndex (0,3,4),true,(53369/200000)⟩, ⟨areaIndex (3,5,9),true,(22019/100000)⟩,
   ⟨areaIndex (2,4,9),true,(154013/1000000)⟩, ⟨areaIndex (0,2,7),true,(24711/200000)⟩, ⟨areaIndex (4,5,9),true,(18381/50000)⟩,
   ⟨areaIndex (2,5,9),true,(298421/1000000)⟩, ⟨areaIndex (2,5,8),true,(156523/500000)⟩, ⟨areaIndex (1,3,4),true,(161903/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[224, 29, 6, 241, 233, 240, 37],⟨areaIndex (1,7,9),true,(114147/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 231, 27, 40, 252, 68, 189],⟨areaIndex (0,4,7),true,(96071/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 222, 226, 232, 235, 38, 43],⟨areaIndex (3,5,7),true,(22639/125000)⟩⟩, .regular ⟨.polynomial 37,[227, 13, 9, 226, 236, 225, 40],⟨areaIndex (5,8,9),true,(173879/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 224, 230, 31, 71, 38, 192],⟨areaIndex (4,7,9),true,(186561/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 256, 27],⟨areaIndex (0,2,3),true,(316317/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[255, 7, 228],⟨areaIndex (0,4,5),true,(355931/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 253, 2],⟨areaIndex (0,4,9),true,(471703/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[230, 11, 4],⟨areaIndex (4,5,9),true,(368331/1000000)⟩⟩, .regular ⟨.polynomial 12,[18],⟨areaIndex (4,5,9),false,(701579/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(355931/1000000)⟩⟩, .regular ⟨.polynomial 16,[13],⟨areaIndex (2,4,5),false,(422953/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(422953/500000)⟩, ⟨areaIndex (0,2,5),true,(355931/1000000)⟩, ⟨areaIndex (4,5,9),false,(701579/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(368331/1000000)⟩, ⟨areaIndex (0,4,9),true,(471703/1000000)⟩, ⟨areaIndex (0,4,5),true,(355931/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(316317/1000000)⟩, ⟨areaIndex (4,7,9),true,(186561/1000000)⟩, ⟨areaIndex (5,8,9),true,(173879/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(22639/125000)⟩, ⟨areaIndex (0,4,7),true,(96071/500000)⟩, ⟨areaIndex (1,7,9),true,(114147/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[230, 34, 263, 19, 5, 79, 238],⟨areaIndex (4,5,7),true,(336731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[231, 35, 264, 20, 14, 23, 236],⟨areaIndex (5,7,8),true,(6383/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[196, 241, 42, 21, 28, 247, 45],⟨areaIndex (3,7,9),true,(63507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[230, 237, 16, 264, 40, 255, 15],⟨areaIndex (1,7,8),true,(6707/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[231, 238, 17, 265, 10, 18, 251],⟨areaIndex (2,3,8),true,(51811/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[232, 239, 18, 266, 31, 241, 22],⟨areaIndex (3,8,9),true,(4221/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[233, 240, 19, 267, 10, 9],⟨areaIndex (4,8,9),true,(20371/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[36, 37, 265, 47, 278, 31, 263],⟨areaIndex (1,2,7),true,(120757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[232, 41, 260, 0, 40, 39, 269],⟨areaIndex (0,7,8),true,(67773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[231, 18, 21, 262, 265, 254, 30],⟨areaIndex (2,7,9),true,(56211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[231, 242, 21, 22, 33, 248, 246],⟨areaIndex (3,4,7),true,(137907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[211, 20, 253, 45, 282, 38, 279],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (3,4,7),true,(137907/1000000)⟩, ⟨areaIndex (2,7,9),true,(56211/500000)⟩,
   ⟨areaIndex (0,7,8),true,(67773/500000)⟩, ⟨areaIndex (1,2,7),true,(120757/1000000)⟩, ⟨areaIndex (4,8,9),true,(20371/200000)⟩,
   ⟨areaIndex (3,8,9),true,(4221/31250)⟩, ⟨areaIndex (2,3,8),true,(51811/250000)⟩, ⟨areaIndex (1,7,8),true,(6707/62500)⟩,
   ⟨areaIndex (3,7,9),true,(63507/500000)⟩, ⟨areaIndex (5,7,8),true,(6383/50000)⟩, ⟨areaIndex (4,5,7),true,(336731/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 246, 34, 133, 13, 17],⟨areaIndex (0,5,8),true,(170851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[13, 247, 35, 134, 13],⟨areaIndex (2,5,8),false,(593549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 12, 253, 256, 261, 9],⟨areaIndex (2,3,7),true,(99881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 13, 254, 257, 94, 136],⟨areaIndex (2,4,7),true,(67359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[232, 250, 251, 253, 43, 44, 284],⟨areaIndex (0,1,8),true,(36057/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[233, 251, 252, 254, 23, 283, 18],⟨areaIndex (0,2,8),true,(371341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[234, 252, 253, 255, 15, 25, 250],⟨areaIndex (7,8,9),true,(113823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[21, 27, 12, 253, 245, 244],⟨areaIndex (0,8,9),false,(763093/1000000)⟩⟩,
   .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [47, 243] ⟨areaIndex (0,1,4),true,(193353/1000000)⟩, .regular ⟨.polynomial 19,[9, 284, 274],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[285, 280, 19],⟨areaIndex (0,3,9),true,(156507/500000)⟩⟩, .regular ⟨.polynomial 21,[284, 10, 257],⟨areaIndex (0,4,5),true,(356851/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(356851/1000000)⟩, ⟨areaIndex (0,3,9),true,(156507/500000)⟩, ⟨areaIndex (0,1,3),true,(306543/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(193353/1000000)⟩, ⟨areaIndex (0,8,9),false,(763093/1000000)⟩, ⟨areaIndex (7,8,9),true,(113823/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(371341/1000000)⟩, ⟨areaIndex (0,1,8),true,(36057/250000)⟩, ⟨areaIndex (2,4,7),true,(67359/500000)⟩,
   ⟨areaIndex (2,3,7),true,(99881/1000000)⟩, ⟨areaIndex (2,5,8),false,(593549/1000000)⟩, ⟨areaIndex (0,5,8),true,(170851/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[16, 20, 263],⟨areaIndex (1,2,8),true,(321069/1000000)⟩⟩, .regular ⟨.polynomial 23,[267, 264, 23],⟨areaIndex (2,5,8),true,(15683/50000)⟩⟩,
   .regular ⟨.polynomial 24,[268, 16, 258],⟨areaIndex (2,5,9),true,(149211/500000)⟩⟩, .regular ⟨.polynomial 44,[261, 20, 35],⟨areaIndex (4,5,9),true,(184367/500000)⟩⟩,
   .regular ⟨.polynomial 25,[294, 270, 29, 12, 28],⟨areaIndex (0,2,7),true,(15521/125000)⟩⟩, .regular ⟨.polynomial 26,[43, 2, 274, 108, 229],⟨areaIndex (2,4,9),true,(9633/62500)⟩⟩,
   .regular ⟨.polynomial 28,[296, 268, 6, 44, 30],⟨areaIndex (0,3,4),true,(267457/1000000)⟩⟩, .regular ⟨.polynomial 45,[292, 3, 35, 265, 258],⟨areaIndex (4,8,9),true,(6369/62500)⟩⟩,
   .regular ⟨.polynomial 29,[111, 268, 2, 270, 34],⟨areaIndex (2,3,4),true,(154143/1000000)⟩⟩, .regular ⟨.polynomial 30,[34, 267, 9, 7, 33],⟨areaIndex (0,5,8),true,(171451/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[113, 22, 10, 26, 35, 286, 263],⟨areaIndex (1,5,7),true,(184231/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 277, 24, 36, 298, 114, 235],⟨areaIndex (0,4,7),true,(192927/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(192927/1000000)⟩, ⟨areaIndex (1,5,7),true,(184231/1000000)⟩, ⟨areaIndex (0,5,8),true,(171451/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(154143/1000000)⟩, ⟨areaIndex (4,8,9),true,(6369/62500)⟩, ⟨areaIndex (0,3,4),true,(267457/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(9633/62500)⟩, ⟨areaIndex (0,2,7),true,(15521/125000)⟩, ⟨areaIndex (4,5,9),true,(184367/500000)⟩,
   ⟨areaIndex (2,5,9),true,(149211/500000)⟩, ⟨areaIndex (2,5,8),true,(15683/50000)⟩, ⟨areaIndex (1,2,8),true,(321069/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[3, 268, 272, 278, 281, 35, 89],⟨areaIndex (3,5,7),true,(181273/1000000)⟩⟩, .regular ⟨.polynomial 37,[273, 11, 7, 272, 282, 271, 86],⟨areaIndex (5,8,9),true,(87053/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 270, 276, 28, 117, 35, 238],⟨areaIndex (4,7,9),true,(186779/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 302, 24],⟨areaIndex (0,2,3),true,(317049/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[301, 6, 274],⟨areaIndex (0,4,5),true,(357451/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 299, 2],⟨areaIndex (0,4,9),true,(236353/500000)⟩⟩,
   .regular ⟨.polynomial 43,[276, 10, 4],⟨areaIndex (4,5,9),true,(36901/100000)⟩⟩, .regular ⟨.polynomial 12,[16],⟨areaIndex (4,5,9),false,(350789/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,2,5),true,(357451/1000000)⟩⟩, .regular ⟨.polynomial 16,[12],⟨areaIndex (2,4,5),false,(845857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[276, 31, 309, 17, 12, 20, 281],⟨areaIndex (5,7,8),true,(15991/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[241, 286, 38, 18, 24, 292, 41],⟨areaIndex (3,7,9),true,(12709/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(12709/100000)⟩, ⟨areaIndex (5,7,8),true,(15991/125000)⟩, ⟨areaIndex (2,4,5),false,(845857/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(357451/1000000)⟩, ⟨areaIndex (4,5,9),false,(350789/500000)⟩, ⟨areaIndex (4,5,9),true,(36901/100000)⟩,
   ⟨areaIndex (0,4,9),true,(236353/500000)⟩, ⟨areaIndex (0,4,5),true,(357451/1000000)⟩, ⟨areaIndex (0,2,3),true,(317049/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(186779/1000000)⟩, ⟨areaIndex (5,8,9),true,(87053/500000)⟩, ⟨areaIndex (3,5,7),true,(181273/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[275, 282, 14, 309, 36, 300, 13],⟨areaIndex (1,7,8),true,(107401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[276, 283, 15, 310, 9, 16, 296],⟨areaIndex (2,3,8),true,(20737/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[277, 284, 16, 311, 27, 286, 67],⟨areaIndex (3,8,9),true,(135099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[278, 285, 17, 312, 9, 8],⟨areaIndex (4,8,9),true,(102059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[32, 33, 310, 43, 323, 27, 308],⟨areaIndex (1,2,7),true,(24159/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[277, 37, 305, 0, 36, 35, 314],⟨areaIndex (0,7,8),true,(135793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[276, 17, 19, 307, 310, 299, 27],⟨areaIndex (2,7,9),true,(112423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[255, 18, 297, 40, 326, 33, 323],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 290, 30, 177, 11, 15],⟨areaIndex (0,5,8),true,(3437/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[11, 291, 31, 178, 11],⟨areaIndex (2,5,8),false,(1187/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 11, 297, 300, 305, 8],⟨areaIndex (2,3,7),true,(99909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 12, 298, 301, 138, 180],⟨areaIndex (2,4,7),true,(134729/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(134729/1000000)⟩, ⟨areaIndex (2,3,7),true,(99909/1000000)⟩, ⟨areaIndex (2,5,8),false,(1187/2000)⟩,
   ⟨areaIndex (0,5,8),true,(3437/20000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩, ⟨areaIndex (2,7,9),true,(112423/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(135793/1000000)⟩, ⟨areaIndex (1,2,7),true,(24159/200000)⟩, ⟨areaIndex (4,8,9),true,(102059/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(135099/1000000)⟩, ⟨areaIndex (2,3,8),true,(20737/100000)⟩, ⟨areaIndex (1,7,8),true,(107401/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[276, 294, 295, 297, 38, 39, 328],⟨areaIndex (0,1,8),true,(72117/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[277, 295, 296, 298, 21, 327, 16],⟨areaIndex (0,2,8),true,(186041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[278, 296, 297, 299, 14, 23, 294],⟨areaIndex (7,8,9),true,(113871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[19, 25, 11, 297, 289, 288],⟨areaIndex (0,8,9),false,(190773/250000)⟩⟩,
   .support 17 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [42, 287] ⟨areaIndex (0,1,4),true,(96679/500000)⟩, .regular ⟨.polynomial 19,[9, 328, 318],⟨areaIndex (0,1,3),true,(19159/62500)⟩⟩,
   .regular ⟨.polynomial 20,[329, 324, 18],⟨areaIndex (0,3,9),true,(31309/100000)⟩⟩, .regular ⟨.polynomial 21,[328, 10, 301],⟨areaIndex (0,4,5),true,(7157/20000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 19, 307],⟨areaIndex (1,2,8),true,(80299/250000)⟩⟩, .regular ⟨.polynomial 23,[311, 308, 22],⟨areaIndex (2,5,8),true,(39241/125000)⟩⟩,
   .regular ⟨.polynomial 24,[312, 15, 302],⟨areaIndex (2,5,9),true,(298423/1000000)⟩⟩, .regular ⟨.polynomial 25,[337, 313, 26, 11, 25],⟨areaIndex (0,2,7),true,(62211/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(62211/500000)⟩, ⟨areaIndex (2,5,9),true,(298423/1000000)⟩, ⟨areaIndex (2,5,8),true,(39241/125000)⟩,
   ⟨areaIndex (1,2,8),true,(80299/250000)⟩, ⟨areaIndex (0,4,5),true,(7157/20000)⟩, ⟨areaIndex (0,3,9),true,(31309/100000)⟩,
   ⟨areaIndex (0,1,3),true,(19159/62500)⟩, ⟨areaIndex (0,1,4),true,(96679/500000)⟩, ⟨areaIndex (0,8,9),false,(190773/250000)⟩,
   ⟨areaIndex (7,8,9),true,(113871/1000000)⟩, ⟨areaIndex (0,2,8),true,(186041/500000)⟩, ⟨areaIndex (0,1,8),true,(72117/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 26,[39, 1, 317, 151, 272],⟨areaIndex (2,4,9),true,(154149/1000000)⟩⟩, .regular ⟨.polynomial 29,[152, 309, 0, 311, 29],⟨areaIndex (2,3,4),true,(154151/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 308, 6, 4, 28],⟨areaIndex (0,5,8),true,(172111/1000000)⟩⟩, .regular ⟨.polynomial 31,[154, 19, 7, 22, 30, 327, 304],⟨areaIndex (1,5,7),true,(46137/250000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 308, 314, 21, 155, 28, 276],⟨areaIndex (4,7,9),true,(93427/500000)⟩⟩, .regular ⟨.polynomial 41,[5, 340, 18],⟨areaIndex (0,2,3),true,(317331/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[339, 3, 312],⟨areaIndex (0,4,5),true,(358111/1000000)⟩⟩, .regular ⟨.polynomial 12,[8],⟨areaIndex (4,5,9),false,(701577/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1],⟨areaIndex (0,2,5),true,(358111/1000000)⟩⟩, .regular ⟨.polynomial 16,[7],⟨areaIndex (2,4,5),false,(845849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[312, 23, 345, 10, 7, 12, 317],⟨areaIndex (5,7,8),true,(128043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[277, 322, 29, 11, 16, 328, 32],⟨areaIndex (3,7,9),true,(63559/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(63559/500000)⟩, ⟨areaIndex (5,7,8),true,(128043/1000000)⟩, ⟨areaIndex (2,4,5),false,(845849/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(358111/1000000)⟩, ⟨areaIndex (4,5,9),false,(701577/1000000)⟩, ⟨areaIndex (0,4,5),true,(358111/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(317331/1000000)⟩, ⟨areaIndex (4,7,9),true,(93427/500000)⟩, ⟨areaIndex (1,5,7),true,(46137/250000)⟩,
   ⟨areaIndex (0,5,8),true,(172111/1000000)⟩, ⟨areaIndex (2,3,4),true,(154151/1000000)⟩, ⟨areaIndex (2,4,9),true,(154149/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[311, 318, 9, 345, 28, 336, 8],⟨areaIndex (1,7,8),true,(1343/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[312, 319, 10, 346, 7, 11, 332],⟨areaIndex (2,3,8),true,(207411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[313, 320, 11, 347, 19, 322, 103],⟨areaIndex (3,8,9),true,(33777/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[23, 24, 345, 33, 358, 18, 343],⟨areaIndex (1,2,7),true,(12081/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[312, 28, 340, 0, 27, 26, 349],⟨areaIndex (0,7,8),true,(27177/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 323, 19, 210, 8, 10],⟨areaIndex (0,5,8),true,(86141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 324, 20, 211, 8],⟨areaIndex (2,5,8),false,(148373/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 8, 330, 333, 338, 5],⟨areaIndex (2,3,7),true,(99917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 9, 331, 334, 171, 213],⟨areaIndex (2,4,7),true,(134731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[309, 327, 328, 330, 27, 28, 361],⟨areaIndex (0,1,8),true,(28847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[310, 328, 329, 331, 16, 360, 13],⟨areaIndex (0,2,8),true,(18619/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[311, 329, 330, 332, 11, 18, 327],⟨areaIndex (7,8,9),true,(113887/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(113887/1000000)⟩, ⟨areaIndex (0,2,8),true,(18619/50000)⟩, ⟨areaIndex (0,1,8),true,(28847/200000)⟩,
   ⟨areaIndex (2,4,7),true,(134731/1000000)⟩, ⟨areaIndex (2,3,7),true,(99917/1000000)⟩, ⟨areaIndex (2,5,8),false,(148373/250000)⟩,
   ⟨areaIndex (0,5,8),true,(86141/500000)⟩, ⟨areaIndex (0,7,8),true,(27177/200000)⟩, ⟨areaIndex (1,2,7),true,(12081/100000)⟩,
   ⟨areaIndex (3,8,9),true,(33777/250000)⟩, ⟨areaIndex (2,3,8),true,(207411/1000000)⟩, ⟨areaIndex (1,7,8),true,(1343/12500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 20,[359, 354, 12],⟨areaIndex (0,3,9),true,(156559/500000)⟩⟩, .regular ⟨.polynomial 21,[358, 7, 331],⟨areaIndex (0,4,5),true,(179141/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 13, 337],⟨areaIndex (1,2,8),true,(257/800)⟩⟩, .regular ⟨.polynomial 23,[341, 338, 16],⟨areaIndex (2,5,8),true,(314043/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[366, 342, 19, 7, 18],⟨areaIndex (0,2,7),true,(12453/100000)⟩⟩, .regular ⟨.polynomial 26,[27, 30, 346, 180, 301],⟨areaIndex (2,4,9),true,(19269/125000)⟩⟩,
   .regular ⟨.polynomial 29,[181, 338, 0, 340, 22],⟨areaIndex (2,3,4),true,(154153/1000000)⟩⟩, .regular ⟨.polynomial 30,[22, 337, 5, 3, 21],⟨areaIndex (0,5,8),true,(34479/200000)⟩⟩,
   .regular ⟨.polynomial 31,[183, 48, 6, 16, 23, 356, 333],⟨areaIndex (1,5,7),true,(46171/250000)⟩⟩, .regular ⟨.polynomial 38,[2, 337, 343, 50, 184, 21, 305],⟨areaIndex (4,7,9),true,(93441/500000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 369, 14],⟨areaIndex (0,2,3),true,(317447/1000000)⟩⟩, .regular ⟨.polynomial 7,[368, 3, 341],⟨areaIndex (0,4,5),true,(71679/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(71679/200000)⟩, ⟨areaIndex (0,2,3),true,(317447/1000000)⟩, ⟨areaIndex (4,7,9),true,(93441/500000)⟩,
   ⟨areaIndex (1,5,7),true,(46171/250000)⟩, ⟨areaIndex (0,5,8),true,(34479/200000)⟩, ⟨areaIndex (2,3,4),true,(154153/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(19269/125000)⟩, ⟨areaIndex (0,2,7),true,(12453/100000)⟩, ⟨areaIndex (2,5,8),true,(314043/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(257/800)⟩, ⟨areaIndex (0,4,5),true,(179141/500000)⟩, ⟨areaIndex (0,3,9),true,(156559/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(71679/200000)⟩⟩, .regular ⟨.polynomial 16,[6],⟨areaIndex (2,4,5),false,(845847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[340, 18, 373, 9, 6, 10, 345],⟨areaIndex (5,7,8),true,(32023/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[305, 350, 22, 10, 14, 356, 24],⟨areaIndex (3,7,9),true,(127129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[339, 346, 8, 373, 56, 364, 7],⟨areaIndex (1,7,8),true,(1679/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[340, 347, 9, 374, 6, 10, 360],⟨areaIndex (2,3,8),true,(103713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[341, 348, 10, 375, 17, 350, 131],⟨areaIndex (3,8,9),true,(135111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[51, 19, 373, 26, 386, 16, 371],⟨areaIndex (1,2,7),true,(120817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[340, 23, 368, 0, 22, 21, 377],⟨areaIndex (0,7,8),true,(135921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 351, 17, 238, 8, 9],⟨areaIndex (0,5,8),true,(43117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 352, 18, 239, 8],⟨areaIndex (2,5,8),false,(59349/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[0, 8, 358, 361, 366, 5],⟨areaIndex (2,3,7),true,(99919/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(99919/1000000)⟩, ⟨areaIndex (2,5,8),false,(59349/100000)⟩, ⟨areaIndex (0,5,8),true,(43117/250000)⟩,
   ⟨areaIndex (0,7,8),true,(135921/1000000)⟩, ⟨areaIndex (1,2,7),true,(120817/1000000)⟩, ⟨areaIndex (3,8,9),true,(135111/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(103713/500000)⟩, ⟨areaIndex (1,7,8),true,(1679/15625)⟩, ⟨areaIndex (3,7,9),true,(127129/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(32023/250000)⟩, ⟨areaIndex (2,4,5),false,(845847/1000000)⟩, ⟨areaIndex (0,2,5),true,(71679/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 9, 359, 362, 199, 241],⟨areaIndex (2,4,7),true,(33683/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[337, 355, 356, 358, 9, 15, 353],⟨areaIndex (7,8,9),true,(56947/500000)⟩⟩,
   .regular ⟨.polynomial 20,[385, 380, 10],⟨areaIndex (0,3,9),true,(313129/1000000)⟩⟩, .regular ⟨.polynomial 21,[384, 5, 357],⟨areaIndex (0,4,5),true,(89617/250000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 11, 363],⟨areaIndex (1,2,8),true,(321273/1000000)⟩⟩, .regular ⟨.polynomial 23,[367, 364, 14],⟨areaIndex (2,5,8),true,(78523/250000)⟩⟩,
   .regular ⟨.polynomial 25,[392, 368, 17, 5, 16],⟨areaIndex (0,2,7),true,(3893/31250)⟩⟩, .regular ⟨.polynomial 30,[18, 361, 3, 1, 17],⟨areaIndex (0,5,8),true,(43129/250000)⟩⟩,
   .regular ⟨.polynomial 31,[207, 72, 4, 12, 19, 380, 357],⟨areaIndex (1,5,7),true,(184743/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 392, 9],⟨areaIndex (0,2,3),true,(63499/200000)⟩⟩,
   .regular ⟨.polynomial 7,[391, 2, 364],⟨areaIndex (0,4,5),true,(89629/250000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(89629/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(89629/250000)⟩, ⟨areaIndex (0,4,5),true,(89629/250000)⟩, ⟨areaIndex (0,2,3),true,(63499/200000)⟩,
   ⟨areaIndex (1,5,7),true,(184743/1000000)⟩, ⟨areaIndex (0,5,8),true,(43129/250000)⟩, ⟨areaIndex (0,2,7),true,(3893/31250)⟩,
   ⟨areaIndex (2,5,8),true,(78523/250000)⟩, ⟨areaIndex (1,2,8),true,(321273/1000000)⟩, ⟨areaIndex (0,4,5),true,(89617/250000)⟩,
   ⟨areaIndex (0,3,9),true,(313129/1000000)⟩, ⟨areaIndex (7,8,9),true,(56947/500000)⟩, ⟨areaIndex (2,4,7),true,(33683/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[362, 12, 395, 5, 1, 211, 370],⟨areaIndex (4,5,7),true,(42133/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[363, 13, 396, 6, 5, 7, 368],⟨areaIndex (5,7,8),true,(128113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[328, 373, 17, 7, 11, 379, 19],⟨areaIndex (3,7,9),true,(127133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[362, 369, 7, 396, 79, 387, 6],⟨areaIndex (1,7,8),true,(107463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[363, 370, 8, 397, 6, 33, 383],⟨areaIndex (2,3,8),true,(25929/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[73, 15, 395, 20, 408, 12, 393],⟨areaIndex (1,2,7),true,(6041/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[28, 5, 380, 17, 404, 6],⟨areaIndex (0,2,7),true,(24919/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[29, 373, 13, 260, 7, 8],⟨areaIndex (0,5,8),true,(172547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[21, 6, 379, 382, 387, 3],⟨areaIndex (2,3,7),true,(1249/12500)⟩⟩, .regular ⟨.polynomial 20,[404, 399, 6],⟨areaIndex (0,3,9),true,(313133/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[403, 2, 376],⟨areaIndex (0,4,5),true,(358547/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 7, 382],⟨areaIndex (1,2,8),true,(321283/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(321283/1000000)⟩, ⟨areaIndex (0,4,5),true,(358547/1000000)⟩, ⟨areaIndex (0,3,9),true,(313133/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1249/12500)⟩, ⟨areaIndex (0,5,8),true,(172547/1000000)⟩, ⟨areaIndex (0,2,7),true,(24919/200000)⟩,
   ⟨areaIndex (1,2,7),true,(6041/50000)⟩, ⟨areaIndex (2,3,8),true,(25929/125000)⟩, ⟨areaIndex (1,7,8),true,(107463/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(127133/1000000)⟩, ⟨areaIndex (5,7,8),true,(128113/1000000)⟩, ⟨areaIndex (4,5,7),true,(42133/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[386, 383, 10],⟨areaIndex (2,5,8),true,(314113/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 379, 2, 0, 35],⟨areaIndex (0,5,8),true,(21571/125000)⟩⟩,
   .regular ⟨.polynomial 7,[407, 0, 380],⟨areaIndex (0,4,5),true,(44821/125000)⟩⟩, .regular ⟨.polynomial 14,[0],⟨areaIndex (0,2,5),true,(44821/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[378, 7, 411, 9, 1, 227, 386],⟨areaIndex (4,5,7),true,(337071/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(337071/1000000)⟩, ⟨areaIndex (0,2,5),true,(44821/125000)⟩, ⟨areaIndex (0,4,5),true,(44821/125000)⟩,
   ⟨areaIndex (0,5,8),true,(21571/125000)⟩, ⟨areaIndex (2,5,8),true,(314113/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(44821/125000)⟩,
   ⟨areaIndex (0,3,9),true,(313133/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(321283/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(337071/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphStage1
