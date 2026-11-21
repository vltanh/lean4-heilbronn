module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((33297/250000),(653629/1000000)), ((26821/250000),(69127/200000)), ((128743/200000),(20137/25000)), ((689149/1000000),(907/1000)), ((128743/200000),(20137/25000)), ((689149/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4787/10000),(142497/200000)), ((81297/500000),(369837/1000000)), ((107289/1000000),(435751/1000000)), ((419423/1000000),(884551/1000000)), ((114271/125000),(1)), ((428901/1000000),(20211/31250))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(813243061/1562500000)⟩, ⟨areaIndex (3,5,9),false,(15190043/31250000)⟩, ⟨areaIndex (2,5,9),false,(4828806023/6250000000)⟩,
   ⟨areaIndex (2,5,7),false,(61367924891/200000000000)⟩, ⟨areaIndex (2,4,5),false,(20137/25000)⟩, ⟨areaIndex (2,3,5),false,(188026901/200000000)⟩,
   ⟨areaIndex (1,4,5),false,(20137/25000)⟩, ⟨areaIndex (1,2,9),false,(3527809839/7812500000)⟩, ⟨areaIndex (1,2,4),false,(174549/250000)⟩,
   ⟨areaIndex (1,2,3),false,(158315943/250000000)⟩, ⟨areaIndex (0,4,5),false,(4363748311/6250000000)⟩, ⟨areaIndex (0,2,7),false,(2855104887/10000000000)⟩,
   ⟨areaIndex (0,2,4),false,(20137/25000)⟩, ⟨areaIndex (0,2,3),false,(21442856827/25000000000)⟩, ⟨areaIndex (0,1,4),false,(129240605501/200000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(104686395469/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(17717514889/50000000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(820174011/6250000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(52546675499/125000000000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(4863/25000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(33752946597/62500000000)⟩, ⟨areaIndex (1,4,9),true,(1694545791/6250000000)⟩, ⟨areaIndex (1,4,5),true,(476964887219/1000000000000)⟩,
   ⟨areaIndex (1,3,5),true,(689149/1000000)⟩, ⟨areaIndex (1,3,4),true,(47457117/200000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(1283884587/6250000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(128743/200000)⟩,
   ⟨areaIndex (0,1,9),true,(38370370269/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(44682543007/250000000000)⟩, ⟨areaIndex (0,1,3),true,(48208429981/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (813243061/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (15190043/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (4828806023/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (61367924891/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (20137/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (188026901/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (20137/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (3527809839/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (174549/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (158315943/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (4363748311/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (2855104887/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (20137/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (21442856827/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (129240605501/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (104686395469/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (17717514889/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (820174011/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (52546675499/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (4863/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (33752946597/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (1694545791/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (476964887219/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (689149/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (47457117/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (1283884587/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (128743/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (38370370269/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (44682543007/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (48208429981/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 9 2 4 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 3 1 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 1 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 7 0 1 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 7 3 5 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 4 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 3 4 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 9 1 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 9 2 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((571099/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((571099/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (2,3,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,4,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,8,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 2 1 3 4 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 3 2 4 5 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 3 2 4 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 1 4 3 5 7 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 1 5 2 4 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 1 7 2 3 4 5

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 1 7 2 3 4 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 1 8 2 3 5 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 9 0 2 4 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 1 9 2 3 4 5

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 3 1 5 8 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 3 4 5 7 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 4 1 5 7 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 2 4 1 5 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 4 3 5 8 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 5 0 3 4 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 5 1 3 4 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 5 1 3 7 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 5 1 3 8 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 2 5 1 4 7 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 7 1 3 4 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 2 7 1 5 8 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 2 8 1 3 4 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 2 8 1 3 7 9

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 2 8 3 4 5 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 3 8 0 1 2 5

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 3 8 1 2 5 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 3 9 2 4 5 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 4 7 0 1 2 5

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 4 7 1 2 3 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 4 7 1 5 8 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 4 7 2 3 5 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 4 8 0 1 2 5

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 4 8 1 2 3 7

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 4 8 1 2 5 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 4 8 1 2 5 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 4 8 2 3 5 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 4 8 2 3 5 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 4 9 1 3 5 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 4 9 1 3 5 8

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 5 7 1 4 8 9

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 5 8 1 3 7 9

def clause101 : Clause := [(relation101.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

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
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 30, 17],⟨areaIndex (2,4,8),false,(15487/25000)⟩⟩, .regular ⟨.polynomial 1,[2, 22, 16],⟨areaIndex (3,8,9),false,(150041/500000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 18, 17],⟨areaIndex (4,5,9),true,(145343/500000)⟩⟩, .regular ⟨.polynomial 3,[60, 51, 57, 53, 17],⟨areaIndex (0,2,5),true,(66397/500000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 34, 0, 36, 8],⟨areaIndex (0,2,8),true,(120319/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 33, 0, 38, 4],⟨areaIndex (0,2,7),true,(114701/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 37, 42, 39, 10],⟨areaIndex (2,3,7),true,(102587/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 36, 42, 41, 12],⟨areaIndex (2,4,9),true,(155629/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 36, 41, 38, 7],⟨areaIndex (2,5,7),true,(118149/1000000)⟩⟩, .regular ⟨.polynomial 9,[63, 6, 57, 48, 15],⟨areaIndex (0,5,9),true,(110311/500000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 25, 0, 31, 11],⟨areaIndex (0,5,8),true,(9559/100000)⟩⟩, .regular ⟨.polynomial 11,[57, 29, 52, 2, 15],⟨areaIndex (1,5,7),true,(160331/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(160331/1000000)⟩, ⟨areaIndex (0,5,8),true,(9559/100000)⟩, ⟨areaIndex (0,5,9),true,(110311/500000)⟩,
   ⟨areaIndex (2,5,7),true,(118149/1000000)⟩, ⟨areaIndex (2,4,9),true,(155629/1000000)⟩, ⟨areaIndex (2,3,7),true,(102587/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(114701/1000000)⟩, ⟨areaIndex (0,2,8),true,(120319/1000000)⟩, ⟨areaIndex (0,2,5),true,(66397/500000)⟩,
   ⟨areaIndex (4,5,9),true,(145343/500000)⟩, ⟨areaIndex (3,8,9),false,(150041/500000)⟩, ⟨areaIndex (2,4,8),false,(15487/25000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 27, 51, 33, 13],⟨areaIndex (1,5,8),true,(235177/1000000)⟩⟩, .regular ⟨.polynomial 13,[49, 28, 42, 34, 14],⟨areaIndex (2,5,8),true,(26651/125000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 29, 53, 40, 16],⟨areaIndex (1,8,9),true,(114301/500000)⟩⟩, .regular ⟨.polynomial 15,[51, 53, 35, 60, 50, 3, 17],⟨areaIndex (1,3,7),true,(6821/50000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 1, 44, 56, 48, 54, 23],⟨areaIndex (4,7,8),true,(160381/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 52, 55, 53, 56, 10, 26],⟨areaIndex (5,7,9),true,(212951/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 10, 56, 68, 69, 51, 26],⟨areaIndex (0,7,9),true,(31729/250000)⟩⟩, .regular ⟨.polynomial 19,[74, 47, 66, 64, 71, 52, 30],⟨areaIndex (1,4,8),true,(29701/250000)⟩⟩,
   .regular ⟨.polynomial 20,[41, 47, 35, 13, 40, 48, 23],⟨areaIndex (3,8,9),true,(71921/500000)⟩⟩, .regular ⟨.polynomial 20,[42, 48, 36, 14, 41, 49, 19],⟨areaIndex (2,5,7),true,(147081/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[39, 49, 37, 55, 19, 50, 25],⟨areaIndex (4,8,9),true,(72239/500000)⟩⟩, .regular ⟨.polynomial 22,[47, 38, 6, 43, 46, 5, 23],⟨areaIndex (3,7,8),true,(14747/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(14747/100000)⟩, ⟨areaIndex (4,8,9),true,(72239/500000)⟩, ⟨areaIndex (2,5,7),true,(147081/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(71921/500000)⟩, ⟨areaIndex (1,4,8),true,(29701/250000)⟩, ⟨areaIndex (0,7,9),true,(31729/250000)⟩,
   ⟨areaIndex (5,7,9),true,(212951/1000000)⟩, ⟨areaIndex (4,7,8),true,(160381/1000000)⟩, ⟨areaIndex (1,3,7),true,(6821/50000)⟩,
   ⟨areaIndex (1,8,9),true,(114301/500000)⟩, ⟨areaIndex (2,5,8),true,(26651/125000)⟩, ⟨areaIndex (1,5,8),true,(235177/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[60, 62, 66, 51, 70, 43, 33],⟨areaIndex (5,7,9),true,(116647/500000)⟩⟩, .regular ⟨.polynomial 24,[62, 0, 50, 52, 59, 44, 30],⟨areaIndex (4,7,9),true,(126121/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 7, 53],⟨areaIndex (0,2,9),true,(334617/1000000)⟩⟩, .regular ⟨.polynomial 26,[74, 16, 44],⟨areaIndex (0,4,5),true,(28159/100000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 12, 21],⟨areaIndex (1,2,3),true,(332007/1000000)⟩⟩, .regular ⟨.polynomial 28,[22, 57, 5],⟨areaIndex (2,3,8),true,(343057/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[63, 58, 13],⟨areaIndex (2,4,8),true,(346381/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 58, 6],⟨areaIndex (2,5,9),true,(3787/8000)⟩⟩,
   .regular ⟨.polynomial 31,[33, 11, 47],⟨areaIndex (3,5,8),false,(6231/25000)⟩⟩, .regular ⟨.polynomial 31,[54, 12, 48],⟨areaIndex (3,5,9),true,(164921/500000)⟩⟩,
   .regular ⟨.polynomial 32,[51, 11, 49],⟨areaIndex (4,5,9),true,(165239/500000)⟩⟩, .regular ⟨.polynomial 33,[0],⟨areaIndex (2,5,9),false,(334761/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(334761/500000)⟩, ⟨areaIndex (4,5,9),true,(165239/500000)⟩, ⟨areaIndex (3,5,9),true,(164921/500000)⟩,
   ⟨areaIndex (3,5,8),false,(6231/25000)⟩, ⟨areaIndex (2,5,9),true,(3787/8000)⟩, ⟨areaIndex (2,4,8),true,(346381/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(343057/1000000)⟩, ⟨areaIndex (1,2,3),true,(332007/1000000)⟩, ⟨areaIndex (0,4,5),true,(28159/100000)⟩,
   ⟨areaIndex (0,2,9),true,(334617/1000000)⟩, ⟨areaIndex (4,7,9),true,(126121/1000000)⟩, ⟨areaIndex (5,7,9),true,(116647/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[58],⟨areaIndex (4,5,9),false,(478099/1000000)⟩⟩, .regular ⟨.polynomial 35,[62],⟨areaIndex (3,5,9),false,(478099/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9],⟨areaIndex (1,2,5),true,(332007/1000000)⟩⟩, .regular ⟨.polynomial 37,[11],⟨areaIndex (0,2,5),true,(28159/100000)⟩⟩,
   .regular ⟨.polynomial 38,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[51, 58, 30, 88, 97, 84, 83],⟨areaIndex (1,3,8),true,(66257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[52, 59, 31, 89, 23, 16, 17],⟨areaIndex (7,8,9),true,(70251/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[50, 70, 81, 88, 86, 80, 65],⟨areaIndex (3,4,7),true,(17953/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[51, 71, 82, 89, 86, 80, 10],⟨areaIndex (3,5,7),true,(478841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[52, 72, 83, 90, 3, 15, 24],⟨areaIndex (3,7,8),true,(209829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[53, 73, 84, 91, 87, 80, 11],⟨areaIndex (4,5,7),true,(87103/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[54, 74, 85, 92, 27, 16, 24],⟨areaIndex (4,7,8),true,(170961/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(170961/1000000)⟩, ⟨areaIndex (4,5,7),true,(87103/200000)⟩, ⟨areaIndex (3,7,8),true,(209829/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(478841/1000000)⟩, ⟨areaIndex (3,4,7),true,(17953/125000)⟩, ⟨areaIndex (7,8,9),true,(70251/500000)⟩,
   ⟨areaIndex (1,3,8),true,(66257/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(28159/100000)⟩,
   ⟨areaIndex (1,2,5),true,(332007/1000000)⟩, ⟨areaIndex (3,5,9),false,(478099/1000000)⟩, ⟨areaIndex (4,5,9),false,(478099/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[55, 75, 86, 93, 35, 34, 63],⟨areaIndex (5,7,8),true,(73519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 70, 35, 19, 8],⟨areaIndex (2,3,8),false,(75099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 71, 36, 20, 87, 54],⟨areaIndex (2,4,8),false,(24391/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[10, 72, 37, 21, 85, 76],⟨areaIndex (4,5,8),true,(93021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 6, 80, 45, 13, 94, 39],⟨areaIndex (1,5,7),true,(84817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[57, 6, 31, 86, 90, 89],⟨areaIndex (2,3,7),true,(1807/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[58, 7, 32, 87, 89, 76, 20],⟨areaIndex (3,7,9),true,(24069/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[59, 3, 41, 24, 90, 77, 21],⟨areaIndex (3,8,9),true,(194849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[60, 4, 42, 25, 48, 21],⟨areaIndex (4,8,9),true,(20011/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,4, false⟩,[6, 9, 85, 90, 69, 104],⟨areaIndex (0,4,7),false,(480631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,3, false⟩,[7, 10, 86, 91, 67, 101, 16],⟨areaIndex (1,3,7),false,(59209/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[8, 11, 87, 92, 93, 45],⟨areaIndex (2,5,7),true,(172953/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(172953/1000000)⟩, ⟨areaIndex (1,3,7),false,(59209/200000)⟩, ⟨areaIndex (0,4,7),false,(480631/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(20011/125000)⟩, ⟨areaIndex (3,8,9),true,(194849/1000000)⟩, ⟨areaIndex (3,7,9),true,(24069/200000)⟩,
   ⟨areaIndex (2,3,7),true,(1807/15625)⟩, ⟨areaIndex (1,5,7),true,(84817/250000)⟩, ⟨areaIndex (4,5,8),true,(93021/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(24391/50000)⟩, ⟨areaIndex (2,3,8),false,(75099/125000)⟩, ⟨areaIndex (5,7,8),true,(73519/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[9, 12, 88, 93, 19, 85, 27],⟨areaIndex (3,5,7),false,(295479/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,9, false⟩,[10, 13, 89, 94, 25, 26, 76],⟨areaIndex (5,7,9),false,(83377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[24, 77, 6, 83, 33, 23, 106],⟨areaIndex (1,2,8),true,(310913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[25, 78, 7, 84, 105, 102],⟨areaIndex (1,5,8),true,(239103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, false⟩,[26, 79, 8, 85, 48, 11, 102],⟨areaIndex (1,7,8),true,(50453/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[27, 80, 9, 86, 24, 100],⟨areaIndex (2,3,8),false,(10721/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[28, 81, 10, 87, 103, 70, 58],⟨areaIndex (2,4,8),false,(84801/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[30, 82, 10, 15, 117, 27, 40],⟨areaIndex (0,2,8),true,(362347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[31, 83, 11, 16, 102, 36],⟨areaIndex (2,5,8),true,(227099/1000000)⟩⟩, .regular ⟨.polynomial 39,[97, 20],⟨areaIndex (2,4,5),true,(93361/125000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 10, 25],⟨areaIndex (2,3,5),true,(383721/500000)⟩⟩, .regular ⟨.polynomial 41,[75, 104, 11],⟨areaIndex (4,5,7),false,(539527/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(539527/1000000)⟩, ⟨areaIndex (2,3,5),true,(383721/500000)⟩, ⟨areaIndex (2,4,5),true,(93361/125000)⟩,
   ⟨areaIndex (2,5,8),true,(227099/1000000)⟩, ⟨areaIndex (0,2,8),true,(362347/1000000)⟩, ⟨areaIndex (2,4,8),false,(84801/200000)⟩,
   ⟨areaIndex (2,3,8),false,(10721/20000)⟩, ⟨areaIndex (1,7,8),true,(50453/250000)⟩, ⟨areaIndex (1,5,8),true,(239103/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(310913/1000000)⟩, ⟨areaIndex (5,7,9),false,(83377/250000)⟩, ⟨areaIndex (3,5,7),false,(295479/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[105, 100, 24],⟨areaIndex (2,4,8),true,(356961/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 106, 101],⟨areaIndex (4,7,8),false,(47601/200000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 101, 49],⟨areaIndex (2,5,9),true,(499247/1000000)⟩⟩, .regular ⟨.polynomial 44,[103, 102, 32],⟨areaIndex (2,8,9),true,(163251/500000)⟩⟩,
   .regular ⟨.polynomial 1,[97, 20, 91],⟨areaIndex (3,5,9),true,(380849/1000000)⟩⟩, .regular ⟨.polynomial 2,[25, 20, 92],⟨areaIndex (4,5,9),true,(346109/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[128, 106, 10, 111, 11],⟨areaIndex (0,2,7),true,(110333/500000)⟩⟩, .regular ⟨.polynomial 7,[116, 4, 114, 9, 38],⟨areaIndex (2,4,9),true,(183653/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 108, 113, 11, 13],⟨areaIndex (2,5,7),true,(213631/1000000)⟩⟩, .regular ⟨.polynomial 45,[114, 5, 1, 109, 14],⟨areaIndex (2,7,9),true,(22379/200000)⟩⟩,
   .regular ⟨.polynomial 46,[132, 105, 129, 119, 15],⟨areaIndex (0,3,4),true,(36771/200000)⟩⟩, .regular ⟨.polynomial 47,[116, 5, 3, 36, 87],⟨areaIndex (4,7,9),true,(6963/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(6963/50000)⟩, ⟨areaIndex (0,3,4),true,(36771/200000)⟩, ⟨areaIndex (2,7,9),true,(22379/200000)⟩,
   ⟨areaIndex (2,5,7),true,(213631/1000000)⟩, ⟨areaIndex (2,4,9),true,(183653/1000000)⟩, ⟨areaIndex (0,2,7),true,(110333/500000)⟩,
   ⟨areaIndex (4,5,9),true,(346109/1000000)⟩, ⟨areaIndex (3,5,9),true,(380849/1000000)⟩, ⟨areaIndex (2,8,9),true,(163251/500000)⟩,
   ⟨areaIndex (2,5,9),true,(499247/1000000)⟩, ⟨areaIndex (4,7,8),false,(47601/200000)⟩, ⟨areaIndex (2,4,8),true,(356961/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[14, 105, 15, 109, 43],⟨areaIndex (4,5,8),true,(24967/250000)⟩⟩, .regular ⟨.polynomial 49,[15, 8, 10, 110, 44],⟨areaIndex (4,5,9),true,(45601/125000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 101, 11, 1, 49],⟨areaIndex (2,5,8),true,(24957/100000)⟩⟩, .regular ⟨.polynomial 51,[34, 5, 125, 6, 25],⟨areaIndex (1,2,7),true,(173399/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 33, 126, 43, 26],⟨areaIndex (1,3,7),true,(5119/20000)⟩⟩, .regular ⟨.polynomial 52,[36, 34, 127, 44, 30],⟨areaIndex (5,7,9),true,(288339/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 35, 128, 44, 31],⟨areaIndex (7,8,9),true,(73977/500000)⟩⟩, .regular ⟨.polynomial 54,[124, 46, 10, 47, 19],⟨areaIndex (2,3,7),true,(8713/62500)⟩⟩,
   .regular ⟨.polynomial 55,[125, 43, 120, 45, 18],⟨areaIndex (2,5,7),true,(227631/1000000)⟩⟩, .regular ⟨.polynomial 56,[126, 2, 121, 9, 19],⟨areaIndex (2,7,9),true,(28057/250000)⟩⟩,
   .regular ⟨.polynomial 57,[21, 115, 7, 117, 28],⟨areaIndex (4,5,8),true,(105227/1000000)⟩⟩, .regular ⟨.polynomial 58,[22, 46, 123, 0, 21],⟨areaIndex (2,5,8),true,(52329/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(52329/200000)⟩, ⟨areaIndex (4,5,8),true,(105227/1000000)⟩, ⟨areaIndex (2,7,9),true,(28057/250000)⟩,
   ⟨areaIndex (2,5,7),true,(227631/1000000)⟩, ⟨areaIndex (2,3,7),true,(8713/62500)⟩, ⟨areaIndex (7,8,9),true,(73977/500000)⟩,
   ⟨areaIndex (5,7,9),true,(288339/1000000)⟩, ⟨areaIndex (1,3,7),true,(5119/20000)⟩, ⟨areaIndex (1,2,7),true,(173399/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(24957/100000)⟩, ⟨areaIndex (4,5,9),true,(45601/125000)⟩, ⟨areaIndex (4,5,8),true,(24967/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[135, 41, 134, 19, 34],⟨areaIndex (1,3,9),true,(12043/40000)⟩⟩, .regular ⟨.polynomial 60,[140, 18, 53, 154, 8, 147, 110],⟨areaIndex (1,4,7),true,(26871/100000)⟩⟩,
   .regular ⟨.polynomial 61,[28, 9, 5, 141, 131, 140, 107],⟨areaIndex (4,5,7),true,(3907/8000)⟩⟩, .regular ⟨.polynomial 62,[132, 57, 127, 142, 26, 10, 108],⟨areaIndex (4,7,8),true,(218043/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[133, 58, 128, 143, 27, 11, 26],⟨areaIndex (1,2,3),true,(580153/1000000)⟩⟩, .regular ⟨.polynomial 62,[27, 110, 134, 59, 129, 144, 12],⟨areaIndex (2,4,8),false,(406349/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[28, 111, 135, 60, 130, 145, 29],⟨areaIndex (1,3,7),false,(145681/500000)⟩⟩, .regular ⟨.polynomial 63,[13, 146, 48, 144, 26, 5, 42],⟨areaIndex (1,4,9),true,(386079/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[137, 40, 4, 65, 132, 145, 2],⟨areaIndex (1,5,7),true,(85509/250000)⟩⟩, .regular ⟨.polynomial 65,[142, 0, 130, 17, 35, 16, 64],⟨areaIndex (1,4,7),true,(301901/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[143, 144, 128, 18, 141, 0, 3],⟨areaIndex (2,4,9),true,(1069/5000)⟩⟩, .regular ⟨.polynomial 15,[36, 145, 30, 19, 142, 2, 4],⟨areaIndex (2,5,9),true,(58079/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(58079/100000)⟩, ⟨areaIndex (2,4,9),true,(1069/5000)⟩, ⟨areaIndex (1,4,7),true,(301901/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(85509/250000)⟩, ⟨areaIndex (1,4,9),true,(386079/1000000)⟩, ⟨areaIndex (1,3,7),false,(145681/500000)⟩,
   ⟨areaIndex (2,4,8),false,(406349/1000000)⟩, ⟨areaIndex (1,2,3),true,(580153/1000000)⟩, ⟨areaIndex (4,7,8),true,(218043/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(3907/8000)⟩, ⟨areaIndex (1,4,7),true,(26871/100000)⟩, ⟨areaIndex (1,3,9),true,(12043/40000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 67,[31, 45, 0, 66, 143, 44, 67],⟨areaIndex (1,8,9),true,(324777/1000000)⟩⟩, .regular ⟨.polynomial 68,[159, 147, 142, 160, 30, 5, 51],⟨areaIndex (1,2,9),true,(331509/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[147, 149, 135, 0, 40, 13, 69],⟨areaIndex (1,4,9),true,(397739/1000000)⟩⟩, .regular ⟨.polynomial 16,[37, 118, 139, 0, 38, 149, 144],⟨areaIndex (1,8,9),false,(400929/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[145, 3, 140, 1, 39, 150, 119],⟨areaIndex (4,7,8),true,(222321/1000000)⟩⟩, .regular ⟨.polynomial 16,[146, 4, 141, 2, 40, 151, 39],⟨areaIndex (1,2,9),true,(421803/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 121, 147, 5, 41, 152, 142],⟨areaIndex (1,4,9),false,(473891/1000000)⟩⟩, .regular ⟨.polynomial 17,[53, 124, 10, 150, 153, 44, 154],⟨areaIndex (2,3,7),false,(40003/200000)⟩⟩,
   .regular ⟨.polynomial 70,[4, 75, 52, 151, 131, 15, 155],⟨areaIndex (2,3,8),false,(33267/62500)⟩⟩, .regular ⟨.polynomial 71,[18, 152, 27, 154, 31, 25, 76],⟨areaIndex (4,7,9),true,(83993/500000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 11, 156, 48, 157, 151, 56],⟨areaIndex (1,2,4),true,(578133/1000000)⟩⟩, .regular ⟨.polynomial 73,[7, 123, 55, 12, 134, 0, 46],⟨areaIndex (1,5,9),false,(305431/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,9),false,(305431/500000)⟩, ⟨areaIndex (1,2,4),true,(578133/1000000)⟩, ⟨areaIndex (4,7,9),true,(83993/500000)⟩,
   ⟨areaIndex (2,3,8),false,(33267/62500)⟩, ⟨areaIndex (2,3,7),false,(40003/200000)⟩, ⟨areaIndex (1,4,9),false,(473891/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(421803/1000000)⟩, ⟨areaIndex (4,7,8),true,(222321/1000000)⟩, ⟨areaIndex (1,8,9),false,(400929/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(397739/1000000)⟩, ⟨areaIndex (1,2,9),true,(331509/1000000)⟩, ⟨areaIndex (1,8,9),true,(324777/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 74,[141, 13, 135, 157, 43, 47, 124],⟨areaIndex (3,8,9),true,(215923/1000000)⟩⟩, .regular ⟨.polynomial 75,[38, 25, 144, 81, 168, 50, 125],⟨areaIndex (0,3,8),true,(90421/500000)⟩⟩,
   .regular ⟨.polynomial 76,[165, 14, 144, 83, 25, 52, 81],⟨areaIndex (1,4,9),true,(54239/125000)⟩⟩, .regular ⟨.polynomial 76,[166, 15, 145, 84, 26, 53, 8],⟨areaIndex (2,3,5),true,(207621/250000)⟩⟩,
   .regular ⟨.polynomial 77,[69, 85, 162, 0, 27, 31, 88],⟨areaIndex (1,3,7),true,(138699/500000)⟩⟩, .regular ⟨.polynomial 77,[70, 86, 163, 1, 28, 32, 22],⟨areaIndex (2,5,9),true,(127487/200000)⟩⟩,
   .regular ⟨.polynomial 77,[23, 90, 164, 2, 29, 33, 71],⟨areaIndex (1,2,5),false,(409691/1000000)⟩⟩, .regular ⟨.polynomial 77,[24, 91, 72, 88, 165, 3, 34],⟨areaIndex (1,3,9),false,(171073/500000)⟩⟩,
   .regular ⟨.polynomial 77,[25, 92, 73, 89, 166, 4, 31],⟨areaIndex (2,5,7),false,(258683/1000000)⟩⟩, .regular ⟨.polynomial 78,[17, 88, 8, 90, 32, 33, 3],⟨areaIndex (1,3,8),false,(167217/500000)⟩⟩,
   .regular ⟨.polynomial 79,[12, 91, 168, 60, 7, 37, 94],⟨areaIndex (1,4,7),true,(167287/500000)⟩⟩, .regular ⟨.polynomial 80,[174, 37, 153, 43, 34, 164, 16],⟨areaIndex (2,3,7),true,(37327/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(37327/250000)⟩, ⟨areaIndex (1,4,7),true,(167287/500000)⟩, ⟨areaIndex (1,3,8),false,(167217/500000)⟩,
   ⟨areaIndex (2,5,7),false,(258683/1000000)⟩, ⟨areaIndex (1,3,9),false,(171073/500000)⟩, ⟨areaIndex (1,2,5),false,(409691/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(127487/200000)⟩, ⟨areaIndex (1,3,7),true,(138699/500000)⟩, ⟨areaIndex (2,3,5),true,(207621/250000)⟩,
   ⟨areaIndex (1,4,9),true,(54239/125000)⟩, ⟨areaIndex (0,3,8),true,(90421/500000)⟩, ⟨areaIndex (3,8,9),true,(215923/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 81,[68, 38, 147, 44, 171, 160, 20],⟨areaIndex (2,5,7),true,(232421/1000000)⟩⟩, .regular ⟨.polynomial 20,[154, 39, 148, 1, 56, 161, 4],⟨areaIndex (3,8,9),true,(115473/500000)⟩⟩,
   .regular ⟨.polynomial 21,[39, 40, 149, 167, 48, 162, 5],⟨areaIndex (4,8,9),true,(657/3125)⟩⟩, .regular ⟨.polynomial 82,[178, 59, 157, 72, 38, 62, 20],⟨areaIndex (2,3,8),true,(451287/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[81, 73, 174, 0, 39, 164, 33],⟨areaIndex (2,8,9),true,(368567/1000000)⟩⟩, .regular ⟨.polynomial 84,[162, 0, 60, 64, 159, 41, 20],⟨areaIndex (4,5,9),true,(365523/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[195, 159, 99, 16, 192, 2, 8],⟨areaIndex (0,2,5),true,(66177/200000)⟩⟩, .regular ⟨.polynomial 86,[19, 22, 100, 5, 25, 160, 13],⟨areaIndex (1,3,8),false,(5129/15625)⟩⟩,
   .regular ⟨.polynomial 87,[41, 175, 7, 162, 173, 63, 144],⟨areaIndex (3,7,9),true,(63597/500000)⟩⟩, .regular ⟨.polynomial 88,[198, 42, 2, 10, 195, 174, 83],⟨areaIndex (1,2,5),true,(342827/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[15, 84, 199, 43, 196, 175, 11],⟨areaIndex (0,2,5),false,(213469/500000)⟩⟩, .regular ⟨.polynomial 89,[178, 12, 46, 176, 29, 99, 152],⟨areaIndex (4,7,9),true,(37803/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(37803/200000)⟩, ⟨areaIndex (0,2,5),false,(213469/500000)⟩, ⟨areaIndex (1,2,5),true,(342827/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(63597/500000)⟩, ⟨areaIndex (1,3,8),false,(5129/15625)⟩, ⟨areaIndex (0,2,5),true,(66177/200000)⟩,
   ⟨areaIndex (4,5,9),true,(365523/1000000)⟩, ⟨areaIndex (2,8,9),true,(368567/1000000)⟩, ⟨areaIndex (2,3,8),true,(451287/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(657/3125)⟩, ⟨areaIndex (3,8,9),true,(115473/500000)⟩, ⟨areaIndex (2,5,7),true,(232421/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 90,[80, 0, 159, 13, 183, 31, 32],⟨areaIndex (4,5,7),true,(97959/200000)⟩⟩, .regular ⟨.polynomial 91,[68, 178, 19, 101, 180, 0, 104],⟨areaIndex (4,7,9),true,(19021/100000)⟩⟩,
   .regular ⟨.polynomial 92,[203, 51, 4, 193, 200, 73, 3],⟨areaIndex (1,4,8),true,(43839/250000)⟩⟩, .regular ⟨.polynomial 93,[15, 0, 22, 74, 59, 170, 156],⟨areaIndex (4,7,8),true,(111587/500000)⟩⟩,
   .regular ⟨.polynomial 93,[157, 74, 16, 1, 60, 171, 23],⟨areaIndex (2,4,8),false,(390817/1000000)⟩⟩, .regular ⟨.polynomial 94,[7, 1, 16, 2, 61, 54, 0],⟨areaIndex (1,5,7),true,(173371/500000)⟩⟩,
   .regular ⟨.polynomial 95,[8, 15, 24, 3, 36, 55, 30],⟨areaIndex (2,4,8),true,(186817/500000)⟩⟩, .regular ⟨.polynomial 95,[31, 2, 9, 16, 25, 4, 37],⟨areaIndex (4,5,8),false,(2033/15625)⟩⟩,
   .regular ⟨.polynomial 96,[111, 78, 36, 0, 19, 175, 1],⟨areaIndex (3,5,7),false,(589561/1000000)⟩⟩, .regular ⟨.polynomial 97,[76, 2, 27, 176, 188, 58, 112],⟨areaIndex (4,8,9),true,(116519/500000)⟩⟩,
   .regular ⟨.polynomial 98,[196, 8, 4, 176, 29, 16, 1],⟨areaIndex (1,4,9),true,(449021/1000000)⟩⟩, .regular ⟨.polynomial 98,[2, 40, 197, 9, 5, 177, 30],⟨areaIndex (4,5,9),false,(20919/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(20919/50000)⟩, ⟨areaIndex (1,4,9),true,(449021/1000000)⟩, ⟨areaIndex (4,8,9),true,(116519/500000)⟩,
   ⟨areaIndex (3,5,7),false,(589561/1000000)⟩, ⟨areaIndex (4,5,8),false,(2033/15625)⟩, ⟨areaIndex (2,4,8),true,(186817/500000)⟩,
   ⟨areaIndex (1,5,7),true,(173371/500000)⟩, ⟨areaIndex (2,4,8),false,(390817/1000000)⟩, ⟨areaIndex (4,7,8),true,(111587/500000)⟩,
   ⟨areaIndex (1,4,8),true,(43839/250000)⟩, ⟨areaIndex (4,7,9),true,(19021/100000)⟩, ⟨areaIndex (4,5,7),true,(97959/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 99,[198, 2, 92, 178, 16, 0, 41],⟨areaIndex (3,5,8),true,(9601/100000)⟩⟩, .regular ⟨.polynomial 100,[45, 85, 10, 67, 3, 7, 2],⟨areaIndex (5,7,8),false,(189181/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[30, 0, 17, 94, 196, 1, 173],⟨areaIndex (1,3,7),false,(27297/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(27297/100000)⟩, ⟨areaIndex (5,7,8),false,(189181/1000000)⟩, ⟨areaIndex (3,5,8),true,(9601/100000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 34) (u := 0)
    (index := areaIndex (1,3,7)) (low := (138699/500000))
    (high := (27297/100000)) hb14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppppmStage0
