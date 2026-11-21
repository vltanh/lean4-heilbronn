module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppppStage0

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(4828806023/6250000000)⟩, ⟨areaIndex (2,5,7),false,(61367924891/200000000000)⟩, ⟨areaIndex (2,4,9),false,(71257/200000)⟩,
   ⟨areaIndex (2,4,5),false,(20137/25000)⟩, ⟨areaIndex (2,3,9),false,(34067900443/200000000000)⟩, ⟨areaIndex (2,3,5),false,(188026901/200000000)⟩,
   ⟨areaIndex (2,3,4),false,(71257/200000)⟩, ⟨areaIndex (1,2,9),false,(3527809839/7812500000)⟩, ⟨areaIndex (1,2,4),false,(174549/250000)⟩,
   ⟨areaIndex (0,4,5),false,(4363748311/6250000000)⟩, ⟨areaIndex (0,2,7),false,(2855104887/10000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(17717514889/50000000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(820174011/6250000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(4863/25000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(1694545791/6250000000)⟩, ⟨areaIndex (1,4,5),true,(476964887219/1000000000000)⟩,
   ⟨areaIndex (1,3,5),true,(689149/1000000)⟩, ⟨areaIndex (1,3,4),true,(47457117/200000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,8),true,(781385049/6250000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(1283884587/6250000000)⟩,
   ⟨areaIndex (1,2,4),true,(1863/6250)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(3557143173/25000000000)⟩, ⟨areaIndex (0,2,4),true,(128743/200000)⟩, ⟨areaIndex (0,2,3),true,(98213687023/200000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(44682543007/250000000000)⟩, ⟨areaIndex (0,1,3),true,(48208429981/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (71257/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (34067900443/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71257/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (17717514889/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (820174011/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (781385049/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (1283884587/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (1863/6250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (3557143173/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (128743/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (98213687023/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 0 4 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 4 2 3 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 7 2 3 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 8 2 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 9 2 4 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 5 1 3 4 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 7 0 1 4 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 7 2 3 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 8 2 3 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 2 3 4 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 9 0 1 2 4

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,3,5,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,5,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (5,7,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1169459/1000000),[(2,5,9)]), ((-1169459/1000000),[(2,4,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      have hl := UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at hl
      rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at hl
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hl
      have hu := box_seed hbox hs (2,4,9) false false
          [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (71257/200000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hu
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
      have hg : (67543/200000) ≤ sarea (W 2) (W 9) (W 5) - sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [hl,hu]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (38/125)) (g := (67543/200000)) h0 h1 h2 (by norm_num) (fun _ => hg)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .fan (1,2,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,8,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,1,5,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨9,1,3,4,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 9 2 3 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,4,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (3,4,5,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 25, 23],⟨areaIndex (4,5,7),false,(15487/25000)⟩⟩, .regular ⟨.polynomial 1,[4, 23, 15],⟨areaIndex (2,4,8),false,(15487/25000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 25, 21],⟨areaIndex (5,7,9),false,(586609/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 25, 14],⟨areaIndex (2,8,9),false,(586609/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 27, 32, 29, 7],⟨areaIndex (2,3,7),true,(102587/1000000)⟩⟩, .regular ⟨.polynomial 5,[34, 26, 32, 31, 10],⟨areaIndex (2,4,9),true,(42449/200000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 26, 31, 28, 4],⟨areaIndex (2,5,7),true,(118149/1000000)⟩⟩, .regular ⟨.polynomial 7,[32, 28, 1, 0, 10],⟨areaIndex (2,7,9),true,(111261/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 0, 29, 28, 4],⟨areaIndex (2,5,7),true,(7979/62500)⟩⟩, .regular ⟨.polynomial 9,[53, 25, 51, 36, 15],⟨areaIndex (0,3,9),true,(82661/500000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 26, 37, 28, 16],⟨areaIndex (3,5,9),true,(51357/250000)⟩⟩, .regular ⟨.polynomial 11,[37, 27, 5, 29, 17],⟨areaIndex (4,5,9),true,(118277/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(118277/500000)⟩, ⟨areaIndex (3,5,9),true,(51357/250000)⟩, ⟨areaIndex (0,3,9),true,(82661/500000)⟩,
   ⟨areaIndex (2,5,7),true,(7979/62500)⟩, ⟨areaIndex (2,7,9),true,(111261/1000000)⟩, ⟨areaIndex (2,5,7),true,(118149/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(42449/200000)⟩, ⟨areaIndex (2,3,7),true,(102587/1000000)⟩, ⟨areaIndex (2,8,9),false,(586609/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(586609/1000000)⟩, ⟨areaIndex (2,4,8),false,(15487/25000)⟩, ⟨areaIndex (4,5,7),false,(15487/25000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 1, 45, 33, 17],⟨areaIndex (1,5,9),true,(55361/100000)⟩⟩, .regular ⟨.polynomial 13,[51, 28, 45, 4, 16],⟨areaIndex (1,5,7),true,(82983/500000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 25, 1, 27, 11],⟨areaIndex (1,5,8),true,(713/6250)⟩⟩, .regular ⟨.polynomial 15,[41, 28, 6, 29, 14],⟨areaIndex (2,5,8),true,(123353/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 27, 0, 4, 16],⟨areaIndex (4,5,8),true,(24261/200000)⟩⟩, .regular ⟨.polynomial 17,[8, 28, 38, 30, 14],⟨areaIndex (2,5,8),true,(26053/200000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 30, 10, 31, 19],⟨areaIndex (7,8,9),true,(29571/250000)⟩⟩, .regular ⟨.polynomial 19,[54, 35, 50, 46, 21],⟨areaIndex (1,3,9),true,(71799/500000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 8, 41, 36, 22],⟨areaIndex (3,5,9),true,(242899/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 68, 61, 55, 62, 54, 30],⟨areaIndex (1,3,8),true,(156903/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 61, 43, 56, 49, 54, 27],⟨areaIndex (1,4,9),true,(149679/500000)⟩⟩, .regular ⟨.polynomial 23,[51, 53, 2, 60, 50, 9, 23],⟨areaIndex (1,3,7),true,(132753/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(132753/1000000)⟩, ⟨areaIndex (1,4,9),true,(149679/500000)⟩, ⟨areaIndex (1,3,8),true,(156903/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(242899/1000000)⟩, ⟨areaIndex (1,3,9),true,(71799/500000)⟩, ⟨areaIndex (7,8,9),true,(29571/250000)⟩,
   ⟨areaIndex (2,5,8),true,(26053/200000)⟩, ⟨areaIndex (4,5,8),true,(24261/200000)⟩, ⟨areaIndex (2,5,8),true,(123353/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(713/6250)⟩, ⟨areaIndex (1,5,7),true,(82983/500000)⟩, ⟨areaIndex (1,5,9),true,(55361/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3, 60, 45, 2, 51, 9, 29],⟨areaIndex (1,8,9),true,(15941/100000)⟩⟩, .regular ⟨.polynomial 25,[50, 0, 45, 2, 49, 55, 32],⟨areaIndex (4,7,8),true,(30389/200000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 47, 42, 64, 6, 52, 31],⟨areaIndex (1,4,9),true,(150743/500000)⟩⟩, .regular ⟨.polynomial 27,[73, 47, 68, 64, 72, 52, 37],⟨areaIndex (1,4,8),true,(29701/250000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 53, 49, 45, 55, 43, 33],⟨areaIndex (4,7,9),true,(9747/62500)⟩⟩, .regular ⟨.polynomial 29,[58, 40, 45, 11, 56, 12, 31],⟨areaIndex (3,5,8),true,(116441/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[59, 11, 46, 50, 57, 4, 32],⟨areaIndex (3,7,8),true,(32129/250000)⟩⟩, .regular ⟨.polynomial 31,[79, 2, 74, 61, 77, 23, 39],⟨areaIndex (0,7,9),true,(134997/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[69, 8, 27],⟨areaIndex (1,2,3),true,(16417/50000)⟩⟩, .regular ⟨.polynomial 33,[70, 63, 25],⟨areaIndex (1,2,9),true,(297261/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[38, 55, 13],⟨areaIndex (2,3,5),true,(766559/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 55, 4],⟨areaIndex (2,3,8),true,(324103/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(324103/1000000)⟩, ⟨areaIndex (2,3,5),true,(766559/1000000)⟩, ⟨areaIndex (1,2,9),true,(297261/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(16417/50000)⟩, ⟨areaIndex (0,7,9),true,(134997/1000000)⟩, ⟨areaIndex (3,7,8),true,(32129/250000)⟩,
   ⟨areaIndex (3,5,8),true,(116441/1000000)⟩, ⟨areaIndex (4,7,9),true,(9747/62500)⟩, ⟨areaIndex (1,4,8),true,(29701/250000)⟩,
   ⟨areaIndex (1,4,9),true,(150743/500000)⟩, ⟨areaIndex (4,7,8),true,(30389/200000)⟩, ⟨areaIndex (1,8,9),true,(15941/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[61, 56, 10],⟨areaIndex (2,4,8),true,(67589/200000)⟩⟩, .regular ⟨.polynomial 37,[19, 37, 48],⟨areaIndex (2,8,9),false,(17167/31250)⟩⟩,
   .regular ⟨.polynomial 38,[51, 49, 19],⟨areaIndex (5,7,9),true,(76071/250000)⟩⟩, .regular ⟨.polynomial 39,[65],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 39,[34],⟨areaIndex (2,4,5),false,(157551/200000)⟩⟩, .regular ⟨.polynomial 40,[29],⟨areaIndex (2,5,9),false,(381723/500000)⟩⟩,
   .regular ⟨.polynomial 40,[63],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 41 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [6, 5] ⟨areaIndex (4,8,9),true,(15647/100000)⟩,
   .regular ⟨.polynomial 42,[11],⟨areaIndex (1,2,5),true,(16417/50000)⟩⟩, .regular ⟨.polynomial 43,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 44,[72],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[56, 30, 87, 88, 94, 81, 80],⟨areaIndex (1,3,8),true,(264863/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(264863/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(16417/50000)⟩, ⟨areaIndex (4,8,9),true,(15647/100000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,5,9),false,(381723/500000)⟩, ⟨areaIndex (2,4,5),false,(157551/200000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (5,7,9),true,(76071/250000)⟩, ⟨areaIndex (2,8,9),false,(17167/31250)⟩, ⟨areaIndex (2,4,8),true,(67589/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[57, 31, 88, 89, 38, 64, 27],⟨areaIndex (3,8,9),true,(125531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[58, 32, 89, 90, 17, 20, 10],⟨areaIndex (7,8,9),true,(160337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[57, 42, 80, 87, 83, 15, 29],⟨areaIndex (3,5,7),true,(460701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[58, 43, 81, 88, 3, 15, 2],⟨areaIndex (3,7,8),true,(200757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[59, 44, 82, 89, 84, 78, 40],⟨areaIndex (4,5,7),true,(390001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[60, 45, 83, 90, 25, 16, 9],⟨areaIndex (4,7,8),true,(85847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 24, 36, 18, 8],⟨areaIndex (2,3,8),false,(330147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[9, 25, 37, 19, 15, 71, 12],⟨areaIndex (4,8,9),false,(49739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 4, 76, 51, 21, 38],⟨areaIndex (2,5,7),true,(25641/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[2, 5, 77, 52, 17, 73, 1],⟨areaIndex (4,7,9),false,(2409/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[17, 5, 1, 83, 52, 79],⟨areaIndex (2,7,9),true,(116473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[18, 6, 2, 84, 13, 77],⟨areaIndex (3,5,7),false,(25487/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(25487/40000)⟩, ⟨areaIndex (2,7,9),true,(116473/1000000)⟩, ⟨areaIndex (4,7,9),false,(2409/10000)⟩,
   ⟨areaIndex (2,5,7),true,(25641/200000)⟩, ⟨areaIndex (4,8,9),false,(49739/200000)⟩, ⟨areaIndex (2,3,8),false,(330147/500000)⟩,
   ⟨areaIndex (4,7,8),true,(85847/500000)⟩, ⟨areaIndex (4,5,7),true,(390001/1000000)⟩, ⟨areaIndex (3,7,8),true,(200757/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(460701/1000000)⟩, ⟨areaIndex (7,8,9),true,(160337/1000000)⟩, ⟨areaIndex (3,8,9),true,(125531/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 7, 3, 85, 87, 76, 39],⟨areaIndex (3,7,9),true,(13837/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[20, 44, 43, 24, 20],⟨areaIndex (2,4,8),false,(107237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, false⟩,[21, 45, 44, 25, 56, 83],⟨areaIndex (2,8,9),true,(332821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 9, 83, 88, 89, 45],⟨areaIndex (2,5,7),true,(71483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[22, 25, 5, 0, 19, 30],⟨areaIndex (1,2,7),true,(52879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[23, 26, 6, 1, 23],⟨areaIndex (5,7,9),false,(504007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[24, 77, 3, 48, 25, 60],⟨areaIndex (2,4,8),false,(521167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[25, 78, 4, 49, 25],⟨areaIndex (2,8,9),false,(540181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[26, 79, 5, 50, 33, 47],⟨areaIndex (3,5,8),true,(16853/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[1, 19, 10, 89, 2, 63],⟨areaIndex (2,4,7),false,(240207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[2, 20, 11, 90, 52, 91],⟨areaIndex (2,5,7),true,(147569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, false⟩,[11, 84, 19, 2, 87, 28, 13],⟨areaIndex (4,8,9),false,(233989/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(233989/1000000)⟩, ⟨areaIndex (2,5,7),true,(147569/1000000)⟩, ⟨areaIndex (2,4,7),false,(240207/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(16853/125000)⟩, ⟨areaIndex (2,8,9),false,(540181/1000000)⟩, ⟨areaIndex (2,4,8),false,(521167/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(504007/1000000)⟩, ⟨areaIndex (1,2,7),true,(52879/500000)⟩, ⟨areaIndex (2,5,7),true,(71483/500000)⟩,
   ⟨areaIndex (2,8,9),true,(332821/1000000)⟩, ⟨areaIndex (2,4,8),false,(107237/200000)⟩, ⟨areaIndex (3,7,9),true,(13837/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[6, 22, 83, 85, 31, 2, 66],⟨areaIndex (2,4,8),false,(2511/5000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 23, 84, 86, 2, 94],⟨areaIndex (2,5,8),true,(155287/1000000)⟩⟩,
   .support 45 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1169459/1000000)⟩ [95, 33] ⟨areaIndex (2,4,9),true,(226517/1000000)⟩, .regular ⟨.polynomial 46,[10, 105, 16],⟨areaIndex (1,2,9),true,(315231/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[101, 96, 22],⟨areaIndex (2,4,8),true,(178847/500000)⟩⟩, .regular ⟨.polynomial 2,[35, 6, 18],⟨areaIndex (5,7,9),false,(124851/250000)⟩⟩,
   .regular ⟨.polynomial 3,[36, 4, 89],⟨areaIndex (2,8,9),false,(515159/1000000)⟩⟩, .regular ⟨.polynomial 48,[99, 20, 29],⟨areaIndex (2,8,9),true,(36981/100000)⟩⟩,
   .regular ⟨.polynomial 49,[35, 0, 4, 6, 38],⟨areaIndex (1,2,8),true,(44633/200000)⟩⟩, .regular ⟨.polynomial 6,[107, 101, 106, 7, 8],⟨areaIndex (2,5,7),true,(6291/40000)⟩⟩,
   .regular ⟨.polynomial 7,[107, 103, 7, 0, 41],⟨areaIndex (2,7,9),true,(25431/200000)⟩⟩, .regular ⟨.polynomial 8,[9, 0, 104, 103, 4],⟨areaIndex (2,5,7),true,(81807/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(81807/500000)⟩, ⟨areaIndex (2,7,9),true,(25431/200000)⟩, ⟨areaIndex (2,5,7),true,(6291/40000)⟩,
   ⟨areaIndex (1,2,8),true,(44633/200000)⟩, ⟨areaIndex (2,8,9),true,(36981/100000)⟩, ⟨areaIndex (2,8,9),false,(515159/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(124851/250000)⟩, ⟨areaIndex (2,4,8),true,(178847/500000)⟩, ⟨areaIndex (1,2,9),true,(315231/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(226517/1000000)⟩, ⟨areaIndex (2,5,8),true,(155287/1000000)⟩, ⟨areaIndex (2,4,8),false,(2511/5000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[49, 100, 111, 102, 37],⟨areaIndex (3,5,9),true,(130619/500000)⟩⟩, .regular ⟨.polynomial 11,[111, 101, 10, 103, 42],⟨areaIndex (2,3,4),true,(69941/250000)⟩⟩,
   .regular ⟨.polynomial 11,[112, 102, 11, 104, 39],⟨areaIndex (4,5,9),true,(69941/250000)⟩⟩, .regular ⟨.polynomial 50,[42, 36, 120, 3, 41],⟨areaIndex (1,5,7),true,(72773/250000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 3, 121, 109, 42],⟨areaIndex (1,5,9),true,(621879/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 100, 0, 102, 11],⟨areaIndex (1,5,8),true,(34003/200000)⟩⟩,
   .regular ⟨.polynomial 51,[44, 47, 111, 108, 116],⟨areaIndex (3,5,9),false,(306917/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 102, 112, 104, 13],⟨areaIndex (2,5,8),true,(79853/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 108, 65, 119, 52],⟨areaIndex (1,3,9),true,(187433/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 6, 4, 109, 2],⟨areaIndex (1,4,9),true,(44911/125000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 33, 124, 110, 36],⟨areaIndex (1,3,9),true,(200999/1000000)⟩⟩, .regular ⟨.polynomial 20,[122, 8, 116, 111, 4],⟨areaIndex (2,4,9),true,(295063/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(295063/1000000)⟩, ⟨areaIndex (1,3,9),true,(200999/1000000)⟩, ⟨areaIndex (1,4,9),true,(44911/125000)⟩,
   ⟨areaIndex (1,3,9),true,(187433/1000000)⟩, ⟨areaIndex (2,5,8),true,(79853/500000)⟩, ⟨areaIndex (3,5,9),false,(306917/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(34003/200000)⟩, ⟨areaIndex (1,5,9),true,(621879/1000000)⟩, ⟨areaIndex (1,5,7),true,(72773/250000)⟩,
   ⟨areaIndex (4,5,9),true,(69941/250000)⟩, ⟨areaIndex (2,3,4),true,(69941/250000)⟩, ⟨areaIndex (3,5,9),true,(130619/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[123, 9, 117, 112, 56],⟨areaIndex (3,5,9),true,(295947/1000000)⟩⟩, .regular ⟨.polynomial 20,[57, 6, 124, 10, 118],⟨areaIndex (3,4,9),false,(97837/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 17, 119, 50, 125, 8, 52],⟨areaIndex (1,8,9),true,(18307/62500)⟩⟩, .regular ⟨.polynomial 54,[13, 10, 117, 23, 125, 4, 53],⟨areaIndex (1,4,9),true,(377937/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[125, 1, 120, 0, 23, 130, 107],⟨areaIndex (4,7,8),true,(211831/1000000)⟩⟩, .regular ⟨.polynomial 36,[126, 121, 0],⟨areaIndex (2,4,8),true,(397831/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 6, 30],⟨areaIndex (2,8,9),true,(91781/200000)⟩⟩, .regular ⟨.polynomial 37,[11, 0, 114],⟨areaIndex (2,5,9),true,(711611/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[122, 6, 7],⟨areaIndex (4,5,9),true,(29111/100000)⟩⟩, .regular ⟨.polynomial 40,[0],⟨areaIndex (2,5,9),false,(70889/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(70889/100000)⟩, ⟨areaIndex (4,5,9),true,(29111/100000)⟩, ⟨areaIndex (2,5,9),true,(711611/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(91781/200000)⟩, ⟨areaIndex (2,4,8),true,(397831/1000000)⟩, ⟨areaIndex (4,7,8),true,(211831/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(377937/1000000)⟩, ⟨areaIndex (1,8,9),true,(18307/62500)⟩, ⟨areaIndex (3,4,9),false,(97837/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(295947/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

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
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (2,5,9)) (low := (711611/1000000))
    (high := (70889/100000)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppppStage0
