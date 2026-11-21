module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(28711/50000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((7989/25000),(135963/200000)), ((545643/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((466481/1000000),(907/1000)), ((20841/40000),(907/1000)), ((21649/200000),(485183/1000000)), ((198403/500000),(884817/1000000)), ((71/100),(1)), ((119863/1000000),(16769/31250))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(7438086307/10000000000)⟩, ⟨areaIndex (3,4,9),false,(14064237507/25000000000)⟩, ⟨areaIndex (3,4,5),false,(54251404957/100000000000)⟩,
   ⟨areaIndex (2,4,9),false,(512609159/781250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(16889077/25000000)⟩,
   ⟨areaIndex (1,5,9),false,(5943886141/6250000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(9818933061/12500000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(7989/25000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(215660928897/500000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(234575761977/500000000000)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(1964519317/6250000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(427359879/1250000000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(26265900099/200000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (7438086307/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (14064237507/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (54251404957/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (512609159/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (16889077/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (5943886141/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (9818933061/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (7989/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (215660928897/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (234575761977/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (1964519317/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (427359879/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (26265900099/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 4 1 5 8 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 4 2 5 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 1 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 5 0 4 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 1 3 4 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 7 0 4 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,5,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,5,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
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
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation25 : Relation := .fan (0,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,5,7) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,5,9) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 5 0 3 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 3 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 3 7 0 2 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 3 7 2 4 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 7 0 3 5 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 7 2 3 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 8 0 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 8 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,3,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,4,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,4,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,5,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,4,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,4,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 0 4 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 7 0 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (3,4,9) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 5 0 3 4 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (3,4,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 7 0 3 4 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 5 8 0 3 4 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hbox hs,
   clause43_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 22, 45, 30, 5],⟨areaIndex (0,3,9),true,(667/5000)⟩⟩, .regular ⟨.polynomial 1,[33, 22, 32, 25, 3],⟨areaIndex (2,3,7),true,(60883/500000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 24, 32, 27, 7],⟨areaIndex (3,5,9),true,(216539/1000000)⟩⟩, .regular ⟨.polynomial 3,[50, 26, 46, 35, 16],⟨areaIndex (2,4,8),true,(154463/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 20, 46, 28, 5],⟨areaIndex (0,4,7),true,(98083/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 27, 47, 28, 18],⟨areaIndex (4,8,9),true,(144673/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 48, 20, 58, 39, 49, 17],⟨areaIndex (1,8,9),true,(56317/500000)⟩⟩, .regular ⟨.polynomial 7,[34, 49, 21, 54, 33, 50, 18],⟨areaIndex (2,8,9),true,(72681/500000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 49, 33, 58, 44, 51, 15],⟨areaIndex (0,3,8),true,(73647/500000)⟩⟩, .regular ⟨.polynomial 9,[52, 42, 3, 60, 51, 43, 16],⟨areaIndex (0,8,9),true,(100959/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 36, 32, 49, 45, 39, 14],⟨areaIndex (1,4,9),true,(152611/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 30, 51, 35, 53, 32, 11],⟨areaIndex (0,3,7),true,(27267/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(27267/250000)⟩, ⟨areaIndex (1,4,9),true,(152611/1000000)⟩, ⟨areaIndex (0,8,9),true,(100959/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(73647/500000)⟩, ⟨areaIndex (2,8,9),true,(72681/500000)⟩, ⟨areaIndex (1,8,9),true,(56317/500000)⟩,
   ⟨areaIndex (4,8,9),true,(144673/1000000)⟩, ⟨areaIndex (0,4,7),true,(98083/1000000)⟩, ⟨areaIndex (2,4,8),true,(154463/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(216539/1000000)⟩, ⟨areaIndex (2,3,7),true,(60883/500000)⟩, ⟨areaIndex (0,3,9),true,(667/5000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 7, 36],⟨areaIndex (0,3,4),true,(300151/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 54, 33],⟨areaIndex (0,3,5),true,(166647/500000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 4, 28],⟨areaIndex (0,5,9),true,(286959/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 8, 29],⟨areaIndex (1,5,9),true,(149317/500000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 44, 40],⟨areaIndex (2,3,4),true,(153883/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 44, 34],⟨areaIndex (2,4,5),true,(340463/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[45, 10, 32],⟨areaIndex (2,5,9),true,(165681/500000)⟩⟩, .regular ⟨.polynomial 19,[41],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[45],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 21,[65],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 22,[47],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (2,4,5),false,(346117/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(346117/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (2,5,9),true,(165681/500000)⟩,
   ⟨areaIndex (2,4,5),true,(340463/1000000)⟩, ⟨areaIndex (2,3,4),true,(153883/500000)⟩, ⟨areaIndex (1,5,9),true,(149317/500000)⟩,
   ⟨areaIndex (0,5,9),true,(286959/1000000)⟩, ⟨areaIndex (0,3,5),true,(166647/500000)⟩, ⟨areaIndex (0,3,4),true,(300151/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,4),false,(659537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[36, 42, 66, 68, 78, 62, 61],⟨areaIndex (1,3,8),true,(114079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[37, 43, 67, 69, 75, 15, 10],⟨areaIndex (1,8,9),true,(134227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[38, 44, 68, 70, 75, 10, 58],⟨areaIndex (2,3,8),true,(68347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[39, 45, 69, 71, 27, 50, 25],⟨areaIndex (3,8,9),true,(168953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[37, 49, 63, 3, 67, 59, 10],⟨areaIndex (2,8,9),true,(36981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[36, 44, 3, 64, 67, 55, 52],⟨areaIndex (3,4,8),true,(56769/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[33, 49, 52, 55, 79, 78, 9],⟨areaIndex (0,2,7),true,(64397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[34, 50, 53, 56, 15, 63],⟨areaIndex (2,3,7),true,(126697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,4, true⟩,[34, 49, 52, 57, 20, 75],⟨areaIndex (0,4,7),true,(5079/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[35, 50, 53, 58, 9, 64],⟨areaIndex (2,3,7),false,(426103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[36, 51, 54, 59, 7, 31, 5],⟨areaIndex (2,7,8),true,(33949/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(33949/200000)⟩, ⟨areaIndex (2,3,7),false,(426103/1000000)⟩, ⟨areaIndex (0,4,7),true,(5079/50000)⟩,
   ⟨areaIndex (2,3,7),true,(126697/1000000)⟩, ⟨areaIndex (0,2,7),true,(64397/250000)⟩, ⟨areaIndex (3,4,8),true,(56769/200000)⟩,
   ⟨areaIndex (2,8,9),true,(36981/250000)⟩, ⟨areaIndex (3,8,9),true,(168953/1000000)⟩, ⟨areaIndex (2,3,8),true,(68347/250000)⟩,
   ⟨areaIndex (1,8,9),true,(134227/1000000)⟩, ⟨areaIndex (1,3,8),true,(114079/500000)⟩, ⟨areaIndex (2,3,4),false,(659537/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [17, 12] ⟨areaIndex (2,4,9),true,(41469/200000)⟩, .regular ⟨.polynomial 25,[25, 3, 61],⟨areaIndex (0,3,4),true,(9489/31250)⟩⟩,
   .regular ⟨.polynomial 26,[5, 66, 62],⟨areaIndex (2,3,4),true,(312697/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 66, 59],⟨areaIndex (2,3,5),true,(114847/250000)⟩⟩,
   .regular ⟨.polynomial 28,[67, 4, 55],⟨areaIndex (2,5,7),true,(71149/200000)⟩⟩, .regular ⟨.polynomial 29,[68, 11, 55],⟨areaIndex (2,5,9),true,(83481/250000)⟩⟩,
   .regular ⟨.polynomial 0,[90, 64, 4, 72, 17],⟨areaIndex (0,3,9),true,(140117/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 64, 3, 67, 45],⟨areaIndex (2,3,7),true,(66177/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 66, 74, 69, 19],⟨areaIndex (3,5,9),true,(233673/1000000)⟩⟩, .regular ⟨.polynomial 30,[27, 0, 3, 70, 22],⟨areaIndex (4,5,9),true,(119779/500000)⟩⟩,
   .regular ⟨.polynomial 31,[74, 67, 5, 70, 11],⟨areaIndex (4,5,7),true,(97941/1000000)⟩⟩, .regular ⟨.polynomial 7,[74, 89, 61, 94, 5, 90, 58],⟨areaIndex (2,8,9),true,(153899/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(153899/1000000)⟩, ⟨areaIndex (4,5,7),true,(97941/1000000)⟩, ⟨areaIndex (4,5,9),true,(119779/500000)⟩,
   ⟨areaIndex (3,5,9),true,(233673/1000000)⟩, ⟨areaIndex (2,3,7),true,(66177/500000)⟩, ⟨areaIndex (0,3,9),true,(140117/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(83481/250000)⟩, ⟨areaIndex (2,5,7),true,(71149/200000)⟩, ⟨areaIndex (2,3,5),true,(114847/250000)⟩,
   ⟨areaIndex (2,3,4),true,(312697/1000000)⟩, ⟨areaIndex (0,3,4),true,(9489/31250)⟩, ⟨areaIndex (2,4,9),true,(41469/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[10, 75, 17, 26, 91, 8, 24],⟨areaIndex (0,3,8),true,(216913/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 7, 20, 27, 6, 76, 26],⟨areaIndex (0,8,9),true,(22989/125000)⟩⟩,
   .regular ⟨.polynomial 34,[97, 71, 94, 6, 28, 74, 26],⟨areaIndex (0,3,7),true,(136759/1000000)⟩⟩, .regular ⟨.polynomial 35,[33, 70, 9, 75, 14, 72, 31],⟨areaIndex (2,3,7),true,(136409/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 68, 37, 76, 9, 5, 31],⟨areaIndex (0,4,7),true,(59393/500000)⟩⟩, .regular ⟨.polynomial 37,[13, 69, 11, 77, 83, 6, 32],⟨areaIndex (2,4,7),true,(68941/500000)⟩⟩,
   .regular ⟨.polynomial 38,[102, 71, 14, 97, 32, 23, 66],⟨areaIndex (2,4,8),true,(162823/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 69, 77, 82, 85, 72, 58],⟨areaIndex (3,5,8),true,(97047/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 3, 80],⟨areaIndex (0,3,4),true,(69709/200000)⟩⟩, .regular ⟨.polynomial 13,[8, 98, 1],⟨areaIndex (0,3,5),true,(5087/12500)⟩⟩,
   .regular ⟨.polynomial 16,[6, 4, 82],⟨areaIndex (2,3,4),true,(367291/1000000)⟩⟩, .regular ⟨.polynomial 40,[31, 86, 3],⟨areaIndex (2,3,5),true,(92687/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(92687/200000)⟩, ⟨areaIndex (2,3,4),true,(367291/1000000)⟩, ⟨areaIndex (0,3,5),true,(5087/12500)⟩,
   ⟨areaIndex (0,3,4),true,(69709/200000)⟩, ⟨areaIndex (3,5,8),true,(97047/1000000)⟩, ⟨areaIndex (2,4,8),true,(162823/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(68941/500000)⟩, ⟨areaIndex (0,4,7),true,(59393/500000)⟩, ⟨areaIndex (2,3,7),true,(136409/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(136759/1000000)⟩, ⟨areaIndex (0,8,9),true,(22989/125000)⟩, ⟨areaIndex (0,3,8),true,(216913/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[5, 87, 77],⟨areaIndex (2,4,5),true,(348823/1000000)⟩⟩, .regular ⟨.polynomial 18,[88, 13, 75],⟨areaIndex (2,5,9),true,(339899/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[86, 83, 15],⟨areaIndex (3,4,5),true,(283941/1000000)⟩⟩, .regular ⟨.polynomial 42,[2],⟨areaIndex (2,4,9),false,(651177/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18],⟨areaIndex (2,5,9),false,(380221/500000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (3,5,9),false,(149049/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,5),false,(716059/1000000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (3,4,5),false,(107313/200000)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (2,4,5),false,(632709/1000000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (2,3,4),false,(651177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,5, false⟩,[83, 94, 17, 19, 48, 3, 1],⟨areaIndex (2,5,7),false,(583739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[82, 88, 112, 114, 119, 12, 11],⟨areaIndex (2,3,8),true,(287631/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(287631/1000000)⟩, ⟨areaIndex (2,5,7),false,(583739/1000000)⟩, ⟨areaIndex (2,3,4),false,(651177/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(632709/1000000)⟩, ⟨areaIndex (3,4,5),false,(107313/200000)⟩, ⟨areaIndex (2,3,5),false,(716059/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(149049/250000)⟩, ⟨areaIndex (2,5,9),false,(380221/500000)⟩, ⟨areaIndex (2,4,9),false,(651177/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(283941/1000000)⟩, ⟨areaIndex (2,5,9),true,(339899/1000000)⟩, ⟨areaIndex (2,4,5),true,(348823/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[83, 89, 113, 115, 40, 18, 31],⟨areaIndex (2,7,8),true,(190351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[84, 90, 114, 116, 30, 95, 28],⟨areaIndex (3,8,9),true,(35249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, true⟩,[4, 98, 20, 22, 121, 17],⟨areaIndex (0,4,7),true,(122629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 99, 21, 23, 53, 17, 119],⟨areaIndex (0,5,7),true,(153047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[6, 100, 22, 24, 6],⟨areaIndex (2,3,7),false,(84059/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[7, 101, 23, 25, 16, 14],⟨areaIndex (4,5,7),true,(5497/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[7, 93, 5, 105, 56, 2],⟨areaIndex (0,5,8),true,(18643/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[14, 93, 31, 106, 27, 100, 98],⟨areaIndex (3,7,8),true,(24577/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, true⟩,[15, 94, 32, 107, 26, 2, 96],⟨areaIndex (4,7,8),true,(101917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[13, 3, 102, 105, 129, 128, 59],⟨areaIndex (0,2,7),true,(128947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[14, 4, 103, 106, 23, 22],⟨areaIndex (2,3,7),true,(28797/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[15, 5, 104, 107, 16, 14],⟨areaIndex (2,5,7),false,(288751/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(288751/500000)⟩, ⟨areaIndex (2,3,7),true,(28797/200000)⟩, ⟨areaIndex (0,2,7),true,(128947/500000)⟩,
   ⟨areaIndex (4,7,8),true,(101917/1000000)⟩, ⟨areaIndex (3,7,8),true,(24577/250000)⟩, ⟨areaIndex (0,5,8),true,(18643/200000)⟩,
   ⟨areaIndex (4,5,7),true,(5497/50000)⟩, ⟨areaIndex (2,3,7),false,(84059/200000)⟩, ⟨areaIndex (0,5,7),true,(153047/500000)⟩,
   ⟨areaIndex (0,4,7),true,(122629/1000000)⟩, ⟨areaIndex (3,8,9),true,(35249/200000)⟩, ⟨areaIndex (2,7,8),true,(190351/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[85, 100, 103, 108, 35, 127, 34],⟨areaIndex (0,7,8),true,(128513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[86, 101, 104, 109, 29, 102, 99],⟨areaIndex (5,7,8),true,(93669/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 11, 110],⟨areaIndex (0,3,4),true,(88097/250000)⟩⟩, .regular ⟨.polynomial 44,[38, 8, 31],⟨areaIndex (0,3,5),true,(16287/40000)⟩⟩,
   .regular ⟨.polynomial 45,[131, 9, 105],⟨areaIndex (0,4,5),true,(55843/200000)⟩⟩, .regular ⟨.polynomial 46,[10, 4, 3],⟨areaIndex (0,5,7),true,(315397/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 36, 114],⟨areaIndex (2,3,4),true,(374867/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 118, 35],⟨areaIndex (2,3,5),true,(238839/500000)⟩⟩,
   .regular ⟨.polynomial 28,[119, 19, 6],⟨areaIndex (2,5,7),true,(18851/50000)⟩⟩, .regular ⟨.polynomial 47,[117, 114, 15],⟨areaIndex (3,4,5),true,(14797/50000)⟩⟩,
   .regular ⟨.polynomial 48,[118, 14, 13],⟨areaIndex (3,4,8),true,(11729/40000)⟩⟩, .regular ⟨.polynomial 0,[143, 117, 8, 125, 25],⟨areaIndex (0,3,9),true,(148877/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(148877/1000000)⟩, ⟨areaIndex (3,4,8),true,(11729/40000)⟩, ⟨areaIndex (3,4,5),true,(14797/50000)⟩,
   ⟨areaIndex (2,5,7),true,(18851/50000)⟩, ⟨areaIndex (2,3,5),true,(238839/500000)⟩, ⟨areaIndex (2,3,4),true,(374867/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(315397/1000000)⟩, ⟨areaIndex (0,4,5),true,(55843/200000)⟩, ⟨areaIndex (0,3,5),true,(16287/40000)⟩,
   ⟨areaIndex (0,3,4),true,(88097/250000)⟩, ⟨areaIndex (5,7,8),true,(93669/1000000)⟩, ⟨areaIndex (0,7,8),true,(128513/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 1,[5, 117, 4, 120, 28],⟨areaIndex (2,3,7),true,(147767/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 119, 127, 3, 27],⟨areaIndex (3,5,9),true,(246929/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[145, 3, 141, 7, 111],⟨areaIndex (2,4,8),true,(34401/200000)⟩⟩, .regular ⟨.polynomial 49,[77, 13, 9, 126, 15],⟨areaIndex (0,5,8),true,(96043/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 2, 38, 6, 33],⟨areaIndex (4,5,9),true,(130383/500000)⟩⟩, .regular ⟨.polynomial 31,[47, 122, 8, 125, 24],⟨areaIndex (4,5,7),true,(113933/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 149, 40, 15, 132, 13, 35],⟨areaIndex (0,4,9),true,(321433/1000000)⟩⟩, .regular ⟨.polynomial 7,[130, 0, 117, 150, 41, 146, 114],⟨areaIndex (2,8,9),true,(155933/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 131, 9, 82, 147, 12, 35],⟨areaIndex (0,3,8),true,(251309/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 43, 31, 83, 9, 132, 38],⟨areaIndex (0,8,9),true,(207297/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[153, 127, 17, 9, 84, 130, 37],⟨areaIndex (0,3,7),true,(19559/125000)⟩⟩, .regular ⟨.polynomial 51,[155, 5, 19, 53, 85, 131, 40],⟨areaIndex (0,4,7),true,(151237/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(151237/1000000)⟩, ⟨areaIndex (0,3,7),true,(19559/125000)⟩, ⟨areaIndex (0,8,9),true,(207297/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(251309/1000000)⟩, ⟨areaIndex (2,8,9),true,(155933/1000000)⟩, ⟨areaIndex (0,4,9),true,(321433/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(113933/1000000)⟩, ⟨areaIndex (4,5,9),true,(130383/500000)⟩, ⟨areaIndex (0,5,8),true,(96043/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(34401/200000)⟩, ⟨areaIndex (3,5,9),true,(246929/1000000)⟩, ⟨areaIndex (2,3,7),true,(147767/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[16, 124, 46, 132, 138, 6, 42],⟨areaIndex (2,4,7),true,(29061/200000)⟩⟩, .regular ⟨.polynomial 39,[18, 123, 131, 136, 139, 126, 45],⟨areaIndex (3,5,8),true,(53333/500000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 2, 134],⟨areaIndex (0,3,4),true,(400709/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 11, 1],⟨areaIndex (0,3,5),true,(227009/500000)⟩⟩,
   .regular ⟨.polynomial 52,[155, 12, 129],⟨areaIndex (0,4,5),true,(282043/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 4, 137],⟨areaIndex (2,3,4),true,(48259/125000)⟩⟩,
   .regular ⟨.polynomial 40,[42, 141, 4],⟨areaIndex (2,3,5),true,(487297/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 142, 132],⟨areaIndex (2,4,5),true,(71601/200000)⟩⟩,
   .regular ⟨.polynomial 18,[143, 12, 130],⟨areaIndex (2,5,9),true,(341933/1000000)⟩⟩, .regular ⟨.polynomial 41,[141, 138, 15],⟨areaIndex (3,4,5),true,(299933/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2],⟨areaIndex (2,4,9),false,(128399/200000)⟩⟩, .regular ⟨.polynomial 43,[18],⟨areaIndex (2,5,9),false,(369617/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(369617/500000)⟩, ⟨areaIndex (2,4,9),false,(128399/200000)⟩, ⟨areaIndex (3,4,5),true,(299933/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(341933/1000000)⟩, ⟨areaIndex (2,4,5),true,(71601/200000)⟩, ⟨areaIndex (2,3,5),true,(487297/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(48259/125000)⟩, ⟨areaIndex (0,4,5),true,(282043/1000000)⟩, ⟨areaIndex (0,3,5),true,(227009/500000)⟩,
   ⟨areaIndex (0,3,4),true,(400709/1000000)⟩, ⟨areaIndex (3,5,8),true,(53333/500000)⟩, ⟨areaIndex (2,4,7),true,(29061/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[2],⟨areaIndex (3,5,9),false,(145051/250000)⟩⟩, .regular ⟨.polynomial 21,[8],⟨areaIndex (0,2,5),true,(282043/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,5),false,(700067/1000000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (3,4,5),false,(512703/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(76741/125000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (2,3,4),false,(128399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[138, 16, 26, 21, 172, 156, 9],⟨areaIndex (2,8,9),true,(82039/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[138, 144, 27, 170, 175, 13, 12],⟨areaIndex (2,3,8),true,(295053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[139, 145, 28, 171, 46, 19, 35],⟨areaIndex (2,7,8),true,(198821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[140, 146, 29, 172, 33, 151, 31],⟨areaIndex (3,8,9),true,(46251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[4, 154, 21, 33, 4],⟨areaIndex (2,3,7),false,(40369/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[5, 155, 22, 34, 15, 13],⟨areaIndex (4,5,7),true,(23949/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(23949/200000)⟩, ⟨areaIndex (2,3,7),false,(40369/100000)⟩, ⟨areaIndex (3,8,9),true,(46251/250000)⟩,
   ⟨areaIndex (2,7,8),true,(198821/1000000)⟩, ⟨areaIndex (2,3,8),true,(295053/1000000)⟩, ⟨areaIndex (2,8,9),true,(82039/500000)⟩,
   ⟨areaIndex (2,3,4),false,(128399/200000)⟩, ⟨areaIndex (2,4,5),false,(76741/125000)⟩, ⟨areaIndex (3,4,5),false,(512703/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(700067/1000000)⟩, ⟨areaIndex (0,2,5),true,(282043/1000000)⟩, ⟨areaIndex (3,5,9),false,(145051/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[9, 22, 159, 4, 10, 20],⟨areaIndex (0,5,8),true,(103287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[10, 23, 160, 5, 17, 15],⟨areaIndex (4,5,8),true,(11799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[14, 148, 7, 161, 37, 155, 153],⟨areaIndex (3,7,8),true,(9989/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, true⟩,[15, 149, 8, 162, 26, 3, 151],⟨areaIndex (4,7,8),true,(26379/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[12, 4, 157, 160, 184, 183, 14],⟨areaIndex (0,2,7),true,(259743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[13, 5, 158, 161, 23, 22],⟨areaIndex (2,3,7),true,(158421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[14, 6, 159, 162, 12, 22],⟨areaIndex (2,4,7),false,(344151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[15, 7, 160, 163, 16, 14],⟨areaIndex (2,5,7),false,(34841/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[16, 8, 161, 164, 162, 42],⟨areaIndex (3,7,9),true,(95399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[142, 157, 0, 165, 36, 184, 35],⟨areaIndex (0,7,8),true,(27613/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[143, 158, 1, 166, 32, 8, 156],⟨areaIndex (5,7,8),true,(19099/200000)⟩⟩, .regular ⟨.polynomial 44,[38, 10, 33],⟨areaIndex (0,3,5),true,(230631/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(230631/500000)⟩, ⟨areaIndex (5,7,8),true,(19099/200000)⟩, ⟨areaIndex (0,7,8),true,(27613/200000)⟩,
   ⟨areaIndex (3,7,9),true,(95399/1000000)⟩, ⟨areaIndex (2,5,7),false,(34841/62500)⟩, ⟨areaIndex (2,4,7),false,(344151/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(158421/1000000)⟩, ⟨areaIndex (0,2,7),true,(259743/1000000)⟩, ⟨areaIndex (4,7,8),true,(26379/250000)⟩,
   ⟨areaIndex (3,7,8),true,(9989/100000)⟩, ⟨areaIndex (4,5,8),true,(11799/125000)⟩, ⟨areaIndex (0,5,8),true,(103287/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 45,[187, 11, 10],⟨areaIndex (0,4,5),true,(290679/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 3, 2],⟨areaIndex (0,5,7),true,(336847/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 40, 160],⟨areaIndex (0,5,9),true,(6306/15625)⟩⟩, .regular ⟨.polynomial 26,[9, 38, 171],⟨areaIndex (2,3,4),true,(198363/500000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 175, 38],⟨areaIndex (2,3,5),true,(494719/1000000)⟩⟩, .regular ⟨.polynomial 54,[50, 176, 15],⟨areaIndex (2,4,5),true,(359397/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[177, 21, 7],⟨areaIndex (2,5,7),true,(96829/250000)⟩⟩, .regular ⟨.polynomial 29,[178, 24, 165],⟨areaIndex (2,5,9),true,(175039/500000)⟩⟩,
   .regular ⟨.polynomial 47,[176, 173, 20],⟨areaIndex (3,4,5),true,(61149/200000)⟩⟩, .regular ⟨.polynomial 48,[177, 18, 17],⟨areaIndex (3,4,8),true,(149203/500000)⟩⟩,
   .regular ⟨.polynomial 55,[178, 13, 170],⟨areaIndex (3,4,9),true,(281399/1000000)⟩⟩, .regular ⟨.polynomial 0,[203, 0, 44, 185, 29],⟨areaIndex (0,3,9),true,(79433/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(79433/500000)⟩, ⟨areaIndex (3,4,9),true,(281399/1000000)⟩, ⟨areaIndex (3,4,8),true,(149203/500000)⟩,
   ⟨areaIndex (3,4,5),true,(61149/200000)⟩, ⟨areaIndex (2,5,9),true,(175039/500000)⟩, ⟨areaIndex (2,5,7),true,(96829/250000)⟩,
   ⟨areaIndex (2,4,5),true,(359397/1000000)⟩, ⟨areaIndex (2,3,5),true,(494719/1000000)⟩, ⟨areaIndex (2,3,4),true,(198363/500000)⟩,
   ⟨areaIndex (0,5,9),true,(6306/15625)⟩, ⟨areaIndex (0,5,7),true,(336847/1000000)⟩, ⟨areaIndex (0,4,5),true,(290679/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 1,[8, 177, 7, 180, 32],⟨areaIndex (2,3,7),true,(1617/10000)⟩⟩, .regular ⟨.polynomial 2,[8, 2, 187, 4, 31],⟨areaIndex (3,5,9),true,(52227/200000)⟩⟩,
   .regular ⟨.polynomial 56,[182, 0, 3, 179, 34],⟨areaIndex (3,7,9),true,(98411/1000000)⟩⟩, .regular ⟨.polynomial 3,[206, 5, 202, 11, 172],⟨areaIndex (2,4,8),true,(11053/62500)⟩⟩,
   .regular ⟨.polynomial 49,[38, 17, 14, 187, 20],⟨areaIndex (0,5,8),true,(104511/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 51, 188, 8, 38],⟨areaIndex (4,5,8),true,(5961/62500)⟩⟩,
   .regular ⟨.polynomial 31,[53, 183, 11, 186, 31],⟨areaIndex (4,5,7),true,(61351/500000)⟩⟩, .regular ⟨.polynomial 50,[5, 210, 11, 52, 193, 18, 40],⟨areaIndex (0,4,9),true,(91631/250000)⟩⟩,
   .regular ⟨.polynomial 7,[191, 0, 178, 211, 12, 207, 175],⟨areaIndex (2,8,9),true,(164523/1000000)⟩⟩, .regular ⟨.polynomial 32,[54, 192, 11, 43, 208, 16, 40],⟨areaIndex (0,3,8),true,(68183/250000)⟩⟩,
   .regular ⟨.polynomial 58,[55, 14, 11, 44, 10, 16, 43],⟨areaIndex (0,4,9),true,(395307/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 15, 37, 45, 11, 194, 44],⟨areaIndex (0,8,9),true,(116011/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(116011/500000)⟩, ⟨areaIndex (0,4,9),true,(395307/1000000)⟩, ⟨areaIndex (0,3,8),true,(68183/250000)⟩,
   ⟨areaIndex (2,8,9),true,(164523/1000000)⟩, ⟨areaIndex (0,4,9),true,(91631/250000)⟩, ⟨areaIndex (4,5,7),true,(61351/500000)⟩,
   ⟨areaIndex (4,5,8),true,(5961/62500)⟩, ⟨areaIndex (0,5,8),true,(104511/1000000)⟩, ⟨areaIndex (2,4,8),true,(11053/62500)⟩,
   ⟨areaIndex (3,7,9),true,(98411/1000000)⟩, ⟨areaIndex (3,5,9),true,(52227/200000)⟩, ⟨areaIndex (2,3,7),true,(1617/10000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 11,[23, 9, 21, 192, 1, 189, 148],⟨areaIndex (0,3,7),true,(8559/50000)⟩⟩, .regular ⟨.polynomial 51,[217, 6, 25, 60, 47, 193, 46],⟨areaIndex (0,4,7),true,(173521/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[21, 186, 18, 194, 200, 7, 31],⟨areaIndex (3,5,9),true,(261447/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 187, 19, 195, 201, 8, 50],⟨areaIndex (2,4,7),true,(77539/500000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 186, 17, 199, 202, 10, 53],⟨areaIndex (3,5,8),true,(2241/20000)⟩⟩, .regular ⟨.polynomial 12,[4, 3, 197],⟨areaIndex (0,3,4),true,(437701/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 13, 1],⟨areaIndex (0,3,5),true,(489293/1000000)⟩⟩, .regular ⟨.polynomial 52,[218, 14, 13],⟨areaIndex (0,4,5),true,(292887/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[19, 4, 200],⟨areaIndex (2,3,4),true,(204889/500000)⟩⟩, .regular ⟨.polynomial 40,[49, 204, 4],⟨areaIndex (2,3,5),true,(500103/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 205, 16],⟨areaIndex (2,4,5),true,(45653/125000)⟩⟩, .regular ⟨.polynomial 18,[206, 14, 193],⟨areaIndex (2,5,9),true,(350523/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(350523/1000000)⟩, ⟨areaIndex (2,4,5),true,(45653/125000)⟩, ⟨areaIndex (2,3,5),true,(500103/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(204889/500000)⟩, ⟨areaIndex (0,4,5),true,(292887/1000000)⟩, ⟨areaIndex (0,3,5),true,(489293/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(437701/1000000)⟩, ⟨areaIndex (3,5,8),true,(2241/20000)⟩, ⟨areaIndex (2,4,7),true,(77539/500000)⟩,
   ⟨areaIndex (3,5,9),true,(261447/1000000)⟩, ⟨areaIndex (0,4,7),true,(173521/1000000)⟩, ⟨areaIndex (0,3,7),true,(8559/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[204, 201, 17],⟨areaIndex (3,4,5),true,(154351/500000)⟩⟩, .regular ⟨.polynomial 59,[205, 22, 197],⟨areaIndex (3,4,9),true,(284411/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3],⟨areaIndex (2,4,9),false,(79347/125000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (4,5,9),false,(297863/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (3,5,9),false,(114287/200000)⟩⟩, .regular ⟨.polynomial 21,[9],⟨areaIndex (0,2,5),true,(292887/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,3,5),false,(345649/500000)⟩⟩, .regular ⟨.polynomial 22,[9],⟨areaIndex (3,4,5),false,(499897/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (2,4,5),false,(295111/500000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (2,3,4),false,(79347/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[202, 17, 29, 24, 236, 220, 10],⟨areaIndex (2,8,9),true,(172799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[202, 29, 30, 234, 239, 14, 13],⟨areaIndex (2,3,8),true,(303393/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(303393/1000000)⟩, ⟨areaIndex (2,8,9),true,(172799/1000000)⟩, ⟨areaIndex (2,3,4),false,(79347/125000)⟩,
   ⟨areaIndex (2,4,5),false,(295111/500000)⟩, ⟨areaIndex (3,4,5),false,(499897/1000000)⟩, ⟨areaIndex (2,3,5),false,(345649/500000)⟩,
   ⟨areaIndex (0,2,5),true,(292887/1000000)⟩, ⟨areaIndex (3,5,9),false,(114287/200000)⟩, ⟨areaIndex (4,5,9),false,(297863/500000)⟩,
   ⟨areaIndex (2,4,9),false,(79347/125000)⟩, ⟨areaIndex (3,4,9),true,(284411/1000000)⟩, ⟨areaIndex (3,4,5),true,(154351/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[203, 30, 31, 235, 55, 20, 41],⟨areaIndex (2,7,8),true,(207859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[204, 31, 32, 236, 37, 11, 22],⟨areaIndex (3,8,9),true,(196739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[203, 208, 26, 33, 20, 13, 12],⟨areaIndex (3,4,8),true,(76753/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[5, 219, 23, 38, 5],⟨areaIndex (2,3,7),false,(193349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[6, 220, 24, 39, 17, 15],⟨areaIndex (4,5,7),true,(5157/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[10, 24, 224, 5, 11, 22],⟨areaIndex (0,5,8),true,(113297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[11, 25, 225, 6, 19, 17],⟨areaIndex (4,5,8),true,(100727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[11, 2, 220, 223, 247, 246, 13],⟨areaIndex (0,2,7),true,(131261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[12, 3, 221, 224, 26, 25],⟨areaIndex (0,3,7),true,(21557/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[13, 4, 222, 225, 24, 23],⟨areaIndex (2,3,7),true,(21159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[14, 5, 223, 226, 12, 23],⟨areaIndex (2,4,7),false,(165323/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[15, 6, 224, 227, 21, 32],⟨areaIndex (3,7,9),true,(2031/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(2031/20000)⟩, ⟨areaIndex (2,4,7),false,(165323/500000)⟩, ⟨areaIndex (2,3,7),true,(21159/125000)⟩,
   ⟨areaIndex (0,3,7),true,(21557/125000)⟩, ⟨areaIndex (0,2,7),true,(131261/500000)⟩, ⟨areaIndex (4,5,8),true,(100727/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(113297/1000000)⟩, ⟨areaIndex (4,5,7),true,(5157/40000)⟩, ⟨areaIndex (2,3,7),false,(193349/500000)⟩,
   ⟨areaIndex (3,4,8),true,(76753/250000)⟩, ⟨areaIndex (3,8,9),true,(196739/1000000)⟩, ⟨areaIndex (2,7,8),true,(207859/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[205, 220, 0, 228, 31, 5, 218],⟨areaIndex (5,7,8),true,(12193/125000)⟩⟩, .regular ⟨.polynomial 25,[4, 35, 229],⟨areaIndex (0,3,4),true,(438977/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 8, 33],⟨areaIndex (0,3,5),true,(498079/1000000)⟩⟩, .regular ⟨.polynomial 45,[250, 9, 8],⟨areaIndex (0,4,5),true,(19189/62500)⟩⟩,
   .regular ⟨.polynomial 53,[10, 40, 222],⟨areaIndex (0,5,9),true,(438319/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 37, 233],⟨areaIndex (2,3,4),true,(8347/20000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 237, 37],⟨areaIndex (2,3,5),true,(508443/1000000)⟩⟩, .regular ⟨.polynomial 54,[51, 238, 12],⟨areaIndex (2,4,5),true,(14823/40000)⟩⟩,
   .regular ⟨.polynomial 28,[239, 19, 7],⟨areaIndex (2,5,7),true,(398403/1000000)⟩⟩, .regular ⟨.polynomial 29,[240, 22, 227],⟨areaIndex (2,5,9),true,(358799/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[238, 235, 17],⟨areaIndex (3,4,5),true,(12597/40000)⟩⟩, .regular ⟨.polynomial 55,[239, 11, 231],⟨areaIndex (3,4,9),true,(5751/20000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(5751/20000)⟩, ⟨areaIndex (3,4,5),true,(12597/40000)⟩, ⟨areaIndex (2,5,9),true,(358799/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(398403/1000000)⟩, ⟨areaIndex (2,4,5),true,(14823/40000)⟩, ⟨areaIndex (2,3,5),true,(508443/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(8347/20000)⟩, ⟨areaIndex (0,5,9),true,(438319/1000000)⟩, ⟨areaIndex (0,4,5),true,(19189/62500)⟩,
   ⟨areaIndex (0,3,5),true,(498079/1000000)⟩, ⟨areaIndex (0,3,4),true,(438977/1000000)⟩, ⟨areaIndex (5,7,8),true,(12193/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[264, 0, 10, 246, 26],⟨areaIndex (0,3,9),true,(42127/250000)⟩⟩, .regular ⟨.polynomial 1,[7, 238, 6, 241, 29],⟨areaIndex (2,3,7),true,(21529/125000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 2, 248, 3, 28],⟨areaIndex (3,5,9),true,(276461/1000000)⟩⟩, .regular ⟨.polynomial 56,[243, 0, 3, 240, 31],⟨areaIndex (3,7,9),true,(104927/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[267, 25, 263, 10, 233],⟨areaIndex (2,4,8),true,(36607/200000)⟩⟩, .regular ⟨.polynomial 60,[35, 48, 14, 248, 34],⟨areaIndex (0,5,8),true,(114479/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 49, 249, 7, 35],⟨areaIndex (4,5,8),true,(102431/1000000)⟩⟩, .regular ⟨.polynomial 31,[51, 244, 10, 247, 27],⟨areaIndex (4,5,7),true,(13311/100000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 251, 29, 38, 267, 13, 35],⟨areaIndex (0,3,8),true,(4713/15625)⟩⟩, .regular ⟨.polynomial 58,[19, 11, 9, 39, 8, 13, 38],⟨areaIndex (0,4,9),true,(109999/250000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 12, 32, 40, 9, 253, 39],⟨areaIndex (0,8,9),true,(16411/62500)⟩⟩, .regular ⟨.polynomial 11,[19, 7, 18, 251, 1, 248, 43],⟨areaIndex (0,3,7),true,(23899/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(23899/125000)⟩, ⟨areaIndex (0,8,9),true,(16411/62500)⟩, ⟨areaIndex (0,4,9),true,(109999/250000)⟩,
   ⟨areaIndex (0,3,8),true,(4713/15625)⟩, ⟨areaIndex (4,5,7),true,(13311/100000)⟩, ⟨areaIndex (4,5,8),true,(102431/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(114479/1000000)⟩, ⟨areaIndex (2,4,8),true,(36607/200000)⟩, ⟨areaIndex (3,7,9),true,(104927/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(276461/1000000)⟩, ⟨areaIndex (2,3,7),true,(21529/125000)⟩, ⟨areaIndex (0,3,9),true,(42127/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 51,[276, 4, 21, 56, 42, 252, 41],⟨areaIndex (0,4,7),true,(6107/31250)⟩⟩, .regular ⟨.polynomial 37,[18, 245, 15, 253, 259, 5, 26],⟨areaIndex (3,5,9),true,(140683/500000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 246, 16, 254, 260, 6, 45],⟨areaIndex (2,4,7),true,(32561/200000)⟩⟩, .regular ⟨.polynomial 39,[21, 245, 15, 258, 261, 8, 48],⟨areaIndex (3,5,8),true,(2957/25000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 3, 256],⟨areaIndex (0,3,4),true,(7494/15625)⟩⟩, .regular ⟨.polynomial 13,[8, 11, 1],⟨areaIndex (0,3,5),true,(534391/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[277, 12, 11],⟨areaIndex (0,4,5),true,(30991/100000)⟩⟩, .regular ⟨.polynomial 16,[17, 4, 259],⟨areaIndex (2,3,4),true,(428037/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[44, 263, 4],⟨areaIndex (2,3,5),true,(514673/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 264, 14],⟨areaIndex (2,4,5),true,(189233/500000)⟩⟩,
   .regular ⟨.polynomial 41,[262, 259, 14],⟨areaIndex (3,4,5),true,(31911/100000)⟩⟩, .regular ⟨.polynomial 59,[263, 19, 255],⟨areaIndex (3,4,9),true,(290927/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(290927/1000000)⟩, ⟨areaIndex (3,4,5),true,(31911/100000)⟩, ⟨areaIndex (2,4,5),true,(189233/500000)⟩,
   ⟨areaIndex (2,3,5),true,(514673/1000000)⟩, ⟨areaIndex (2,3,4),true,(428037/1000000)⟩, ⟨areaIndex (0,4,5),true,(30991/100000)⟩,
   ⟨areaIndex (0,3,5),true,(534391/1000000)⟩, ⟨areaIndex (0,3,4),true,(7494/15625)⟩, ⟨areaIndex (3,5,8),true,(2957/25000)⟩,
   ⟨areaIndex (2,4,7),true,(32561/200000)⟩, ⟨areaIndex (3,5,9),true,(140683/500000)⟩, ⟨areaIndex (0,4,7),true,(6107/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[2],⟨areaIndex (2,4,9),false,(310767/500000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (4,5,9),false,(58921/100000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (3,5,9),false,(561027/1000000)⟩⟩, .regular ⟨.polynomial 21,[8],⟨areaIndex (0,2,5),true,(30991/100000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,3,5),false,(68089/100000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (3,4,5),false,(485327/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(571963/1000000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (2,3,4),false,(310767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[260, 16, 26, 23, 294, 278, 34],⟨areaIndex (2,8,9),true,(46023/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[260, 26, 27, 292, 297, 13, 12],⟨areaIndex (2,3,8),true,(156073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[261, 27, 28, 293, 50, 19, 37],⟨areaIndex (2,7,8),true,(43299/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[262, 28, 29, 294, 34, 11, 21],⟨areaIndex (3,8,9),true,(3273/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(3273/15625)⟩, ⟨areaIndex (2,7,8),true,(43299/200000)⟩, ⟨areaIndex (2,3,8),true,(156073/500000)⟩,
   ⟨areaIndex (2,8,9),true,(46023/250000)⟩, ⟨areaIndex (2,3,4),false,(310767/500000)⟩, ⟨areaIndex (2,4,5),false,(571963/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(485327/1000000)⟩, ⟨areaIndex (2,3,5),false,(68089/100000)⟩, ⟨areaIndex (0,2,5),true,(30991/100000)⟩,
   ⟨areaIndex (3,5,9),false,(561027/1000000)⟩, ⟨areaIndex (4,5,9),false,(58921/100000)⟩, ⟨areaIndex (2,4,9),false,(310767/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[261, 266, 25, 30, 19, 13, 12],⟨areaIndex (3,4,8),true,(39909/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[5, 277, 22, 35, 5],⟨areaIndex (2,3,7),false,(365729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[6, 278, 23, 36, 16, 15],⟨areaIndex (4,5,7),true,(140217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[10, 23, 282, 5, 11, 21],⟨areaIndex (0,5,8),true,(5073/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[11, 24, 283, 6, 18, 17],⟨areaIndex (4,5,8),true,(10933/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[11, 2, 278, 281, 305, 304, 13],⟨areaIndex (0,2,7),true,(6669/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[12, 3, 279, 282, 25, 24],⟨areaIndex (0,3,7),true,(194307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[13, 4, 280, 283, 23, 22],⟨areaIndex (2,3,7),true,(36129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[14, 5, 281, 284, 12, 22],⟨areaIndex (2,4,7),false,(310811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[15, 6, 282, 285, 21, 31],⟨areaIndex (3,7,9),true,(3427/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[263, 278, 0, 286, 30, 5, 276],⟨areaIndex (5,7,8),true,(50181/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 34, 287],⟨areaIndex (0,3,4),true,(482731/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(482731/1000000)⟩, ⟨areaIndex (5,7,8),true,(50181/500000)⟩, ⟨areaIndex (3,7,9),true,(3427/31250)⟩,
   ⟨areaIndex (2,4,7),false,(310811/1000000)⟩, ⟨areaIndex (2,3,7),true,(36129/200000)⟩, ⟨areaIndex (0,3,7),true,(194307/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6669/25000)⟩, ⟨areaIndex (4,5,8),true,(10933/100000)⟩, ⟨areaIndex (0,5,8),true,(5073/40000)⟩,
   ⟨areaIndex (4,5,7),true,(140217/1000000)⟩, ⟨areaIndex (2,3,7),false,(365729/1000000)⟩, ⟨areaIndex (3,4,8),true,(39909/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[39, 8, 32],⟨areaIndex (0,3,5),true,(546737/1000000)⟩⟩, .regular ⟨.polynomial 45,[308, 9, 8],⟨areaIndex (0,4,5),true,(65831/200000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 39, 280],⟨areaIndex (0,5,9),true,(482401/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 36, 291],⟨areaIndex (2,3,4),true,(8729/20000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 295, 36],⟨areaIndex (2,3,5),true,(261713/500000)⟩⟩, .regular ⟨.polynomial 54,[48, 296, 12],⟨areaIndex (2,4,5),true,(77073/200000)⟩⟩,
   .regular ⟨.polynomial 28,[297, 19, 7],⟨areaIndex (2,5,7),true,(409857/1000000)⟩⟩, .regular ⟨.polynomial 29,[298, 22, 285],⟨areaIndex (2,5,9),true,(92523/250000)⟩⟩,
   .regular ⟨.polynomial 47,[296, 293, 17],⟨areaIndex (3,4,5),true,(326217/1000000)⟩⟩, .regular ⟨.polynomial 55,[297, 11, 289],⟨areaIndex (3,4,9),true,(18479/62500)⟩⟩,
   .regular ⟨.polynomial 61,[6, 2, 304, 4, 29],⟨areaIndex (2,4,9),true,(36233/125000)⟩⟩, .regular ⟨.polynomial 0,[323, 1, 11, 305, 27],⟨areaIndex (0,3,9),true,(11353/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(11353/62500)⟩, ⟨areaIndex (2,4,9),true,(36233/125000)⟩, ⟨areaIndex (3,4,9),true,(18479/62500)⟩,
   ⟨areaIndex (3,4,5),true,(326217/1000000)⟩, ⟨areaIndex (2,5,9),true,(92523/250000)⟩, ⟨areaIndex (2,5,7),true,(409857/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(77073/200000)⟩, ⟨areaIndex (2,3,5),true,(261713/500000)⟩, ⟨areaIndex (2,3,4),true,(8729/20000)⟩,
   ⟨areaIndex (0,5,9),true,(482401/1000000)⟩, ⟨areaIndex (0,4,5),true,(65831/200000)⟩, ⟨areaIndex (0,3,5),true,(546737/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 1,[8, 297, 7, 300, 30],⟨areaIndex (2,3,7),true,(91967/500000)⟩⟩, .regular ⟨.polynomial 2,[8, 3, 307, 4, 29],⟨areaIndex (3,5,9),true,(59561/200000)⟩⟩,
   .regular ⟨.polynomial 56,[302, 0, 4, 299, 32],⟨areaIndex (3,7,9),true,(56861/500000)⟩⟩, .regular ⟨.polynomial 60,[35, 47, 14, 306, 34],⟨areaIndex (0,5,8),true,(2008/15625)⟩⟩,
   .regular ⟨.polynomial 57,[10, 48, 307, 7, 35],⟨areaIndex (4,5,8),true,(111499/1000000)⟩⟩, .regular ⟨.polynomial 30,[11, 3, 9, 8, 36],⟨areaIndex (4,5,9),true,(345861/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[51, 303, 11, 306, 28],⟨areaIndex (4,5,7),true,(7281/50000)⟩⟩, .regular ⟨.polynomial 32,[19, 310, 30, 39, 326, 14, 36],⟨areaIndex (0,3,8),true,(21037/62500)⟩⟩,
   .regular ⟨.polynomial 58,[20, 12, 10, 40, 8, 14, 39],⟨areaIndex (0,4,9),true,(124941/250000)⟩⟩, .regular ⟨.polynomial 33,[1, 13, 33, 41, 9, 312, 40],⟨areaIndex (0,8,9),true,(4736/15625)⟩⟩,
   .regular ⟨.polynomial 11,[20, 7, 19, 310, 1, 307, 44],⟨areaIndex (0,3,7),true,(27319/125000)⟩⟩, .regular ⟨.polynomial 51,[335, 4, 22, 56, 43, 311, 42],⟨areaIndex (0,4,7),true,(222249/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(222249/1000000)⟩, ⟨areaIndex (0,3,7),true,(27319/125000)⟩, ⟨areaIndex (0,8,9),true,(4736/15625)⟩,
   ⟨areaIndex (0,4,9),true,(124941/250000)⟩, ⟨areaIndex (0,3,8),true,(21037/62500)⟩, ⟨areaIndex (4,5,7),true,(7281/50000)⟩,
   ⟨areaIndex (4,5,9),true,(345861/1000000)⟩, ⟨areaIndex (4,5,8),true,(111499/1000000)⟩, ⟨areaIndex (0,5,8),true,(2008/15625)⟩,
   ⟨areaIndex (3,7,9),true,(56861/500000)⟩, ⟨areaIndex (3,5,9),true,(59561/200000)⟩, ⟨areaIndex (2,3,7),true,(91967/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[19, 304, 16, 312, 318, 5, 27],⟨areaIndex (3,5,9),true,(310927/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 305, 17, 313, 319, 6, 46],⟨areaIndex (2,4,7),true,(34451/200000)⟩⟩,
   .regular ⟨.polynomial 38,[338, 9, 21, 333, 46, 37, 302],⟨areaIndex (2,4,8),true,(196867/1000000)⟩⟩, .regular ⟨.polynomial 39,[23, 305, 17, 318, 321, 10, 50],⟨areaIndex (3,5,8),true,(126229/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 4, 316],⟨areaIndex (0,3,4),true,(533801/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 13, 1],⟨areaIndex (0,3,5),true,(591333/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[337, 14, 13],⟨areaIndex (0,4,5),true,(333011/1000000)⟩⟩, .regular ⟨.polynomial 16,[18, 5, 319],⟨areaIndex (2,3,4),true,(449189/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[46, 323, 4],⟨areaIndex (2,3,5),true,(4251/8000)⟩⟩, .regular ⟨.polynomial 17,[6, 324, 16],⟨areaIndex (2,4,5),true,(200683/500000)⟩⟩,
   .regular ⟨.polynomial 41,[322, 319, 15],⟨areaIndex (3,4,5),true,(16581/50000)⟩⟩, .regular ⟨.polynomial 59,[323, 20, 315],⟨areaIndex (3,4,9),true,(149861/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(149861/500000)⟩, ⟨areaIndex (3,4,5),true,(16581/50000)⟩, ⟨areaIndex (2,4,5),true,(200683/500000)⟩,
   ⟨areaIndex (2,3,5),true,(4251/8000)⟩, ⟨areaIndex (2,3,4),true,(449189/1000000)⟩, ⟨areaIndex (0,4,5),true,(333011/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(591333/1000000)⟩, ⟨areaIndex (0,3,4),true,(533801/1000000)⟩, ⟨areaIndex (3,5,8),true,(126229/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(196867/1000000)⟩, ⟨areaIndex (2,4,7),true,(34451/200000)⟩, ⟨areaIndex (3,5,9),true,(310927/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 19,[18],⟨areaIndex (3,4,9),false,(133569/250000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (4,5,9),false,(116083/200000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (3,5,9),false,(548517/1000000)⟩⟩, .regular ⟨.polynomial 21,[8],⟨areaIndex (0,2,5),true,(333011/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,3,5),false,(33419/50000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (3,4,5),false,(3749/8000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(550811/1000000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (2,3,4),false,(299317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[320, 16, 28, 24, 354, 338, 36],⟨areaIndex (2,8,9),true,(24871/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[320, 28, 29, 352, 357, 13, 12],⟨areaIndex (2,3,8),true,(32393/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[321, 29, 30, 353, 52, 20, 39],⟨areaIndex (2,7,8),true,(226797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[322, 30, 31, 354, 35, 11, 22],⟨areaIndex (3,8,9),true,(113551/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(113551/500000)⟩, ⟨areaIndex (2,7,8),true,(226797/1000000)⟩, ⟨areaIndex (2,3,8),true,(32393/100000)⟩,
   ⟨areaIndex (2,8,9),true,(24871/125000)⟩, ⟨areaIndex (2,3,4),false,(299317/500000)⟩, ⟨areaIndex (2,4,5),false,(550811/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(3749/8000)⟩, ⟨areaIndex (2,3,5),false,(33419/50000)⟩, ⟨areaIndex (0,2,5),true,(333011/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(548517/1000000)⟩, ⟨areaIndex (4,5,9),false,(116083/200000)⟩, ⟨areaIndex (3,4,9),false,(133569/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[321, 326, 26, 32, 19, 13, 12],⟨areaIndex (3,4,8),true,(335441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[5, 337, 23, 36, 5],⟨areaIndex (2,3,7),false,(333379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[6, 338, 24, 37, 16, 15],⟨areaIndex (4,5,7),true,(9861/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[10, 23, 342, 5, 11, 21],⟨areaIndex (0,5,8),true,(145171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 24, 343, 6, 11],⟨areaIndex (2,3,8),false,(449151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[12, 25, 344, 7, 21, 10],⟨areaIndex (2,4,8),false,(76911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[13, 26, 345, 8, 20, 19],⟨areaIndex (4,5,8),true,(121943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[13, 4, 340, 343, 367, 366, 15],⟨areaIndex (0,2,7),true,(54531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[14, 5, 341, 344, 27, 26],⟨areaIndex (0,3,7),true,(111643/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[15, 6, 342, 345, 25, 24],⟨areaIndex (2,3,7),true,(38919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[16, 7, 343, 346, 14, 24],⟨areaIndex (2,4,7),false,(281381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,8, false⟩,[17, 8, 344, 347, 6, 5, 350],⟨areaIndex (2,7,8),false,(156739/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(156739/500000)⟩, ⟨areaIndex (2,4,7),false,(281381/1000000)⟩, ⟨areaIndex (2,3,7),true,(38919/200000)⟩,
   ⟨areaIndex (0,3,7),true,(111643/500000)⟩, ⟨areaIndex (0,2,7),true,(54531/200000)⟩, ⟨areaIndex (4,5,8),true,(121943/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(76911/250000)⟩, ⟨areaIndex (2,3,8),false,(449151/1000000)⟩, ⟨areaIndex (0,5,8),true,(145171/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(9861/62500)⟩, ⟨areaIndex (2,3,7),false,(333379/1000000)⟩, ⟨areaIndex (3,4,8),true,(335441/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[18, 9, 345, 348, 354, 49, 52],⟨areaIndex (2,7,9),true,(187057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[19, 10, 346, 349, 25, 36],⟨areaIndex (3,7,9),true,(24237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[25, 342, 0, 350, 34, 7, 340],⟨areaIndex (5,7,8),true,(26337/250000)⟩⟩, .regular ⟨.polynomial 25,[6, 39, 351],⟨areaIndex (0,3,4),true,(107707/200000)⟩⟩,
   .regular ⟨.polynomial 44,[44, 12, 36],⟨areaIndex (0,3,5),true,(75999/125000)⟩⟩, .regular ⟨.polynomial 45,[372, 13, 10],⟨areaIndex (0,4,5),true,(180057/500000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 44, 344],⟨areaIndex (0,5,9),true,(21651/40000)⟩⟩, .regular ⟨.polynomial 26,[9, 41, 355],⟨areaIndex (2,3,4),true,(9197/20000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 359, 40],⟨areaIndex (2,3,5),true,(543159/1000000)⟩⟩, .regular ⟨.polynomial 54,[42, 360, 14],⟨areaIndex (2,4,5),true,(41181/100000)⟩⟩,
   .regular ⟨.polynomial 28,[361, 23, 7],⟨areaIndex (2,5,7),true,(85029/200000)⟩⟩, .regular ⟨.polynomial 29,[362, 26, 349],⟨areaIndex (2,5,9),true,(48121/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(48121/125000)⟩, ⟨areaIndex (2,5,7),true,(85029/200000)⟩, ⟨areaIndex (2,4,5),true,(41181/100000)⟩,
   ⟨areaIndex (2,3,5),true,(543159/1000000)⟩, ⟨areaIndex (2,3,4),true,(9197/20000)⟩, ⟨areaIndex (0,5,9),true,(21651/40000)⟩,
   ⟨areaIndex (0,4,5),true,(180057/500000)⟩, ⟨areaIndex (0,3,5),true,(75999/125000)⟩, ⟨areaIndex (0,3,4),true,(107707/200000)⟩,
   ⟨areaIndex (5,7,8),true,(26337/250000)⟩, ⟨areaIndex (3,7,9),true,(24237/200000)⟩, ⟨areaIndex (2,7,9),true,(187057/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 47,[360, 357, 21],⟨areaIndex (3,4,5),true,(10743/31250)⟩⟩, .regular ⟨.polynomial 55,[361, 11, 353],⟨areaIndex (3,4,9),true,(61437/200000)⟩⟩,
   .regular ⟨.polynomial 62,[386, 4, 34, 6, 33],⟨areaIndex (0,2,4),true,(23177/62500)⟩⟩, .regular ⟨.polynomial 61,[7, 3, 369, 5, 34],⟨areaIndex (2,4,9),true,(4027/12500)⟩⟩,
   .regular ⟨.polynomial 0,[388, 2, 12, 370, 32],⟨areaIndex (0,3,9),true,(50423/250000)⟩⟩, .regular ⟨.polynomial 1,[9, 362, 8, 365, 35],⟨areaIndex (2,3,7),true,(3981/20000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 4, 372, 5, 34],⟨areaIndex (3,5,9),true,(2657/8000)⟩⟩, .regular ⟨.polynomial 3,[4, 30, 386, 11, 25],⟨areaIndex (0,3,4),true,(543349/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 31, 387, 12, 357],⟨areaIndex (2,4,8),true,(212801/1000000)⟩⟩, .regular ⟨.polynomial 60,[41, 53, 16, 372, 40],⟨areaIndex (0,5,8),true,(147489/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 54, 373, 9, 41],⟨areaIndex (4,5,8),true,(125607/1000000)⟩⟩, .regular ⟨.polynomial 63,[10, 361, 4, 0, 45],⟨areaIndex (3,5,8),true,(63479/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(63479/500000)⟩, ⟨areaIndex (4,5,8),true,(125607/1000000)⟩, ⟨areaIndex (0,5,8),true,(147489/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(212801/1000000)⟩, ⟨areaIndex (0,3,4),true,(543349/1000000)⟩, ⟨areaIndex (3,5,9),true,(2657/8000)⟩,
   ⟨areaIndex (2,3,7),true,(3981/20000)⟩, ⟨areaIndex (0,3,9),true,(50423/250000)⟩, ⟨areaIndex (2,4,9),true,(4027/12500)⟩,
   ⟨areaIndex (0,2,4),true,(23177/62500)⟩, ⟨areaIndex (3,4,9),true,(61437/200000)⟩, ⟨areaIndex (3,4,5),true,(10743/31250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[58, 369, 13, 372, 34],⟨areaIndex (4,5,7),true,(166651/1000000)⟩⟩, .regular ⟨.polynomial 64,[7, 365, 24, 373, 26],⟨areaIndex (3,7,9),true,(127613/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 2, 377, 37, 33],⟨areaIndex (4,5,8),true,(64803/500000)⟩⟩, .regular ⟨.polynomial 32,[7, 378, 38, 47, 394, 18, 44],⟨areaIndex (0,3,8),true,(309/800)⟩⟩,
   .regular ⟨.polynomial 58,[8, 16, 14, 48, 11, 18, 47],⟨areaIndex (0,4,9),true,(590273/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 17, 41, 49, 12, 380, 48],⟨areaIndex (0,8,9),true,(363683/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[41, 34, 397, 12, 2, 64, 30],⟨areaIndex (0,3,4),true,(563053/1000000)⟩⟩, .regular ⟨.polynomial 11,[25, 5, 24, 379, 2, 376, 53],⟨areaIndex (0,3,7),true,(65121/250000)⟩⟩,
   .regular ⟨.polynomial 35,[22, 6, 20, 380, 16, 377, 54],⟨areaIndex (2,3,7),true,(40769/200000)⟩⟩, .regular ⟨.polynomial 51,[405, 8, 28, 67, 53, 381, 52],⟨areaIndex (0,4,7),true,(130189/500000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 374, 22, 382, 388, 9, 55],⟨areaIndex (2,4,7),true,(185617/1000000)⟩⟩, .regular ⟨.polynomial 38,[407, 8, 26, 402, 55, 46, 371],⟨areaIndex (2,4,8),true,(109091/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(109091/500000)⟩, ⟨areaIndex (2,4,7),true,(185617/1000000)⟩, ⟨areaIndex (0,4,7),true,(130189/500000)⟩,
   ⟨areaIndex (2,3,7),true,(40769/200000)⟩, ⟨areaIndex (0,3,7),true,(65121/250000)⟩, ⟨areaIndex (0,3,4),true,(563053/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(363683/1000000)⟩, ⟨areaIndex (0,4,9),true,(590273/1000000)⟩, ⟨areaIndex (0,3,8),true,(309/800)⟩,
   ⟨areaIndex (4,5,8),true,(64803/500000)⟩, ⟨areaIndex (3,7,9),true,(127613/1000000)⟩, ⟨areaIndex (4,5,7),true,(166651/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 38,[372, 42, 408, 9, 27, 403, 47],⟨areaIndex (0,2,5),false,(567743/1000000)⟩⟩, .regular ⟨.polynomial 67,[6, 375, 23, 15, 20, 10, 371],⟨areaIndex (3,5,8),true,(2198/15625)⟩⟩,
   .regular ⟨.polynomial 12,[6, 4, 386],⟨areaIndex (0,3,4),true,(306931/500000)⟩⟩, .regular ⟨.polynomial 52,[406, 17, 12],⟨areaIndex (0,4,5),true,(74019/200000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 5, 388],⟨areaIndex (2,3,4),true,(241231/500000)⟩⟩, .regular ⟨.polynomial 40,[55, 392, 3],⟨areaIndex (2,3,5),true,(278801/500000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 393, 15],⟨areaIndex (2,4,5),true,(110197/250000)⟩⟩, .regular ⟨.polynomial 41,[391, 388, 18],⟨areaIndex (3,4,5),true,(352651/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[392, 18, 384],⟨areaIndex (3,4,9),true,(313613/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (0,2,5),true,(74019/200000)⟩⟩,
   .regular ⟨.polynomial 21,[9],⟨areaIndex (0,4,5),false,(567743/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,5),false,(647349/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(647349/1000000)⟩, ⟨areaIndex (0,4,5),false,(567743/1000000)⟩, ⟨areaIndex (0,2,5),true,(74019/200000)⟩,
   ⟨areaIndex (3,4,9),true,(313613/1000000)⟩, ⟨areaIndex (3,4,5),true,(352651/1000000)⟩, ⟨areaIndex (2,4,5),true,(110197/250000)⟩,
   ⟨areaIndex (2,3,5),true,(278801/500000)⟩, ⟨areaIndex (2,3,4),true,(241231/500000)⟩, ⟨areaIndex (0,4,5),true,(74019/200000)⟩,
   ⟨areaIndex (0,3,4),true,(306931/500000)⟩, ⟨areaIndex (3,5,8),true,(2198/15625)⟩, ⟨areaIndex (0,2,5),false,(567743/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 22,[6],⟨areaIndex (3,4,5),false,(221199/500000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (2,4,5),false,(258769/500000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (2,3,4),false,(139803/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,9, true⟩,[388, 399, 17, 19, 34, 6],⟨areaIndex (3,7,9),true,(31969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[5, 25, 30, 419, 424, 11, 10],⟨areaIndex (2,3,8),true,(69851/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[386, 391, 23, 31, 14, 9, 8],⟨areaIndex (3,4,8),true,(361469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,7, false⟩,[387, 392, 24, 32, 22, 399, 2],⟨areaIndex (3,7,8),true,(116541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[4, 403, 20, 22, 12, 11],⟨areaIndex (4,5,7),true,(190359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[5, 404, 21, 23, 20, 2],⟨areaIndex (4,7,8),true,(31253/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 19, 408, 4, 16, 7],⟨areaIndex (2,4,8),false,(65353/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[10, 20, 409, 5, 15, 14],⟨areaIndex (4,5,8),true,(9153/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[10, 3, 404, 407, 18, 17],⟨areaIndex (2,3,7),true,(2733/12500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(2733/12500)⟩, ⟨areaIndex (4,5,8),true,(9153/62500)⟩, ⟨areaIndex (2,4,8),false,(65353/250000)⟩,
   ⟨areaIndex (4,7,8),true,(31253/200000)⟩, ⟨areaIndex (4,5,7),true,(190359/1000000)⟩, ⟨areaIndex (3,7,8),true,(116541/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(361469/1000000)⟩, ⟨areaIndex (2,3,8),true,(69851/200000)⟩, ⟨areaIndex (3,7,9),true,(31969/250000)⟩,
   ⟨areaIndex (2,3,4),false,(139803/250000)⟩, ⟨areaIndex (2,4,5),false,(258769/500000)⟩, ⟨areaIndex (3,4,5),false,(221199/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 26,[0, 25, 408],⟨areaIndex (2,3,4),true,(497257/1000000)⟩⟩, .regular ⟨.polynomial 54,[25, 412, 2],⟨areaIndex (2,4,5),true,(45763/100000)⟩⟩,
   .regular ⟨.polynomial 48,[410, 7, 5],⟨areaIndex (3,4,8),true,(182903/500000)⟩⟩, .regular ⟨.polynomial 62,[435, 1, 17, 2, 15],⟨areaIndex (0,2,4),true,(446889/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 1, 431, 3, 6],⟨areaIndex (0,3,4),true,(50141/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(50141/62500)⟩, ⟨areaIndex (0,2,4),true,(446889/1000000)⟩, ⟨areaIndex (3,4,8),true,(182903/500000)⟩,
   ⟨areaIndex (2,4,5),true,(45763/100000)⟩, ⟨areaIndex (2,3,4),true,(497257/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 402)
    (index := areaIndex (0,3,4)) (low := (50141/62500))
    (high := (9818933061/12500000000)) hb33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmmpStage0
