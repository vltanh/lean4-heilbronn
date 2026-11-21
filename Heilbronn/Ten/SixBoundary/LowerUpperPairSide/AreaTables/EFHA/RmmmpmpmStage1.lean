module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((19047/125000),(30309/125000)), ((259333/1000000),(111693/250000)), ((310319/500000),(847881/1000000)), ((502249/1000000),(11969/15625)), ((259333/1000000),(111693/250000)), ((126017/250000),(204459/250000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11859/25000),(419859/500000)), ((14757/25000),(103803/125000)), ((165827/1000000),(88443/250000)), ((372767/1000000),(639663/1000000)), ((163727/200000),(1)), ((154653/1000000),(435729/1000000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(495252907281/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(124186169567/250000000000)⟩, ⟨areaIndex (2,3,9),false,(115963945203/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(2050398159/3125000000)⟩, ⟨areaIndex (1,4,5),false,(111693/250000)⟩, ⟨areaIndex (1,2,4),false,(147137/250000)⟩,
   ⟨areaIndex (0,4,9),false,(847033498759/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(611363/1000000)⟩, ⟨areaIndex (0,3,5),false,(33273/50000)⟩,
   ⟨areaIndex (0,3,4),false,(756890385291/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(406330938417/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(98345201877/125000000000)⟩,
   ⟨areaIndex (0,1,9),false,(82203454101/250000000000)⟩, ⟨areaIndex (0,1,4),false,(111693/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(502525704461/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(353575594141/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(371863/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(125813830433/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(138307/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(124036004181/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(13325791351/25000000000)⟩,
   ⟨areaIndex (0,2,3),true,(184760239487/500000000000)⟩, ⟨areaIndex (0,1,9),true,(125330828001/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(243109614709/1000000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (495252907281/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (124186169567/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (115963945203/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (2050398159/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (111693/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (147137/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (847033498759/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (611363/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (33273/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (756890385291/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (406330938417/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (98345201877/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (82203454101/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (111693/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (502525704461/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (353575594141/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (371863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (125813830433/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (138307/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (124036004181/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (13325791351/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (184760239487/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (125330828001/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (243109614709/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 3 4 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 7 0 2 3 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (3,4,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((845347/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation28 : Relation := .fan (0,1,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,4,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,4,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,4,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 1 4 2 5 7 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 5 0 4 7 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 0 1 2 3

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,1,2,3)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,4,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (3,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-1),[(1,2,4),(1,4,7)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,7)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .fan (2,4,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,2,3,5,7⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 1 4 2 3 5 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 4 7 1 3 5 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 4 8 0 1 3 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 4 8 0 1 2 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def terms68 : SignedPoly := [((845347/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation69 : Relation := .fan (1,4,5) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 8 3 4 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 3 7 1 4 5 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (2,3,5,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (1,5,7) 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 1 9 0 2 3 4

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 3 7 2 4 5 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (1,3,4,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,5,7,8)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (1,3,4) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (1,3,5) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (2,3,5) 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   clause68_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 39, 22],⟨areaIndex (0,3,7),false,(384891/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 23, 21],⟨areaIndex (4,5,7),false,(62149/200000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 31, 51, 36, 14],⟨areaIndex (1,2,4),true,(92043/500000)⟩⟩, .regular ⟨.polynomial 3,[54, 28, 48, 37, 13],⟨areaIndex (1,2,3),true,(5293/50000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 25, 46, 29, 7],⟨areaIndex (0,3,9),true,(31937/125000)⟩⟩, .regular ⟨.polynomial 5,[47, 25, 46, 27, 6],⟨areaIndex (0,3,7),true,(45541/250000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 26, 38, 28, 7],⟨areaIndex (1,3,7),true,(197793/1000000)⟩⟩, .regular ⟨.polynomial 7,[34, 27, 33, 29, 8],⟨areaIndex (2,3,7),true,(80139/500000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 29, 33, 31, 11],⟨areaIndex (3,5,9),true,(25323/100000)⟩⟩, .regular ⟨.polynomial 9,[31, 0, 30, 29, 10],⟨areaIndex (3,7,9),true,(99643/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 40, 48, 7, 23],⟨areaIndex (2,4,8),true,(5971/40000)⟩⟩, .regular ⟨.polynomial 11,[44, 26, 40, 33, 11],⟨areaIndex (1,4,7),true,(43429/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(43429/250000)⟩, ⟨areaIndex (2,4,8),true,(5971/40000)⟩, ⟨areaIndex (3,7,9),true,(99643/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(25323/100000)⟩, ⟨areaIndex (2,3,7),true,(80139/500000)⟩, ⟨areaIndex (1,3,7),true,(197793/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(45541/250000)⟩, ⟨areaIndex (0,3,9),true,(31937/125000)⟩, ⟨areaIndex (1,2,3),true,(5293/50000)⟩,
   ⟨areaIndex (1,2,4),true,(92043/500000)⟩, ⟨areaIndex (4,5,7),false,(62149/200000)⟩, ⟨areaIndex (0,3,7),false,(384891/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 32, 49, 34, 11],⟨areaIndex (4,5,7),true,(134827/1000000)⟩⟩, .regular ⟨.polynomial 13,[36, 48, 33, 51, 35, 49, 11],⟨areaIndex (0,3,8),true,(27833/200000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 29, 39, 53, 57, 36, 21],⟨areaIndex (2,4,7),true,(1469/12500)⟩⟩, .regular ⟨.polynomial 15,[60, 31, 42, 50, 59, 33, 24],⟨areaIndex (2,7,8),true,(154341/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[25, 10, 38],⟨areaIndex (0,4,7),false,(481727/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 53, 36],⟨areaIndex (0,3,5),true,(65033/200000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 3, 40],⟨areaIndex (2,3,4),true,(185399/500000)⟩⟩, .regular ⟨.polynomial 19,[43, 3, 33],⟨areaIndex (2,5,7),true,(340341/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[42, 40, 7],⟨areaIndex (3,4,5),true,(320827/1000000)⟩⟩, .regular ⟨.polynomial 21,[43, 11, 36],⟨areaIndex (3,4,9),true,(285643/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[64],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 23,[72],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,9),true,(285643/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(320827/1000000)⟩, ⟨areaIndex (2,5,7),true,(340341/1000000)⟩, ⟨areaIndex (2,3,4),true,(185399/500000)⟩,
   ⟨areaIndex (0,3,5),true,(65033/200000)⟩, ⟨areaIndex (0,4,7),false,(481727/1000000)⟩, ⟨areaIndex (2,7,8),true,(154341/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(1469/12500)⟩, ⟨areaIndex (0,3,8),true,(27833/200000)⟩, ⟨areaIndex (4,5,7),true,(134827/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (3,5,9),false,(13113/25000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [20, 2] ⟨areaIndex (1,3,9),true,(179071/1000000)⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,3,5),false,(679173/1000000)⟩⟩, .regular ⟨.polynomial 27,[8],⟨areaIndex (2,4,5),false,(314601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[41, 58, 66, 75, 67, 16],⟨areaIndex (4,7,8),true,(94237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[38, 51, 68, 23, 80, 25, 26],⟨areaIndex (1,2,7),true,(59831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[13, 1, 65, 68, 72, 24],⟨areaIndex (0,3,8),true,(42287/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,9, true⟩,[7, 53, 19, 24, 5, 9],⟨areaIndex (3,7,9),true,(50729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[36, 49, 60, 62, 2, 17, 12],⟨areaIndex (2,7,8),true,(41087/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[5, 50, 57, 22, 84, 82, 81],⟨areaIndex (0,1,8),true,(120491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[35, 21, 54, 56, 76, 16],⟨areaIndex (0,3,7),true,(95403/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[36, 22, 55, 57, 44, 75],⟨areaIndex (0,4,7),false,(456071/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(456071/1000000)⟩, ⟨areaIndex (0,3,7),true,(95403/500000)⟩, ⟨areaIndex (0,1,8),true,(120491/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(41087/250000)⟩, ⟨areaIndex (3,7,9),true,(50729/500000)⟩, ⟨areaIndex (0,3,8),true,(42287/250000)⟩,
   ⟨areaIndex (1,2,7),true,(59831/500000)⟩, ⟨areaIndex (4,7,8),true,(94237/1000000)⟩, ⟨areaIndex (2,4,5),false,(314601/500000)⟩,
   ⟨areaIndex (2,3,5),false,(679173/1000000)⟩, ⟨areaIndex (1,3,9),true,(179071/1000000)⟩, ⟨areaIndex (3,5,9),false,(13113/25000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[37, 23, 56, 58, 12, 67],⟨areaIndex (1,4,7),false,(398797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[38, 24, 57, 59, 18, 63],⟨areaIndex (2,3,7),true,(81751/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 76, 68],⟨areaIndex (0,1,4),true,(306491/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 75, 58],⟨areaIndex (0,3,5),true,(88787/250000)⟩⟩,
   .regular ⟨.polynomial 30,[78, 75, 11],⟨areaIndex (0,4,7),true,(280237/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 26, 63],⟨areaIndex (2,3,4),true,(187011/500000)⟩⟩,
   .regular ⟨.polynomial 32,[66, 9, 56],⟨areaIndex (2,5,7),true,(87587/250000)⟩⟩, .regular ⟨.polynomial 33,[65, 61, 14],⟨areaIndex (3,4,8),true,(280237/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[66, 12, 59],⟨areaIndex (3,4,9),true,(143729/500000)⟩⟩, .regular ⟨.polynomial 35,[96, 14, 11, 90, 22],⟨areaIndex (0,2,8),true,(19691/100000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 52, 7, 41, 88],⟨areaIndex (0,1,9),false,(130321/500000)⟩⟩, .regular ⟨.polynomial 37,[89, 82, 12, 85, 11],⟨areaIndex (0,3,8),true,(7217/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(7217/40000)⟩, ⟨areaIndex (0,1,9),false,(130321/500000)⟩, ⟨areaIndex (0,2,8),true,(19691/100000)⟩,
   ⟨areaIndex (3,4,9),true,(143729/500000)⟩, ⟨areaIndex (3,4,8),true,(280237/1000000)⟩, ⟨areaIndex (2,5,7),true,(87587/250000)⟩,
   ⟨areaIndex (2,3,4),true,(187011/500000)⟩, ⟨areaIndex (0,4,7),true,(280237/1000000)⟩, ⟨areaIndex (0,3,5),true,(88787/250000)⟩,
   ⟨areaIndex (0,1,4),true,(306491/1000000)⟩, ⟨areaIndex (2,3,7),true,(81751/500000)⟩, ⟨areaIndex (1,4,7),false,(398797/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 38,[99, 81, 9, 44, 25],⟨areaIndex (1,2,4),true,(274167/1000000)⟩⟩, .regular ⟨.polynomial 38,[26, 54, 100, 82, 10],⟨areaIndex (1,2,3),false,(419737/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[101, 82, 98, 46, 27],⟨areaIndex (1,2,5),true,(185123/1000000)⟩⟩, .regular ⟨.polynomial 40,[102, 25, 101, 85, 4],⟨areaIndex (1,2,3),true,(75319/500000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 26, 98, 85, 29],⟨areaIndex (1,4,9),true,(101487/250000)⟩⟩, .regular ⟨.polynomial 42,[2, 78, 87, 79, 3],⟨areaIndex (2,5,9),true,(3809/25000)⟩⟩,
   .regular ⟨.polynomial 43,[104, 9, 96, 28, 30],⟨areaIndex (0,3,9),true,(269291/1000000)⟩⟩, .regular ⟨.polynomial 5,[97, 75, 15, 77, 56],⟨areaIndex (0,3,7),true,(9821/50000)⟩⟩,
   .regular ⟨.polynomial 44,[0, 11, 1, 78, 65],⟨areaIndex (3,7,9),true,(53843/500000)⟩⟩, .regular ⟨.polynomial 7,[15, 77, 83, 79, 58],⟨areaIndex (2,3,7),true,(82053/500000)⟩⟩,
   .regular ⟨.polynomial 11,[91, 73, 5, 80, 58],⟨areaIndex (1,4,7),true,(45029/250000)⟩⟩, .regular ⟨.polynomial 45,[8, 78, 91, 83, 32],⟨areaIndex (1,5,8),true,(4713/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(4713/50000)⟩, ⟨areaIndex (1,4,7),true,(45029/250000)⟩, ⟨areaIndex (2,3,7),true,(82053/500000)⟩,
   ⟨areaIndex (3,7,9),true,(53843/500000)⟩, ⟨areaIndex (0,3,7),true,(9821/50000)⟩, ⟨areaIndex (0,3,9),true,(269291/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(3809/25000)⟩, ⟨areaIndex (1,4,9),true,(101487/250000)⟩, ⟨areaIndex (1,2,3),true,(75319/500000)⟩,
   ⟨areaIndex (1,2,5),true,(185123/1000000)⟩, ⟨areaIndex (1,2,3),false,(419737/1000000)⟩, ⟨areaIndex (1,2,4),true,(274167/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[19, 80, 97, 82, 59],⟨areaIndex (4,5,7),true,(67563/500000)⟩⟩, .regular ⟨.polynomial 46,[18, 91, 75, 12, 85, 2, 65],⟨areaIndex (2,7,8),true,(167491/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 81, 97, 41, 100, 82, 70],⟨areaIndex (4,7,8),true,(96997/1000000)⟩⟩, .regular ⟨.polynomial 48,[89, 78, 9, 85, 88, 2, 38],⟨areaIndex (2,4,7),true,(17509/125000)⟩⟩,
   .regular ⟨.polynomial 49,[115, 20, 12, 102, 109, 94, 41],⟨areaIndex (2,4,8),true,(243257/1000000)⟩⟩, .regular ⟨.polynomial 50,[116, 42, 110],⟨areaIndex (1,2,3),true,(3913/25000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 102, 85],⟨areaIndex (0,3,5),true,(14657/40000)⟩⟩, .regular ⟨.polynomial 51,[105, 102, 4],⟨areaIndex (0,4,7),true,(282997/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[98, 8, 85],⟨areaIndex (1,4,5),true,(14013/50000)⟩⟩, .regular ⟨.polynomial 18,[11, 5, 91],⟨areaIndex (2,3,4),true,(198589/500000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 94, 87],⟨areaIndex (2,4,5),true,(429257/1000000)⟩⟩, .regular ⟨.polynomial 19,[95, 9, 85],⟨areaIndex (2,5,7),true,(353491/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(353491/1000000)⟩, ⟨areaIndex (2,4,5),true,(429257/1000000)⟩, ⟨areaIndex (2,3,4),true,(198589/500000)⟩,
   ⟨areaIndex (1,4,5),true,(14013/50000)⟩, ⟨areaIndex (0,4,7),true,(282997/1000000)⟩, ⟨areaIndex (0,3,5),true,(14657/40000)⟩,
   ⟨areaIndex (1,2,3),true,(3913/25000)⟩, ⟨areaIndex (2,4,8),true,(243257/1000000)⟩, ⟨areaIndex (2,4,7),true,(17509/125000)⟩,
   ⟨areaIndex (4,7,8),true,(96997/1000000)⟩, ⟨areaIndex (2,7,8),true,(167491/1000000)⟩, ⟨areaIndex (4,5,7),true,(67563/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[94, 92, 11],⟨areaIndex (3,4,5),true,(160563/500000)⟩⟩, .regular ⟨.polynomial 54,[95, 91, 10],⟨areaIndex (3,4,8),true,(282997/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[96, 17, 89],⟨areaIndex (3,4,9),true,(146843/500000)⟩⟩, .regular ⟨.polynomial 23,[36],⟨areaIndex (1,3,4),false,(693509/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (3,5,9),false,(524221/1000000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [22, 54] ⟨areaIndex (1,3,9),true,(9437/50000)⟩,
   .support 55 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [29, 41] ⟨areaIndex (1,2,7),true,(20911/125000)⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,5),false,(339437/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10],⟨areaIndex (2,4,5),false,(301411/500000)⟩⟩, .regular ⟨.polynomial 27,[10],⟨areaIndex (2,3,4),false,(570743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,7, true⟩,[93, 17, 120, 36, 14, 18],⟨areaIndex (4,7,8),true,(13007/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,9, true⟩,[92, 105, 15, 27, 28, 8],⟨areaIndex (3,7,9),true,(54651/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(54651/500000)⟩, ⟨areaIndex (4,7,8),true,(13007/125000)⟩, ⟨areaIndex (2,3,4),false,(570743/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(301411/500000)⟩, ⟨areaIndex (2,3,5),false,(339437/500000)⟩, ⟨areaIndex (1,2,7),true,(20911/125000)⟩,
   ⟨areaIndex (1,3,9),true,(9437/50000)⟩, ⟨areaIndex (3,5,9),false,(524221/1000000)⟩, ⟨areaIndex (1,3,4),false,(693509/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(146843/500000)⟩, ⟨areaIndex (3,4,8),true,(282997/1000000)⟩, ⟨areaIndex (3,4,5),true,(160563/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[48, 1, 119, 122, 126, 28],⟨areaIndex (0,3,8),true,(18157/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[89, 102, 25, 115, 19, 15, 111],⟨areaIndex (2,3,8),true,(139659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[90, 103, 26, 116, 7, 22, 14],⟨areaIndex (2,7,8),true,(95081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[5, 109, 23, 29, 16, 14],⟨areaIndex (4,5,7),true,(37189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[6, 110, 24, 30, 23, 14],⟨areaIndex (4,7,8),true,(10909/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 108, 113, 3, 18, 16],⟨areaIndex (4,5,8),true,(25699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 0, 114, 25, 141, 51, 138],⟨areaIndex (0,1,8),true,(7871/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[92, 3, 111, 113, 133, 24],⟨areaIndex (0,3,7),true,(198531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[93, 4, 112, 114, 16, 23],⟨areaIndex (1,4,7),false,(95341/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[94, 5, 113, 115, 23, 119],⟨areaIndex (2,3,7),true,(168441/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 132, 124],⟨areaIndex (0,1,4),true,(4874/15625)⟩⟩, .regular ⟨.polynomial 29,[10, 131, 114],⟨areaIndex (0,3,5),true,(36757/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(36757/100000)⟩, ⟨areaIndex (0,1,4),true,(4874/15625)⟩, ⟨areaIndex (2,3,7),true,(168441/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(95341/250000)⟩, ⟨areaIndex (0,3,7),true,(198531/1000000)⟩, ⟨areaIndex (0,1,8),true,(7871/62500)⟩,
   ⟨areaIndex (4,5,8),true,(25699/250000)⟩, ⟨areaIndex (4,7,8),true,(10909/100000)⟩, ⟨areaIndex (4,5,7),true,(37189/250000)⟩,
   ⟨areaIndex (2,7,8),true,(95081/500000)⟩, ⟨areaIndex (2,3,8),true,(139659/500000)⟩, ⟨areaIndex (0,3,8),true,(18157/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[2, 32, 118],⟨areaIndex (2,3,4),true,(401513/1000000)⟩⟩, .regular ⟨.polynomial 56,[32, 121, 7],⟨areaIndex (2,4,5),true,(439053/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[122, 11, 112],⟨areaIndex (2,5,7),true,(188081/500000)⟩⟩, .regular ⟨.polynomial 1,[121, 119, 11],⟨areaIndex (3,4,5),true,(83689/250000)⟩⟩,
   .regular ⟨.polynomial 33,[122, 118, 11],⟨areaIndex (3,4,8),true,(29509/100000)⟩⟩, .regular ⟨.polynomial 34,[123, 17, 116],⟨areaIndex (3,4,9),true,(147651/500000)⟩⟩,
   .regular ⟨.polynomial 57,[153, 144, 7, 147, 79],⟨areaIndex (0,2,4),true,(58761/100000)⟩⟩, .regular ⟨.polynomial 57,[80, 114, 154, 145, 8],⟨areaIndex (0,2,3),false,(564883/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[81, 110, 9, 49, 146],⟨areaIndex (0,1,9),false,(252437/1000000)⟩⟩, .regular ⟨.polynomial 37,[147, 140, 13, 143, 69],⟨areaIndex (0,3,8),true,(182001/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[157, 139, 11, 40, 83],⟨areaIndex (1,2,4),true,(163847/500000)⟩⟩, .regular ⟨.polynomial 38,[84, 112, 158, 140, 12],⟨areaIndex (1,2,3),false,(41241/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(41241/100000)⟩, ⟨areaIndex (1,2,4),true,(163847/500000)⟩, ⟨areaIndex (0,3,8),true,(182001/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(252437/1000000)⟩, ⟨areaIndex (0,2,3),false,(564883/1000000)⟩, ⟨areaIndex (0,2,4),true,(58761/100000)⟩,
   ⟨areaIndex (3,4,9),true,(147651/500000)⟩, ⟨areaIndex (3,4,8),true,(29509/100000)⟩, ⟨areaIndex (3,4,5),true,(83689/250000)⟩,
   ⟨areaIndex (2,5,7),true,(188081/500000)⟩, ⟨areaIndex (2,4,5),true,(439053/1000000)⟩, ⟨areaIndex (2,3,4),true,(401513/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[159, 140, 156, 42, 85],⟨areaIndex (1,2,5),true,(200519/1000000)⟩⟩, .regular ⟨.polynomial 40,[160, 31, 159, 143, 4],⟨areaIndex (1,2,3),true,(159097/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[158, 32, 156, 142, 87],⟨areaIndex (1,5,9),true,(65871/250000)⟩⟩, .regular ⟨.polynomial 59,[8, 136, 154, 14, 7],⟨areaIndex (2,4,9),true,(36981/200000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 137, 146, 138, 4],⟨areaIndex (2,5,9),true,(158539/1000000)⟩⟩, .regular ⟨.polynomial 4,[158, 11, 155, 138, 31],⟨areaIndex (0,3,9),true,(304273/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[156, 134, 18, 136, 115],⟨areaIndex (0,3,7),true,(39749/200000)⟩⟩, .regular ⟨.polynomial 44,[0, 13, 1, 137, 124],⟨areaIndex (3,7,9),true,(114927/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[19, 136, 142, 138, 117],⟨areaIndex (2,3,7),true,(169253/1000000)⟩⟩, .regular ⟨.polynomial 60,[19, 139, 53, 17, 35],⟨areaIndex (4,5,7),true,(153697/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[54, 17, 53, 140, 36],⟨areaIndex (4,7,8),true,(56029/500000)⟩⟩, .regular ⟨.polynomial 45,[10, 138, 151, 143, 39],⟨areaIndex (1,5,8),true,(96411/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(96411/1000000)⟩, ⟨areaIndex (4,7,8),true,(56029/500000)⟩, ⟨areaIndex (4,5,7),true,(153697/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(169253/1000000)⟩, ⟨areaIndex (3,7,9),true,(114927/1000000)⟩, ⟨areaIndex (0,3,7),true,(39749/200000)⟩,
   ⟨areaIndex (0,3,9),true,(304273/1000000)⟩, ⟨areaIndex (2,5,9),true,(158539/1000000)⟩, ⟨areaIndex (2,4,9),true,(36981/200000)⟩,
   ⟨areaIndex (1,5,9),true,(65871/250000)⟩, ⟨areaIndex (1,2,3),true,(159097/1000000)⟩, ⟨areaIndex (1,2,5),true,(200519/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 62,[22, 139, 144, 20, 40],⟨areaIndex (4,5,8),true,(21201/200000)⟩⟩, .regular ⟨.polynomial 63,[147, 151, 140, 14, 145, 154, 125],⟨areaIndex (2,3,8),true,(143989/500000)⟩⟩,
   .regular ⟨.polynomial 64,[154, 137, 11, 144, 44, 4, 45],⟨areaIndex (1,4,7),true,(191361/1000000)⟩⟩, .regular ⟨.polynomial 48,[149, 138, 10, 145, 148, 5, 46],⟨areaIndex (2,4,7),true,(144543/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[175, 23, 14, 162, 169, 154, 101],⟨areaIndex (2,4,8),true,(125171/500000)⟩⟩, .regular ⟨.polynomial 65,[47, 163, 11, 155, 171, 24, 102],⟨areaIndex (4,8,9),true,(270699/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 162, 145],⟨areaIndex (0,3,5),true,(368001/1000000)⟩⟩, .regular ⟨.polynomial 52,[157, 7, 6],⟨areaIndex (1,4,5),true,(36927/125000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 4, 150],⟨areaIndex (2,3,4),true,(101699/250000)⟩⟩, .regular ⟨.polynomial 53,[4, 153, 8],⟨areaIndex (2,4,5),true,(449347/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[152, 150, 12],⟨areaIndex (3,4,5),true,(339697/1000000)⟩⟩, .regular ⟨.polynomial 54,[153, 149, 12],⟨areaIndex (3,4,8),true,(149029/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(149029/500000)⟩, ⟨areaIndex (3,4,5),true,(339697/1000000)⟩, ⟨areaIndex (2,4,5),true,(449347/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(101699/250000)⟩, ⟨areaIndex (1,4,5),true,(36927/125000)⟩, ⟨areaIndex (0,3,5),true,(368001/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(270699/1000000)⟩, ⟨areaIndex (2,4,8),true,(125171/500000)⟩, ⟨areaIndex (2,4,7),true,(144543/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(191361/1000000)⟩, ⟨areaIndex (2,3,8),true,(143989/500000)⟩, ⟨areaIndex (4,5,8),true,(21201/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[154, 16, 147],⟨areaIndex (3,4,9),true,(300927/1000000)⟩⟩, .regular ⟨.polynomial 23,[38],⟨areaIndex (1,3,4),false,(10751/15625)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (3,5,9),false,(10113/20000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [21, 112] ⟨areaIndex (1,3,9),true,(106629/500000)⟩,
   .support 55 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [29, 43] ⟨areaIndex (1,2,7),true,(205533/1000000)⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,5),false,(660303/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9],⟨areaIndex (2,4,5),false,(148301/250000)⟩⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (2,3,4),false,(550653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[153, 170, 178, 49, 26, 4, 7],⟨areaIndex (3,8,9),true,(51383/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[105, 22, 176, 179, 183, 26],⟨areaIndex (0,3,8),true,(45511/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,5, false⟩,[8, 164, 19, 135, 33, 4, 3],⟨areaIndex (2,5,7),false,(104933/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[147, 22, 23, 173, 6, 19, 44],⟨areaIndex (2,7,8),true,(207227/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(207227/1000000)⟩, ⟨areaIndex (2,5,7),false,(104933/200000)⟩, ⟨areaIndex (0,3,8),true,(45511/250000)⟩,
   ⟨areaIndex (3,8,9),true,(51383/200000)⟩, ⟨areaIndex (2,3,4),false,(550653/1000000)⟩, ⟨areaIndex (2,4,5),false,(148301/250000)⟩,
   ⟨areaIndex (2,3,5),false,(660303/1000000)⟩, ⟨areaIndex (1,2,7),true,(205533/1000000)⟩, ⟨areaIndex (1,3,9),true,(106629/500000)⟩,
   ⟨areaIndex (3,5,9),false,(10113/20000)⟩, ⟨areaIndex (1,3,4),false,(10751/15625)⟩, ⟨areaIndex (3,4,9),true,(300927/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[4, 166, 20, 27, 14, 13],⟨areaIndex (4,5,7),true,(82529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[5, 167, 21, 28, 20, 13],⟨areaIndex (4,7,8),true,(60259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[8, 165, 170, 24, 16, 15],⟨areaIndex (4,5,8),true,(27783/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 0, 171, 22, 198, 52, 195],⟨areaIndex (0,1,8),true,(127323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[9, 1, 172, 23, 8, 149],⟨areaIndex (3,4,8),false,(220787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[6, 163, 5, 173, 10, 25],⟨areaIndex (2,4,8),false,(71457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[151, 5, 170, 172, 192, 23],⟨areaIndex (0,3,7),true,(99413/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[152, 6, 171, 173, 17, 23],⟨areaIndex (1,4,7),false,(4689/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[153, 7, 172, 174, 23, 178],⟨areaIndex (2,3,7),true,(85121/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[154, 8, 173, 175, 178, 41, 40],⟨areaIndex (2,7,9),true,(30619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[5, 8, 172, 176, 21, 13],⟨areaIndex (3,7,9),true,(117487/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 193, 185],⟨areaIndex (0,1,4),true,(313323/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(313323/1000000)⟩, ⟨areaIndex (3,7,9),true,(117487/1000000)⟩, ⟨areaIndex (2,7,9),true,(30619/250000)⟩,
   ⟨areaIndex (2,3,7),true,(85121/500000)⟩, ⟨areaIndex (1,4,7),false,(4689/12500)⟩, ⟨areaIndex (0,3,7),true,(99413/500000)⟩,
   ⟨areaIndex (2,4,8),false,(71457/200000)⟩, ⟨areaIndex (3,4,8),false,(220787/500000)⟩, ⟨areaIndex (0,1,8),true,(127323/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(27783/250000)⟩, ⟨areaIndex (4,7,8),true,(60259/500000)⟩, ⟨areaIndex (4,5,7),true,(82529/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[14, 192, 175],⟨areaIndex (0,3,5),true,(92011/250000)⟩⟩, .regular ⟨.polynomial 31,[4, 33, 179],⟨areaIndex (2,3,4),true,(81557/200000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 182, 11],⟨areaIndex (2,4,5),true,(227237/500000)⟩⟩, .regular ⟨.polynomial 32,[183, 15, 173],⟨areaIndex (2,5,7),true,(393227/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[182, 180, 15],⟨areaIndex (3,4,5),true,(175529/500000)⟩⟩, .regular ⟨.polynomial 33,[183, 179, 15],⟨areaIndex (3,4,8),true,(153259/500000)⟩⟩,
   .regular ⟨.polynomial 34,[184, 7, 177],⟨areaIndex (3,4,9),true,(303487/1000000)⟩⟩, .regular ⟨.polynomial 57,[214, 205, 7, 208, 140],⟨areaIndex (0,2,4),true,(117857/200000)⟩⟩,
   .regular ⟨.polynomial 57,[141, 175, 215, 206, 8],⟨areaIndex (0,2,3),false,(281191/500000)⟩⟩, .regular ⟨.polynomial 36,[142, 171, 9, 51, 207],⟨areaIndex (0,1,9),false,(47221/200000)⟩⟩,
   .regular ⟨.polynomial 37,[208, 201, 15, 204, 130],⟨areaIndex (0,3,8),true,(182061/1000000)⟩⟩, .regular ⟨.polynomial 38,[218, 200, 11, 57, 144],⟨areaIndex (1,2,4),true,(165521/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(165521/500000)⟩, ⟨areaIndex (0,3,8),true,(182061/1000000)⟩, ⟨areaIndex (0,1,9),false,(47221/200000)⟩,
   ⟨areaIndex (0,2,3),false,(281191/500000)⟩, ⟨areaIndex (0,2,4),true,(117857/200000)⟩, ⟨areaIndex (3,4,9),true,(303487/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(153259/500000)⟩, ⟨areaIndex (3,4,5),true,(175529/500000)⟩, ⟨areaIndex (2,5,7),true,(393227/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(227237/500000)⟩, ⟨areaIndex (2,3,4),true,(81557/200000)⟩, ⟨areaIndex (0,3,5),true,(92011/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[145, 173, 219, 201, 12],⟨areaIndex (1,2,3),false,(82117/200000)⟩⟩, .regular ⟨.polynomial 39,[220, 201, 217, 59, 146],⟨areaIndex (1,2,5),true,(201303/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[221, 34, 220, 204, 4],⟨areaIndex (1,2,3),true,(179759/1000000)⟩⟩, .regular ⟨.polynomial 58,[219, 35, 217, 203, 148],⟨areaIndex (1,5,9),true,(54187/200000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 197, 215, 14, 7],⟨areaIndex (2,4,9),true,(187387/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 198, 207, 199, 4],⟨areaIndex (2,5,9),true,(159421/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[224, 11, 216, 38, 40],⟨areaIndex (0,3,9),true,(322327/1000000)⟩⟩, .regular ⟨.polynomial 5,[217, 195, 18, 197, 176],⟨areaIndex (0,3,7),true,(99417/500000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 196, 202, 198, 177],⟨areaIndex (2,3,7),true,(170427/1000000)⟩⟩, .regular ⟨.polynomial 8,[203, 14, 202, 16, 37],⟨areaIndex (3,5,9),true,(84063/250000)⟩⟩,
   .regular ⟨.polynomial 9,[200, 0, 15, 198, 179],⟨areaIndex (3,7,9),true,(119771/1000000)⟩⟩, .regular ⟨.polynomial 66,[185, 39, 15, 16, 221],⟨areaIndex (2,4,9),false,(414383/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(414383/1000000)⟩, ⟨areaIndex (3,7,9),true,(119771/1000000)⟩, ⟨areaIndex (3,5,9),true,(84063/250000)⟩,
   ⟨areaIndex (2,3,7),true,(170427/1000000)⟩, ⟨areaIndex (0,3,7),true,(99417/500000)⟩, ⟨areaIndex (0,3,9),true,(322327/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(159421/1000000)⟩, ⟨areaIndex (2,4,9),true,(187387/1000000)⟩, ⟨areaIndex (1,5,9),true,(54187/200000)⟩,
   ⟨areaIndex (1,2,3),true,(179759/1000000)⟩, ⟨areaIndex (1,2,5),true,(201303/1000000)⟩, ⟨areaIndex (1,2,3),false,(82117/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 60,[21, 202, 56, 19, 40],⟨areaIndex (4,5,7),true,(84453/500000)⟩⟩, .regular ⟨.polynomial 61,[57, 19, 56, 203, 41],⟨areaIndex (4,7,8),true,(122739/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 201, 214, 206, 44],⟨areaIndex (1,5,8),true,(99233/1000000)⟩⟩, .regular ⟨.polynomial 62,[24, 202, 207, 22, 45],⟨areaIndex (4,5,8),true,(56727/500000)⟩⟩,
   .regular ⟨.polynomial 64,[216, 199, 12, 206, 48, 3, 49],⟨areaIndex (1,4,7),true,(106813/500000)⟩⟩, .regular ⟨.polynomial 48,[211, 200, 11, 207, 210, 4, 50],⟨areaIndex (2,4,7),true,(152811/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[237, 24, 15, 224, 231, 216, 163],⟨areaIndex (2,4,8),true,(52019/200000)⟩⟩, .regular ⟨.polynomial 67,[238, 61, 221, 225, 230, 217, 37],⟨areaIndex (0,1,9),true,(25391/200000)⟩⟩,
   .regular ⟨.polynomial 65,[52, 226, 13, 218, 0, 26, 165],⟨areaIndex (4,8,9),true,(57989/200000)⟩⟩, .regular ⟨.polynomial 17,[22, 225, 208],⟨areaIndex (0,3,5),true,(368061/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 4, 212],⟨areaIndex (2,3,4),true,(208119/500000)⟩⟩, .regular ⟨.polynomial 53,[4, 215, 7],⟨areaIndex (2,4,5),true,(466549/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(466549/1000000)⟩, ⟨areaIndex (2,3,4),true,(208119/500000)⟩, ⟨areaIndex (0,3,5),true,(368061/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(57989/200000)⟩, ⟨areaIndex (0,1,9),true,(25391/200000)⟩, ⟨areaIndex (2,4,8),true,(52019/200000)⟩,
   ⟨areaIndex (2,4,7),true,(152811/1000000)⟩, ⟨areaIndex (1,4,7),true,(106813/500000)⟩, ⟨areaIndex (4,5,8),true,(56727/500000)⟩,
   ⟨areaIndex (1,5,8),true,(99233/1000000)⟩, ⟨areaIndex (4,7,8),true,(122739/1000000)⟩, ⟨areaIndex (4,5,7),true,(84453/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[214, 212, 11],⟨areaIndex (3,4,5),true,(177453/500000)⟩⟩, .regular ⟨.polynomial 54,[215, 211, 11],⟨areaIndex (3,4,8),true,(308739/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[216, 15, 209],⟨areaIndex (3,4,9),true,(305771/1000000)⟩⟩, .regular ⟨.polynomial 23,[39],⟨areaIndex (1,3,4),false,(686677/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[1],⟨areaIndex (4,5,9),false,(67447/125000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (3,5,9),false,(490441/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [23, 175] ⟨areaIndex (1,3,9),true,(28239/125000)⟩, .support 55 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [31, 47] ⟨areaIndex (1,2,7),true,(209653/1000000)⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,5),false,(322547/500000)⟩⟩, .regular ⟨.polynomial 27,[10],⟨areaIndex (2,4,5),false,(291881/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10],⟨areaIndex (2,3,4),false,(533451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[216, 233, 241, 55, 28, 4, 8],⟨areaIndex (3,8,9),true,(13437/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(13437/50000)⟩, ⟨areaIndex (2,3,4),false,(533451/1000000)⟩, ⟨areaIndex (2,4,5),false,(291881/500000)⟩,
   ⟨areaIndex (2,3,5),false,(322547/500000)⟩, ⟨areaIndex (1,2,7),true,(209653/1000000)⟩, ⟨areaIndex (1,3,9),true,(28239/125000)⟩,
   ⟨areaIndex (3,5,9),false,(490441/1000000)⟩, ⟨areaIndex (4,5,9),false,(67447/125000)⟩, ⟨areaIndex (1,3,4),false,(686677/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(305771/1000000)⟩, ⟨areaIndex (3,4,8),true,(308739/1000000)⟩, ⟨areaIndex (3,4,5),true,(177453/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[168, 22, 239, 242, 246, 28],⟨areaIndex (0,3,8),true,(91031/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[169, 23, 240, 243, 248, 32, 51],⟨areaIndex (2,8,9),true,(34033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,5, false⟩,[10, 228, 21, 199, 36, 5, 4],⟨areaIndex (2,5,7),false,(512797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[211, 23, 24, 237, 36, 16, 233],⟨areaIndex (2,3,8),true,(29947/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[212, 24, 25, 238, 8, 22, 48],⟨areaIndex (2,7,8),true,(21729/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[6, 231, 23, 32, 17, 16],⟨areaIndex (4,5,7),true,(183001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[7, 232, 24, 33, 23, 16],⟨areaIndex (4,7,8),true,(16723/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[10, 230, 235, 3, 41, 243],⟨areaIndex (1,5,8),true,(25393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[11, 231, 236, 4, 20, 19],⟨areaIndex (4,5,8),true,(4737/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[12, 232, 237, 5, 33, 18, 16],⟨areaIndex (4,8,9),false,(399659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 1, 238, 27, 265, 58, 262],⟨areaIndex (0,1,8),true,(128099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[13, 2, 239, 28, 12, 216],⟨areaIndex (3,4,8),false,(27007/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(27007/62500)⟩, ⟨areaIndex (0,1,8),true,(128099/1000000)⟩, ⟨areaIndex (4,8,9),false,(399659/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(4737/40000)⟩, ⟨areaIndex (1,5,8),true,(25393/250000)⟩, ⟨areaIndex (4,7,8),true,(16723/125000)⟩,
   ⟨areaIndex (4,5,7),true,(183001/1000000)⟩, ⟨areaIndex (2,7,8),true,(21729/100000)⟩, ⟨areaIndex (2,3,8),true,(29947/100000)⟩,
   ⟨areaIndex (2,5,7),false,(512797/1000000)⟩, ⟨areaIndex (2,8,9),true,(34033/250000)⟩, ⟨areaIndex (0,3,8),true,(91031/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[9, 230, 7, 240, 14, 30],⟨areaIndex (2,4,8),false,(344309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[218, 7, 237, 239, 259, 27],⟨areaIndex (0,3,7),true,(198837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[219, 8, 238, 240, 27, 244],⟨areaIndex (2,3,7),true,(172009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[220, 9, 239, 241, 244, 46, 45],⟨areaIndex (2,7,9),true,(61553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,4, false⟩,[4, 9, 238, 242, 24, 250],⟨areaIndex (1,4,7),false,(185543/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[5, 10, 239, 243, 26, 17],⟨areaIndex (3,7,9),true,(123647/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 260, 252],⟨areaIndex (0,1,4),true,(314099/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 259, 242],⟨areaIndex (0,3,5),true,(184031/500000)⟩⟩,
   .regular ⟨.polynomial 69,[254, 12, 11],⟨areaIndex (1,4,5),true,(312997/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 39, 247],⟨areaIndex (2,3,4),true,(20891/50000)⟩⟩,
   .regular ⟨.polynomial 56,[39, 250, 13],⟨areaIndex (2,4,5),true,(2947/6250)⟩⟩, .regular ⟨.polynomial 32,[251, 18, 241],⟨areaIndex (2,5,7),true,(40329/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(40329/100000)⟩, ⟨areaIndex (2,4,5),true,(2947/6250)⟩, ⟨areaIndex (2,3,4),true,(20891/50000)⟩,
   ⟨areaIndex (1,4,5),true,(312997/1000000)⟩, ⟨areaIndex (0,3,5),true,(184031/500000)⟩, ⟨areaIndex (0,1,4),true,(314099/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(123647/1000000)⟩, ⟨areaIndex (1,4,7),false,(185543/500000)⟩, ⟨areaIndex (2,7,9),true,(61553/500000)⟩,
   ⟨areaIndex (2,3,7),true,(172009/1000000)⟩, ⟨areaIndex (0,3,7),true,(198837/1000000)⟩, ⟨areaIndex (2,4,8),false,(344309/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 1,[250, 248, 18],⟨areaIndex (3,4,5),true,(369001/1000000)⟩⟩, .regular ⟨.polynomial 33,[251, 247, 18],⟨areaIndex (3,4,8),true,(39973/125000)⟩⟩,
   .regular ⟨.polynomial 34,[252, 8, 245],⟨areaIndex (3,4,9),true,(309647/1000000)⟩⟩, .regular ⟨.polynomial 57,[282, 273, 8, 276, 208],⟨areaIndex (0,2,4),true,(295111/500000)⟩⟩,
   .regular ⟨.polynomial 57,[209, 243, 283, 274, 9],⟨areaIndex (0,2,3),false,(560993/1000000)⟩⟩, .regular ⟨.polynomial 70,[284, 9, 281, 278, 210],⟨areaIndex (0,2,5),true,(224167/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[211, 240, 11, 59, 276],⟨areaIndex (0,1,9),false,(113797/500000)⟩⟩, .regular ⟨.polynomial 37,[277, 270, 17, 273, 199],⟨areaIndex (0,3,8),true,(182063/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[287, 269, 13, 65, 213],⟨areaIndex (1,2,4),true,(176327/500000)⟩⟩, .regular ⟨.polynomial 38,[214, 242, 288, 270, 14],⟨areaIndex (1,2,3),false,(40957/100000)⟩⟩,
   .regular ⟨.polynomial 39,[289, 270, 286, 67, 215],⟨areaIndex (1,2,5),true,(103791/500000)⟩⟩, .regular ⟨.polynomial 40,[290, 40, 289, 273, 4],⟨areaIndex (1,2,3),true,(47913/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(47913/250000)⟩, ⟨areaIndex (1,2,5),true,(103791/500000)⟩, ⟨areaIndex (1,2,3),false,(40957/100000)⟩,
   ⟨areaIndex (1,2,4),true,(176327/500000)⟩, ⟨areaIndex (0,3,8),true,(182063/1000000)⟩, ⟨areaIndex (0,1,9),false,(113797/500000)⟩,
   ⟨areaIndex (0,2,5),true,(224167/1000000)⟩, ⟨areaIndex (0,2,3),false,(560993/1000000)⟩, ⟨areaIndex (0,2,4),true,(295111/500000)⟩,
   ⟨areaIndex (3,4,9),true,(309647/1000000)⟩, ⟨areaIndex (3,4,8),true,(39973/125000)⟩, ⟨areaIndex (3,4,5),true,(369001/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[17, 41, 52, 273, 217],⟨areaIndex (1,4,9),true,(461417/1000000)⟩⟩, .regular ⟨.polynomial 58,[289, 42, 53, 273, 218],⟨areaIndex (1,5,9),true,(69363/250000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 267, 285, 16, 9],⟨areaIndex (2,4,9),true,(7609/40000)⟩⟩, .regular ⟨.polynomial 42,[4, 268, 277, 269, 5],⟨areaIndex (2,5,9),true,(80621/500000)⟩⟩,
   .regular ⟨.polynomial 43,[294, 13, 286, 45, 48],⟨areaIndex (0,3,9),true,(337947/1000000)⟩⟩, .regular ⟨.polynomial 7,[19, 265, 271, 267, 246],⟨areaIndex (2,3,7),true,(86153/500000)⟩⟩,
   .regular ⟨.polynomial 8,[272, 15, 271, 17, 43],⟨areaIndex (3,5,9),true,(178013/500000)⟩⟩, .regular ⟨.polynomial 9,[269, 0, 16, 267, 248],⟨areaIndex (3,7,9),true,(62313/500000)⟩⟩,
   .regular ⟨.polynomial 60,[21, 270, 62, 19, 45],⟨areaIndex (4,5,7),true,(93953/500000)⟩⟩, .regular ⟨.polynomial 71,[46, 52, 22, 18, 20],⟨areaIndex (2,4,9),false,(38437/100000)⟩⟩,
   .regular ⟨.polynomial 61,[64, 20, 63, 272, 47],⟨areaIndex (4,7,8),true,(34237/250000)⟩⟩, .regular ⟨.polynomial 45,[12, 270, 283, 275, 50],⟨areaIndex (1,5,8),true,(102477/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(102477/1000000)⟩, ⟨areaIndex (4,7,8),true,(34237/250000)⟩, ⟨areaIndex (2,4,9),false,(38437/100000)⟩,
   ⟨areaIndex (4,5,7),true,(93953/500000)⟩, ⟨areaIndex (3,7,9),true,(62313/500000)⟩, ⟨areaIndex (3,5,9),true,(178013/500000)⟩,
   ⟨areaIndex (2,3,7),true,(86153/500000)⟩, ⟨areaIndex (0,3,9),true,(337947/1000000)⟩, ⟨areaIndex (2,5,9),true,(80621/500000)⟩,
   ⟨areaIndex (2,4,9),true,(7609/40000)⟩, ⟨areaIndex (1,5,9),true,(69363/250000)⟩, ⟨areaIndex (1,4,9),true,(461417/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 62,[25, 271, 276, 23, 51],⟨areaIndex (4,5,8),true,(121173/1000000)⟩⟩, .regular ⟨.polynomial 72,[24, 47, 6, 66, 22, 277, 56],⟨areaIndex (2,3,8),true,(79521/250000)⟩⟩,
   .regular ⟨.polynomial 73,[29, 6, 12, 276, 13, 274, 57],⟨areaIndex (1,3,7),true,(99821/500000)⟩⟩, .regular ⟨.polynomial 48,[281, 270, 11, 277, 280, 6, 57],⟨areaIndex (2,4,7),true,(80749/500000)⟩⟩,
   .regular ⟨.polynomial 49,[307, 26, 16, 294, 301, 286, 233],⟨areaIndex (2,4,8),true,(267741/1000000)⟩⟩, .regular ⟨.polynomial 67,[308, 68, 291, 295, 300, 287, 40],⟨areaIndex (0,1,9),true,(68469/500000)⟩⟩,
   .regular ⟨.polynomial 65,[59, 296, 13, 288, 0, 28, 235],⟨areaIndex (4,8,9),true,(12579/40000)⟩⟩, .regular ⟨.polynomial 65,[236, 45, 60, 297, 14, 289, 29],⟨areaIndex (0,1,9),false,(4369/20000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 4, 282],⟨areaIndex (2,3,4),true,(106701/250000)⟩⟩, .regular ⟨.polynomial 74,[7, 285, 280],⟨areaIndex (2,3,5),true,(126021/250000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 286, 9],⟨areaIndex (2,4,5),true,(240957/500000)⟩⟩, .regular ⟨.polynomial 20,[285, 283, 14],⟨areaIndex (3,4,5),true,(186953/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(186953/500000)⟩, ⟨areaIndex (2,4,5),true,(240957/500000)⟩, ⟨areaIndex (2,3,5),true,(126021/250000)⟩,
   ⟨areaIndex (2,3,4),true,(106701/250000)⟩, ⟨areaIndex (0,1,9),false,(4369/20000)⟩, ⟨areaIndex (4,8,9),true,(12579/40000)⟩,
   ⟨areaIndex (0,1,9),true,(68469/500000)⟩, ⟨areaIndex (2,4,8),true,(267741/1000000)⟩, ⟨areaIndex (2,4,7),true,(80749/500000)⟩,
   ⟨areaIndex (1,3,7),true,(99821/500000)⟩, ⟨areaIndex (2,3,8),true,(79521/250000)⟩, ⟨areaIndex (4,5,8),true,(121173/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 54,[286, 282, 13],⟨areaIndex (3,4,8),true,(80737/250000)⟩⟩, .regular ⟨.polynomial 21,[287, 17, 280],⟨areaIndex (3,4,9),true,(155313/500000)⟩⟩,
   .regular ⟨.polynomial 23,[43],⟨areaIndex (1,3,4),false,(685901/1000000)⟩⟩, .regular ⟨.polynomial 68,[1],⟨areaIndex (4,5,9),false,(534721/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (3,5,9),false,(471441/1000000)⟩⟩, .regular ⟨.polynomial 24,[22],⟨areaIndex (3,4,5),false,(489321/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [25, 247] ⟨areaIndex (1,3,9),true,(11843/50000)⟩, .support 55 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [34, 50] ⟨areaIndex (1,2,7),true,(224731/1000000)⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (2,3,5),false,(313047/500000)⟩⟩, .regular ⟨.polynomial 27,[12],⟨areaIndex (2,4,5),false,(143299/250000)⟩⟩,
   .regular ⟨.polynomial 27,[11],⟨areaIndex (2,3,4),false,(259043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[288, 305, 313, 60, 30, 4, 9],⟨areaIndex (3,8,9),true,(69763/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(69763/250000)⟩, ⟨areaIndex (2,3,4),false,(259043/500000)⟩, ⟨areaIndex (2,4,5),false,(143299/250000)⟩,
   ⟨areaIndex (2,3,5),false,(313047/500000)⟩, ⟨areaIndex (1,2,7),true,(224731/1000000)⟩, ⟨areaIndex (1,3,9),true,(11843/50000)⟩,
   ⟨areaIndex (3,4,5),false,(489321/1000000)⟩, ⟨areaIndex (3,5,9),false,(471441/1000000)⟩, ⟨areaIndex (4,5,9),false,(534721/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(685901/1000000)⟩, ⟨areaIndex (3,4,9),true,(155313/500000)⟩, ⟨areaIndex (3,4,8),true,(80737/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[240, 25, 311, 314, 327, 39, 4],⟨areaIndex (1,2,8),true,(172809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[241, 26, 312, 315, 327, 310, 22],⟨areaIndex (1,3,8),true,(71199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[242, 27, 313, 316, 321, 35, 58],⟨areaIndex (2,8,9),true,(137071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[283, 26, 27, 309, 7, 23, 51],⟨areaIndex (2,7,8),true,(228979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 302, 24, 34, 3, 2, 310],⟨areaIndex (1,7,8),true,(20889/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, false⟩,[6, 303, 25, 35, 8, 7],⟨areaIndex (2,5,7),false,(496113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[7, 304, 26, 36, 19, 18],⟨areaIndex (4,5,7),true,(203061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[8, 305, 27, 37, 26, 18],⟨areaIndex (4,7,8),true,(14873/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[11, 303, 308, 30, 45, 316],⟨areaIndex (1,5,8),true,(105587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[12, 304, 309, 31, 287, 16],⟨areaIndex (3,8,9),false,(91459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[13, 305, 310, 32, 23, 22],⟨areaIndex (4,5,8),true,(127123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[14, 306, 311, 33, 37, 21, 19],⟨areaIndex (4,8,9),false,(386821/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(386821/1000000)⟩, ⟨areaIndex (4,5,8),true,(127123/1000000)⟩, ⟨areaIndex (3,8,9),false,(91459/250000)⟩,
   ⟨areaIndex (1,5,8),true,(105587/1000000)⟩, ⟨areaIndex (4,7,8),true,(14873/100000)⟩, ⟨areaIndex (4,5,7),true,(203061/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(496113/1000000)⟩, ⟨areaIndex (1,7,8),true,(20889/125000)⟩, ⟨areaIndex (2,7,8),true,(228979/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(137071/1000000)⟩, ⟨areaIndex (1,3,8),true,(71199/250000)⟩, ⟨areaIndex (1,2,8),true,(172809/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 1, 312, 31, 339, 65, 336],⟨areaIndex (0,1,8),true,(16109/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[15, 2, 313, 32, 14, 19],⟨areaIndex (3,4,8),false,(26287/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[8, 304, 10, 314, 56, 327],⟨areaIndex (0,5,8),true,(47161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[9, 305, 11, 315, 17, 35],⟨areaIndex (2,4,8),false,(328023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[10, 306, 12, 316, 29, 9],⟨areaIndex (4,5,8),true,(128403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[23, 10, 313, 315, 32, 31],⟨areaIndex (2,3,7),true,(176923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[4, 10, 312, 316, 28, 18],⟨areaIndex (3,7,9),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 333, 325],⟨areaIndex (0,1,4),true,(39359/125000)⟩⟩,
   .regular ⟨.polynomial 29,[60, 5, 315],⟨areaIndex (0,3,5),true,(73877/200000)⟩⟩, .regular ⟨.polynomial 69,[327, 12, 4],⟨areaIndex (1,4,5),true,(32699/100000)⟩⟩,
   .regular ⟨.polynomial 75,[13, 17, 312],⟨areaIndex (1,5,7),true,(365699/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 43, 321],⟨areaIndex (2,3,4),true,(431421/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(431421/1000000)⟩, ⟨areaIndex (1,5,7),true,(365699/1000000)⟩, ⟨areaIndex (1,4,5),true,(32699/100000)⟩,
   ⟨areaIndex (0,3,5),true,(73877/200000)⟩, ⟨areaIndex (0,1,4),true,(39359/125000)⟩, ⟨areaIndex (3,7,9),true,(130387/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(176923/1000000)⟩, ⟨areaIndex (4,5,8),true,(128403/1000000)⟩, ⟨areaIndex (2,4,8),false,(328023/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(47161/500000)⟩, ⟨areaIndex (3,4,8),false,(26287/62500)⟩, ⟨areaIndex (0,1,8),true,(16109/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 56,[43, 324, 7],⟨areaIndex (2,4,5),true,(61143/125000)⟩⟩, .regular ⟨.polynomial 32,[325, 21, 315],⟨areaIndex (2,5,7),true,(414979/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[324, 322, 19],⟨areaIndex (3,4,5),true,(389061/1000000)⟩⟩, .regular ⟨.polynomial 33,[325, 321, 19],⟨areaIndex (3,4,8),true,(33473/100000)⟩⟩,
   .regular ⟨.polynomial 34,[326, 9, 319],⟨areaIndex (3,4,9),true,(316387/1000000)⟩⟩, .regular ⟨.polynomial 57,[356, 347, 9, 350, 282],⟨areaIndex (0,2,4),true,(118231/200000)⟩⟩,
   .regular ⟨.polynomial 57,[283, 317, 357, 348, 10],⟨areaIndex (0,2,3),false,(111923/200000)⟩⟩, .regular ⟨.polynomial 36,[11, 62, 49, 349, 284],⟨areaIndex (0,4,9),true,(658317/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[359, 341, 12, 68, 285],⟨areaIndex (1,2,4),true,(182673/500000)⟩⟩, .regular ⟨.polynomial 38,[286, 314, 360, 342, 13],⟨areaIndex (1,2,3),false,(81713/200000)⟩⟩,
   .regular ⟨.polynomial 39,[361, 342, 358, 70, 287],⟨areaIndex (1,2,5),true,(211197/1000000)⟩⟩, .regular ⟨.polynomial 40,[362, 40, 361, 345, 51],⟨areaIndex (1,2,3),true,(40867/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(40867/200000)⟩, ⟨areaIndex (1,2,5),true,(211197/1000000)⟩, ⟨areaIndex (1,2,3),false,(81713/200000)⟩,
   ⟨areaIndex (1,2,4),true,(182673/500000)⟩, ⟨areaIndex (0,4,9),true,(658317/1000000)⟩, ⟨areaIndex (0,2,3),false,(111923/200000)⟩,
   ⟨areaIndex (0,2,4),true,(118231/200000)⟩, ⟨areaIndex (3,4,9),true,(316387/1000000)⟩, ⟨areaIndex (3,4,8),true,(33473/100000)⟩,
   ⟨areaIndex (3,4,5),true,(389061/1000000)⟩, ⟨areaIndex (2,5,7),true,(414979/1000000)⟩, ⟨areaIndex (2,4,5),true,(61143/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 41,[16, 41, 54, 345, 289],⟨areaIndex (1,4,9),true,(245651/500000)⟩⟩, .regular ⟨.polynomial 58,[361, 42, 55, 345, 290],⟨areaIndex (1,5,9),true,(148599/500000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 339, 357, 14, 7],⟨areaIndex (2,4,9),true,(193863/1000000)⟩⟩, .regular ⟨.polynomial 42,[4, 340, 349, 53, 5],⟨areaIndex (2,5,9),true,(2544/15625)⟩⟩,
   .regular ⟨.polynomial 43,[366, 11, 358, 45, 49],⟨areaIndex (0,3,9),true,(87949/250000)⟩⟩, .regular ⟨.polynomial 5,[359, 337, 20, 339, 47],⟨areaIndex (0,3,7),true,(101053/500000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 13, 343, 15, 43],⟨areaIndex (3,5,9),true,(15107/40000)⟩⟩, .regular ⟨.polynomial 9,[341, 0, 14, 339, 49],⟨areaIndex (3,7,9),true,(16489/125000)⟩⟩,
   .regular ⟨.polynomial 76,[53, 52, 22, 15, 17],⟨areaIndex (1,4,9),false,(135357/200000)⟩⟩, .regular ⟨.polynomial 60,[20, 343, 65, 18, 46],⟨areaIndex (4,5,7),true,(104541/500000)⟩⟩,
   .regular ⟨.polynomial 71,[47, 54, 21, 17, 19],⟨areaIndex (2,4,9),false,(314277/1000000)⟩⟩, .regular ⟨.polynomial 61,[67, 19, 66, 345, 48],⟨areaIndex (4,7,8),true,(152403/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(152403/1000000)⟩, ⟨areaIndex (2,4,9),false,(314277/1000000)⟩, ⟨areaIndex (4,5,7),true,(104541/500000)⟩,
   ⟨areaIndex (1,4,9),false,(135357/200000)⟩, ⟨areaIndex (3,7,9),true,(16489/125000)⟩, ⟨areaIndex (3,5,9),true,(15107/40000)⟩,
   ⟨areaIndex (0,3,7),true,(101053/500000)⟩, ⟨areaIndex (0,3,9),true,(87949/250000)⟩, ⟨areaIndex (2,5,9),true,(2544/15625)⟩,
   ⟨areaIndex (2,4,9),true,(193863/1000000)⟩, ⟨areaIndex (1,5,9),true,(148599/500000)⟩, ⟨areaIndex (1,4,9),true,(245651/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 77,[13, 338, 25, 348, 42],⟨areaIndex (1,5,8),true,(108143/1000000)⟩⟩, .regular ⟨.polynomial 78,[24, 339, 349, 3, 43],⟨areaIndex (4,5,8),true,(130887/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[68, 11, 18, 360, 5],⟨areaIndex (0,2,9),true,(129687/1000000)⟩⟩, .regular ⟨.polynomial 80,[361, 22, 14, 352, 4],⟨areaIndex (1,3,9),true,(239009/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[353, 69, 49, 23, 42],⟨areaIndex (2,4,9),true,(99243/500000)⟩⟩, .regular ⟨.polynomial 82,[29, 71, 371, 363, 23, 1, 8],⟨areaIndex (0,2,3),true,(195713/500000)⟩⟩,
   .regular ⟨.polynomial 72,[27, 51, 11, 73, 25, 354, 62],⟨areaIndex (2,3,8),true,(68773/200000)⟩⟩, .regular ⟨.polynomial 73,[33, 11, 17, 353, 18, 351, 63],⟨areaIndex (1,3,7),true,(54451/250000)⟩⟩,
   .regular ⟨.polynomial 83,[31, 12, 16, 354, 3, 352, 64],⟨areaIndex (2,3,7),true,(183507/1000000)⟩⟩, .regular ⟨.polynomial 64,[365, 348, 19, 355, 5, 11, 64],⟨areaIndex (1,4,7),true,(131951/500000)⟩⟩,
   .regular ⟨.polynomial 48,[72, 349, 18, 356, 359, 12, 65],⟨areaIndex (2,4,7),true,(86401/500000)⟩⟩, .regular ⟨.polynomial 49,[312, 43, 386, 31, 5, 365, 373],⟨areaIndex (1,2,3),false,(176573/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(176573/500000)⟩, ⟨areaIndex (2,4,7),true,(86401/500000)⟩, ⟨areaIndex (1,4,7),true,(131951/500000)⟩,
   ⟨areaIndex (2,3,7),true,(183507/1000000)⟩, ⟨areaIndex (1,3,7),true,(54451/250000)⟩, ⟨areaIndex (2,3,8),true,(68773/200000)⟩,
   ⟨areaIndex (0,2,3),true,(195713/500000)⟩, ⟨areaIndex (2,4,9),true,(99243/500000)⟩, ⟨areaIndex (1,3,9),true,(239009/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(129687/1000000)⟩, ⟨areaIndex (4,5,8),true,(130887/1000000)⟩, ⟨areaIndex (1,5,8),true,(108143/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 49,[387, 32, 24, 374, 6, 366, 313],⟨areaIndex (2,4,8),true,(70699/250000)⟩⟩, .regular ⟨.polynomial 67,[388, 78, 371, 375, 10, 367, 45],⟨areaIndex (0,1,9),true,(76147/500000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 376, 21, 368, 0, 34, 50],⟨areaIndex (0,1,3),true,(273827/1000000)⟩⟩, .regular ⟨.polynomial 65,[316, 51, 11, 377, 22, 369, 35],⟨areaIndex (0,1,9),false,(94737/500000)⟩⟩,
   .regular ⟨.polynomial 51,[378, 375, 16],⟨areaIndex (0,4,7),true,(338403/1000000)⟩⟩, .regular ⟨.polynomial 84,[9, 7, 363],⟨areaIndex (1,3,4),true,(287353/500000)⟩⟩,
   .regular ⟨.polynomial 85,[17, 61, 356],⟨areaIndex (1,5,7),true,(73651/200000)⟩⟩, .regular ⟨.polynomial 18,[10, 8, 365],⟨areaIndex (2,3,4),true,(449309/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[13, 368, 363],⟨areaIndex (2,3,5),true,(105973/200000)⟩⟩, .regular ⟨.polynomial 53,[8, 369, 19],⟨areaIndex (2,4,5),true,(506683/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[368, 366, 24],⟨areaIndex (3,4,5),true,(197541/500000)⟩⟩, .regular ⟨.polynomial 54,[369, 365, 23],⟨areaIndex (3,4,8),true,(338403/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(338403/1000000)⟩, ⟨areaIndex (3,4,5),true,(197541/500000)⟩, ⟨areaIndex (2,4,5),true,(506683/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(105973/200000)⟩, ⟨areaIndex (2,3,4),true,(449309/1000000)⟩, ⟨areaIndex (1,5,7),true,(73651/200000)⟩,
   ⟨areaIndex (1,3,4),true,(287353/500000)⟩, ⟨areaIndex (0,4,7),true,(338403/1000000)⟩, ⟨areaIndex (0,1,9),false,(94737/500000)⟩,
   ⟨areaIndex (0,1,3),true,(273827/1000000)⟩, ⟨areaIndex (0,1,9),true,(76147/500000)⟩, ⟨areaIndex (2,4,8),true,(70699/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 21,[370, 28, 363],⟨areaIndex (3,4,9),true,(39739/125000)⟩⟩, .regular ⟨.polynomial 22,[10],⟨areaIndex (0,3,4),false,(726173/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8],⟨areaIndex (0,1,4),false,(212647/500000)⟩⟩, .regular ⟨.polynomial 23,[55],⟨areaIndex (1,3,4),false,(85641/125000)⟩⟩,
   .regular ⟨.polynomial 68,[3],⟨areaIndex (4,5,9),false,(105487/200000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (3,5,9),false,(90053/200000)⟩⟩,
   .regular ⟨.polynomial 24,[35],⟨areaIndex (3,4,5),false,(58459/125000)⟩⟩, .support 25 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [38, 332] ⟨areaIndex (1,3,9),true,(123283/500000)⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (2,3,5),false,(302459/500000)⟩⟩, .regular ⟨.polynomial 27,[13],⟨areaIndex (2,4,5),false,(550691/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[12],⟨areaIndex (2,3,4),false,(493317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 389, 397, 70, 42, 3, 10],⟨areaIndex (3,8,9),true,(72799/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(72799/250000)⟩, ⟨areaIndex (2,3,4),false,(493317/1000000)⟩, ⟨areaIndex (2,4,5),false,(550691/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(302459/500000)⟩, ⟨areaIndex (1,3,9),true,(123283/500000)⟩, ⟨areaIndex (3,4,5),false,(58459/125000)⟩,
   ⟨areaIndex (3,5,9),false,(90053/200000)⟩, ⟨areaIndex (4,5,9),false,(105487/200000)⟩, ⟨areaIndex (1,3,4),false,(85641/125000)⟩,
   ⟨areaIndex (0,1,4),false,(212647/500000)⟩, ⟨areaIndex (0,3,4),false,(726173/1000000)⟩, ⟨areaIndex (3,4,9),true,(39739/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[10, 382, 19, 42, 10],⟨areaIndex (0,4,7),false,(431067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[0, 37, 396, 399, 22, 19, 29],⟨areaIndex (1,3,8),true,(31461/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, true⟩,[3, 384, 27, 29, 53, 20],⟨areaIndex (1,4,7),true,(135093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, false⟩,[4, 385, 28, 30, 6, 5],⟨areaIndex (2,5,7),false,(117677/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[5, 386, 29, 31, 18, 17],⟨areaIndex (4,5,7),true,(233911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[6, 387, 30, 32, 28, 17],⟨areaIndex (4,7,8),true,(3437/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 385, 390, 35, 20, 19],⟨areaIndex (4,5,8),true,(138637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 0, 391, 30, 418, 71, 415],⟨areaIndex (0,1,8),true,(130469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[10, 1, 392, 31, 24, 23],⟨areaIndex (2,3,8),true,(347979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,7, false⟩,[11, 2, 393, 32, 34, 67],⟨areaIndex (2,7,8),true,(121143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[12, 3, 394, 33, 11, 15],⟨areaIndex (3,4,8),false,(396837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[7, 385, 1, 395, 60, 28],⟨areaIndex (1,5,8),true,(22897/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(22897/200000)⟩, ⟨areaIndex (3,4,8),false,(396837/1000000)⟩, ⟨areaIndex (2,7,8),true,(121143/500000)⟩,
   ⟨areaIndex (2,3,8),true,(347979/1000000)⟩, ⟨areaIndex (0,1,8),true,(130469/1000000)⟩, ⟨areaIndex (4,5,8),true,(138637/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(3437/20000)⟩, ⟨areaIndex (4,5,7),true,(233911/1000000)⟩, ⟨areaIndex (2,5,7),false,(117677/250000)⟩,
   ⟨areaIndex (1,4,7),true,(135093/500000)⟩, ⟨areaIndex (1,3,8),true,(31461/100000)⟩, ⟨areaIndex (0,4,7),false,(431067/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[8, 386, 2, 396, 14, 37],⟨areaIndex (2,4,8),false,(59789/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[9, 387, 3, 397, 27, 8],⟨areaIndex (4,5,8),true,(73161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[19, 9, 394, 396, 30, 29],⟨areaIndex (2,3,7),true,(38943/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,4, false⟩,[4, 9, 393, 397, 23, 405],⟨areaIndex (1,4,7),false,(34221/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[5, 10, 394, 398, 27, 16],⟨areaIndex (3,7,9),true,(71373/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 415, 407],⟨areaIndex (0,1,4),true,(316469/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[46, 15, 400],⟨areaIndex (1,3,4),true,(58099/100000)⟩⟩, .regular ⟨.polynomial 87,[17, 7, 398],⟨areaIndex (1,3,5),true,(104419/200000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 45, 402],⟨areaIndex (2,3,4),true,(460517/1000000)⟩⟩, .regular ⟨.polynomial 88,[12, 405, 400],⟨areaIndex (2,3,5),true,(533979/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[45, 406, 8],⟨areaIndex (2,4,5),true,(261059/500000)⟩⟩, .regular ⟨.polynomial 1,[405, 403, 18],⟨areaIndex (3,4,5),true,(419911/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(419911/1000000)⟩, ⟨areaIndex (2,4,5),true,(261059/500000)⟩, ⟨areaIndex (2,3,5),true,(533979/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(460517/1000000)⟩, ⟨areaIndex (1,3,5),true,(104419/200000)⟩, ⟨areaIndex (1,3,4),true,(58099/100000)⟩,
   ⟨areaIndex (0,1,4),true,(316469/1000000)⟩, ⟨areaIndex (3,7,9),true,(71373/500000)⟩, ⟨areaIndex (1,4,7),false,(34221/100000)⟩,
   ⟨areaIndex (2,3,7),true,(38943/200000)⟩, ⟨areaIndex (4,5,8),true,(73161/500000)⟩, ⟨areaIndex (2,4,8),false,(59789/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 34,[406, 7, 399],⟨areaIndex (3,4,9),true,(164373/500000)⟩⟩, .regular ⟨.polynomial 39,[436, 5, 433, 73, 362],⟨areaIndex (1,2,5),true,(220777/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[437, 30, 47, 420, 46],⟨areaIndex (1,2,3),true,(10217/40000)⟩⟩, .regular ⟨.polynomial 2,[438, 74, 9, 421, 47],⟨areaIndex (1,2,4),true,(1239/3125)⟩⟩,
   .regular ⟨.polynomial 42,[2, 413, 422, 6, 52],⟨areaIndex (2,5,9),true,(99381/500000)⟩⟩, .regular ⟨.polynomial 89,[8, 0, 414, 6, 32],⟨areaIndex (2,4,9),true,(46317/200000)⟩⟩,
   .regular ⟨.polynomial 90,[3, 5, 11, 415, 31],⟨areaIndex (1,3,9),true,(279743/1000000)⟩⟩, .regular ⟨.polynomial 91,[11, 6, 0, 7, 37],⟨areaIndex (1,3,4),true,(321037/500000)⟩⟩,
   .regular ⟨.polynomial 92,[4, 7, 0, 2, 33],⟨areaIndex (1,4,9),true,(8838/15625)⟩⟩, .regular ⟨.polynomial 93,[5, 19, 423, 10, 20],⟨areaIndex (1,4,5),true,(356489/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[0, 9, 1, 10, 41],⟨areaIndex (1,3,4),true,(672517/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 410, 2, 417, 19],⟨areaIndex (3,4,9),true,(336483/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(336483/1000000)⟩, ⟨areaIndex (1,3,4),true,(672517/1000000)⟩, ⟨areaIndex (1,4,5),true,(356489/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(8838/15625)⟩, ⟨areaIndex (1,3,4),true,(321037/500000)⟩, ⟨areaIndex (1,3,9),true,(279743/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(46317/200000)⟩, ⟨areaIndex (2,5,9),true,(99381/500000)⟩, ⟨areaIndex (1,2,4),true,(1239/3125)⟩,
   ⟨areaIndex (1,2,3),true,(10217/40000)⟩, ⟨areaIndex (1,2,5),true,(220777/1000000)⟩, ⟨areaIndex (3,4,9),true,(164373/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 71,[13, 0, 6, 12, 43],⟨areaIndex (2,3,4),true,(64683/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(64683/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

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
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  exact false_of_endpoints (l := 0) (u := 38)
    (index := areaIndex (2,3,4)) (low := (64683/125000))
    (high := (493317/1000000)) hb34
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmpmStage1
