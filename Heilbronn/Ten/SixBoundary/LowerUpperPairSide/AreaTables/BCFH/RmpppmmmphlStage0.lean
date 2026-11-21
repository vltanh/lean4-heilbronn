module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121629/1000000),(57029/100000)), ((105877/1000000),(255161/500000)), ((61877/100000),(869989/1000000)), ((8321/20000),(836553/1000000)), ((61877/100000),(869989/1000000)), ((533549/1000000),(1533549/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((154479/500000),(715367/1000000)), ((214629/1000000),(76597/125000)), ((437631/1000000),(26349/40000)), ((134013/200000),(893163/1000000)), ((785181/1000000),(1)), ((121631/1000000),(523819/1000000))]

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
   Bracket.fact (1,4,8) true, Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(323601168829/500000000000)⟩, ⟨areaIndex (3,4,5),false,(568673837511/1000000000000)⟩, ⟨areaIndex (2,8,9),false,(435384580331/1000000000000)⟩,
   ⟨areaIndex (2,4,8),false,(216179/500000)⟩, ⟨areaIndex (2,4,5),false,(869989/1000000)⟩, ⟨areaIndex (1,5,9),false,(1482102201053/2000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(1572210968183/2000000000000)⟩, ⟨areaIndex (1,3,5),false,(802384003677/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(13614677347/20000000000)⟩,
   ⟨areaIndex (1,2,4),false,(47757/62500)⟩, ⟨areaIndex (0,5,9),false,(1290291/2000000)⟩, ⟨areaIndex (0,4,9),false,(43918488123/50000000000)⟩,
   ⟨areaIndex (0,4,5),false,(1122538976799/2000000000000)⟩, ⟨areaIndex (0,3,5),false,(1290291/2000000)⟩, ⟨areaIndex (0,2,4),false,(869989/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(801935881107/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(431326162489/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(130011/1000000)⟩, ⟨areaIndex (1,5,8),true,(247951486951/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(236793337661/500000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(15565717987/50000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(61877/100000)⟩, ⟨areaIndex (0,2,3),true,(30380788217/100000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (323601168829/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (568673837511/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (435384580331/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (216179/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (869989/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1482102201053/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (1572210968183/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (802384003677/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (13614677347/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (47757/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (1290291/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (43918488123/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1122538976799/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1290291/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (869989/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (801935881107/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (431326162489/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (130011/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (247951486951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (236793337661/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (15565717987/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (61877/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30380788217/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 0 4 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (4,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (1,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,5,8) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 7 0 2 4 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 7 2 3 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 7 2 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 5 8 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 9 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,2,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,2,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (4,5,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (0,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (4,5,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 7 0 2 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,2,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 45, 19],⟨areaIndex (0,5,8),false,(37527/100000)⟩⟩, .regular ⟨.polynomial 1,[37, 36, 20],⟨areaIndex (1,4,5),true,(433951/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 0, 55, 42, 9],⟨areaIndex (0,1,4),true,(45807/250000)⟩⟩, .regular ⟨.polynomial 3,[0, 22, 48, 1, 15],⟨areaIndex (1,4,8),true,(102263/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 29, 50, 38, 8],⟨areaIndex (0,3,4),true,(240129/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 24, 50, 35, 8],⟨areaIndex (0,4,5),true,(35297/125000)⟩⟩,
   .regular ⟨.polynomial 5,[57, 25, 51, 36, 18],⟨areaIndex (2,4,8),true,(2719/12500)⟩⟩, .regular ⟨.polynomial 6,[60, 32, 1, 46, 13],⟨areaIndex (0,3,5),true,(203123/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 27, 53, 36, 11],⟨areaIndex (0,5,8),true,(1984/15625)⟩⟩, .regular ⟨.polynomial 8,[38, 5, 35, 7, 37, 46, 18],⟨areaIndex (5,7,8),true,(99219/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 36, 29, 60, 55, 39, 9],⟨areaIndex (2,4,7),true,(116073/1000000)⟩⟩, .regular ⟨.polynomial 10,[65, 31, 3, 48, 64, 35, 18],⟨areaIndex (0,4,7),true,(65667/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(65667/500000)⟩, ⟨areaIndex (2,4,7),true,(116073/1000000)⟩, ⟨areaIndex (5,7,8),true,(99219/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1984/15625)⟩, ⟨areaIndex (0,3,5),true,(203123/1000000)⟩, ⟨areaIndex (2,4,8),true,(2719/12500)⟩,
   ⟨areaIndex (0,4,5),true,(35297/125000)⟩, ⟨areaIndex (0,3,4),true,(240129/1000000)⟩, ⟨areaIndex (1,4,8),true,(102263/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(45807/250000)⟩, ⟨areaIndex (1,4,5),true,(433951/1000000)⟩, ⟨areaIndex (0,5,8),false,(37527/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[66, 31, 51, 57, 65, 35, 25],⟨areaIndex (1,4,8),true,(60947/500000)⟩⟩, .regular ⟨.polynomial 12,[58, 4, 32],⟨areaIndex (0,4,5),true,(19561/62500)⟩⟩,
   .regular ⟨.polynomial 13,[1, 49, 33],⟨areaIndex (1,4,5),true,(92569/200000)⟩⟩, .regular ⟨.polynomial 14,[44, 41, 5],⟨areaIndex (2,5,8),true,(285219/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 34, 6],⟨areaIndex (4,5,7),true,(285219/1000000)⟩⟩, .regular ⟨.polynomial 16,[47],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 17,[45],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩, .support 18 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [5, 19] ⟨areaIndex (0,5,7),true,(114971/1000000)⟩,
   .support 19 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [13, 22] ⟨areaIndex (4,8,9),true,(7809/62500)⟩, .support 20 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [4, 22] ⟨areaIndex (3,5,7),true,(126669/1000000)⟩,
   .regular ⟨.polynomial 21,[8],⟨areaIndex (0,2,5),true,(19561/62500)⟩⟩, .regular ⟨.polynomial 22,[48],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(19561/62500)⟩, ⟨areaIndex (3,5,7),true,(126669/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(7809/62500)⟩, ⟨areaIndex (0,5,7),true,(114971/1000000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(285219/1000000)⟩, ⟨areaIndex (2,5,8),true,(285219/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(92569/200000)⟩, ⟨areaIndex (0,4,5),true,(19561/62500)⟩, ⟨areaIndex (1,4,8),true,(60947/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[54],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[40, 57, 73, 75, 11, 55, 50],⟨areaIndex (4,5,7),true,(331067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[41, 58, 74, 76, 71, 19, 49],⟨areaIndex (4,7,8),true,(1343/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[42, 59, 75, 77, 18, 11, 48],⟨areaIndex (5,7,8),true,(119231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[42, 17, 16, 78, 75, 59, 50],⟨areaIndex (3,7,9),true,(23563/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[41, 48, 20, 74, 40, 39],⟨areaIndex (0,8,9),false,(86773/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[42, 49, 21, 75, 82, 64, 63],⟨areaIndex (2,3,8),true,(41747/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[43, 50, 22, 76, 8, 35],⟨areaIndex (2,5,8),false,(16557/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[42, 49, 75, 12, 27, 57, 54],⟨areaIndex (3,4,7),true,(141021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[3, 49, 76, 77, 88, 75, 74],⟨areaIndex (1,2,7),true,(58959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[42, 1, 71, 72, 73, 19],⟨areaIndex (1,5,7),true,(31983/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[42, 13, 0, 73, 76, 66, 62],⟨areaIndex (2,7,9),true,(57279/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(57279/500000)⟩, ⟨areaIndex (1,5,7),true,(31983/250000)⟩, ⟨areaIndex (1,2,7),true,(58959/500000)⟩,
   ⟨areaIndex (3,4,7),true,(141021/1000000)⟩, ⟨areaIndex (2,5,8),false,(16557/31250)⟩, ⟨areaIndex (2,3,8),true,(41747/200000)⟩,
   ⟨areaIndex (0,8,9),false,(86773/125000)⟩, ⟨areaIndex (3,7,9),true,(23563/200000)⟩, ⟨areaIndex (5,7,8),true,(119231/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1343/12500)⟩, ⟨areaIndex (4,5,7),true,(331067/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 14, 65, 68, 91, 90, 89],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[41, 56, 21, 30, 14, 23],⟨areaIndex (0,5,8),true,(136063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 10, 64, 67, 71, 7],⟨areaIndex (2,3,7),true,(112349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 11, 65, 68, 69, 32],⟨areaIndex (2,4,7),true,(159999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[41, 59, 61, 63, 94, 37, 93],⟨areaIndex (0,1,8),true,(138173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[42, 60, 62, 64, 93, 92, 18],⟨areaIndex (0,2,8),true,(71363/200000)⟩⟩,
   .regular ⟨.polynomial 24,[68, 15],⟨areaIndex (2,4,5),true,(70729/100000)⟩⟩, .regular ⟨.polynomial 25,[6, 91, 81],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[92, 87, 15],⟨areaIndex (0,3,9),true,(60763/200000)⟩⟩, .regular ⟨.polynomial 0,[90, 7, 64],⟨areaIndex (0,4,5),true,(322063/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[84, 83, 13],⟨areaIndex (1,3,4),true,(327021/1000000)⟩⟩, .regular ⟨.polynomial 28,[76, 73, 19],⟨areaIndex (2,5,8),true,(305231/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(305231/1000000)⟩, ⟨areaIndex (1,3,4),true,(327021/1000000)⟩, ⟨areaIndex (0,4,5),true,(322063/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(60763/200000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (2,4,5),true,(70729/100000)⟩,
   ⟨areaIndex (0,2,8),true,(71363/200000)⟩, ⟨areaIndex (0,1,8),true,(138173/1000000)⟩, ⟨areaIndex (2,4,7),true,(159999/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(112349/1000000)⟩, ⟨areaIndex (0,5,8),true,(136063/1000000)⟩, ⟨areaIndex (0,1,7),true,(116991/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[77, 12, 65],⟨areaIndex (2,5,9),true,(150279/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 34, 102, 2, 56],⟨areaIndex (0,1,4),true,(212679/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[101, 79, 27, 10, 54],⟨areaIndex (0,2,7),true,(15463/125000)⟩⟩, .regular ⟨.polynomial 31,[85, 2, 82, 8, 27],⟨areaIndex (2,4,9),true,(36357/250000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 78, 45, 81, 20],⟨areaIndex (2,4,7),true,(162331/1000000)⟩⟩, .regular ⟨.polynomial 4,[104, 78, 7, 87, 57],⟨areaIndex (0,3,4),true,(61641/250000)⟩⟩,
   .regular ⟨.polynomial 5,[105, 73, 99, 11, 66],⟨areaIndex (2,4,8),true,(109861/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 77, 3, 80, 36],⟨areaIndex (2,3,4),true,(73753/500000)⟩⟩,
   .regular ⟨.polynomial 34,[33, 75, 10, 8, 60],⟨areaIndex (0,5,8),true,(2929/20000)⟩⟩, .regular ⟨.polynomial 35,[14, 20, 11, 23, 34, 94, 71],⟨areaIndex (1,5,7),true,(8611/50000)⟩⟩,
   .regular ⟨.polynomial 36,[80, 24, 6, 96, 89, 95, 33],⟨areaIndex (1,7,9),true,(108301/1000000)⟩⟩, .regular ⟨.polynomial 37,[5, 88, 26, 36, 107, 16, 35],⟨areaIndex (0,4,7),true,(737/4000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(737/4000)⟩, ⟨areaIndex (1,7,9),true,(108301/1000000)⟩, ⟨areaIndex (1,5,7),true,(8611/50000)⟩,
   ⟨areaIndex (0,5,8),true,(2929/20000)⟩, ⟨areaIndex (2,3,4),true,(73753/500000)⟩, ⟨areaIndex (2,4,8),true,(109861/500000)⟩,
   ⟨areaIndex (0,3,4),true,(61641/250000)⟩, ⟨areaIndex (2,4,7),true,(162331/1000000)⟩, ⟨areaIndex (2,4,9),true,(36357/250000)⟩,
   ⟨areaIndex (0,2,7),true,(15463/125000)⟩, ⟨areaIndex (0,1,4),true,(212679/1000000)⟩, ⟨areaIndex (2,5,9),true,(150279/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[16, 79, 99, 105, 113, 83, 73],⟨areaIndex (1,4,8),true,(15669/125000)⟩⟩, .regular ⟨.polynomial 38,[5, 78, 83, 90, 92, 35, 43],⟨areaIndex (3,5,7),true,(173713/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[84, 14, 10, 83, 93, 81, 37],⟨areaIndex (5,8,9),true,(165229/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 80, 88, 27, 20, 34, 39],⟨areaIndex (4,7,9),true,(17893/100000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 112, 25],⟨areaIndex (0,2,3),true,(329053/1000000)⟩⟩, .regular ⟨.polynomial 12,[110, 8, 84],⟨areaIndex (0,4,5),true,(6649/20000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 109, 2],⟨areaIndex (0,4,9),true,(22809/50000)⟩⟩, .regular ⟨.polynomial 43,[33, 104, 14],⟨areaIndex (1,2,4),true,(373249/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 103, 87],⟨areaIndex (1,4,5),true,(466303/1000000)⟩⟩, .regular ⟨.polynomial 44,[88, 48, 6],⟨areaIndex (4,5,9),true,(383173/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[27],⟨areaIndex (2,4,9),false,(29271/100000)⟩⟩, .regular ⟨.polynomial 17,[22],⟨areaIndex (4,5,9),false,(349721/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(349721/500000)⟩, ⟨areaIndex (2,4,9),false,(29271/100000)⟩, ⟨areaIndex (4,5,9),true,(383173/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(466303/1000000)⟩, ⟨areaIndex (1,2,4),true,(373249/1000000)⟩, ⟨areaIndex (0,4,9),true,(22809/50000)⟩,
   ⟨areaIndex (0,4,5),true,(6649/20000)⟩, ⟨areaIndex (0,2,3),true,(329053/1000000)⟩, ⟨areaIndex (4,7,9),true,(17893/100000)⟩,
   ⟨areaIndex (5,8,9),true,(165229/1000000)⟩, ⟨areaIndex (3,5,7),true,(173713/1000000)⟩, ⟨areaIndex (1,4,8),true,(15669/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[6],⟨areaIndex (0,2,5),true,(6649/20000)⟩⟩, .regular ⟨.polynomial 23,[17],⟨areaIndex (2,4,5),false,(426247/500000)⟩⟩,
   .regular ⟨.polynomial 23,[31],⟨areaIndex (2,3,4),false,(29271/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[90, 36, 123, 24, 9, 32, 100],⟨areaIndex (4,5,7),true,(84039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[91, 37, 124, 25, 121, 21, 99],⟨areaIndex (4,7,8),true,(21539/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[92, 38, 125, 26, 20, 29, 98],⟨areaIndex (5,7,8),true,(1251/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[92, 25, 18, 27, 33, 109, 100],⟨areaIndex (3,7,9),true,(26467/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[91, 98, 22, 124, 42, 116, 21],⟨areaIndex (1,7,8),true,(110101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[92, 99, 23, 125, 15, 24, 113],⟨areaIndex (2,3,8),true,(44923/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[93, 100, 24, 126, 8, 7],⟨areaIndex (2,5,8),false,(5149/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[94, 101, 25, 127, 15, 12],⟨areaIndex (4,8,9),true,(139077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[94, 19, 126, 23, 138, 15, 124],⟨areaIndex (1,2,7),true,(7667/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(7667/62500)⟩, ⟨areaIndex (4,8,9),true,(139077/1000000)⟩, ⟨areaIndex (2,5,8),false,(5149/10000)⟩,
   ⟨areaIndex (2,3,8),true,(44923/200000)⟩, ⟨areaIndex (1,7,8),true,(110101/1000000)⟩, ⟨areaIndex (3,7,9),true,(26467/200000)⟩,
   ⟨areaIndex (5,7,8),true,(1251/10000)⟩, ⟨areaIndex (4,7,8),true,(21539/200000)⟩, ⟨areaIndex (4,5,7),true,(84039/250000)⟩,
   ⟨areaIndex (2,3,4),false,(29271/100000)⟩, ⟨areaIndex (2,4,5),false,(426247/500000)⟩, ⟨areaIndex (0,2,5),true,(6649/20000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[93, 31, 121, 0, 43, 42, 129],⟨areaIndex (0,7,8),true,(26941/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[92, 23, 27, 123, 126, 116, 36],⟨areaIndex (2,7,9),true,(1829/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[91, 103, 27, 28, 39, 111, 108],⟨areaIndex (3,4,7),true,(9347/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[63, 25, 116, 48, 142, 43, 140],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 107, 40, 33, 15, 22],⟨areaIndex (0,5,8),true,(155299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 11, 115, 118, 122, 8],⟨areaIndex (2,3,7),true,(59237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 12, 116, 119, 47, 35],⟨areaIndex (2,4,7),true,(83717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 13, 117, 120, 39, 21, 8],⟨areaIndex (4,7,9),true,(46177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[93, 111, 113, 115, 48, 42, 145],⟨areaIndex (0,1,8),true,(146913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[94, 112, 114, 116, 28, 144, 20],⟨areaIndex (0,2,8),true,(94247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[95, 113, 115, 117, 15, 2, 111],⟨areaIndex (7,8,9),true,(11443/100000)⟩⟩, .regular ⟨.polynomial 24,[121, 18],⟨areaIndex (2,4,5),true,(141509/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(141509/200000)⟩, ⟨areaIndex (7,8,9),true,(11443/100000)⟩, ⟨areaIndex (0,2,8),true,(94247/250000)⟩,
   ⟨areaIndex (0,1,8),true,(146913/1000000)⟩, ⟨areaIndex (4,7,9),true,(46177/250000)⟩, ⟨areaIndex (2,4,7),true,(83717/500000)⟩,
   ⟨areaIndex (2,3,7),true,(59237/500000)⟩, ⟨areaIndex (0,5,8),true,(155299/1000000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩,
   ⟨areaIndex (3,4,7),true,(9347/62500)⟩, ⟨areaIndex (2,7,9),true,(1829/15625)⟩, ⟨areaIndex (0,7,8),true,(26941/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[8, 144, 134],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 26,[145, 140, 18],⟨areaIndex (0,3,9),true,(63667/200000)⟩⟩,
   .regular ⟨.polynomial 0,[143, 9, 117],⟨areaIndex (0,4,5),true,(341299/1000000)⟩⟩, .regular ⟨.polynomial 45,[39, 142, 7],⟨areaIndex (0,4,9),true,(230979/500000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 20, 126],⟨areaIndex (1,2,8),true,(325773/1000000)⟩⟩, .regular ⟨.polynomial 27,[139, 138, 14],⟨areaIndex (1,3,4),true,(5243/15625)⟩⟩,
   .regular ⟨.polynomial 28,[131, 128, 24],⟨areaIndex (2,5,8),true,(3111/10000)⟩⟩, .regular ⟨.polynomial 29,[132, 17, 120],⟨areaIndex (2,5,9),true,(18941/62500)⟩⟩,
   .regular ⟨.polynomial 47,[123, 21, 41],⟨areaIndex (4,5,9),true,(198653/500000)⟩⟩, .regular ⟨.polynomial 2,[8, 36, 158, 3, 112],⟨areaIndex (0,1,4),true,(54193/250000)⟩⟩,
   .regular ⟨.polynomial 30,[157, 135, 33, 15, 32],⟨areaIndex (0,2,7),true,(132797/1000000)⟩⟩, .regular ⟨.polynomial 31,[51, 3, 138, 11, 83],⟨areaIndex (2,4,9),true,(30653/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(30653/200000)⟩, ⟨areaIndex (0,2,7),true,(132797/1000000)⟩, ⟨areaIndex (0,1,4),true,(54193/250000)⟩,
   ⟨areaIndex (4,5,9),true,(198653/500000)⟩, ⟨areaIndex (2,5,9),true,(18941/62500)⟩, ⟨areaIndex (2,5,8),true,(3111/10000)⟩,
   ⟨areaIndex (1,3,4),true,(5243/15625)⟩, ⟨areaIndex (1,2,8),true,(325773/1000000)⟩, ⟨areaIndex (0,4,9),true,(230979/500000)⟩,
   ⟨areaIndex (0,4,5),true,(341299/1000000)⟩, ⟨areaIndex (0,3,9),true,(63667/200000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[12, 134, 53, 137, 26],⟨areaIndex (2,4,7),true,(4187/25000)⟩⟩, .regular ⟨.polynomial 4,[160, 134, 10, 53, 35],⟨areaIndex (0,3,4),true,(130781/500000)⟩⟩,
   .regular ⟨.polynomial 5,[161, 129, 155, 14, 122],⟨areaIndex (2,4,8),true,(54941/250000)⟩⟩, .regular ⟨.polynomial 48,[156, 6, 11, 130, 123],⟨areaIndex (4,8,9),true,(17797/125000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 134, 4, 137, 40],⟨areaIndex (2,3,4),true,(155213/1000000)⟩⟩, .regular ⟨.polynomial 34,[40, 132, 14, 10, 39],⟨areaIndex (0,5,8),true,(160817/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 26, 15, 30, 41, 151, 128],⟨areaIndex (1,5,7),true,(90663/500000)⟩⟩, .regular ⟨.polynomial 36,[137, 31, 7, 153, 146, 152, 40],⟨areaIndex (1,7,9),true,(58609/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 145, 29, 43, 164, 20, 92],⟨areaIndex (0,4,7),true,(4849/25000)⟩⟩, .regular ⟨.polynomial 11,[20, 136, 156, 162, 170, 140, 130],⟨areaIndex (1,4,8),true,(62899/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 135, 140, 147, 149, 42, 47],⟨areaIndex (3,5,7),true,(92833/500000)⟩⟩, .regular ⟨.polynomial 39,[141, 16, 11, 140, 150, 138, 44],⟨areaIndex (5,8,9),true,(88543/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(88543/500000)⟩, ⟨areaIndex (3,5,7),true,(92833/500000)⟩, ⟨areaIndex (1,4,8),true,(62899/500000)⟩,
   ⟨areaIndex (0,4,7),true,(4849/25000)⟩, ⟨areaIndex (1,7,9),true,(58609/500000)⟩, ⟨areaIndex (1,5,7),true,(90663/500000)⟩,
   ⟨areaIndex (0,5,8),true,(160817/1000000)⟩, ⟨areaIndex (2,3,4),true,(155213/1000000)⟩, ⟨areaIndex (4,8,9),true,(17797/125000)⟩,
   ⟨areaIndex (2,4,8),true,(54941/250000)⟩, ⟨areaIndex (0,3,4),true,(130781/500000)⟩, ⟨areaIndex (2,4,7),true,(4187/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[7, 137, 145, 34, 24, 41, 96],⟨areaIndex (4,7,9),true,(97591/500000)⟩⟩, .regular ⟨.polynomial 41,[14, 169, 31],⟨areaIndex (0,2,3),true,(344271/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[167, 8, 141],⟨areaIndex (0,4,5),true,(346817/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 166, 2],⟨areaIndex (0,4,9),true,(241071/500000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 159, 143],⟨areaIndex (1,4,5),true,(466749/1000000)⟩⟩, .regular ⟨.polynomial 44,[144, 13, 5],⟨areaIndex (4,5,9),true,(206231/500000)⟩⟩,
   .regular ⟨.polynomial 16,[30],⟨areaIndex (2,4,9),false,(58491/200000)⟩⟩, .regular ⟨.polynomial 17,[23],⟨areaIndex (4,5,9),false,(43559/62500)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (0,2,5),true,(346817/1000000)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (2,4,5),false,(844787/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[34],⟨areaIndex (2,3,4),false,(58491/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[146, 41, 179, 24, 8, 35, 156],⟨areaIndex (4,5,7),true,(338717/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(338717/1000000)⟩, ⟨areaIndex (2,3,4),false,(58491/200000)⟩, ⟨areaIndex (2,4,5),false,(844787/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(346817/1000000)⟩, ⟨areaIndex (4,5,9),false,(43559/62500)⟩, ⟨areaIndex (2,4,9),false,(58491/200000)⟩,
   ⟨areaIndex (4,5,9),true,(206231/500000)⟩, ⟨areaIndex (1,4,5),true,(466749/1000000)⟩, ⟨areaIndex (0,4,9),true,(241071/500000)⟩,
   ⟨areaIndex (0,4,5),true,(346817/1000000)⟩, ⟨areaIndex (0,2,3),true,(344271/1000000)⟩, ⟨areaIndex (4,7,9),true,(97591/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[147, 42, 180, 25, 177, 21, 155],⟨areaIndex (4,7,8),true,(1077/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[148, 43, 181, 26, 19, 30, 154],⟨areaIndex (5,7,8),true,(128311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[148, 25, 17, 27, 36, 165, 156],⟨areaIndex (3,7,9),true,(68189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[147, 154, 21, 180, 47, 172, 20],⟨areaIndex (1,7,8),true,(112123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[148, 155, 22, 181, 14, 23, 169],⟨areaIndex (2,3,8),true,(232289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[149, 156, 23, 182, 8, 7],⟨areaIndex (2,5,8),false,(253683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[150, 157, 24, 183, 14, 12],⟨areaIndex (4,8,9),true,(18529/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[109, 44, 182, 54, 194, 38, 180],⟨areaIndex (1,2,7),true,(15523/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[149, 31, 177, 0, 47, 46, 185],⟨areaIndex (0,7,8),true,(6969/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[148, 22, 26, 179, 182, 172, 37],⟨areaIndex (2,7,9),true,(58673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[147, 159, 26, 27, 40, 167, 164],⟨areaIndex (3,4,7),true,(7643/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[119, 24, 172, 53, 198, 46, 196],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (3,4,7),true,(7643/50000)⟩, ⟨areaIndex (2,7,9),true,(58673/500000)⟩,
   ⟨areaIndex (0,7,8),true,(6969/50000)⟩, ⟨areaIndex (1,2,7),true,(15523/125000)⟩, ⟨areaIndex (4,8,9),true,(18529/125000)⟩,
   ⟨areaIndex (2,5,8),false,(253683/500000)⟩, ⟨areaIndex (2,3,8),true,(232289/1000000)⟩, ⟨areaIndex (1,7,8),true,(112123/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(68189/500000)⟩, ⟨areaIndex (5,7,8),true,(128311/1000000)⟩, ⟨areaIndex (4,7,8),true,(1077/10000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 163, 41, 33, 15, 21],⟨areaIndex (0,5,8),true,(82949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 11, 171, 174, 178, 8],⟨areaIndex (2,3,7),true,(3041/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 12, 172, 175, 50, 35],⟨areaIndex (2,4,7),true,(6799/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 13, 173, 176, 39, 21, 8],⟨areaIndex (4,7,9),true,(98969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[149, 167, 169, 171, 51, 42, 201],⟨areaIndex (0,1,8),true,(148089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[150, 168, 170, 172, 27, 200, 20],⟨areaIndex (0,2,8),true,(194789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[151, 169, 171, 173, 15, 2, 167],⟨areaIndex (7,8,9),true,(23451/200000)⟩⟩, .regular ⟨.polynomial 24,[177, 18],⟨areaIndex (2,4,5),true,(14151/20000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 200, 190],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩, .regular ⟨.polynomial 26,[201, 196, 18],⟨areaIndex (0,3,9),true,(161189/500000)⟩⟩,
   .regular ⟨.polynomial 0,[199, 9, 173],⟨areaIndex (0,4,5),true,(175949/500000)⟩⟩, .regular ⟨.polynomial 45,[38, 198, 7],⟨areaIndex (0,4,9),true,(242449/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(242449/500000)⟩, ⟨areaIndex (0,4,5),true,(175949/500000)⟩, ⟨areaIndex (0,3,9),true,(161189/500000)⟩,
   ⟨areaIndex (0,1,3),true,(61297/200000)⟩, ⟨areaIndex (2,4,5),true,(14151/20000)⟩, ⟨areaIndex (7,8,9),true,(23451/200000)⟩,
   ⟨areaIndex (0,2,8),true,(194789/500000)⟩, ⟨areaIndex (0,1,8),true,(148089/1000000)⟩, ⟨areaIndex (4,7,9),true,(98969/500000)⟩,
   ⟨areaIndex (2,4,7),true,(6799/40000)⟩, ⟨areaIndex (2,3,7),true,(3041/25000)⟩, ⟨areaIndex (0,5,8),true,(82949/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 46,[16, 20, 182],⟨areaIndex (1,2,8),true,(329307/1000000)⟩⟩, .regular ⟨.polynomial 27,[195, 194, 14],⟨areaIndex (1,3,4),true,(16943/50000)⟩⟩,
   .regular ⟨.polynomial 28,[187, 184, 24],⟨areaIndex (2,5,8),true,(314311/1000000)⟩⟩, .regular ⟨.polynomial 29,[188, 17, 176],⟨areaIndex (2,5,9),true,(151673/500000)⟩⟩,
   .regular ⟨.polynomial 47,[179, 21, 40],⟨areaIndex (4,5,9),true,(209159/500000)⟩⟩, .regular ⟨.polynomial 2,[8, 36, 214, 3, 168],⟨areaIndex (0,1,4),true,(108779/500000)⟩⟩,
   .regular ⟨.polynomial 30,[213, 191, 33, 15, 32],⟨areaIndex (0,2,7),true,(137899/1000000)⟩⟩, .regular ⟨.polynomial 31,[50, 3, 194, 11, 139],⟨areaIndex (2,4,9),true,(156567/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 190, 53, 193, 26],⟨areaIndex (2,4,7),true,(21247/125000)⟩⟩, .regular ⟨.polynomial 4,[216, 190, 10, 52, 35],⟨areaIndex (0,3,4),true,(269009/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[217, 185, 211, 14, 178],⟨areaIndex (2,4,8),true,(43953/200000)⟩⟩, .regular ⟨.polynomial 48,[212, 6, 11, 186, 179],⟨areaIndex (4,8,9),true,(149659/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(149659/1000000)⟩, ⟨areaIndex (2,4,8),true,(43953/200000)⟩, ⟨areaIndex (0,3,4),true,(269009/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(21247/125000)⟩, ⟨areaIndex (2,4,9),true,(156567/1000000)⟩, ⟨areaIndex (0,2,7),true,(137899/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(108779/500000)⟩, ⟨areaIndex (4,5,9),true,(209159/500000)⟩, ⟨areaIndex (2,5,9),true,(151673/500000)⟩,
   ⟨areaIndex (2,5,8),true,(314311/1000000)⟩, ⟨areaIndex (1,3,4),true,(16943/50000)⟩, ⟨areaIndex (1,2,8),true,(329307/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[16, 190, 4, 193, 40],⟨areaIndex (2,3,4),true,(39273/250000)⟩⟩, .regular ⟨.polynomial 34,[40, 188, 14, 10, 39],⟨areaIndex (0,5,8),true,(84553/500000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 26, 15, 30, 41, 207, 184],⟨areaIndex (1,5,7),true,(185293/1000000)⟩⟩, .regular ⟨.polynomial 36,[193, 31, 7, 209, 202, 208, 40],⟨areaIndex (1,7,9),true,(118851/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 201, 29, 43, 220, 20, 148],⟨areaIndex (0,4,7),true,(49873/250000)⟩⟩, .regular ⟨.polynomial 11,[20, 192, 212, 218, 226, 196, 186],⟨areaIndex (1,4,8),true,(3933/31250)⟩⟩,
   .regular ⟨.polynomial 38,[5, 191, 196, 203, 205, 42, 47],⟨areaIndex (3,5,7),true,(187239/1000000)⟩⟩, .regular ⟨.polynomial 39,[197, 16, 11, 196, 206, 194, 44],⟨areaIndex (5,8,9),true,(179311/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 193, 201, 34, 24, 41, 152],⟨areaIndex (4,7,9),true,(39901/200000)⟩⟩, .regular ⟨.polynomial 41,[14, 225, 31],⟨areaIndex (0,2,3),true,(352539/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[223, 8, 197],⟨areaIndex (0,4,5),true,(177553/500000)⟩⟩, .regular ⟨.polynomial 42,[6, 222, 2],⟨areaIndex (0,4,9),true,(491997/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(491997/1000000)⟩, ⟨areaIndex (0,4,5),true,(177553/500000)⟩, ⟨areaIndex (0,2,3),true,(352539/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(39901/200000)⟩, ⟨areaIndex (5,8,9),true,(179311/1000000)⟩, ⟨areaIndex (3,5,7),true,(187239/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(3933/31250)⟩, ⟨areaIndex (0,4,7),true,(49873/250000)⟩, ⟨areaIndex (1,7,9),true,(118851/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(185293/1000000)⟩, ⟨areaIndex (0,5,8),true,(84553/500000)⟩, ⟨areaIndex (2,3,4),true,(39273/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[6, 215, 199],⟨areaIndex (1,4,5),true,(466807/1000000)⟩⟩, .regular ⟨.polynomial 44,[200, 13, 5],⟨areaIndex (4,5,9),true,(42197/100000)⟩⟩,
   .regular ⟨.polynomial 17,[22],⟨areaIndex (4,5,9),false,(348327/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (0,2,5),true,(177553/500000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (2,4,5),false,(210727/250000)⟩⟩, .regular ⟨.polynomial 23,[33],⟨areaIndex (2,3,4),false,(5849/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[201, 40, 234, 23, 16, 27, 207],⟨areaIndex (5,7,8),true,(130209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[201, 22, 14, 24, 33, 218, 209],⟨areaIndex (3,7,9),true,(27563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[200, 207, 18, 233, 44, 225, 17],⟨areaIndex (1,7,8),true,(56423/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[201, 208, 19, 234, 11, 20, 222],⟨areaIndex (2,3,8),true,(58729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[202, 209, 20, 235, 6, 5],⟨areaIndex (2,5,8),false,(15773/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[203, 210, 21, 236, 11, 9],⟨areaIndex (4,8,9),true,(1893/12500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(1893/12500)⟩, ⟨areaIndex (2,5,8),false,(15773/31250)⟩, ⟨areaIndex (2,3,8),true,(58729/250000)⟩,
   ⟨areaIndex (1,7,8),true,(56423/500000)⟩, ⟨areaIndex (3,7,9),true,(27563/200000)⟩, ⟨areaIndex (5,7,8),true,(130209/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(5849/20000)⟩, ⟨areaIndex (2,4,5),false,(210727/250000)⟩, ⟨areaIndex (0,2,5),true,(177553/500000)⟩,
   ⟨areaIndex (4,5,9),false,(348327/500000)⟩, ⟨areaIndex (4,5,9),true,(42197/100000)⟩, ⟨areaIndex (1,4,5),true,(466807/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[162, 41, 235, 51, 247, 35, 233],⟨areaIndex (1,2,7),true,(62329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[202, 28, 230, 0, 44, 43, 238],⟨areaIndex (0,7,8),true,(2827/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[201, 19, 23, 232, 235, 225, 34],⟨areaIndex (2,7,9),true,(5869/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[200, 212, 23, 24, 37, 220, 217],⟨areaIndex (3,4,7),true,(30737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[172, 21, 225, 50, 251, 43, 249],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 216, 38, 30, 13, 18],⟨areaIndex (0,5,8),true,(85797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 11, 224, 227, 231, 8],⟨areaIndex (2,3,7),true,(61379/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 12, 225, 228, 47, 32],⟨areaIndex (2,4,7),true,(85431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 13, 226, 229, 36, 18, 8],⟨areaIndex (4,7,9),true,(202609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[202, 220, 222, 224, 48, 39, 254],⟨areaIndex (0,1,8),true,(148283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[203, 221, 223, 225, 24, 253, 18],⟨areaIndex (0,2,8),true,(396497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[204, 222, 224, 226, 15, 2, 220],⟨areaIndex (7,8,9),true,(59127/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(59127/500000)⟩, ⟨areaIndex (0,2,8),true,(396497/1000000)⟩, ⟨areaIndex (0,1,8),true,(148283/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(202609/1000000)⟩, ⟨areaIndex (2,4,7),true,(85431/500000)⟩, ⟨areaIndex (2,3,7),true,(61379/500000)⟩,
   ⟨areaIndex (0,5,8),true,(85797/500000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩, ⟨areaIndex (3,4,7),true,(30737/200000)⟩,
   ⟨areaIndex (2,7,9),true,(5869/50000)⟩, ⟨areaIndex (0,7,8),true,(2827/20000)⟩, ⟨areaIndex (1,2,7),true,(62329/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[7, 252, 242],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 26,[253, 248, 17],⟨areaIndex (0,3,9),true,(64763/200000)⟩⟩,
   .regular ⟨.polynomial 0,[251, 8, 225],⟨areaIndex (0,4,5),true,(178797/500000)⟩⟩, .regular ⟨.polynomial 45,[34, 250, 6],⟨areaIndex (0,4,9),true,(495101/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 19, 234],⟨areaIndex (1,2,8),true,(41313/125000)⟩⟩, .regular ⟨.polynomial 27,[247, 246, 13],⟨areaIndex (1,3,4),true,(67937/200000)⟩⟩,
   .regular ⟨.polynomial 28,[239, 236, 23],⟨areaIndex (2,5,8),true,(316209/1000000)⟩⟩, .regular ⟨.polynomial 29,[240, 16, 228],⟨areaIndex (2,5,9),true,(15169/50000)⟩⟩,
   .regular ⟨.polynomial 47,[231, 20, 36],⟨areaIndex (4,5,9),true,(423751/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 32, 266, 3, 220],⟨areaIndex (0,1,4),true,(108853/500000)⟩⟩,
   .regular ⟨.polynomial 30,[265, 243, 30, 14, 29],⟨areaIndex (0,2,7),true,(35063/250000)⟩⟩, .regular ⟨.polynomial 31,[46, 3, 246, 63, 191],⟨areaIndex (2,4,9),true,(31473/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(31473/200000)⟩, ⟨areaIndex (0,2,7),true,(35063/250000)⟩, ⟨areaIndex (0,1,4),true,(108853/500000)⟩,
   ⟨areaIndex (4,5,9),true,(423751/1000000)⟩, ⟨areaIndex (2,5,9),true,(15169/50000)⟩, ⟨areaIndex (2,5,8),true,(316209/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(67937/200000)⟩, ⟨areaIndex (1,2,8),true,(41313/125000)⟩, ⟨areaIndex (0,4,9),true,(495101/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(178797/500000)⟩, ⟨areaIndex (0,3,9),true,(64763/200000)⟩, ⟨areaIndex (0,1,3),true,(38317/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 4,[267, 241, 9, 47, 31],⟨areaIndex (0,3,4),true,(54291/200000)⟩⟩, .regular ⟨.polynomial 48,[262, 4, 9, 236, 229],⟨areaIndex (4,8,9),true,(152249/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[66, 240, 2, 243, 35],⟨areaIndex (2,3,4),true,(157477/1000000)⟩⟩, .regular ⟨.polynomial 34,[35, 238, 12, 8, 34],⟨areaIndex (0,5,8),true,(173327/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[68, 23, 13, 27, 36, 257, 234],⟨areaIndex (1,5,7),true,(46807/250000)⟩⟩, .regular ⟨.polynomial 36,[243, 28, 5, 259, 252, 258, 35],⟨areaIndex (1,7,9),true,(59629/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 251, 26, 38, 270, 70, 198],⟨areaIndex (0,4,7),true,(50493/250000)⟩⟩, .regular ⟨.polynomial 49,[71, 271, 16, 24, 39, 27, 237],⟨areaIndex (3,5,7),true,(188823/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 243, 263, 269, 277, 247, 237],⟨areaIndex (1,4,8),true,(125863/1000000)⟩⟩, .regular ⟨.polynomial 39,[247, 14, 9, 246, 256, 244, 39],⟨areaIndex (5,8,9),true,(45043/250000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 274, 27],⟨areaIndex (0,2,3),true,(35601/100000)⟩⟩, .regular ⟨.polynomial 12,[272, 7, 246],⟨areaIndex (0,4,5),true,(359327/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(359327/1000000)⟩, ⟨areaIndex (0,2,3),true,(35601/100000)⟩, ⟨areaIndex (5,8,9),true,(45043/250000)⟩,
   ⟨areaIndex (1,4,8),true,(125863/1000000)⟩, ⟨areaIndex (3,5,7),true,(188823/1000000)⟩, ⟨areaIndex (0,4,7),true,(50493/250000)⟩,
   ⟨areaIndex (1,7,9),true,(59629/500000)⟩, ⟨areaIndex (1,5,7),true,(46807/250000)⟩, ⟨areaIndex (0,5,8),true,(173327/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(157477/1000000)⟩, ⟨areaIndex (4,8,9),true,(152249/1000000)⟩, ⟨areaIndex (0,3,4),true,(54291/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[5, 271, 27],⟨areaIndex (0,4,9),true,(497581/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 264, 248],⟨areaIndex (1,4,5),true,(233407/500000)⟩⟩,
   .regular ⟨.polynomial 44,[249, 12, 4],⟨areaIndex (4,5,9),true,(425421/1000000)⟩⟩, .regular ⟨.polynomial 17,[19],⟨areaIndex (4,5,9),false,(34831/50000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (0,2,5),true,(359327/1000000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (2,4,5),false,(842523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[249, 35, 282, 19, 14, 23, 255],⟨areaIndex (5,7,8),true,(131181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[249, 35, 12, 20, 29, 266, 257],⟨areaIndex (3,7,9),true,(138331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[248, 255, 16, 281, 39, 273, 15],⟨areaIndex (1,7,8),true,(4527/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[249, 256, 17, 282, 10, 18, 270],⟨areaIndex (2,3,8),true,(58937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[250, 257, 18, 283, 5, 4],⟨areaIndex (2,5,8),false,(503779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[251, 258, 19, 284, 10, 8],⟨areaIndex (4,8,9),true,(152937/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(152937/1000000)⟩, ⟨areaIndex (2,5,8),false,(503779/1000000)⟩, ⟨areaIndex (2,3,8),true,(58937/250000)⟩,
   ⟨areaIndex (1,7,8),true,(4527/40000)⟩, ⟨areaIndex (3,7,9),true,(138331/1000000)⟩, ⟨areaIndex (5,7,8),true,(131181/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(842523/1000000)⟩, ⟨areaIndex (0,2,5),true,(359327/1000000)⟩, ⟨areaIndex (4,5,9),false,(34831/50000)⟩,
   ⟨areaIndex (4,5,9),true,(425421/1000000)⟩, ⟨areaIndex (1,4,5),true,(233407/500000)⟩, ⟨areaIndex (0,4,9),true,(497581/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[210, 36, 283, 46, 295, 31, 281],⟨areaIndex (1,2,7),true,(62409/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[250, 41, 278, 0, 39, 38, 286],⟨areaIndex (0,7,8),true,(1423/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[249, 18, 21, 280, 283, 273, 30],⟨areaIndex (2,7,9),true,(14673/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[248, 260, 21, 22, 33, 268, 265],⟨areaIndex (3,4,7),true,(153891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[220, 20, 273, 45, 299, 39, 297],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 264, 34, 78, 12, 17],⟨areaIndex (0,5,8),true,(174523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 11, 272, 275, 279, 8],⟨areaIndex (2,3,7),true,(24629/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 12, 273, 276, 95, 80],⟨areaIndex (2,4,7),true,(85593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 13, 274, 277, 32, 17, 8],⟨areaIndex (4,7,9),true,(204391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[250, 268, 270, 272, 44, 35, 302],⟨areaIndex (0,1,8),true,(29663/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[251, 269, 271, 273, 23, 301, 17],⟨areaIndex (0,2,8),true,(399523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[252, 270, 272, 274, 15, 2, 268],⟨areaIndex (7,8,9),true,(11863/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(11863/100000)⟩, ⟨areaIndex (0,2,8),true,(399523/1000000)⟩, ⟨areaIndex (0,1,8),true,(29663/200000)⟩,
   ⟨areaIndex (4,7,9),true,(204391/1000000)⟩, ⟨areaIndex (2,4,7),true,(85593/500000)⟩, ⟨areaIndex (2,3,7),true,(24629/200000)⟩,
   ⟨areaIndex (0,5,8),true,(174523/1000000)⟩, ⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (3,4,7),true,(153891/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14673/125000)⟩, ⟨areaIndex (0,7,8),true,(1423/10000)⟩, ⟨areaIndex (1,2,7),true,(62409/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[7, 300, 290],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩, .regular ⟨.polynomial 26,[301, 296, 17],⟨areaIndex (0,3,9),true,(324331/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[299, 8, 273],⟨areaIndex (0,4,5),true,(360523/1000000)⟩⟩, .regular ⟨.polynomial 45,[32, 298, 6],⟨areaIndex (0,4,9),true,(499363/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 19, 282],⟨areaIndex (1,2,8),true,(330993/1000000)⟩⟩, .regular ⟨.polynomial 27,[295, 294, 13],⟨areaIndex (1,3,4),true,(339891/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[287, 284, 23],⟨areaIndex (2,5,8),true,(317181/1000000)⟩⟩, .regular ⟨.polynomial 29,[288, 16, 276],⟨areaIndex (2,5,9),true,(37923/125000)⟩⟩,
   .regular ⟨.polynomial 47,[279, 20, 34],⟨areaIndex (4,5,9),true,(426109/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 31, 314, 3, 268],⟨areaIndex (0,1,4),true,(27217/125000)⟩⟩,
   .regular ⟨.polynomial 30,[313, 291, 29, 14, 28],⟨areaIndex (0,2,7),true,(14131/100000)⟩⟩, .regular ⟨.polynomial 31,[44, 3, 294, 111, 239],⟨areaIndex (2,4,9),true,(19691/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(19691/125000)⟩, ⟨areaIndex (0,2,7),true,(14131/100000)⟩, ⟨areaIndex (0,1,4),true,(27217/125000)⟩,
   ⟨areaIndex (4,5,9),true,(426109/1000000)⟩, ⟨areaIndex (2,5,9),true,(37923/125000)⟩, ⟨areaIndex (2,5,8),true,(317181/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(339891/1000000)⟩, ⟨areaIndex (1,2,8),true,(330993/1000000)⟩, ⟨areaIndex (0,4,9),true,(499363/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(360523/1000000)⟩, ⟨areaIndex (0,3,9),true,(324331/1000000)⟩, ⟨areaIndex (0,1,3),true,(306543/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 4,[315, 289, 9, 45, 30],⟨areaIndex (0,3,4),true,(27229/100000)⟩⟩, .regular ⟨.polynomial 48,[310, 4, 9, 284, 277],⟨areaIndex (4,8,9),true,(76673/500000)⟩⟩,
   .regular ⟨.polynomial 33,[114, 288, 2, 291, 34],⟨areaIndex (2,3,4),true,(157549/1000000)⟩⟩, .regular ⟨.polynomial 34,[34, 286, 12, 8, 33],⟨areaIndex (0,5,8),true,(43847/250000)⟩⟩,
   .regular ⟨.polynomial 35,[116, 23, 13, 27, 35, 305, 282],⟨areaIndex (1,5,7),true,(188171/1000000)⟩⟩, .regular ⟨.polynomial 36,[291, 28, 5, 307, 300, 306, 83],⟨areaIndex (1,7,9),true,(119361/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 299, 26, 37, 318, 118, 246],⟨areaIndex (0,4,7),true,(101541/500000)⟩⟩, .regular ⟨.polynomial 49,[119, 319, 16, 24, 38, 27, 285],⟨areaIndex (3,5,7),true,(190227/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 291, 311, 317, 325, 295, 285],⟨areaIndex (1,4,8),true,(15733/125000)⟩⟩, .regular ⟨.polynomial 39,[295, 14, 9, 294, 304, 292, 87],⟨areaIndex (5,8,9),true,(180533/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 322, 27],⟨areaIndex (0,2,3),true,(71491/200000)⟩⟩, .regular ⟨.polynomial 12,[320, 7, 294],⟨areaIndex (0,4,5),true,(90347/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(90347/250000)⟩, ⟨areaIndex (0,2,3),true,(71491/200000)⟩, ⟨areaIndex (5,8,9),true,(180533/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(15733/125000)⟩, ⟨areaIndex (3,5,7),true,(190227/1000000)⟩, ⟨areaIndex (0,4,7),true,(101541/500000)⟩,
   ⟨areaIndex (1,7,9),true,(119361/1000000)⟩, ⟨areaIndex (1,5,7),true,(188171/1000000)⟩, ⟨areaIndex (0,5,8),true,(43847/250000)⟩,
   ⟨areaIndex (2,3,4),true,(157549/1000000)⟩, ⟨areaIndex (4,8,9),true,(76673/500000)⟩, ⟨areaIndex (0,3,4),true,(27229/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 42,[5, 319, 27],⟨areaIndex (0,4,9),true,(500473/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 312, 296],⟨areaIndex (1,4,5),true,(93363/200000)⟩⟩,
   .regular ⟨.polynomial 44,[297, 12, 4],⟨areaIndex (4,5,9),true,(426879/1000000)⟩⟩, .regular ⟨.polynomial 17,[19],⟨areaIndex (4,5,9),false,(87077/125000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (0,2,5),true,(90347/250000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (2,4,5),false,(842451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[297, 35, 330, 19, 14, 23, 303],⟨areaIndex (5,7,8),true,(131649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[297, 35, 12, 20, 29, 314, 305],⟨areaIndex (3,7,9),true,(69259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[296, 303, 16, 329, 39, 321, 15],⟨areaIndex (1,7,8),true,(113333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[297, 304, 17, 330, 10, 18, 318],⟨areaIndex (2,3,8),true,(59009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[298, 305, 18, 331, 5, 4],⟨areaIndex (2,5,8),false,(50339/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[299, 306, 19, 332, 10, 8],⟨areaIndex (4,8,9),true,(76829/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(76829/500000)⟩, ⟨areaIndex (2,5,8),false,(50339/100000)⟩, ⟨areaIndex (2,3,8),true,(59009/250000)⟩,
   ⟨areaIndex (1,7,8),true,(113333/1000000)⟩, ⟨areaIndex (3,7,9),true,(69259/500000)⟩, ⟨areaIndex (5,7,8),true,(131649/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(842451/1000000)⟩, ⟨areaIndex (0,2,5),true,(90347/250000)⟩, ⟨areaIndex (4,5,9),false,(87077/125000)⟩,
   ⟨areaIndex (4,5,9),true,(426879/1000000)⟩, ⟨areaIndex (1,4,5),true,(93363/200000)⟩, ⟨areaIndex (0,4,9),true,(500473/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[258, 36, 331, 46, 343, 31, 329],⟨areaIndex (1,2,7),true,(124883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[298, 41, 326, 0, 39, 38, 334],⟨areaIndex (0,7,8),true,(142699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[295, 307, 20, 21, 32, 315, 312],⟨areaIndex (3,4,7),true,(153943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[267, 19, 320, 44, 346, 38, 344],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 311, 33, 125, 11, 16],⟨areaIndex (0,5,8),true,(43989/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 10, 319, 322, 326, 7],⟨areaIndex (2,3,7),true,(123293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 11, 320, 323, 142, 127],⟨areaIndex (2,4,7),true,(171319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[8, 12, 321, 324, 31, 16, 7],⟨areaIndex (4,7,9),true,(102573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[297, 315, 317, 319, 43, 34, 349],⟨areaIndex (0,1,8),true,(148321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[298, 316, 318, 320, 22, 348, 16],⟨areaIndex (0,2,8),true,(400833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[299, 317, 319, 321, 14, 2, 315],⟨areaIndex (7,8,9),true,(1856/15625)⟩⟩, .regular ⟨.polynomial 25,[7, 347, 337],⟨areaIndex (0,1,3),true,(19159/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(19159/62500)⟩, ⟨areaIndex (7,8,9),true,(1856/15625)⟩, ⟨areaIndex (0,2,8),true,(400833/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(148321/1000000)⟩, ⟨areaIndex (4,7,9),true,(102573/500000)⟩, ⟨areaIndex (2,4,7),true,(171319/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(123293/1000000)⟩, ⟨areaIndex (0,5,8),true,(43989/250000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩,
   ⟨areaIndex (3,4,7),true,(153943/1000000)⟩, ⟨areaIndex (0,7,8),true,(142699/1000000)⟩, ⟨areaIndex (1,2,7),true,(124883/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[348, 343, 16],⟨areaIndex (0,3,9),true,(162259/500000)⟩⟩, .regular ⟨.polynomial 0,[346, 8, 320],⟨areaIndex (0,4,5),true,(90489/250000)⟩⟩,
   .regular ⟨.polynomial 45,[31, 345, 6],⟨areaIndex (0,4,9),true,(125307/250000)⟩⟩, .regular ⟨.polynomial 46,[14, 18, 329],⟨areaIndex (1,2,8),true,(20701/62500)⟩⟩,
   .regular ⟨.polynomial 27,[342, 341, 13],⟨areaIndex (1,3,4),true,(339943/1000000)⟩⟩, .regular ⟨.polynomial 28,[334, 331, 22],⟨areaIndex (2,5,8),true,(317649/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[325, 18, 32],⟨areaIndex (4,5,9),true,(427191/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 29, 360, 2, 314],⟨areaIndex (0,1,4),true,(217743/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[359, 337, 27, 13, 26],⟨areaIndex (0,2,7),true,(70899/500000)⟩⟩, .regular ⟨.polynomial 31,[42, 49, 340, 157, 285],⟨areaIndex (2,4,9),true,(78779/500000)⟩⟩,
   .regular ⟨.polynomial 4,[361, 335, 8, 43, 28],⟨areaIndex (0,3,4),true,(68153/250000)⟩⟩, .regular ⟨.polynomial 48,[356, 4, 8, 330, 323],⟨areaIndex (4,8,9),true,(30767/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(30767/200000)⟩, ⟨areaIndex (0,3,4),true,(68153/250000)⟩, ⟨areaIndex (2,4,9),true,(78779/500000)⟩,
   ⟨areaIndex (0,2,7),true,(70899/500000)⟩, ⟨areaIndex (0,1,4),true,(217743/1000000)⟩, ⟨areaIndex (4,5,9),true,(427191/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(317649/1000000)⟩, ⟨areaIndex (1,3,4),true,(339943/1000000)⟩, ⟨areaIndex (1,2,8),true,(20701/62500)⟩,
   ⟨areaIndex (0,4,9),true,(125307/250000)⟩, ⟨areaIndex (0,4,5),true,(90489/250000)⟩, ⟨areaIndex (0,3,9),true,(162259/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 33,[160, 334, 2, 337, 32],⟨areaIndex (2,3,4),true,(78781/500000)⟩⟩, .regular ⟨.polynomial 34,[32, 332, 11, 7, 31],⟨areaIndex (0,5,8),true,(176371/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[162, 22, 12, 25, 33, 351, 328],⟨areaIndex (1,5,7),true,(1509/8000)⟩⟩, .regular ⟨.polynomial 36,[337, 26, 5, 353, 346, 352, 129],⟨areaIndex (1,7,9),true,(119391/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 345, 25, 35, 364, 164, 292],⟨areaIndex (0,4,7),true,(203589/1000000)⟩⟩, .regular ⟨.polynomial 39,[339, 11, 7, 338, 348, 336, 131],⟨areaIndex (5,8,9),true,(180691/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 366, 24],⟨areaIndex (0,2,3),true,(358091/1000000)⟩⟩, .regular ⟨.polynomial 12,[364, 5, 338],⟨areaIndex (0,4,5),true,(362371/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 363, 24],⟨areaIndex (0,4,9),true,(100347/200000)⟩⟩, .regular ⟨.polynomial 44,[340, 9, 3],⟨areaIndex (4,5,9),true,(213763/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (0,2,5),true,(362371/1000000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(421219/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(421219/500000)⟩, ⟨areaIndex (0,2,5),true,(362371/1000000)⟩, ⟨areaIndex (4,5,9),true,(213763/500000)⟩,
   ⟨areaIndex (0,4,9),true,(100347/200000)⟩, ⟨areaIndex (0,4,5),true,(362371/1000000)⟩, ⟨areaIndex (0,2,3),true,(358091/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(180691/1000000)⟩, ⟨areaIndex (0,4,7),true,(203589/1000000)⟩, ⟨areaIndex (1,7,9),true,(119391/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(1509/8000)⟩, ⟨areaIndex (0,5,8),true,(176371/1000000)⟩, ⟨areaIndex (2,3,4),true,(78781/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[339, 30, 372, 15, 10, 18, 345],⟨areaIndex (5,7,8),true,(13187/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[339, 30, 8, 16, 24, 356, 347],⟨areaIndex (3,7,9),true,(13859/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[338, 345, 12, 371, 34, 363, 11],⟨areaIndex (1,7,8),true,(1772/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[339, 346, 13, 372, 8, 14, 360],⟨areaIndex (2,3,8),true,(4723/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[340, 347, 14, 373, 5, 4],⟨areaIndex (2,5,8),false,(251609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[341, 348, 15, 374, 8, 7],⟨areaIndex (4,8,9),true,(76987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[300, 31, 373, 40, 385, 26, 371],⟨areaIndex (1,2,7),true,(124913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[340, 36, 368, 0, 34, 33, 376],⟨areaIndex (0,7,8),true,(142869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[337, 349, 16, 17, 27, 357, 354],⟨areaIndex (3,4,7),true,(153957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 352, 27, 166, 10, 13],⟨areaIndex (0,5,8),true,(88319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 9, 360, 363, 367, 6],⟨areaIndex (2,3,7),true,(30839/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 10, 361, 364, 183, 168],⟨areaIndex (2,4,7),true,(171377/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(171377/1000000)⟩, ⟨areaIndex (2,3,7),true,(30839/250000)⟩, ⟨areaIndex (0,5,8),true,(88319/500000)⟩,
   ⟨areaIndex (3,4,7),true,(153957/1000000)⟩, ⟨areaIndex (0,7,8),true,(142869/1000000)⟩, ⟨areaIndex (1,2,7),true,(124913/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(76987/500000)⟩, ⟨areaIndex (2,5,8),false,(251609/500000)⟩, ⟨areaIndex (2,3,8),true,(4723/20000)⟩,
   ⟨areaIndex (1,7,8),true,(1772/15625)⟩, ⟨areaIndex (3,7,9),true,(13859/100000)⟩, ⟨areaIndex (5,7,8),true,(13187/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 11, 362, 365, 26, 14, 6],⟨areaIndex (4,7,9),true,(51367/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[338, 356, 358, 360, 37, 29, 390],⟨areaIndex (0,1,8),true,(74161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[339, 357, 359, 361, 19, 389, 15],⟨areaIndex (0,2,8),true,(401421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[340, 358, 360, 362, 13, 2, 356],⟨areaIndex (7,8,9),true,(1857/15625)⟩⟩,
   .regular ⟨.polynomial 26,[388, 383, 14],⟨areaIndex (0,3,9),true,(32459/100000)⟩⟩, .regular ⟨.polynomial 0,[386, 7, 360],⟨areaIndex (0,4,5),true,(181319/500000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 385, 5],⟨areaIndex (0,4,9),true,(502057/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 16, 369],⟨areaIndex (1,2,8),true,(331321/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[382, 381, 11],⟨areaIndex (1,3,4),true,(339957/1000000)⟩⟩, .regular ⟨.polynomial 28,[374, 371, 20],⟨areaIndex (2,5,8),true,(31787/100000)⟩⟩,
   .regular ⟨.polynomial 47,[365, 16, 28],⟨areaIndex (4,5,9),true,(85533/200000)⟩⟩, .regular ⟨.polynomial 30,[398, 376, 24, 11, 23],⟨areaIndex (0,2,7),true,(5681/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(5681/40000)⟩, ⟨areaIndex (4,5,9),true,(85533/200000)⟩, ⟨areaIndex (2,5,8),true,(31787/100000)⟩,
   ⟨areaIndex (1,3,4),true,(339957/1000000)⟩, ⟨areaIndex (1,2,8),true,(331321/1000000)⟩, ⟨areaIndex (0,4,9),true,(502057/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(181319/500000)⟩, ⟨areaIndex (0,3,9),true,(32459/100000)⟩, ⟨areaIndex (7,8,9),true,(1857/15625)⟩,
   ⟨areaIndex (0,2,8),true,(401421/1000000)⟩, ⟨areaIndex (0,1,8),true,(74161/500000)⟩, ⟨areaIndex (4,7,9),true,(51367/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[35, 88, 379, 196, 324],⟨areaIndex (2,4,9),true,(39391/250000)⟩⟩, .regular ⟨.polynomial 4,[400, 374, 7, 36, 25],⟨areaIndex (0,3,4),true,(272749/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[395, 3, 7, 369, 362],⟨areaIndex (4,8,9),true,(154051/1000000)⟩⟩, .regular ⟨.polynomial 33,[199, 373, 2, 376, 71],⟨areaIndex (2,3,4),true,(31513/200000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 371, 10, 6, 28],⟨areaIndex (0,5,8),true,(88417/500000)⟩⟩, .regular ⟨.polynomial 35,[201, 61, 11, 22, 30, 390, 367],⟨areaIndex (1,5,7),true,(188841/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[376, 23, 5, 392, 385, 391, 168],⟨areaIndex (1,7,9),true,(59701/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 384, 22, 32, 403, 203, 331],⟨areaIndex (0,4,7),true,(12739/62500)⟩⟩,
   .regular ⟨.polynomial 39,[378, 10, 7, 377, 387, 375, 170],⟨areaIndex (5,8,9),true,(180763/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 405, 22],⟨areaIndex (0,2,3),true,(358381/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[403, 5, 377],⟨areaIndex (0,4,5),true,(181417/500000)⟩⟩, .regular ⟨.polynomial 42,[3, 402, 22],⟨areaIndex (0,4,9),true,(125573/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(125573/250000)⟩, ⟨areaIndex (0,4,5),true,(181417/500000)⟩, ⟨areaIndex (0,2,3),true,(358381/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(180763/1000000)⟩, ⟨areaIndex (0,4,7),true,(12739/62500)⟩, ⟨areaIndex (1,7,9),true,(59701/500000)⟩,
   ⟨areaIndex (1,5,7),true,(188841/1000000)⟩, ⟨areaIndex (0,5,8),true,(88417/500000)⟩, ⟨areaIndex (2,3,4),true,(31513/200000)⟩,
   ⟨areaIndex (4,8,9),true,(154051/1000000)⟩, ⟨areaIndex (0,3,4),true,(272749/1000000)⟩, ⟨areaIndex (2,4,9),true,(39391/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[379, 9, 3],⟨areaIndex (4,5,9),true,(213907/500000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (0,2,5),true,(181417/500000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (2,4,5),false,(168487/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[378, 28, 411, 15, 10, 17, 384],⟨areaIndex (5,7,8),true,(131973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[378, 28, 8, 16, 23, 395, 386],⟨areaIndex (3,7,9),true,(6931/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[377, 384, 12, 410, 73, 402, 11],⟨areaIndex (1,7,8),true,(28361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[378, 385, 13, 411, 8, 14, 399],⟨areaIndex (2,3,8),true,(1181/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[379, 386, 14, 412, 5, 4],⟨areaIndex (2,5,8),false,(25157/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[380, 387, 15, 413, 8, 7],⟨areaIndex (4,8,9),true,(77057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[339, 29, 412, 37, 424, 25, 410],⟨areaIndex (1,2,7),true,(124927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[379, 34, 407, 0, 32, 31, 415],⟨areaIndex (0,7,8),true,(28589/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[376, 388, 16, 17, 26, 396, 393],⟨areaIndex (3,4,7),true,(153961/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(153961/1000000)⟩, ⟨areaIndex (0,7,8),true,(28589/200000)⟩, ⟨areaIndex (1,2,7),true,(124927/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(77057/500000)⟩, ⟨areaIndex (2,5,8),false,(25157/50000)⟩, ⟨areaIndex (2,3,8),true,(1181/5000)⟩,
   ⟨areaIndex (1,7,8),true,(28361/250000)⟩, ⟨areaIndex (3,7,9),true,(6931/50000)⟩, ⟨areaIndex (5,7,8),true,(131973/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(168487/200000)⟩, ⟨areaIndex (0,2,5),true,(181417/500000)⟩, ⟨areaIndex (4,5,9),true,(213907/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 391, 26, 205, 10, 13],⟨areaIndex (0,5,8),true,(553/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 9, 399, 402, 406, 6],⟨areaIndex (2,3,7),true,(24677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 10, 400, 403, 222, 207],⟨areaIndex (2,4,7),true,(42851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 11, 401, 404, 26, 14, 6],⟨areaIndex (4,7,9),true,(205609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[377, 395, 397, 399, 11, 0, 393],⟨areaIndex (7,8,9),true,(29719/250000)⟩⟩, .regular ⟨.polynomial 26,[425, 420, 12],⟨areaIndex (0,3,9),true,(16231/50000)⟩⟩,
   .regular ⟨.polynomial 0,[423, 5, 397],⟨areaIndex (0,4,5),true,(4537/12500)⟩⟩, .regular ⟨.polynomial 46,[9, 13, 405],⟨areaIndex (1,2,8),true,(331371/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[409, 406, 16],⟨areaIndex (2,5,8),true,(317973/1000000)⟩⟩, .regular ⟨.polynomial 30,[432, 410, 19, 6, 18],⟨areaIndex (0,2,7),true,(142131/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[433, 407, 3, 30, 19],⟨areaIndex (0,3,4),true,(68203/250000)⟩⟩, .regular ⟨.polynomial 34,[21, 402, 4, 2, 20],⟨areaIndex (0,5,8),true,(44263/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(44263/250000)⟩, ⟨areaIndex (0,3,4),true,(68203/250000)⟩, ⟨areaIndex (0,2,7),true,(142131/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(317973/1000000)⟩, ⟨areaIndex (1,2,8),true,(331371/1000000)⟩, ⟨areaIndex (0,4,5),true,(4537/12500)⟩,
   ⟨areaIndex (0,3,9),true,(16231/50000)⟩, ⟨areaIndex (7,8,9),true,(29719/250000)⟩, ⟨areaIndex (4,7,9),true,(205609/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(42851/250000)⟩, ⟨areaIndex (2,3,7),true,(24677/200000)⟩, ⟨areaIndex (0,5,8),true,(553/3125)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 35,[232, 92, 5, 14, 22, 421, 398],⟨areaIndex (1,5,7),true,(94471/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 414, 13, 23, 433, 233, 361],⟨areaIndex (0,4,7),true,(203933/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 434, 12],⟨areaIndex (0,2,3),true,(89629/250000)⟩⟩, .regular ⟨.polynomial 12,[432, 3, 406],⟨areaIndex (0,4,5),true,(90763/250000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (0,2,5),true,(90763/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[404, 15, 437, 7, 5, 8, 410],⟨areaIndex (5,7,8),true,(66011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[404, 15, 4, 8, 12, 421, 412],⟨areaIndex (3,7,9),true,(138633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[403, 410, 7, 436, 99, 428, 6],⟨areaIndex (1,7,8),true,(113461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[404, 411, 8, 437, 5, 40, 425],⟨areaIndex (2,3,8),true,(118111/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[405, 412, 9, 438, 4, 30],⟨areaIndex (2,5,8),false,(503103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[364, 17, 437, 23, 449, 14, 435],⟨areaIndex (1,2,7),true,(62467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[32, 414, 14, 228, 6, 7],⟨areaIndex (0,5,8),true,(177111/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(177111/1000000)⟩, ⟨areaIndex (1,2,7),true,(62467/500000)⟩, ⟨areaIndex (2,5,8),false,(503103/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(118111/500000)⟩, ⟨areaIndex (1,7,8),true,(113461/1000000)⟩, ⟨areaIndex (3,7,9),true,(138633/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(66011/500000)⟩, ⟨areaIndex (0,2,5),true,(90763/250000)⟩, ⟨areaIndex (0,4,5),true,(90763/250000)⟩,
   ⟨areaIndex (0,2,3),true,(89629/250000)⟩, ⟨areaIndex (0,4,7),true,(203933/1000000)⟩, ⟨areaIndex (1,5,7),true,(94471/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 6, 422, 425, 429, 3],⟨areaIndex (2,3,7),true,(61699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 7, 423, 426, 245, 230],⟨areaIndex (2,4,7),true,(21427/125000)⟩⟩,
   .regular ⟨.polynomial 26,[446, 441, 7],⟨areaIndex (0,3,9),true,(324633/1000000)⟩⟩, .regular ⟨.polynomial 0,[444, 3, 418],⟨areaIndex (0,4,5),true,(363111/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 437, 2],⟨areaIndex (1,2,4),true,(7787/20000)⟩⟩, .regular ⟨.polynomial 46,[6, 9, 427],⟨areaIndex (1,2,8),true,(66279/200000)⟩⟩,
   .regular ⟨.polynomial 28,[431, 428, 12],⟨areaIndex (2,5,8),true,(159011/500000)⟩⟩, .regular ⟨.polynomial 30,[454, 432, 14, 5, 40],⟨areaIndex (0,2,7),true,(142181/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 423, 4, 1, 41],⟨areaIndex (0,5,8),true,(88577/500000)⟩⟩, .regular ⟨.polynomial 35,[253, 113, 5, 10, 16, 442, 419],⟨areaIndex (1,5,7),true,(18899/100000)⟩⟩,
   .regular ⟨.polynomial 12,[451, 1, 425],⟨areaIndex (0,4,5),true,(181577/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (0,2,5),true,(181577/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(181577/500000)⟩, ⟨areaIndex (0,4,5),true,(181577/500000)⟩, ⟨areaIndex (1,5,7),true,(18899/100000)⟩,
   ⟨areaIndex (0,5,8),true,(88577/500000)⟩, ⟨areaIndex (0,2,7),true,(142181/1000000)⟩, ⟨areaIndex (2,5,8),true,(159011/500000)⟩,
   ⟨areaIndex (1,2,8),true,(66279/200000)⟩, ⟨areaIndex (1,2,4),true,(7787/20000)⟩, ⟨areaIndex (0,4,5),true,(363111/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(324633/1000000)⟩, ⟨areaIndex (2,4,7),true,(21427/125000)⟩, ⟨areaIndex (2,3,7),true,(61699/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[423, 11, 456, 4, 1, 256, 433],⟨areaIndex (4,5,7),true,(341647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[424, 12, 457, 5, 4, 6, 430],⟨areaIndex (5,7,8),true,(33011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[422, 429, 5, 455, 118, 447, 4],⟨areaIndex (1,7,8),true,(113469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[423, 430, 6, 456, 3, 48],⟨areaIndex (2,5,8),false,(503087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 2, 438, 441, 260, 245],⟨areaIndex (2,4,7),true,(85711/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(85711/500000)⟩, ⟨areaIndex (2,5,8),false,(503087/1000000)⟩, ⟨areaIndex (1,7,8),true,(113469/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(33011/250000)⟩, ⟨areaIndex (4,5,7),true,(341647/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(181577/500000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(324633/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(7787/20000)⟩, ⟨areaIndex (1,2,8),true,(66279/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(113469/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(85711/500000)⟩, ⟨areaIndex (2,4,8),true,(43953/200000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(341647/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphlStage0
