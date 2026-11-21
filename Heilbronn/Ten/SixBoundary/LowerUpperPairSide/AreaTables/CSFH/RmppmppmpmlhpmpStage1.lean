module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((61999/500000),(189317/1000000)), ((26541/250000),(376897/1000000)), ((158447/200000),(855729/1000000)), ((141259/200000),(451167/500000)), ((158447/200000),(855729/1000000)), ((934681/1000000),(1)), ((23867/200000),(25447/100000)), ((594787/1000000),(751937/1000000)), ((601581/1000000),(381449/500000)), ((149223/500000),(97851/200000)), ((679461/2000000),(492863/1000000)), ((689239/1000000),(43691/50000)), ((954689/1000000),(1)), ((64847/250000),(455669/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false, Bracket.fact (6,7,9) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,8) false, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(265927199769/1000000000000)⟩, ⟨areaIndex (2,8,9),false,(775482970621/2000000000000)⟩, ⟨areaIndex (2,5,9),false,(113752386043/200000000000)⟩,
   ⟨areaIndex (2,4,8),false,(1031997/2000000)⟩, ⟨areaIndex (2,4,6),false,(368197/500000)⟩, ⟨areaIndex (2,4,5),false,(855729/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(149913/200000)⟩, ⟨areaIndex (0,8,9),false,(140765177521/200000000000)⟩, ⟨areaIndex (0,6,9),false,(12235644687/20000000000)⟩,
   ⟨areaIndex (0,5,9),false,(438001/500000)⟩, ⟨areaIndex (0,5,8),false,(215874486863/500000000000)⟩, ⟨areaIndex (0,4,9),false,(15374826067/20000000000)⟩,
   ⟨areaIndex (0,3,5),false,(438001/500000)⟩, ⟨areaIndex (0,2,5),false,(374810157729/500000000000)⟩, ⟨areaIndex (0,2,3),false,(799466324393/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(165081262897/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(333020986817/1000000000000)⟩, ⟨areaIndex (4,5,9),true,(86247613957/200000000000)⟩,
   ⟨areaIndex (4,5,7),true,(392176736449/1000000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(74843/250000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(158447/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(144271/1000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(747421528351/1000000000000)⟩,
   ⟨areaIndex (1,2,9),true,(13466711643/125000000000)⟩, ⟨areaIndex (1,2,6),true,(123518821503/500000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(16759782521/100000000000)⟩, ⟨areaIndex (0,5,9),true,(177897702949/250000000000)⟩,
   ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(546025011979/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(28205027909/125000000000)⟩, ⟨areaIndex (0,2,8),true,(920744929477/2000000000000)⟩,
   ⟨areaIndex (0,2,6),true,(68763933929/200000000000)⟩, ⟨areaIndex (0,2,5),true,(29525172427/50000000000)⟩, ⟨areaIndex (0,2,4),true,(158447/200000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (265927199769/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (775482970621/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (113752386043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1031997/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,6) true false
      [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((1),[2])] (368197/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (855729/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (149913/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (140765177521/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (12235644687/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (438001/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (215874486863/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (15374826067/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (438001/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (374810157729/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (799466324393/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (165081262897/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,6,9) true true
      [((-1),[6, 13]), ((1),[6]), ((1),[4, 13]), ((1),[7, 12]), ((-1),[4, 7]), ((-1),[12])] (333020986817/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (86247613957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (392176736449/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (74843/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (158447/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (144271/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (747421528351/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (13466711643/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,6) true true
      [((-1),[2, 7]), ((1),[1, 7])] (123518821503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,6,7) false true
      [((1),[6, 9]), ((-1),[0, 6]), ((-1),[7, 8]), ((1),[0, 8])] (16759782521/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (177897702949/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (546025011979/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (28205027909/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (920744929477/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,6) true true
      [((-1),[2, 7]), ((1),[0, 2]), ((-1),[0, 6])] (68763933929/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (29525172427/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (158447/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,6,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,2,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,6,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,2,6,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,4,6⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,6,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 5 6 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 6 0 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 0 5 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 8 0 6 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 8 0 2 4 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 2 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 2 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 2 4 5 6

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,6,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,7,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,5,8) 6

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (0,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨9,0,6,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 5 0 6 7 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 9 0 2 5 6

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,1,2,5)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,2,5,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,4,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,7,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,5,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,6,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨0,2,5,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,6,7,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 6 8 0 2 5 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[43, 41, 17],⟨areaIndex (0,6,9),true,(353597/1000000)⟩⟩, .regular ⟨.polynomial 1,[41, 38, 32],⟨areaIndex (1,2,5),true,(433037/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 37, 51, 38, 16],⟨areaIndex (2,4,9),true,(132877/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 32, 53, 36, 6],⟨areaIndex (0,2,7),true,(225761/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 34, 1, 35, 8],⟨areaIndex (2,5,9),true,(316937/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 0, 49, 36, 18],⟨areaIndex (5,6,9),true,(63801/500000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 31, 51, 32, 18],⟨areaIndex (4,5,8),true,(103297/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 38, 44, 41, 13],⟨areaIndex (4,5,6),true,(47757/250000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 26, 52, 35, 10],⟨areaIndex (0,8,9),true,(192979/500000)⟩⟩, .regular ⟨.polynomial 9,[56, 26, 50, 31, 17],⟨areaIndex (4,7,9),true,(33407/250000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 7, 27, 44, 4, 43, 14],⟨areaIndex (5,7,9),true,(33237/250000)⟩⟩, .regular ⟨.polynomial 11,[56, 41, 29, 62, 2, 42, 20],⟨areaIndex (2,6,8),true,(33267/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(33267/200000)⟩, ⟨areaIndex (5,7,9),true,(33237/250000)⟩, ⟨areaIndex (4,7,9),true,(33407/250000)⟩,
   ⟨areaIndex (0,8,9),true,(192979/500000)⟩, ⟨areaIndex (4,5,6),true,(47757/250000)⟩, ⟨areaIndex (4,5,8),true,(103297/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(63801/500000)⟩, ⟨areaIndex (2,5,9),true,(316937/1000000)⟩, ⟨areaIndex (0,2,7),true,(225761/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(132877/1000000)⟩, ⟨areaIndex (1,2,5),true,(433037/1000000)⟩, ⟨areaIndex (0,6,9),true,(353597/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 40, 30, 8, 56, 41, 19],⟨areaIndex (2,5,7),true,(80361/500000)⟩⟩, .regular ⟨.polynomial 13,[30, 63, 54, 1, 12, 42, 14],⟨areaIndex (0,6,7),true,(117563/500000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 32, 11, 59, 63, 7, 25],⟨areaIndex (2,5,8),true,(174387/1000000)⟩⟩, .regular ⟨.polynomial 15,[48, 33, 44, 38, 47, 4, 17],⟨areaIndex (4,7,8),true,(155697/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 35, 64, 45, 68, 0, 21],⟨areaIndex (0,7,8),true,(268963/1000000)⟩⟩, .regular ⟨.polynomial 17,[51, 34, 9, 45, 48, 7, 21],⟨areaIndex (5,7,9),true,(141053/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[27, 59, 0],⟨areaIndex (0,5,7),false,(641949/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 60, 36],⟨areaIndex (0,6,9),true,(210563/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 61, 36],⟨areaIndex (0,8,9),true,(454963/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 49, 3],⟨areaIndex (2,5,9),true,(15791/40000)⟩⟩,
   .regular ⟨.polynomial 22,[70],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 23,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (2,5,9),true,(15791/40000)⟩,
   ⟨areaIndex (0,8,9),true,(454963/1000000)⟩, ⟨areaIndex (0,6,9),true,(210563/500000)⟩, ⟨areaIndex (0,5,7),false,(641949/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(141053/1000000)⟩, ⟨areaIndex (0,7,8),true,(268963/1000000)⟩, ⟨areaIndex (4,7,8),true,(155697/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(174387/1000000)⟩, ⟨areaIndex (0,6,7),true,(117563/500000)⟩, ⟨areaIndex (2,5,7),true,(80361/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,5,9, true⟩,[37, 55, 70, 75, 68, 2],⟨areaIndex (5,6,9),true,(68629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[38, 56, 71, 76, 4, 52, 43],⟨areaIndex (6,8,9),true,(160981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[35, 1, 6, 72, 3, 75],⟨areaIndex (0,2,6),true,(71517/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[36, 2, 7, 73, 82, 25, 66],⟨areaIndex (1,2,6),true,(16127/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,2,5, false⟩,[36, 45, 69, 14, 5, 59, 30],⟨areaIndex (2,5,7),false,(138103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[37, 46, 70, 15, 74, 49, 47],⟨areaIndex (5,7,8),true,(60637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[38, 47, 71, 16, 9, 4],⟨areaIndex (7,8,9),true,(1463/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,0,2, true⟩,[37, 62, 68, 3, 86, 44],⟨areaIndex (0,2,6),false,(138017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,0,5, true⟩,[38, 63, 69, 4, 86, 9],⟨areaIndex (0,5,6),true,(24411/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[36, 17, 62, 66, 67, 18],⟨areaIndex (2,5,7),true,(174217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[37, 18, 63, 67, 39, 34],⟨areaIndex (4,5,7),false,(595197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[38, 19, 64, 68, 66, 27, 55],⟨areaIndex (5,6,7),true,(110667/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(110667/1000000)⟩, ⟨areaIndex (4,5,7),false,(595197/1000000)⟩, ⟨areaIndex (2,5,7),true,(174217/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(24411/250000)⟩, ⟨areaIndex (0,2,6),false,(138017/250000)⟩, ⟨areaIndex (7,8,9),true,(1463/15625)⟩,
   ⟨areaIndex (5,7,8),true,(60637/500000)⟩, ⟨areaIndex (2,5,7),false,(138103/500000)⟩, ⟨areaIndex (1,2,6),true,(16127/62500)⟩,
   ⟨areaIndex (0,2,6),true,(71517/200000)⟩, ⟨areaIndex (6,8,9),true,(160981/1000000)⟩, ⟨areaIndex (5,6,9),true,(68629/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[37, 5, 64, 65, 13, 81, 80],⟨areaIndex (0,5,7),true,(482971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,6, true⟩,[38, 6, 65, 66, 10, 79, 17],⟨areaIndex (0,6,7),true,(235593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[3, 8, 22, 31, 72, 4],⟨areaIndex (2,5,8),true,(23957/125000)⟩⟩, .regular ⟨.polynomial 24,[6, 81, 59],⟨areaIndex (0,5,8),true,(70911/250000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 81, 57],⟨areaIndex (0,6,9),true,(421593/1000000)⟩⟩, .regular ⟨.polynomial 25,[24, 82, 10],⟨areaIndex (0,8,9),true,(91119/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 70, 24],⟨areaIndex (2,5,9),true,(40827/100000)⟩⟩, .regular ⟨.polynomial 27,[20, 2, 92, 10, 52],⟨areaIndex (0,2,6),true,(22447/62500)⟩⟩,
   .regular ⟨.polynomial 28,[97, 10, 21, 77, 49],⟨areaIndex (0,2,7),true,(236713/1000000)⟩⟩, .regular ⟨.polynomial 29,[79, 74, 78, 6, 48],⟨areaIndex (2,5,7),true,(177329/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 16, 6, 0, 27],⟨areaIndex (2,5,8),true,(209459/1000000)⟩⟩, .regular ⟨.polynomial 31,[80, 17, 76, 71, 18],⟨areaIndex (4,7,8),true,(172881/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(172881/1000000)⟩, ⟨areaIndex (2,5,8),true,(209459/1000000)⟩, ⟨areaIndex (2,5,7),true,(177329/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(236713/1000000)⟩, ⟨areaIndex (0,2,6),true,(22447/62500)⟩, ⟨areaIndex (2,5,9),true,(40827/100000)⟩,
   ⟨areaIndex (0,8,9),true,(91119/200000)⟩, ⟨areaIndex (0,6,9),true,(421593/1000000)⟩, ⟨areaIndex (0,5,8),true,(70911/250000)⟩,
   ⟨areaIndex (2,5,8),true,(23957/125000)⟩, ⟨areaIndex (0,6,7),true,(235593/1000000)⟩, ⟨areaIndex (0,5,7),true,(482971/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[89, 22, 6, 65, 56],⟨areaIndex (7,8,9),true,(2929/31250)⟩⟩, .regular ⟨.polynomial 33,[66, 26, 90, 80, 8, 3, 51],⟨areaIndex (0,6,7),true,(260129/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[103, 20, 98, 79, 27, 2, 55],⟨areaIndex (0,7,8),true,(163953/500000)⟩⟩, .regular ⟨.polynomial 34,[28, 68, 82, 92, 18, 79, 19],⟨areaIndex (5,7,9),true,(4657/31250)⟩⟩,
   .regular ⟨.polynomial 35,[107, 67, 29],⟨areaIndex (1,2,5),true,(456837/1000000)⟩⟩, .regular ⟨.polynomial 36,[30, 62, 10],⟨areaIndex (0,2,9),true,(56567/250000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 95, 2],⟨areaIndex (0,5,7),false,(316989/500000)⟩⟩, .regular ⟨.polynomial 18,[18, 96, 3],⟨areaIndex (0,5,9),true,(144999/200000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 97, 73],⟨areaIndex (0,6,9),true,(446129/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 98, 8],⟨areaIndex (0,8,9),true,(257317/500000)⟩⟩,
   .regular ⟨.polynomial 37,[91, 87, 10],⟨areaIndex (2,4,8),true,(358881/1000000)⟩⟩, .regular ⟨.polynomial 38,[88, 87, 10],⟨areaIndex (2,8,9),true,(17483/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(17483/62500)⟩, ⟨areaIndex (2,4,8),true,(358881/1000000)⟩, ⟨areaIndex (0,8,9),true,(257317/500000)⟩,
   ⟨areaIndex (0,6,9),true,(446129/1000000)⟩, ⟨areaIndex (0,5,9),true,(144999/200000)⟩, ⟨areaIndex (0,5,7),false,(316989/500000)⟩,
   ⟨areaIndex (0,2,9),true,(56567/250000)⟩, ⟨areaIndex (1,2,5),true,(456837/1000000)⟩, ⟨areaIndex (5,7,9),true,(4657/31250)⟩,
   ⟨areaIndex (0,7,8),true,(163953/500000)⟩, ⟨areaIndex (0,6,7),true,(260129/1000000)⟩, ⟨areaIndex (7,8,9),true,(2929/31250)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[73, 91, 27, 16, 9, 89, 30],⟨areaIndex (6,7,8),true,(135689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[74, 92, 28, 17, 3, 1, 79],⟨areaIndex (6,8,9),true,(169631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 6,5,9, true⟩,[7, 26, 12, 29, 6, 10],⟨areaIndex (5,6,9),true,(149507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,2,7, false⟩,[73, 83, 105, 30, 18, 17, 92],⟨areaIndex (2,6,7),true,(3553/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[73, 1, 7, 31, 41, 10],⟨areaIndex (0,2,6),true,(18933/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[74, 2, 8, 32, 120, 12, 104],⟨areaIndex (1,2,6),true,(4374/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[74, 83, 107, 16, 26, 86, 84],⟨areaIndex (5,7,8),true,(6099/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[75, 84, 108, 17, 9, 5],⟨areaIndex (7,8,9),true,(52009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[71, 20, 97, 101, 102, 21],⟨areaIndex (2,5,7),true,(90269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[70, 1, 97, 98, 46, 29, 13],⟨areaIndex (0,5,7),true,(249793/500000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 111, 18],⟨areaIndex (0,5,9),true,(74161/100000)⟩⟩, .regular ⟨.polynomial 25,[20, 112, 3],⟨areaIndex (0,8,9),true,(131231/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(131231/250000)⟩, ⟨areaIndex (0,5,9),true,(74161/100000)⟩, ⟨areaIndex (0,5,7),true,(249793/500000)⟩,
   ⟨areaIndex (2,5,7),true,(90269/500000)⟩, ⟨areaIndex (7,8,9),true,(52009/500000)⟩, ⟨areaIndex (5,7,8),true,(6099/50000)⟩,
   ⟨areaIndex (1,2,6),true,(4374/15625)⟩, ⟨areaIndex (0,2,6),true,(18933/50000)⟩, ⟨areaIndex (2,6,7),true,(3553/25000)⟩,
   ⟨areaIndex (5,6,9),true,(149507/1000000)⟩, ⟨areaIndex (6,8,9),true,(169631/1000000)⟩, ⟨areaIndex (6,7,8),true,(135689/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[6, 109, 103],⟨areaIndex (1,2,5),true,(29121/62500)⟩⟩, .regular ⟨.polynomial 26,[4, 101, 21],⟨areaIndex (2,5,9),true,(211281/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 102, 91],⟨areaIndex (2,6,9),true,(8203/25000)⟩⟩, .regular ⟨.polynomial 41,[52, 3, 21, 35, 84],⟨areaIndex (0,2,8),true,(489127/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[129, 7, 53, 109, 81],⟨areaIndex (0,2,7),true,(48513/200000)⟩⟩, .regular ⟨.polynomial 30,[54, 10, 37, 8, 22],⟨areaIndex (2,5,8),true,(214301/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[45, 26, 7, 42, 23],⟨areaIndex (5,6,9),true,(152407/1000000)⟩⟩, .regular ⟨.polynomial 32,[120, 17, 7, 96, 87],⟨areaIndex (7,8,9),true,(52791/500000)⟩⟩,
   .regular ⟨.polynomial 11,[40, 5, 98, 15, 8, 111, 89],⟨areaIndex (2,6,8),true,(202171/1000000)⟩⟩, .regular ⟨.polynomial 13,[98, 5, 122, 0, 24, 110, 82],⟨areaIndex (0,6,7),true,(68203/250000)⟩⟩,
   .regular ⟨.polynomial 15,[115, 100, 111, 105, 23, 30, 84],⟨areaIndex (4,7,8),true,(179751/1000000)⟩⟩, .regular ⟨.polynomial 43,[60, 22, 14, 125, 6, 103, 28],⟨areaIndex (2,6,8),true,(210601/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(210601/1000000)⟩, ⟨areaIndex (4,7,8),true,(179751/1000000)⟩, ⟨areaIndex (0,6,7),true,(68203/250000)⟩,
   ⟨areaIndex (2,6,8),true,(202171/1000000)⟩, ⟨areaIndex (7,8,9),true,(52791/500000)⟩, ⟨areaIndex (5,6,9),true,(152407/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(214301/1000000)⟩, ⟨areaIndex (0,2,7),true,(48513/200000)⟩, ⟨areaIndex (0,2,8),true,(489127/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(8203/25000)⟩, ⟨areaIndex (2,5,9),true,(211281/500000)⟩, ⟨areaIndex (1,2,5),true,(29121/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[137, 17, 132, 113, 61, 1, 89],⟨areaIndex (0,7,8),true,(334131/1000000)⟩⟩, .regular ⟨.polynomial 36,[62, 94, 11],⟨areaIndex (0,2,9),true,(3007/12500)⟩⟩,
   .regular ⟨.polynomial 19,[4, 127, 103],⟨areaIndex (0,6,9),true,(114703/250000)⟩⟩, .regular ⟨.polynomial 20,[2, 128, 7],⟨areaIndex (0,8,9),true,(532713/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[121, 117, 5],⟨areaIndex (2,4,8),true,(365751/1000000)⟩⟩, .regular ⟨.polynomial 38,[118, 117, 9],⟨areaIndex (2,8,9),true,(145791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[103, 121, 57, 25, 5, 119, 23],⟨areaIndex (6,7,8),true,(68777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[104, 122, 58, 26, 3, 1, 109],⟨areaIndex (6,8,9),true,(86709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[101, 13, 5, 59, 69, 6],⟨areaIndex (0,2,6),true,(390301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[102, 14, 6, 60, 148, 20, 132],⟨areaIndex (1,2,6),true,(28997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[102, 111, 135, 12, 6, 2],⟨areaIndex (7,8,9),true,(53671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[98, 12, 124, 128, 129, 17],⟨areaIndex (2,5,7),true,(181411/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(181411/1000000)⟩, ⟨areaIndex (7,8,9),true,(53671/500000)⟩, ⟨areaIndex (1,2,6),true,(28997/100000)⟩,
   ⟨areaIndex (0,2,6),true,(390301/1000000)⟩, ⟨areaIndex (6,8,9),true,(86709/500000)⟩, ⟨areaIndex (6,7,8),true,(68777/500000)⟩,
   ⟨areaIndex (2,8,9),true,(145791/500000)⟩, ⟨areaIndex (2,4,8),true,(365751/1000000)⟩, ⟨areaIndex (0,8,9),true,(532713/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(114703/250000)⟩, ⟨areaIndex (0,2,9),true,(3007/12500)⟩, ⟨areaIndex (0,7,8),true,(334131/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[97, 1, 124, 125, 73, 56, 25],⟨areaIndex (0,5,7),true,(507089/1000000)⟩⟩, .regular ⟨.polynomial 39,[0, 138, 45],⟨areaIndex (0,5,9),true,(749113/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 139, 3],⟨areaIndex (0,8,9),true,(534473/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 136, 130],⟨areaIndex (1,2,5),true,(47597/100000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 128, 48],⟨areaIndex (2,5,9),true,(84687/200000)⟩⟩, .regular ⟨.polynomial 41,[78, 2, 15, 61, 110],⟨areaIndex (0,2,8),true,(12533/25000)⟩⟩,
   .regular ⟨.polynomial 28,[155, 6, 79, 135, 107],⟨areaIndex (0,2,7),true,(243373/1000000)⟩⟩, .regular ⟨.polynomial 30,[80, 36, 63, 7, 48],⟨areaIndex (2,5,8),true,(53673/250000)⟩⟩,
   .regular ⟨.polynomial 42,[71, 52, 6, 68, 49],⟨areaIndex (5,6,9),true,(153717/1000000)⟩⟩, .regular ⟨.polynomial 32,[146, 13, 6, 122, 113],⟨areaIndex (7,8,9),true,(107609/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[123, 4, 147, 22, 19, 135, 107],⟨areaIndex (0,6,7),true,(351/1250)⟩⟩, .regular ⟨.polynomial 15,[140, 125, 136, 130, 18, 55, 109],⟨areaIndex (4,7,8),true,(181551/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(181551/1000000)⟩, ⟨areaIndex (0,6,7),true,(351/1250)⟩, ⟨areaIndex (7,8,9),true,(107609/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(153717/1000000)⟩, ⟨areaIndex (2,5,8),true,(53673/250000)⟩, ⟨areaIndex (0,2,7),true,(243373/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(12533/25000)⟩, ⟨areaIndex (2,5,9),true,(84687/200000)⟩, ⟨areaIndex (1,2,5),true,(47597/100000)⟩,
   ⟨areaIndex (0,8,9),true,(534473/1000000)⟩, ⟨areaIndex (0,5,9),true,(749113/1000000)⟩, ⟨areaIndex (0,5,7),true,(507089/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[85, 17, 12, 150, 5, 128, 53],⟨areaIndex (2,6,8),true,(212889/1000000)⟩⟩, .regular ⟨.polynomial 16,[162, 42, 157, 138, 86, 1, 114],⟨areaIndex (0,7,8),true,(335591/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[87, 119, 9],⟨areaIndex (0,2,9),true,(241433/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 152, 128],⟨areaIndex (0,6,9),true,(1167/2500)⟩⟩,
   .regular ⟨.polynomial 20,[2, 153, 6],⟨areaIndex (0,8,9),true,(2681/5000)⟩⟩, .regular ⟨.polynomial 37,[146, 142, 5],⟨areaIndex (2,4,8),true,(367551/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[143, 142, 8],⟨areaIndex (2,8,9),true,(293609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[128, 146, 82, 22, 5, 144, 48],⟨areaIndex (6,7,8),true,(27637/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[129, 147, 83, 23, 3, 1, 134],⟨areaIndex (6,8,9),true,(34823/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[126, 12, 5, 84, 94, 6],⟨areaIndex (0,2,6),true,(396727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[127, 13, 6, 85, 173, 18, 157],⟨areaIndex (1,2,6),true,(298717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[127, 136, 160, 12, 6, 2],⟨areaIndex (7,8,9),true,(53989/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(53989/500000)⟩, ⟨areaIndex (1,2,6),true,(298717/1000000)⟩, ⟨areaIndex (0,2,6),true,(396727/1000000)⟩,
   ⟨areaIndex (6,8,9),true,(34823/200000)⟩, ⟨areaIndex (6,7,8),true,(27637/200000)⟩, ⟨areaIndex (2,8,9),true,(293609/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(367551/1000000)⟩, ⟨areaIndex (0,8,9),true,(2681/5000)⟩, ⟨areaIndex (0,6,9),true,(1167/2500)⟩,
   ⟨areaIndex (0,2,9),true,(241433/1000000)⟩, ⟨areaIndex (0,7,8),true,(335591/1000000)⟩, ⟨areaIndex (2,6,8),true,(212889/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[123, 12, 149, 153, 154, 16],⟨areaIndex (2,5,7),true,(181481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[122, 1, 149, 150, 98, 81, 23],⟨areaIndex (0,5,7),true,(254781/500000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 163, 70],⟨areaIndex (0,5,9),true,(375793/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 164, 3],⟨areaIndex (0,8,9),true,(536569/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 161, 155],⟨areaIndex (1,2,5),true,(484717/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 153, 73],⟨areaIndex (2,5,9),true,(84701/200000)⟩⟩,
   .regular ⟨.polynomial 41,[103, 2, 15, 86, 135],⟨areaIndex (0,2,8),true,(503263/1000000)⟩⟩, .regular ⟨.polynomial 28,[180, 6, 104, 160, 132],⟨areaIndex (0,2,7),true,(121719/500000)⟩⟩,
   .regular ⟨.polynomial 30,[105, 61, 88, 7, 73],⟨areaIndex (2,5,8),true,(214723/1000000)⟩⟩, .regular ⟨.polynomial 42,[96, 77, 6, 93, 74],⟨areaIndex (5,6,9),true,(38537/250000)⟩⟩,
   .regular ⟨.polynomial 32,[171, 13, 6, 147, 138],⟨areaIndex (7,8,9),true,(54017/500000)⟩⟩, .regular ⟨.polynomial 13,[148, 4, 172, 22, 19, 160, 132],⟨areaIndex (0,6,7),true,(283731/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(283731/1000000)⟩, ⟨areaIndex (7,8,9),true,(54017/500000)⟩, ⟨areaIndex (5,6,9),true,(38537/250000)⟩,
   ⟨areaIndex (2,5,8),true,(214723/1000000)⟩, ⟨areaIndex (0,2,7),true,(121719/500000)⟩, ⟨areaIndex (0,2,8),true,(503263/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(84701/200000)⟩, ⟨areaIndex (1,2,5),true,(484717/1000000)⟩, ⟨areaIndex (0,8,9),true,(536569/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(375793/500000)⟩, ⟨areaIndex (0,5,7),true,(254781/500000)⟩, ⟨areaIndex (2,5,7),true,(181481/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[165, 150, 161, 155, 18, 80, 134],⟨areaIndex (4,7,8),true,(182023/1000000)⟩⟩, .regular ⟨.polynomial 43,[110, 17, 12, 175, 5, 153, 78],⟨areaIndex (2,6,8),true,(267/1250)⟩⟩,
   .regular ⟨.polynomial 16,[187, 67, 182, 163, 111, 1, 139],⟨areaIndex (0,7,8),true,(167987/500000)⟩⟩, .regular ⟨.polynomial 36,[112, 144, 9],⟨areaIndex (0,2,9),true,(241503/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 177, 153],⟨areaIndex (0,6,9),true,(469731/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 178, 6],⟨areaIndex (0,8,9),true,(33563/62500)⟩⟩,
   .regular ⟨.polynomial 37,[171, 167, 5],⟨areaIndex (2,4,8),true,(368023/1000000)⟩⟩, .regular ⟨.polynomial 38,[168, 167, 8],⟨areaIndex (2,8,9),true,(147017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[153, 171, 107, 22, 5, 169, 73],⟨areaIndex (6,7,8),true,(138481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[154, 172, 108, 23, 3, 1, 159],⟨areaIndex (6,8,9),true,(174271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[151, 12, 5, 109, 119, 6],⟨areaIndex (0,2,6),true,(24941/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[152, 13, 6, 110, 198, 18, 182],⟨areaIndex (1,2,6),true,(304689/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(304689/1000000)⟩, ⟨areaIndex (0,2,6),true,(24941/62500)⟩, ⟨areaIndex (6,8,9),true,(174271/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(138481/1000000)⟩, ⟨areaIndex (2,8,9),true,(147017/500000)⟩, ⟨areaIndex (2,4,8),true,(368023/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(33563/62500)⟩, ⟨areaIndex (0,6,9),true,(469731/1000000)⟩, ⟨areaIndex (0,2,9),true,(241503/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(167987/500000)⟩, ⟨areaIndex (2,6,8),true,(267/1250)⟩, ⟨areaIndex (4,7,8),true,(182023/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[152, 161, 185, 12, 6, 2],⟨areaIndex (7,8,9),true,(27031/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[148, 12, 174, 178, 179, 16],⟨areaIndex (2,5,7),true,(181487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[147, 1, 174, 175, 123, 106, 23],⟨areaIndex (0,5,7),true,(51031/100000)⟩⟩, .regular ⟨.polynomial 39,[0, 188, 95],⟨areaIndex (0,5,9),true,(376167/500000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 189, 3],⟨areaIndex (0,8,9),true,(268549/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 186, 180],⟨areaIndex (1,2,5),true,(490689/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 178, 98],⟨areaIndex (2,5,9),true,(423511/1000000)⟩⟩, .regular ⟨.polynomial 41,[128, 2, 15, 111, 160],⟨areaIndex (0,2,8),true,(100741/200000)⟩⟩,
   .regular ⟨.polynomial 28,[205, 6, 129, 185, 157],⟨areaIndex (0,2,7),true,(60861/250000)⟩⟩, .regular ⟨.polynomial 42,[120, 101, 5, 117, 98],⟨areaIndex (5,6,9),true,(154279/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[195, 12, 5, 171, 162],⟨areaIndex (7,8,9),true,(54069/500000)⟩⟩, .regular ⟨.polynomial 13,[172, 3, 196, 21, 18, 184, 156],⟨areaIndex (0,6,7),true,(284711/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(284711/1000000)⟩, ⟨areaIndex (7,8,9),true,(54069/500000)⟩, ⟨areaIndex (5,6,9),true,(154279/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(60861/250000)⟩, ⟨areaIndex (0,2,8),true,(100741/200000)⟩, ⟨areaIndex (2,5,9),true,(423511/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(490689/1000000)⟩, ⟨areaIndex (0,8,9),true,(268549/500000)⟩, ⟨areaIndex (0,5,9),true,(376167/500000)⟩,
   ⟨areaIndex (0,5,7),true,(51031/100000)⟩, ⟨areaIndex (2,5,7),true,(181487/1000000)⟩, ⟨areaIndex (7,8,9),true,(27031/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[189, 174, 185, 179, 17, 104, 158],⟨areaIndex (4,7,8),true,(182147/1000000)⟩⟩, .regular ⟨.polynomial 43,[134, 16, 11, 199, 4, 177, 102],⟨areaIndex (2,6,8),true,(106963/500000)⟩⟩,
   .regular ⟨.polynomial 16,[211, 91, 206, 187, 135, 1, 163],⟨areaIndex (0,7,8),true,(168037/500000)⟩⟩, .regular ⟨.polynomial 36,[136, 168, 8],⟨areaIndex (0,2,9),true,(241509/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 201, 177],⟨areaIndex (0,6,9),true,(470711/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 202, 6],⟨areaIndex (0,8,9),true,(134303/250000)⟩⟩,
   .regular ⟨.polynomial 37,[195, 191, 5],⟨areaIndex (2,4,8),true,(368147/1000000)⟩⟩, .regular ⟨.polynomial 38,[192, 191, 8],⟨areaIndex (2,8,9),true,(147069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[177, 195, 131, 21, 5, 193, 97],⟨areaIndex (6,7,8),true,(138583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[178, 196, 132, 22, 3, 1, 183],⟨areaIndex (6,8,9),true,(17431/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[175, 12, 5, 133, 143, 6],⟨areaIndex (0,2,6),true,(399833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[176, 13, 6, 134, 222, 17, 206],⟨areaIndex (1,2,6),true,(19271/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(19271/62500)⟩, ⟨areaIndex (0,2,6),true,(399833/1000000)⟩, ⟨areaIndex (6,8,9),true,(17431/100000)⟩,
   ⟨areaIndex (6,7,8),true,(138583/1000000)⟩, ⟨areaIndex (2,8,9),true,(147069/500000)⟩, ⟨areaIndex (2,4,8),true,(368147/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(134303/250000)⟩, ⟨areaIndex (0,6,9),true,(470711/1000000)⟩, ⟨areaIndex (0,2,9),true,(241509/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(168037/500000)⟩, ⟨areaIndex (2,6,8),true,(106963/500000)⟩, ⟨areaIndex (4,7,8),true,(182147/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[176, 185, 209, 12, 6, 2],⟨areaIndex (7,8,9),true,(108161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[170, 0, 197, 198, 146, 129, 21],⟨areaIndex (0,5,7),true,(7977/15625)⟩⟩,
   .regular ⟨.polynomial 39,[0, 211, 118],⟨areaIndex (0,5,9),true,(94069/125000)⟩⟩, .regular ⟨.polynomial 25,[12, 212, 2],⟨areaIndex (0,8,9),true,(107447/200000)⟩⟩,
   .regular ⟨.polynomial 1,[4, 209, 203],⟨areaIndex (1,2,5),true,(7724/15625)⟩⟩, .regular ⟨.polynomial 41,[150, 1, 13, 133, 182],⟨areaIndex (0,2,8),true,(100763/200000)⟩⟩,
   .regular ⟨.polynomial 42,[141, 122, 3, 138, 119],⟨areaIndex (5,6,9),true,(154317/1000000)⟩⟩, .regular ⟨.polynomial 32,[216, 9, 3, 192, 183],⟨areaIndex (7,8,9),true,(21633/200000)⟩⟩,
   .regular ⟨.polynomial 13,[193, 2, 217, 18, 15, 205, 177],⟨areaIndex (0,6,7),true,(5701/20000)⟩⟩, .regular ⟨.polynomial 15,[210, 195, 206, 200, 14, 125, 179],⟨areaIndex (4,7,8),true,(182179/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[155, 13, 32, 220, 25, 198, 123],⟨areaIndex (2,6,8),true,(214037/1000000)⟩⟩, .regular ⟨.polynomial 16,[232, 112, 227, 208, 156, 1, 184],⟨areaIndex (0,7,8),true,(3361/10000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(3361/10000)⟩, ⟨areaIndex (2,6,8),true,(214037/1000000)⟩, ⟨areaIndex (4,7,8),true,(182179/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(5701/20000)⟩, ⟨areaIndex (7,8,9),true,(21633/200000)⟩, ⟨areaIndex (5,6,9),true,(154317/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(100763/200000)⟩, ⟨areaIndex (1,2,5),true,(7724/15625)⟩, ⟨areaIndex (0,8,9),true,(107447/200000)⟩,
   ⟨areaIndex (0,5,9),true,(94069/125000)⟩, ⟨areaIndex (0,5,7),true,(7977/15625)⟩, ⟨areaIndex (7,8,9),true,(108161/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[3, 221, 197],⟨areaIndex (0,6,9),true,(9421/20000)⟩⟩, .regular ⟨.polynomial 20,[1, 222, 5],⟨areaIndex (0,8,9),true,(107453/200000)⟩⟩,
   .regular ⟨.polynomial 37,[215, 211, 4],⟨areaIndex (2,4,8),true,(368179/1000000)⟩⟩, .regular ⟨.polynomial 38,[212, 211, 7],⟨areaIndex (2,8,9),true,(58833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[197, 215, 151, 17, 4, 213, 117],⟨areaIndex (6,7,8),true,(138617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[198, 216, 152, 18, 3, 1, 203],⟨areaIndex (6,8,9),true,(2179/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,0,2, false⟩,[195, 11, 5, 153, 163, 26],⟨areaIndex (0,2,6),true,(200051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[196, 12, 6, 154, 242, 14, 226],⟨areaIndex (1,2,6),true,(310451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[196, 205, 229, 11, 6, 2],⟨areaIndex (7,8,9),true,(108171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[190, 0, 217, 218, 166, 149, 18],⟨areaIndex (0,5,7),true,(510591/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 231, 138],⟨areaIndex (0,5,9),true,(150523/200000)⟩⟩, .regular ⟨.polynomial 25,[11, 232, 2],⟨areaIndex (0,8,9),true,(537271/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(537271/1000000)⟩, ⟨areaIndex (0,5,9),true,(150523/200000)⟩, ⟨areaIndex (0,5,7),true,(510591/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(108171/1000000)⟩, ⟨areaIndex (1,2,6),true,(310451/1000000)⟩, ⟨areaIndex (0,2,6),true,(200051/500000)⟩,
   ⟨areaIndex (6,8,9),true,(2179/12500)⟩, ⟨areaIndex (6,7,8),true,(138617/1000000)⟩, ⟨areaIndex (2,8,9),true,(58833/200000)⟩,
   ⟨areaIndex (2,4,8),true,(368179/1000000)⟩, ⟨areaIndex (0,8,9),true,(107453/200000)⟩, ⟨areaIndex (0,6,9),true,(9421/20000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 1,[4, 229, 223],⟨areaIndex (1,2,5),true,(496451/1000000)⟩⟩, .regular ⟨.polynomial 41,[170, 1, 33, 153, 202],⟨areaIndex (0,2,8),true,(125961/250000)⟩⟩,
   .regular ⟨.polynomial 42,[161, 142, 3, 158, 139],⟨areaIndex (5,6,9),true,(19291/125000)⟩⟩, .regular ⟨.polynomial 32,[236, 9, 3, 212, 203],⟨areaIndex (7,8,9),true,(27043/250000)⟩⟩,
   .regular ⟨.polynomial 13,[213, 2, 237, 17, 15, 225, 197],⟨areaIndex (0,6,7),true,(57033/200000)⟩⟩, .regular ⟨.polynomial 15,[230, 215, 226, 220, 14, 145, 199],⟨areaIndex (4,7,8),true,(45547/250000)⟩⟩,
   .regular ⟨.polynomial 43,[175, 13, 52, 240, 45, 218, 143],⟨areaIndex (2,6,8),true,(107037/500000)⟩⟩, .regular ⟨.polynomial 16,[252, 132, 247, 228, 176, 1, 204],⟨areaIndex (0,7,8),true,(336107/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 241, 217],⟨areaIndex (0,6,9),true,(94233/200000)⟩⟩, .regular ⟨.polynomial 20,[1, 242, 5],⟨areaIndex (0,8,9),true,(537279/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[235, 231, 4],⟨areaIndex (2,4,8),true,(92047/250000)⟩⟩, .regular ⟨.polynomial 38,[232, 231, 7],⟨areaIndex (2,8,9),true,(73543/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(73543/250000)⟩, ⟨areaIndex (2,4,8),true,(92047/250000)⟩, ⟨areaIndex (0,8,9),true,(537279/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(94233/200000)⟩, ⟨areaIndex (0,7,8),true,(336107/1000000)⟩, ⟨areaIndex (2,6,8),true,(107037/500000)⟩,
   ⟨areaIndex (4,7,8),true,(45547/250000)⟩, ⟨areaIndex (0,6,7),true,(57033/200000)⟩, ⟨areaIndex (7,8,9),true,(27043/250000)⟩,
   ⟨areaIndex (5,6,9),true,(19291/125000)⟩, ⟨areaIndex (0,2,8),true,(125961/250000)⟩, ⟨areaIndex (1,2,5),true,(496451/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[217, 235, 171, 17, 4, 233, 137],⟨areaIndex (6,7,8),true,(34657/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[218, 236, 172, 18, 3, 1, 223],⟨areaIndex (6,8,9),true,(87161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[215, 11, 5, 173, 261, 13, 245],⟨areaIndex (1,2,6),true,(311641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,8,9, true⟩,[215, 224, 248, 10, 5, 1],⟨areaIndex (7,8,9),true,(108173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[209, 0, 236, 237, 185, 168, 17],⟨areaIndex (0,5,7),true,(31913/62500)⟩⟩, .regular ⟨.polynomial 39,[0, 250, 157],⟨areaIndex (0,5,9),true,(94079/125000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 251, 2],⟨areaIndex (0,8,9),true,(1679/3125)⟩⟩, .regular ⟨.polynomial 1,[4, 248, 242],⟨areaIndex (1,2,5),true,(497641/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[189, 1, 52, 172, 221],⟨areaIndex (0,2,8),true,(503851/1000000)⟩⟩, .regular ⟨.polynomial 42,[180, 161, 3, 177, 158],⟨areaIndex (5,6,9),true,(154331/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[255, 8, 3, 231, 222],⟨areaIndex (7,8,9),true,(54087/500000)⟩⟩, .regular ⟨.polynomial 13,[232, 2, 256, 16, 14, 244, 216],⟨areaIndex (0,6,7),true,(285203/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(285203/1000000)⟩, ⟨areaIndex (7,8,9),true,(54087/500000)⟩, ⟨areaIndex (5,6,9),true,(154331/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(503851/1000000)⟩, ⟨areaIndex (1,2,5),true,(497641/1000000)⟩, ⟨areaIndex (0,8,9),true,(1679/3125)⟩,
   ⟨areaIndex (0,5,9),true,(94079/125000)⟩, ⟨areaIndex (0,5,7),true,(31913/62500)⟩, ⟨areaIndex (7,8,9),true,(108173/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(311641/1000000)⟩, ⟨areaIndex (6,8,9),true,(87161/500000)⟩, ⟨areaIndex (6,7,8),true,(34657/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[249, 234, 245, 239, 13, 164, 218],⟨areaIndex (4,7,8),true,(18219/100000)⟩⟩, .regular ⟨.polynomial 43,[194, 12, 71, 259, 64, 237, 162],⟨areaIndex (2,6,8),true,(107043/500000)⟩⟩,
   .regular ⟨.polynomial 16,[271, 151, 266, 247, 195, 1, 223],⟨areaIndex (0,7,8),true,(336109/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 260, 236],⟨areaIndex (0,6,9),true,(471203/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 261, 5],⟨areaIndex (0,8,9),true,(537283/1000000)⟩⟩, .regular ⟨.polynomial 37,[254, 250, 4],⟨areaIndex (2,4,8),true,(36819/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[231, 8, 2, 189, 277, 10, 261],⟨areaIndex (1,2,6),true,(312299/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 260, 254],⟨areaIndex (1,2,5),true,(498299/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[201, 3, 64, 184, 233],⟨areaIndex (0,2,8),true,(503853/1000000)⟩⟩, .regular ⟨.polynomial 13,[242, 0, 266, 7, 5, 254, 226],⟨areaIndex (0,6,7),true,(8913/31250)⟩⟩,
   .regular ⟨.polynomial 19,[0, 267, 243],⟨areaIndex (0,6,9),true,(29451/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(29451/62500)⟩, ⟨areaIndex (0,6,7),true,(8913/31250)⟩, ⟨areaIndex (0,2,8),true,(503853/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(498299/1000000)⟩, ⟨areaIndex (1,2,6),true,(312299/1000000)⟩, ⟨areaIndex (2,4,8),true,(36819/100000)⟩,
   ⟨areaIndex (0,8,9),true,(537283/1000000)⟩, ⟨areaIndex (0,6,9),true,(471203/1000000)⟩, ⟨areaIndex (0,7,8),true,(336109/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(107043/500000)⟩, ⟨areaIndex (4,7,8),true,(18219/100000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,6,9),true,(29451/62500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(537283/1000000)⟩, ⟨areaIndex (1,2,5),true,(498299/1000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(36819/100000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(423511/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpmpStage1
