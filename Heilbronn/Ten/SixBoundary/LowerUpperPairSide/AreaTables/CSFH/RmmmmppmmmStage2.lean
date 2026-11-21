module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmppmmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((61031/250000),(7689/10000)), ((30759/250000),(201211/500000)), ((502709/1000000),(220361/250000)), ((42809/62500),(907/1000)), ((167633/1000000),(736107/1000000)), ((42809/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((455609/1000000),(850989/1000000)), ((152549/1000000),(68923/125000)), ((233289/1000000),(649441/1000000)), ((193443/500000),(153119/200000)), ((25703/31250),(1)), ((981/8000),(107571/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(728982952133/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(100110359/125000000)⟩, ⟨areaIndex (2,8,9),false,(105126479449/200000000000)⟩,
   ⟨areaIndex (2,4,9),false,(33875665099/50000000000)⟩, ⟨areaIndex (2,4,5),false,(48868518367/62500000000)⟩, ⟨areaIndex (2,3,9),false,(124820041/320000000)⟩,
   ⟨areaIndex (2,3,5),false,(953248063/1000000000)⟩, ⟨areaIndex (2,3,4),false,(200301233/250000000)⟩, ⟨areaIndex (1,5,9),false,(47156976389/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(6971962343/8000000000)⟩, ⟨areaIndex (1,4,5),false,(736107/1000000)⟩, ⟨areaIndex (1,3,9),false,(55029491/80000000)⟩,
   ⟨areaIndex (1,3,5),false,(247139413/250000000)⟩, ⟨areaIndex (1,3,4),false,(52901097027/62500000000)⟩, ⟨areaIndex (1,2,9),false,(10197838371/25000000000)⟩,
   ⟨areaIndex (1,2,4),false,(94801/125000)⟩, ⟨areaIndex (1,2,3),false,(85984507/125000000)⟩, ⟨areaIndex (0,5,8),false,(122724216329/250000000000)⟩,
   ⟨areaIndex (0,4,9),false,(845312264393/1000000000000)⟩, ⟨areaIndex (0,4,7),false,(710651159889/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(139101403683/250000000000)⟩,
   ⟨areaIndex (0,3,9),false,(251/320)⟩, ⟨areaIndex (0,2,9),false,(130550319819/200000000000)⟩, ⟨areaIndex (0,2,5),false,(41641397809/62500000000)⟩,
   ⟨areaIndex (0,2,4),false,(211490937553/250000000000)⟩, ⟨areaIndex (0,2,3),false,(2226568541/2500000000)⟩, ⟨areaIndex (0,1,9),false,(37023657369/50000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(168537081803/500000000000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(9598902973/62500000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(42809/62500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1294436233/10000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(3729509119/12500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (728982952133/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (100110359/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (105126479449/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (33875665099/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (48868518367/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (124820041/320000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (953248063/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (200301233/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47156976389/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (6971962343/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (736107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (55029491/80000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (247139413/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (52901097027/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (10197838371/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (94801/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (85984507/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (122724216329/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (845312264393/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (710651159889/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (139101403683/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (251/320) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (130550319819/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (41641397809/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (211490937553/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2226568541/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (37023657369/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (168537081803/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (9598902973/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (42809/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1294436233/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (3729509119/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 2 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 9 2 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 1 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 9 0 2 3 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 9 1 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 1 2 3 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 0 1 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 8 9 0 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,7,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (4,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((7019/8000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[(0,5,7),(0,5,8)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,3) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,1,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,4,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,4,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (3,5,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (4,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 9 2 3 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,3,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def terms53 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (1,2,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 8 2 3 4 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,3,4,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,4,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,2,3,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (3,5,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (4,5,9) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 4 3 5 7 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 9 2 3 4 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 0 3 2 5 7 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def terms66 : SignedPoly := [((-1),[(0,4,5),(0,5,8)]), ((-1023/1000),[(0,4,5)]), ((1023/1000),[(4,5,8)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 8) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation67 : Relation := .affine (0,2,7,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (3,5,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,5,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,3,5,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,3,8,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,5,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (1,4,7,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,5,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def terms76 : SignedPoly := [((7019/8000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   clause53_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   clause76_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[25, 41],⟨areaIndex (0,7,8),false,(145389/500000)⟩⟩, .regular ⟨.polynomial 1,[16, 56, 45],⟨areaIndex (1,2,8),false,(71551/125000)⟩⟩,
   .regular ⟨.polynomial 2,[84, 61, 82, 65, 29],⟨areaIndex (1,2,5),true,(27183/250000)⟩⟩, .regular ⟨.polynomial 3,[81, 48, 80, 52, 10],⟨areaIndex (0,2,7),true,(112941/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 49, 53, 50, 11],⟨areaIndex (2,5,7),true,(112941/1000000)⟩⟩, .regular ⟨.polynomial 5,[79, 53, 78, 55, 30],⟨areaIndex (3,5,8),true,(101601/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 49, 60, 50, 21],⟨areaIndex (4,8,9),true,(59657/500000)⟩⟩, .regular ⟨.polynomial 7,[87, 45, 78, 66, 17],⟨areaIndex (0,3,5),true,(19657/200000)⟩⟩,
   .regular ⟨.polynomial 8,[76, 60, 72, 62, 34],⟨areaIndex (4,7,9),true,(30551/250000)⟩⟩, .regular ⟨.polynomial 9,[38, 87, 48, 1, 51, 82, 30],⟨areaIndex (2,5,8),true,(37581/250000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 74, 55, 82, 59, 78, 32],⟨areaIndex (3,4,7),true,(477/4000)⟩⟩, .regular ⟨.polynomial 11,[63, 88, 75, 73, 90, 56, 14],⟨areaIndex (0,1,7),true,(28723/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(28723/250000)⟩, ⟨areaIndex (3,4,7),true,(477/4000)⟩, ⟨areaIndex (2,5,8),true,(37581/250000)⟩,
   ⟨areaIndex (4,7,9),true,(30551/250000)⟩, ⟨areaIndex (0,3,5),true,(19657/200000)⟩, ⟨areaIndex (4,8,9),true,(59657/500000)⟩,
   ⟨areaIndex (3,5,8),true,(101601/1000000)⟩, ⟨areaIndex (2,5,7),true,(112941/1000000)⟩, ⟨areaIndex (0,2,7),true,(112941/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(27183/250000)⟩, ⟨areaIndex (1,2,8),false,(71551/125000)⟩, ⟨areaIndex (0,7,8),false,(145389/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 55, 41, 63, 47, 56, 16],⟨areaIndex (3,8,9),true,(102623/1000000)⟩⟩, .regular ⟨.polynomial 13,[91, 42, 61, 79, 86, 55, 14],⟨areaIndex (0,2,8),true,(18173/125000)⟩⟩,
   .regular ⟨.polynomial 14,[76, 43, 58, 67, 69, 56, 14],⟨areaIndex (1,2,8),true,(114189/1000000)⟩⟩, .regular ⟨.polynomial 15,[78, 45, 74, 56, 12, 49, 21],⟨areaIndex (1,7,8),true,(104651/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 80, 8, 68, 96, 49, 43],⟨areaIndex (5,7,9),true,(98837/1000000)⟩⟩, .regular ⟨.polynomial 17,[95, 46, 9, 56, 93, 4, 23],⟨areaIndex (0,8,9),true,(21297/200000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 82, 70],⟨areaIndex (0,1,9),true,(75223/250000)⟩⟩, .regular ⟨.polynomial 19,[5, 88, 63],⟨areaIndex (0,2,4),true,(41423/125000)⟩⟩,
   .regular ⟨.polynomial 20,[89, 2, 13],⟨areaIndex (0,4,9),true,(318799/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 76, 65],⟨areaIndex (1,2,4),true,(300189/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 74, 50],⟨areaIndex (1,8,9),true,(290651/1000000)⟩⟩, .regular ⟨.polynomial 23,[72, 68, 12],⟨areaIndex (2,3,4),true,(1221/4000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(1221/4000)⟩, ⟨areaIndex (1,8,9),true,(290651/1000000)⟩, ⟨areaIndex (1,2,4),true,(300189/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(318799/1000000)⟩, ⟨areaIndex (0,2,4),true,(41423/125000)⟩, ⟨areaIndex (0,1,9),true,(75223/250000)⟩,
   ⟨areaIndex (0,8,9),true,(21297/200000)⟩, ⟨areaIndex (5,7,9),true,(98837/1000000)⟩, ⟨areaIndex (1,7,8),true,(104651/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(114189/1000000)⟩, ⟨areaIndex (0,2,8),true,(18173/125000)⟩, ⟨areaIndex (3,8,9),true,(102623/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[68, 14, 56],⟨areaIndex (2,4,5),true,(84081/250000)⟩⟩, .regular ⟨.polynomial 25,[70, 65, 16],⟨areaIndex (2,4,9),true,(77051/250000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 66, 9],⟨areaIndex (2,5,9),true,(152389/500000)⟩⟩, .regular ⟨.polynomial 27,[21, 14, 56],⟨areaIndex (3,5,9),true,(37153/125000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 21, 57],⟨areaIndex (4,5,9),true,(152657/500000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,9),false,(165919/250000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(172949/250000)⟩⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (2,5,9),false,(347343/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (4,5,9),false,(347611/500000)⟩⟩, .regular ⟨.polynomial 31,[71],⟨areaIndex (3,5,9),false,(251/320)⟩⟩,
   .support 32 ⟨areaIndex (0,5,7), areaIndex (0,5,8), areaIndex (0,7,8), (1023/1000)⟩ [33, 51] ⟨areaIndex (0,5,7),false,(559039/1000000)⟩, .regular ⟨.polynomial 33,[98],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,5,7),false,(559039/1000000)⟩, ⟨areaIndex (3,5,9),false,(251/320)⟩,
   ⟨areaIndex (4,5,9),false,(347611/500000)⟩, ⟨areaIndex (2,5,9),false,(347343/500000)⟩, ⟨areaIndex (2,4,5),false,(172949/250000)⟩,
   ⟨areaIndex (2,4,9),false,(165919/250000)⟩, ⟨areaIndex (4,5,9),true,(152657/500000)⟩, ⟨areaIndex (3,5,9),true,(37153/125000)⟩,
   ⟨areaIndex (2,5,9),true,(152389/500000)⟩, ⟨areaIndex (2,4,9),true,(77051/250000)⟩, ⟨areaIndex (2,4,5),true,(84081/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 34,[87],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 35,[13],⟨areaIndex (2,3,4),false,(165919/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[65, 91, 103, 27, 18, 93],⟨areaIndex (4,7,9),true,(63601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[65, 88, 113, 26, 32, 90],⟨areaIndex (3,5,8),true,(12907/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[66, 89, 114, 27, 112, 16, 79],⟨areaIndex (4,5,8),true,(14801/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[64, 82, 106, 38, 117, 18, 78],⟨areaIndex (3,4,7),true,(8027/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[65, 83, 107, 39, 110, 33, 72],⟨areaIndex (5,7,8),true,(101167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[63, 75, 109, 113, 126, 22, 105],⟨areaIndex (1,2,8),true,(120113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[60, 89, 100, 0, 99, 19],⟨areaIndex (4,8,9),true,(24579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[59, 83, 101, 103, 126, 38, 117],⟨areaIndex (0,5,8),true,(4679/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[56, 1, 24, 102, 63, 8, 94],⟨areaIndex (2,3,8),false,(149119/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(149119/250000)⟩, ⟨areaIndex (0,5,8),true,(4679/50000)⟩, ⟨areaIndex (4,8,9),true,(24579/200000)⟩,
   ⟨areaIndex (1,2,8),true,(120113/1000000)⟩, ⟨areaIndex (5,7,8),true,(101167/1000000)⟩, ⟨areaIndex (3,4,7),true,(8027/62500)⟩,
   ⟨areaIndex (4,5,8),true,(14801/125000)⟩, ⟨areaIndex (3,5,8),true,(12907/125000)⟩, ⟨areaIndex (4,7,9),true,(63601/500000)⟩,
   ⟨areaIndex (2,3,4),false,(165919/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 5, 93, 97, 126, 28],⟨areaIndex (0,2,7),true,(28737/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 6, 94, 98, 74, 124],⟨areaIndex (0,3,7),false,(155721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 7, 95, 99, 100, 25],⟨areaIndex (2,5,7),true,(144377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 8, 96, 100, 14, 89],⟨areaIndex (3,5,7),false,(25591/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 9, 97, 101, 21, 14],⟨areaIndex (4,5,7),false,(108159/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 87, 94, 102, 129, 45, 6],⟨areaIndex (0,5,7),true,(46957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[23, 12, 44, 98, 101, 90, 26],⟨areaIndex (3,8,9),true,(60227/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[23, 38, 95, 4, 137, 135, 36],⟨areaIndex (0,1,7),true,(68103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[58, 84, 96, 97, 32, 93, 92],⟨areaIndex (3,4,7),true,(130553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 13, 91, 16, 135, 133, 8],⟨areaIndex (0,2,8),true,(39243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[24, 87, 3, 17, 139, 138, 39],⟨areaIndex (0,1,8),true,(28943/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[6, 15, 90, 17, 79, 24],⟨areaIndex (0,5,8),false,(462409/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(462409/1000000)⟩, ⟨areaIndex (0,1,8),true,(28943/200000)⟩, ⟨areaIndex (0,2,8),true,(39243/200000)⟩,
   ⟨areaIndex (3,4,7),true,(130553/1000000)⟩, ⟨areaIndex (0,1,7),true,(68103/500000)⟩, ⟨areaIndex (3,8,9),true,(60227/500000)⟩,
   ⟨areaIndex (0,5,7),true,(46957/500000)⟩, ⟨areaIndex (4,5,7),false,(108159/200000)⟩, ⟨areaIndex (3,5,7),false,(25591/40000)⟩,
   ⟨areaIndex (2,5,7),true,(144377/1000000)⟩, ⟨areaIndex (0,3,7),false,(155721/250000)⟩, ⟨areaIndex (0,2,7),true,(28737/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[7, 16, 91, 18, 38, 24, 121],⟨areaIndex (1,2,8),true,(32749/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[8, 17, 92, 19, 97, 33, 94],⟨areaIndex (3,8,9),true,(3203/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[29, 91, 16, 20, 132, 8, 126],⟨areaIndex (0,7,8),true,(59021/500000)⟩⟩, .regular ⟨.polynomial 0,[0, 104],⟨areaIndex (0,2,3),true,(179473/250000)⟩⟩,
   .regular ⟨.polynomial 36,[105, 20],⟨areaIndex (2,3,5),true,(701017/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 138, 122],⟨areaIndex (0,1,3),true,(66143/200000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 130, 118],⟨areaIndex (0,1,9),true,(161103/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 136, 111],⟨areaIndex (0,2,4),true,(76443/200000)⟩⟩,
   .regular ⟨.polynomial 40,[141, 50, 6],⟨areaIndex (0,3,9),true,(65521/200000)⟩⟩, .regular ⟨.polynomial 41,[138, 6, 100],⟨areaIndex (0,4,7),true,(152021/500000)⟩⟩,
   .regular ⟨.polynomial 42,[139, 52, 24],⟨areaIndex (0,4,9),true,(16119/50000)⟩⟩, .regular ⟨.polynomial 1,[10, 126, 115],⟨areaIndex (1,2,4),true,(69949/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(69949/200000)⟩, ⟨areaIndex (0,4,9),true,(16119/50000)⟩, ⟨areaIndex (0,4,7),true,(152021/500000)⟩,
   ⟨areaIndex (0,3,9),true,(65521/200000)⟩, ⟨areaIndex (0,2,4),true,(76443/200000)⟩, ⟨areaIndex (0,1,9),true,(161103/500000)⟩,
   ⟨areaIndex (0,1,3),true,(66143/200000)⟩, ⟨areaIndex (2,3,5),true,(701017/1000000)⟩, ⟨areaIndex (0,2,3),true,(179473/250000)⟩,
   ⟨areaIndex (0,7,8),true,(59021/500000)⟩, ⟨areaIndex (3,8,9),true,(3203/25000)⟩, ⟨areaIndex (1,2,8),true,(32749/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[121, 117, 15],⟨areaIndex (2,3,4),true,(316553/1000000)⟩⟩, .regular ⟨.polynomial 44,[117, 63, 31],⟨areaIndex (2,4,5),true,(90433/250000)⟩⟩,
   .regular ⟨.polynomial 45,[119, 114, 34],⟨areaIndex (2,4,9),true,(156601/500000)⟩⟩, .regular ⟨.polynomial 46,[24, 115, 58],⟨areaIndex (2,5,9),true,(168107/500000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 14, 105],⟨areaIndex (3,5,9),true,(40547/125000)⟩⟩, .regular ⟨.polynomial 48,[35, 108, 33],⟨areaIndex (4,5,7),true,(12503/40000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 123, 10, 127, 39],⟨areaIndex (0,2,7),true,(38539/250000)⟩⟩, .regular ⟨.polynomial 4,[14, 124, 128, 5, 40],⟨areaIndex (2,5,7),true,(148921/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[72, 128, 153, 15, 105],⟨areaIndex (3,5,8),true,(103989/1000000)⟩⟩, .regular ⟨.polynomial 6,[136, 6, 135, 125, 96],⟨areaIndex (4,8,9),true,(30877/250000)⟩⟩,
   .regular ⟨.polynomial 49,[162, 17, 74, 46, 94],⟨areaIndex (0,2,5),true,(11711/125000)⟩⟩, .regular ⟨.polynomial 50,[0, 121, 154, 18, 52],⟨areaIndex (0,3,5),true,(53417/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(53417/500000)⟩, ⟨areaIndex (0,2,5),true,(11711/125000)⟩, ⟨areaIndex (4,8,9),true,(30877/250000)⟩,
   ⟨areaIndex (3,5,8),true,(103989/1000000)⟩, ⟨areaIndex (2,5,7),true,(148921/1000000)⟩, ⟨areaIndex (0,2,7),true,(38539/250000)⟩,
   ⟨areaIndex (4,5,7),true,(12503/40000)⟩, ⟨areaIndex (3,5,9),true,(40547/125000)⟩, ⟨areaIndex (2,5,9),true,(168107/500000)⟩,
   ⟨areaIndex (2,4,9),true,(156601/500000)⟩, ⟨areaIndex (2,4,5),true,(90433/250000)⟩, ⟨areaIndex (2,3,4),true,(316553/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 8,[13, 136, 148, 138, 110],⟨areaIndex (4,7,9),true,(31913/250000)⟩⟩, .regular ⟨.polynomial 9,[114, 21, 124, 1, 9, 158, 106],⟨areaIndex (2,5,8),true,(162981/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 150, 131, 17, 135, 15, 108],⟨areaIndex (3,4,7),true,(68853/500000)⟩⟩, .regular ⟨.polynomial 51,[136, 69, 128, 18, 135, 151, 109],⟨areaIndex (3,7,8),true,(25399/250000)⟩⟩,
   .regular ⟨.polynomial 11,[140, 20, 152, 16, 21, 133, 58],⟨areaIndex (0,1,7),true,(73859/500000)⟩⟩, .regular ⟨.polynomial 12,[8, 14, 118, 16, 12, 133, 58],⟨areaIndex (3,8,9),true,(133241/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[153, 46, 149, 131, 54, 2, 53],⟨areaIndex (1,7,8),true,(66301/500000)⟩⟩, .regular ⟨.polynomial 16,[150, 155, 7, 143, 171, 124, 118],⟨areaIndex (5,7,9),true,(49901/500000)⟩⟩,
   .regular ⟨.polynomial 17,[28, 121, 8, 131, 9, 2, 55],⟨areaIndex (0,8,9),true,(24047/200000)⟩⟩, .regular ⟨.polynomial 18,[4, 157, 145],⟨areaIndex (0,1,9),true,(166859/500000)⟩⟩,
   .regular ⟨.polynomial 20,[163, 1, 12],⟨areaIndex (0,4,9),true,(336743/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 147, 123],⟨areaIndex (1,8,9),true,(159301/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(159301/500000)⟩, ⟨areaIndex (0,4,9),true,(336743/1000000)⟩, ⟨areaIndex (0,1,9),true,(166859/500000)⟩,
   ⟨areaIndex (0,8,9),true,(24047/200000)⟩, ⟨areaIndex (5,7,9),true,(49901/500000)⟩, ⟨areaIndex (1,7,8),true,(66301/500000)⟩,
   ⟨areaIndex (3,8,9),true,(133241/1000000)⟩, ⟨areaIndex (0,1,7),true,(73859/500000)⟩, ⟨areaIndex (3,7,8),true,(25399/250000)⟩,
   ⟨areaIndex (3,4,7),true,(68853/500000)⟩, ⟨areaIndex (2,5,8),true,(162981/1000000)⟩, ⟨areaIndex (4,7,9),true,(31913/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[145, 141, 9],⟨areaIndex (2,3,4),true,(161853/500000)⟩⟩, .regular ⟨.polynomial 52,[146, 138, 9],⟨areaIndex (2,3,8),true,(71899/250000)⟩⟩,
   .regular ⟨.polynomial 24,[142, 12, 56],⟨areaIndex (2,4,5),true,(374389/1000000)⟩⟩, .regular ⟨.polynomial 25,[144, 139, 14],⟨areaIndex (2,4,9),true,(78413/250000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 140, 8],⟨areaIndex (2,5,9),true,(341723/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 11, 130],⟨areaIndex (3,5,9),true,(33023/100000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 20, 131],⟨areaIndex (4,5,9),true,(83729/250000)⟩⟩, .regular ⟨.polynomial 53,[37],⟨areaIndex (0,3,4),false,(133857/200000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,9),false,(625611/1000000)⟩⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (2,5,9),false,(166271/250000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (4,5,9),false,(658277/1000000)⟩⟩, .support 32 ⟨areaIndex (0,5,7), areaIndex (0,5,8), areaIndex (0,7,8), (1023/1000)⟩ [106, 47] ⟨areaIndex (0,5,7),false,(53063/100000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(53063/100000)⟩, ⟨areaIndex (4,5,9),false,(658277/1000000)⟩, ⟨areaIndex (2,5,9),false,(166271/250000)⟩,
   ⟨areaIndex (2,4,9),false,(625611/1000000)⟩, ⟨areaIndex (0,3,4),false,(133857/200000)⟩, ⟨areaIndex (4,5,9),true,(83729/250000)⟩,
   ⟨areaIndex (3,5,9),true,(33023/100000)⟩, ⟨areaIndex (2,5,9),true,(341723/1000000)⟩, ⟨areaIndex (2,4,9),true,(78413/250000)⟩,
   ⟨areaIndex (2,4,5),true,(374389/1000000)⟩, ⟨areaIndex (2,3,8),true,(71899/250000)⟩, ⟨areaIndex (2,3,4),true,(161853/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[43],⟨areaIndex (3,4,5),false,(298983/1000000)⟩⟩, .regular ⟨.polynomial 35,[12],⟨areaIndex (2,4,5),false,(338147/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (2,3,4),false,(625611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[137, 163, 175, 22, 16, 165],⟨areaIndex (4,7,9),true,(8091/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[137, 14, 185, 54, 28, 47],⟨areaIndex (3,5,8),true,(53849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[135, 153, 177, 34, 66, 27, 142],⟨areaIndex (5,7,8),true,(103053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[64, 26, 51, 187, 185, 152, 36],⟨areaIndex (4,5,8),true,(125783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[130, 159, 170, 54, 169, 15],⟨areaIndex (4,8,9),true,(123563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[129, 153, 171, 173, 196, 32, 187],⟨areaIndex (0,5,8),true,(2363/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[126, 1, 21, 172, 133, 6, 164],⟨areaIndex (2,3,8),false,(72723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 31, 163, 167, 54, 50],⟨areaIndex (0,2,7),true,(10221/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 32, 164, 168, 144, 194],⟨areaIndex (0,3,7),false,(303297/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(303297/500000)⟩, ⟨areaIndex (0,2,7),true,(10221/62500)⟩, ⟨areaIndex (2,3,8),false,(72723/125000)⟩,
   ⟨areaIndex (0,5,8),true,(2363/25000)⟩, ⟨areaIndex (4,8,9),true,(123563/1000000)⟩, ⟨areaIndex (4,5,8),true,(125783/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(103053/1000000)⟩, ⟨areaIndex (3,5,8),true,(53849/500000)⟩, ⟨areaIndex (4,7,9),true,(8091/62500)⟩,
   ⟨areaIndex (2,3,4),false,(625611/1000000)⟩, ⟨areaIndex (2,4,5),false,(338147/500000)⟩, ⟨areaIndex (3,4,5),false,(298983/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[9, 33, 165, 169, 144, 16],⟨areaIndex (0,4,7),false,(86743/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[10, 34, 166, 170, 184, 49],⟨areaIndex (1,2,7),true,(18693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 35, 167, 171, 57, 23],⟨areaIndex (2,5,7),true,(19983/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[12, 36, 168, 172, 12],⟨areaIndex (3,4,7),false,(439611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 37, 169, 173, 87, 162],⟨areaIndex (3,5,7),false,(155879/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 38, 170, 174, 15, 16],⟨areaIndex (4,5,7),false,(519671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[8, 38, 167, 175, 43, 42, 9],⟨areaIndex (0,5,7),true,(47961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[21, 35, 167, 4, 209, 207, 33],⟨areaIndex (0,1,7),true,(7543/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 14, 40, 15, 64, 45, 9],⟨areaIndex (0,2,8),true,(208919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 15, 160, 14, 200, 8],⟨areaIndex (0,4,8),false,(415501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[4, 16, 161, 15, 150, 22],⟨areaIndex (0,5,8),false,(450593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 17, 162, 16, 59, 95, 9],⟨areaIndex (1,2,8),true,(177489/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(177489/1000000)⟩, ⟨areaIndex (0,5,8),false,(450593/1000000)⟩, ⟨areaIndex (0,4,8),false,(415501/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(208919/1000000)⟩, ⟨areaIndex (0,1,7),true,(7543/50000)⟩, ⟨areaIndex (0,5,7),true,(47961/500000)⟩,
   ⟨areaIndex (4,5,7),false,(519671/1000000)⟩, ⟨areaIndex (3,5,7),false,(155879/250000)⟩, ⟨areaIndex (3,4,7),false,(439611/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(19983/125000)⟩, ⟨areaIndex (1,2,7),true,(18693/200000)⟩, ⟨areaIndex (0,4,7),false,(86743/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[6, 18, 163, 17, 23, 8],⟨areaIndex (3,4,8),false,(81817/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[7, 19, 164, 18, 169, 31, 166],⟨areaIndex (3,8,9),true,(67727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 163, 18, 19, 64, 7, 198],⟨areaIndex (0,7,8),true,(30841/250000)⟩⟩, .regular ⟨.polynomial 0,[0, 176],⟨areaIndex (0,2,3),true,(361607/500000)⟩⟩,
   .regular ⟨.polynomial 36,[177, 22],⟨areaIndex (2,3,5),true,(702903/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 201, 189],⟨areaIndex (0,1,9),true,(16843/50000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 207, 182],⟨areaIndex (0,2,4),true,(394919/1000000)⟩⟩, .regular ⟨.polynomial 40,[212, 46, 5],⟨areaIndex (0,3,9),true,(348689/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[209, 47, 24],⟨areaIndex (0,4,9),true,(168399/500000)⟩⟩, .regular ⟨.polynomial 54,[19, 199, 190],⟨areaIndex (1,2,3),true,(55893/200000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 197, 186],⟨areaIndex (1,2,4),true,(363489/1000000)⟩⟩, .regular ⟨.polynomial 44,[187, 57, 28],⟨areaIndex (2,4,5),true,(95441/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(95441/250000)⟩, ⟨areaIndex (1,2,4),true,(363489/1000000)⟩, ⟨areaIndex (1,2,3),true,(55893/200000)⟩,
   ⟨areaIndex (0,4,9),true,(168399/500000)⟩, ⟨areaIndex (0,3,9),true,(348689/1000000)⟩, ⟨areaIndex (0,2,4),true,(394919/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(16843/50000)⟩, ⟨areaIndex (2,3,5),true,(702903/1000000)⟩, ⟨areaIndex (0,2,3),true,(361607/500000)⟩,
   ⟨areaIndex (0,7,8),true,(30841/250000)⟩, ⟨areaIndex (3,8,9),true,(67727/500000)⟩, ⟨areaIndex (3,4,8),false,(81817/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 45,[189, 184, 32],⟨areaIndex (2,4,9),true,(4929/15625)⟩⟩, .regular ⟨.polynomial 46,[22, 185, 53],⟨areaIndex (2,5,9),true,(176333/500000)⟩⟩,
   .regular ⟨.polynomial 47,[33, 12, 175],⟨areaIndex (3,5,9),true,(42019/125000)⟩⟩, .regular ⟨.polynomial 48,[32, 178, 33],⟨areaIndex (4,5,7),true,(80459/250000)⟩⟩,
   .regular ⟨.polynomial 3,[12, 193, 9, 197, 37],⟨areaIndex (0,2,7),true,(33243/200000)⟩⟩, .regular ⟨.polynomial 55,[7, 194, 6, 198, 38],⟨areaIndex (1,2,7),true,(47789/500000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 195, 199, 6, 39],⟨areaIndex (2,5,7),true,(4031/25000)⟩⟩, .regular ⟨.polynomial 5,[67, 53, 224, 14, 176],⟨areaIndex (3,5,8),true,(21579/200000)⟩⟩,
   .regular ⟨.polynomial 6,[207, 7, 206, 196, 167],⟨areaIndex (4,8,9),true,(15473/125000)⟩⟩, .regular ⟨.polynomial 49,[233, 16, 69, 117, 165],⟨areaIndex (0,2,5),true,(48139/500000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 192, 225, 17, 44],⟨areaIndex (0,3,5),true,(54949/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 207, 219, 209, 181],⟨areaIndex (4,7,9),true,(129463/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(129463/1000000)⟩, ⟨areaIndex (0,3,5),true,(54949/500000)⟩, ⟨areaIndex (0,2,5),true,(48139/500000)⟩,
   ⟨areaIndex (4,8,9),true,(15473/125000)⟩, ⟨areaIndex (3,5,8),true,(21579/200000)⟩, ⟨areaIndex (2,5,7),true,(4031/25000)⟩,
   ⟨areaIndex (1,2,7),true,(47789/500000)⟩, ⟨areaIndex (0,2,7),true,(33243/200000)⟩, ⟨areaIndex (4,5,7),true,(80459/250000)⟩,
   ⟨areaIndex (3,5,9),true,(42019/125000)⟩, ⟨areaIndex (2,5,9),true,(176333/500000)⟩, ⟨areaIndex (2,4,9),true,(4929/15625)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 9,[185, 20, 195, 1, 10, 229, 177],⟨areaIndex (2,5,8),true,(41663/250000)⟩⟩, .regular ⟨.polynomial 56,[60, 40, 195, 28, 13, 230, 120],⟨areaIndex (0,4,8),true,(943/10000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 222, 203, 18, 207, 17, 180],⟨areaIndex (3,4,7),true,(143783/1000000)⟩⟩, .regular ⟨.polynomial 51,[208, 66, 200, 19, 61, 223, 181],⟨areaIndex (3,7,8),true,(13473/125000)⟩⟩,
   .regular ⟨.polynomial 11,[212, 21, 224, 17, 22, 205, 55],⟨areaIndex (0,1,7),true,(2544/15625)⟩⟩, .regular ⟨.polynomial 12,[9, 16, 190, 64, 14, 205, 51],⟨areaIndex (3,8,9),true,(141067/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 48, 221, 203, 126, 2, 125],⟨areaIndex (1,7,8),true,(135139/1000000)⟩⟩, .regular ⟨.polynomial 16,[222, 227, 8, 215, 243, 196, 190],⟨areaIndex (5,7,9),true,(100147/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[28, 193, 9, 203, 10, 2, 127],⟨areaIndex (0,8,9),true,(24587/200000)⟩⟩, .regular ⟨.polynomial 18,[4, 229, 217],⟨areaIndex (0,1,9),true,(21801/62500)⟩⟩,
   .regular ⟨.polynomial 19,[37, 8, 210],⟨areaIndex (0,2,4),true,(396219/1000000)⟩⟩, .regular ⟨.polynomial 57,[240, 37, 34],⟨areaIndex (0,3,4),false,(649769/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(649769/1000000)⟩, ⟨areaIndex (0,2,4),true,(396219/1000000)⟩, ⟨areaIndex (0,1,9),true,(21801/62500)⟩,
   ⟨areaIndex (0,8,9),true,(24587/200000)⟩, ⟨areaIndex (5,7,9),true,(100147/1000000)⟩, ⟨areaIndex (1,7,8),true,(135139/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(141067/1000000)⟩, ⟨areaIndex (0,1,7),true,(2544/15625)⟩, ⟨areaIndex (3,7,8),true,(13473/125000)⟩,
   ⟨areaIndex (3,4,7),true,(143783/1000000)⟩, ⟨areaIndex (0,4,8),true,(943/10000)⟩, ⟨areaIndex (2,5,8),true,(41663/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 58,[10, 33, 199],⟨areaIndex (0,4,7),true,(38833/125000)⟩⟩, .regular ⟨.polynomial 20,[11, 4, 16],⟨areaIndex (0,4,9),true,(341019/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 228, 219],⟨areaIndex (1,2,3),true,(140789/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 223, 199],⟨areaIndex (1,8,9),true,(321139/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[221, 217, 13],⟨areaIndex (2,3,4),true,(329783/1000000)⟩⟩, .regular ⟨.polynomial 52,[222, 214, 13],⟨areaIndex (2,3,8),true,(36723/125000)⟩⟩,
   .regular ⟨.polynomial 24,[218, 17, 59],⟨areaIndex (2,4,5),true,(77087/200000)⟩⟩, .regular ⟨.polynomial 25,[220, 215, 19],⟨areaIndex (2,4,9),true,(315463/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[25, 216, 12],⟨areaIndex (2,5,9),true,(354387/1000000)⟩⟩, .regular ⟨.polynomial 28,[62, 24, 206],⟨areaIndex (4,5,9),true,(342567/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,9),false,(122913/200000)⟩⟩, .regular ⟨.polynomial 30,[1],⟨areaIndex (2,5,9),false,(657433/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(657433/1000000)⟩, ⟨areaIndex (2,4,9),false,(122913/200000)⟩, ⟨areaIndex (4,5,9),true,(342567/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(354387/1000000)⟩, ⟨areaIndex (2,4,9),true,(315463/1000000)⟩, ⟨areaIndex (2,4,5),true,(77087/200000)⟩,
   ⟨areaIndex (2,3,8),true,(36723/125000)⟩, ⟨areaIndex (2,3,4),true,(329783/1000000)⟩, ⟨areaIndex (1,8,9),true,(321139/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(140789/500000)⟩, ⟨areaIndex (0,4,9),true,(341019/1000000)⟩, ⟨areaIndex (0,4,7),true,(38833/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(645613/1000000)⟩⟩, .support 32 ⟨areaIndex (0,5,7), areaIndex (0,5,8), areaIndex (0,7,8), (1023/1000)⟩ [180, 50] ⟨areaIndex (0,5,7),false,(129919/250000)⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (1,2,5),true,(140789/500000)⟩⟩, .regular ⟨.polynomial 34,[46],⟨areaIndex (3,4,5),false,(297097/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (2,4,5),false,(670217/1000000)⟩⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (2,3,4),false,(122913/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[212, 238, 250, 25, 16, 240],⟨areaIndex (4,7,9),true,(129993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[212, 13, 260, 58, 32, 50],⟨areaIndex (3,5,8),true,(6853/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[210, 228, 252, 39, 71, 31, 217],⟨areaIndex (5,7,8),true,(10371/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[69, 29, 54, 262, 260, 227, 41],⟨areaIndex (4,5,8),true,(32021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[205, 234, 245, 58, 244, 14],⟨areaIndex (4,8,9),true,(24757/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[204, 228, 246, 248, 271, 36, 262],⟨areaIndex (0,5,8),true,(11857/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(11857/125000)⟩, ⟨areaIndex (4,8,9),true,(24757/200000)⟩, ⟨areaIndex (4,5,8),true,(32021/250000)⟩,
   ⟨areaIndex (5,7,8),true,(10371/100000)⟩, ⟨areaIndex (3,5,8),true,(6853/62500)⟩, ⟨areaIndex (4,7,9),true,(129993/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(122913/200000)⟩, ⟨areaIndex (2,4,5),false,(670217/1000000)⟩, ⟨areaIndex (3,4,5),false,(297097/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(140789/500000)⟩, ⟨areaIndex (0,5,7),false,(129919/250000)⟩, ⟨areaIndex (4,5,9),false,(645613/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[201, 1, 20, 247, 208, 6, 239],⟨areaIndex (2,3,8),false,(144383/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 34, 238, 242, 57, 26],⟨areaIndex (0,2,7),true,(169399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 35, 239, 243, 219, 269],⟨areaIndex (0,3,7),false,(601489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[9, 36, 240, 244, 219, 27],⟨areaIndex (0,4,7),false,(344129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[10, 37, 241, 245, 25, 53],⟨areaIndex (1,2,7),true,(19523/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 38, 242, 246, 60, 22],⟨areaIndex (2,5,7),true,(82347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[12, 39, 243, 247, 12],⟨areaIndex (3,4,7),false,(85713/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 40, 244, 248, 162, 237],⟨areaIndex (3,5,7),false,(618421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 41, 245, 249, 15, 16],⟨areaIndex (4,5,7),false,(512333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[164, 13, 44, 27, 18, 260],⟨areaIndex (1,5,8),true,(159891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[9, 42, 243, 251, 48, 47, 10],⟨areaIndex (0,5,7),true,(97543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[10, 43, 244, 252, 20, 262, 1],⟨areaIndex (1,5,7),true,(5343/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(5343/20000)⟩, ⟨areaIndex (0,5,7),true,(97543/1000000)⟩, ⟨areaIndex (1,5,8),true,(159891/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(512333/1000000)⟩, ⟨areaIndex (3,5,7),false,(618421/1000000)⟩, ⟨areaIndex (3,4,7),false,(85713/200000)⟩,
   ⟨areaIndex (2,5,7),true,(82347/500000)⟩, ⟨areaIndex (1,2,7),true,(19523/200000)⟩, ⟨areaIndex (0,4,7),false,(344129/500000)⟩,
   ⟨areaIndex (0,3,7),false,(601489/1000000)⟩, ⟨areaIndex (0,2,7),true,(169399/1000000)⟩, ⟨areaIndex (2,3,8),false,(144383/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 15, 44, 16, 68, 50, 10],⟨areaIndex (0,2,8),true,(10719/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[4, 16, 236, 15, 276, 9],⟨areaIndex (0,4,8),false,(407121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[5, 17, 237, 16, 226, 24],⟨areaIndex (0,5,8),false,(446223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 18, 238, 17, 64, 24, 10],⟨areaIndex (1,2,8),true,(46207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 19, 239, 18, 24, 9],⟨areaIndex (3,4,8),false,(79487/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[28, 238, 18, 19, 40, 6, 273],⟨areaIndex (0,7,8),true,(5009/40000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 251],⟨areaIndex (0,2,3),true,(29003/40000)⟩⟩, .regular ⟨.polynomial 36,[252, 22],⟨areaIndex (2,3,5),true,(17589/25000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 54, 256],⟨areaIndex (0,2,4),true,(5021/12500)⟩⟩, .regular ⟨.polynomial 54,[16, 271, 262],⟨areaIndex (1,2,3),true,(56723/200000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 269, 258],⟨areaIndex (1,2,4),true,(92707/250000)⟩⟩, .regular ⟨.polynomial 44,[259, 58, 25],⟨areaIndex (2,4,5),true,(48467/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(48467/125000)⟩, ⟨areaIndex (1,2,4),true,(92707/250000)⟩, ⟨areaIndex (1,2,3),true,(56723/200000)⟩,
   ⟨areaIndex (0,2,4),true,(5021/12500)⟩, ⟨areaIndex (2,3,5),true,(17589/25000)⟩, ⟨areaIndex (0,2,3),true,(29003/40000)⟩,
   ⟨areaIndex (0,7,8),true,(5009/40000)⟩, ⟨areaIndex (3,4,8),false,(79487/250000)⟩, ⟨areaIndex (1,2,8),true,(46207/250000)⟩,
   ⟨areaIndex (0,5,8),false,(446223/1000000)⟩, ⟨areaIndex (0,4,8),false,(407121/1000000)⟩, ⟨areaIndex (0,2,8),true,(10719/50000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[261, 256, 29],⟨areaIndex (2,4,9),true,(315993/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 257, 53],⟨areaIndex (2,5,9),true,(357841/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[30, 58, 29],⟨areaIndex (3,5,7),true,(160571/500000)⟩⟩, .regular ⟨.polynomial 47,[31, 57, 248],⟨areaIndex (3,5,9),true,(68743/200000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 251, 31],⟨areaIndex (4,5,7),true,(162397/500000)⟩⟩, .regular ⟨.polynomial 61,[31, 30, 250],⟨areaIndex (4,5,9),true,(344869/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 267, 9, 271, 36],⟨areaIndex (0,2,7),true,(170507/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 268, 8, 272, 37],⟨areaIndex (1,2,7),true,(49517/500000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 269, 273, 8, 38],⟨areaIndex (2,5,7),true,(82571/500000)⟩⟩, .regular ⟨.polynomial 5,[70, 51, 298, 13, 250],⟨areaIndex (3,5,8),true,(109717/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[281, 9, 280, 270, 241],⟨areaIndex (4,8,9),true,(2477/20000)⟩⟩, .regular ⟨.polynomial 49,[307, 15, 72, 44, 239],⟨areaIndex (0,2,5),true,(97491/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(97491/1000000)⟩, ⟨areaIndex (4,8,9),true,(2477/20000)⟩, ⟨areaIndex (3,5,8),true,(109717/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(82571/500000)⟩, ⟨areaIndex (1,2,7),true,(49517/500000)⟩, ⟨areaIndex (0,2,7),true,(170507/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(344869/1000000)⟩, ⟨areaIndex (4,5,7),true,(162397/500000)⟩, ⟨areaIndex (3,5,9),true,(68743/200000)⟩,
   ⟨areaIndex (3,5,7),true,(160571/500000)⟩, ⟨areaIndex (2,5,9),true,(357841/1000000)⟩, ⟨areaIndex (2,4,9),true,(315993/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[0, 266, 299, 16, 43],⟨areaIndex (0,3,5),true,(55577/500000)⟩⟩, .regular ⟨.polynomial 62,[288, 40, 25, 3, 29],⟨areaIndex (1,5,8),true,(81131/500000)⟩⟩,
   .regular ⟨.polynomial 9,[259, 19, 269, 1, 12, 303, 251],⟨areaIndex (2,5,8),true,(167933/1000000)⟩⟩, .regular ⟨.polynomial 56,[58, 39, 269, 26, 15, 304, 194],⟨areaIndex (0,4,8),true,(96227/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[284, 19, 296, 17, 66, 277, 53],⟨areaIndex (0,1,7),true,(84843/500000)⟩⟩, .regular ⟨.polynomial 63,[14, 277, 44, 60, 7, 278, 48],⟨areaIndex (3,7,8),true,(110817/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 17, 263, 61, 14, 278, 49],⟨areaIndex (3,8,9),true,(4537/31250)⟩⟩, .regular ⟨.polynomial 64,[62, 71, 280, 15, 284, 13, 55],⟨areaIndex (3,4,7),true,(73821/500000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 47, 295, 277, 53, 2, 199],⟨areaIndex (1,7,8),true,(17133/125000)⟩⟩, .regular ⟨.polynomial 16,[296, 301, 8, 289, 317, 270, 264],⟨areaIndex (5,7,9),true,(100289/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[27, 267, 9, 277, 10, 3, 201],⟨areaIndex (0,8,9),true,(124143/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 303, 291],⟨areaIndex (0,1,9),true,(177843/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(177843/500000)⟩, ⟨areaIndex (0,8,9),true,(124143/1000000)⟩, ⟨areaIndex (5,7,9),true,(100289/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(17133/125000)⟩, ⟨areaIndex (3,4,7),true,(73821/500000)⟩, ⟨areaIndex (3,8,9),true,(4537/31250)⟩,
   ⟨areaIndex (3,7,8),true,(110817/1000000)⟩, ⟨areaIndex (0,1,7),true,(84843/500000)⟩, ⟨areaIndex (0,4,8),true,(96227/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(167933/1000000)⟩, ⟨areaIndex (1,5,8),true,(81131/500000)⟩, ⟨areaIndex (0,3,5),true,(55577/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[35, 8, 284],⟨areaIndex (0,2,4),true,(403607/1000000)⟩⟩, .regular ⟨.polynomial 57,[314, 35, 32],⟨areaIndex (0,3,4),false,(632069/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 32, 273],⟨areaIndex (0,4,7),true,(78613/250000)⟩⟩, .regular ⟨.polynomial 20,[11, 4, 16],⟨areaIndex (0,4,9),true,(17211/50000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 302, 293],⟨areaIndex (1,2,3),true,(142517/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 297, 273],⟨areaIndex (1,8,9),true,(40383/125000)⟩⟩,
   .regular ⟨.polynomial 23,[295, 291, 10],⟨areaIndex (2,3,4),true,(166821/500000)⟩⟩, .regular ⟨.polynomial 52,[296, 288, 13],⟨areaIndex (2,3,8),true,(296817/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[292, 17, 58],⟨areaIndex (2,4,5),true,(389017/1000000)⟩⟩, .regular ⟨.polynomial 26,[24, 289, 11],⟨areaIndex (2,5,9),true,(358431/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 23, 279],⟨areaIndex (4,5,9),true,(172467/500000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(610983/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(610983/1000000)⟩, ⟨areaIndex (4,5,9),true,(172467/500000)⟩, ⟨areaIndex (2,5,9),true,(358431/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(389017/1000000)⟩, ⟨areaIndex (2,3,8),true,(296817/1000000)⟩, ⟨areaIndex (2,3,4),true,(166821/500000)⟩,
   ⟨areaIndex (1,8,9),true,(40383/125000)⟩, ⟨areaIndex (1,2,3),true,(142517/500000)⟩, ⟨areaIndex (0,4,9),true,(17211/50000)⟩,
   ⟨areaIndex (0,4,7),true,(78613/250000)⟩, ⟨areaIndex (0,3,4),false,(632069/1000000)⟩, ⟨areaIndex (0,2,4),true,(403607/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[1],⟨areaIndex (2,5,9),false,(327533/500000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(641569/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,5,7), areaIndex (0,5,8), areaIndex (0,7,8), (1023/1000)⟩ [253, 47] ⟨areaIndex (0,5,7),false,(515739/1000000)⟩, .regular ⟨.polynomial 33,[10],⟨areaIndex (1,2,5),true,(142517/500000)⟩⟩,
   .regular ⟨.polynomial 34,[44],⟨areaIndex (3,4,5),false,(7411/25000)⟩⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (2,4,5),false,(333179/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(610983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[285, 311, 323, 26, 15, 313],⟨areaIndex (4,7,9),true,(26079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[285, 12, 333, 55, 31, 48],⟨areaIndex (3,5,8),true,(11051/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[283, 301, 325, 38, 69, 30, 290],⟨areaIndex (5,7,8),true,(5197/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[67, 28, 52, 335, 333, 300, 41],⟨areaIndex (4,5,8),true,(128839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[276, 300, 318, 320, 343, 34, 334],⟨areaIndex (0,5,8),true,(47497/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(47497/500000)⟩, ⟨areaIndex (4,5,8),true,(128839/1000000)⟩, ⟨areaIndex (5,7,8),true,(5197/50000)⟩,
   ⟨areaIndex (3,5,8),true,(11051/100000)⟩, ⟨areaIndex (4,7,9),true,(26079/200000)⟩, ⟨areaIndex (2,3,4),false,(610983/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(333179/500000)⟩, ⟨areaIndex (3,4,5),false,(7411/25000)⟩, ⟨areaIndex (1,2,5),true,(142517/500000)⟩,
   ⟨areaIndex (0,5,7),false,(515739/1000000)⟩, ⟨areaIndex (4,5,9),false,(641569/1000000)⟩, ⟨areaIndex (2,5,9),false,(327533/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[273, 37, 18, 319, 280, 5, 311],⟨areaIndex (2,3,8),false,(576043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 29, 310, 314, 54, 24],⟨areaIndex (0,2,7),true,(859/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 30, 311, 315, 291, 341],⟨areaIndex (0,3,7),false,(599793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[8, 31, 312, 316, 291, 25],⟨areaIndex (0,4,7),false,(684639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 32, 313, 317, 23, 53],⟨areaIndex (1,2,7),true,(99831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 33, 314, 318, 10],⟨areaIndex (3,4,7),false,(424983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 34, 315, 319, 233, 308],⟨areaIndex (3,5,7),false,(616729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 35, 316, 320, 13, 14],⟨areaIndex (4,5,7),false,(508623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[7, 38, 313, 321, 44, 43, 8],⟨areaIndex (0,5,7),true,(98083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 39, 314, 322, 17, 332, 43],⟨areaIndex (1,5,7),true,(54053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 12, 40, 13, 63, 46, 8],⟨areaIndex (0,2,8),true,(8663/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 13, 306, 12, 346, 7],⟨areaIndex (0,4,8),false,(402541/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(402541/1000000)⟩, ⟨areaIndex (0,2,8),true,(8663/40000)⟩, ⟨areaIndex (1,5,7),true,(54053/200000)⟩,
   ⟨areaIndex (0,5,7),true,(98083/1000000)⟩, ⟨areaIndex (4,5,7),false,(508623/1000000)⟩, ⟨areaIndex (3,5,7),false,(616729/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(424983/1000000)⟩, ⟨areaIndex (1,2,7),true,(99831/1000000)⟩, ⟨areaIndex (0,4,7),false,(684639/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(599793/1000000)⟩, ⟨areaIndex (0,2,7),true,(859/5000)⟩, ⟨areaIndex (2,3,8),false,(576043/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[4, 14, 307, 13, 296, 21],⟨areaIndex (0,5,8),false,(27773/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 15, 308, 14, 62, 21, 8],⟨areaIndex (1,2,8),true,(94537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[6, 16, 309, 15, 21, 8],⟨areaIndex (3,4,8),false,(39329/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[7, 17, 310, 16, 7],⟨areaIndex (4,5,8),false,(311683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 309, 53, 17, 37, 7, 344],⟨areaIndex (0,7,8),true,(63041/500000)⟩⟩, .regular ⟨.polynomial 0,[0, 322],⟨areaIndex (0,2,3),true,(181483/250000)⟩⟩,
   .regular ⟨.polynomial 36,[323, 20],⟨areaIndex (2,3,5),true,(70379/100000)⟩⟩, .regular ⟨.polynomial 39,[8, 51, 327],⟨areaIndex (0,2,4),true,(202901/500000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 342, 333],⟨areaIndex (1,2,3),true,(285831/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 340, 329],⟨areaIndex (1,2,4),true,(187537/500000)⟩⟩,
   .regular ⟨.polynomial 44,[330, 55, 23],⟨areaIndex (2,4,5),true,(97443/250000)⟩⟩, .regular ⟨.polynomial 45,[332, 327, 27],⟨areaIndex (2,4,9),true,(63279/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(63279/200000)⟩, ⟨areaIndex (2,4,5),true,(97443/250000)⟩, ⟨areaIndex (1,2,4),true,(187537/500000)⟩,
   ⟨areaIndex (1,2,3),true,(285831/1000000)⟩, ⟨areaIndex (0,2,4),true,(202901/500000)⟩, ⟨areaIndex (2,3,5),true,(70379/100000)⟩,
   ⟨areaIndex (0,2,3),true,(181483/250000)⟩, ⟨areaIndex (0,7,8),true,(63041/500000)⟩, ⟨areaIndex (4,5,8),false,(311683/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(39329/125000)⟩, ⟨areaIndex (1,2,8),true,(94537/500000)⟩, ⟨areaIndex (0,5,8),false,(27773/62500)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 60,[27, 54, 26],⟨areaIndex (3,5,7),true,(325267/1000000)⟩⟩, .regular ⟨.polynomial 47,[28, 54, 318],⟨areaIndex (3,5,9),true,(174347/500000)⟩⟩,
   .regular ⟨.polynomial 48,[27, 321, 28],⟨areaIndex (4,5,7),true,(325779/1000000)⟩⟩, .regular ⟨.polynomial 61,[28, 64, 320],⟨areaIndex (4,5,9),true,(345689/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 337, 8, 341, 33],⟨areaIndex (0,2,7),true,(34453/200000)⟩⟩, .regular ⟨.polynomial 55,[8, 338, 7, 342, 34],⟨areaIndex (1,2,7),true,(50299/500000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 339, 343, 7, 35],⟨areaIndex (2,5,7),true,(33291/200000)⟩⟩, .regular ⟨.polynomial 5,[66, 47, 368, 12, 320],⟨areaIndex (3,5,8),true,(55267/500000)⟩⟩,
   .regular ⟨.polynomial 6,[351, 8, 350, 340, 311],⟨areaIndex (4,8,9),true,(123899/1000000)⟩⟩, .regular ⟨.polynomial 49,[377, 14, 68, 41, 309],⟨areaIndex (0,2,5),true,(98259/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 336, 369, 15, 40],⟨areaIndex (0,3,5),true,(111937/1000000)⟩⟩, .regular ⟨.polynomial 62,[358, 37, 25, 3, 28],⟨areaIndex (1,5,8),true,(1311/8000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(1311/8000)⟩, ⟨areaIndex (0,3,5),true,(111937/1000000)⟩, ⟨areaIndex (0,2,5),true,(98259/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(123899/1000000)⟩, ⟨areaIndex (3,5,8),true,(55267/500000)⟩, ⟨areaIndex (2,5,7),true,(33291/200000)⟩,
   ⟨areaIndex (1,2,7),true,(50299/500000)⟩, ⟨areaIndex (0,2,7),true,(34453/200000)⟩, ⟨areaIndex (4,5,9),true,(345689/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(325779/1000000)⟩, ⟨areaIndex (3,5,9),true,(174347/500000)⟩, ⟨areaIndex (3,5,7),true,(325267/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 65,[5, 373, 38, 18, 341, 1, 33],⟨areaIndex (2,5,8),true,(42241/250000)⟩⟩, .regular ⟨.polynomial 56,[54, 37, 339, 26, 14, 374, 264],⟨areaIndex (0,4,8),true,(24279/250000)⟩⟩,
   .regular ⟨.polynomial 11,[354, 18, 366, 16, 62, 347, 50],⟨areaIndex (0,1,7),true,(173/1000)⟩⟩, .regular ⟨.polynomial 63,[14, 347, 41, 56, 7, 348, 45],⟨areaIndex (3,7,8),true,(3527/31250)⟩⟩,
   .regular ⟨.polynomial 12,[8, 16, 333, 57, 14, 348, 46],⟨areaIndex (3,8,9),true,(2308/15625)⟩⟩, .regular ⟨.polynomial 64,[58, 67, 350, 15, 354, 13, 52],⟨areaIndex (3,4,7),true,(149661/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 44, 365, 347, 50, 2, 269],⟨areaIndex (1,7,8),true,(27691/200000)⟩⟩, .regular ⟨.polynomial 16,[366, 371, 8, 359, 387, 340, 334],⟨areaIndex (5,7,9),true,(100377/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 337, 9, 347, 10, 3, 271],⟨areaIndex (0,8,9),true,(31217/250000)⟩⟩, .regular ⟨.polynomial 18,[6, 373, 361],⟨areaIndex (0,1,9),true,(359/1000)⟩⟩,
   .regular ⟨.polynomial 19,[35, 8, 354],⟨areaIndex (0,2,4),true,(406691/1000000)⟩⟩, .regular ⟨.polynomial 57,[384, 35, 32],⟨areaIndex (0,3,4),false,(624173/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(624173/1000000)⟩, ⟨areaIndex (0,2,4),true,(406691/1000000)⟩, ⟨areaIndex (0,1,9),true,(359/1000)⟩,
   ⟨areaIndex (0,8,9),true,(31217/250000)⟩, ⟨areaIndex (5,7,9),true,(100377/1000000)⟩, ⟨areaIndex (1,7,8),true,(27691/200000)⟩,
   ⟨areaIndex (3,4,7),true,(149661/1000000)⟩, ⟨areaIndex (3,8,9),true,(2308/15625)⟩, ⟨areaIndex (3,7,8),true,(3527/31250)⟩,
   ⟨areaIndex (0,1,7),true,(173/1000)⟩, ⟨areaIndex (0,4,8),true,(24279/250000)⟩, ⟨areaIndex (2,5,8),true,(42241/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 58,[10, 31, 343],⟨areaIndex (0,4,7),true,(158099/500000)⟩⟩, .regular ⟨.polynomial 20,[11, 4, 16],⟨areaIndex (0,4,9),true,(345883/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 372, 363],⟨areaIndex (1,2,3),true,(143299/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 367, 343],⟨areaIndex (1,8,9),true,(64891/200000)⟩⟩,
   .regular ⟨.polynomial 23,[365, 361, 10],⟨areaIndex (2,3,4),true,(335661/1000000)⟩⟩, .regular ⟨.polynomial 52,[366, 358, 13],⟨areaIndex (2,3,8),true,(18679/62500)⟩⟩,
   .regular ⟨.polynomial 24,[362, 17, 55],⟨areaIndex (2,4,5),true,(390803/1000000)⟩⟩, .regular ⟨.polynomial 26,[24, 359, 11],⟨areaIndex (2,5,9),true,(44979/125000)⟩⟩,
   .regular ⟨.polynomial 28,[57, 23, 349],⟨areaIndex (4,5,9),true,(172869/500000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(609197/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,5,9),false,(327131/500000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(80021/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(80021/125000)⟩, ⟨areaIndex (2,5,9),false,(327131/500000)⟩, ⟨areaIndex (2,4,9),false,(609197/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(172869/500000)⟩, ⟨areaIndex (2,5,9),true,(44979/125000)⟩, ⟨areaIndex (2,4,5),true,(390803/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(18679/62500)⟩, ⟨areaIndex (2,3,4),true,(335661/1000000)⟩, ⟨areaIndex (1,8,9),true,(64891/200000)⟩,
   ⟨areaIndex (1,2,3),true,(143299/500000)⟩, ⟨areaIndex (0,4,9),true,(345883/1000000)⟩, ⟨areaIndex (0,4,7),true,(158099/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.support 66 ⟨areaIndex (0,4,5), areaIndex (0,5,8), areaIndex (4,5,8), (1023/1000)⟩ [44, 47] ⟨areaIndex (0,4,5),false,(110209/200000)⟩, .support 32 ⟨areaIndex (0,5,7), areaIndex (0,5,8), areaIndex (0,7,8), (1023/1000)⟩ [324, 48] ⟨areaIndex (0,5,7),false,(102817/200000)⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (1,2,5),true,(143299/500000)⟩⟩, .regular ⟨.polynomial 34,[44],⟨areaIndex (3,4,5),false,(29621/100000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (2,4,5),false,(664339/1000000)⟩⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (2,3,4),false,(609197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[356, 382, 394, 27, 16, 384],⟨areaIndex (4,7,9),true,(32651/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[356, 13, 404, 56, 32, 48],⟨areaIndex (3,5,8),true,(27763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[354, 372, 396, 39, 68, 31, 361],⟨areaIndex (5,7,8),true,(52053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[66, 29, 52, 406, 404, 371, 42],⟨areaIndex (4,5,8),true,(129093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[347, 371, 389, 391, 414, 35, 405],⟨areaIndex (0,5,8),true,(2377/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[344, 38, 19, 390, 351, 5, 382],⟨areaIndex (2,3,8),false,(115051/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(115051/200000)⟩, ⟨areaIndex (0,5,8),true,(2377/25000)⟩, ⟨areaIndex (4,5,8),true,(129093/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(52053/500000)⟩, ⟨areaIndex (3,5,8),true,(27763/250000)⟩, ⟨areaIndex (4,7,9),true,(32651/250000)⟩,
   ⟨areaIndex (2,3,4),false,(609197/1000000)⟩, ⟨areaIndex (2,4,5),false,(664339/1000000)⟩, ⟨areaIndex (3,4,5),false,(29621/100000)⟩,
   ⟨areaIndex (1,2,5),true,(143299/500000)⟩, ⟨areaIndex (0,5,7),false,(102817/200000)⟩, ⟨areaIndex (0,4,5),false,(110209/200000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 30, 381, 385, 54, 25],⟨areaIndex (0,2,7),true,(86453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 31, 382, 386, 362, 412],⟨areaIndex (0,3,7),false,(598941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[8, 32, 383, 387, 362, 26],⟨areaIndex (0,4,7),false,(682961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 33, 384, 388, 24, 53],⟨areaIndex (1,2,7),true,(10101/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 34, 385, 389, 10],⟨areaIndex (3,4,7),false,(423197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 35, 386, 390, 304, 379],⟨areaIndex (3,5,7),false,(307939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 36, 387, 391, 13, 14],⟨areaIndex (4,5,7),false,(506723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[7, 39, 384, 392, 45, 44, 8],⟨areaIndex (0,5,7),true,(24607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 40, 385, 393, 17, 403, 44],⟨areaIndex (1,5,7),true,(4253/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 12, 41, 13, 63, 47, 8],⟨areaIndex (0,2,8),true,(108909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 13, 377, 12, 417, 7],⟨areaIndex (0,4,8),false,(200117/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[4, 14, 378, 13, 22, 21],⟨areaIndex (0,5,8),false,(88099/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(88099/200000)⟩, ⟨areaIndex (0,4,8),false,(200117/500000)⟩, ⟨areaIndex (0,2,8),true,(108909/500000)⟩,
   ⟨areaIndex (1,5,7),true,(4253/15625)⟩, ⟨areaIndex (0,5,7),true,(24607/250000)⟩, ⟨areaIndex (4,5,7),false,(506723/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(307939/500000)⟩, ⟨areaIndex (3,4,7),false,(423197/1000000)⟩, ⟨areaIndex (1,2,7),true,(10101/100000)⟩,
   ⟨areaIndex (0,4,7),false,(682961/1000000)⟩, ⟨areaIndex (0,3,7),false,(598941/1000000)⟩, ⟨areaIndex (0,2,7),true,(86453/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 15, 379, 14, 62, 21, 8],⟨areaIndex (1,2,8),true,(191377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[6, 16, 380, 15, 21, 8],⟨areaIndex (3,4,8),false,(156473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[7, 17, 381, 16, 7],⟨areaIndex (4,5,8),false,(309617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 380, 54, 17, 38, 7, 415],⟨areaIndex (0,7,8),true,(5059/40000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 393],⟨areaIndex (0,2,3),true,(29053/40000)⟩⟩, .regular ⟨.polynomial 36,[394, 20],⟨areaIndex (2,3,5),true,(175989/250000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 52, 398],⟨areaIndex (0,2,4),true,(203967/500000)⟩⟩, .regular ⟨.polynomial 54,[15, 413, 404],⟨areaIndex (1,2,3),true,(28701/100000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 411, 400],⟨areaIndex (1,2,4),true,(377377/1000000)⟩⟩, .regular ⟨.polynomial 44,[401, 56, 23],⟨areaIndex (2,4,5),true,(391057/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[403, 398, 27],⟨areaIndex (2,4,9),true,(79151/250000)⟩⟩, .regular ⟨.polynomial 60,[27, 55, 26],⟨areaIndex (3,5,7),true,(164011/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(164011/500000)⟩, ⟨areaIndex (2,4,9),true,(79151/250000)⟩, ⟨areaIndex (2,4,5),true,(391057/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(377377/1000000)⟩, ⟨areaIndex (1,2,3),true,(28701/100000)⟩, ⟨areaIndex (0,2,4),true,(203967/500000)⟩,
   ⟨areaIndex (2,3,5),true,(175989/250000)⟩, ⟨areaIndex (0,2,3),true,(29053/40000)⟩, ⟨areaIndex (0,7,8),true,(5059/40000)⟩,
   ⟨areaIndex (4,5,8),false,(309617/1000000)⟩, ⟨areaIndex (3,4,8),false,(156473/500000)⟩, ⟨areaIndex (1,2,8),true,(191377/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[28, 55, 389],⟨areaIndex (3,5,9),true,(87941/250000)⟩⟩, .regular ⟨.polynomial 48,[27, 392, 28],⟨areaIndex (4,5,7),true,(326199/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[28, 65, 391],⟨areaIndex (4,5,9),true,(43249/125000)⟩⟩, .regular ⟨.polynomial 3,[10, 408, 8, 412, 33],⟨areaIndex (0,2,7),true,(34631/200000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 409, 7, 413, 34],⟨areaIndex (1,2,7),true,(4057/40000)⟩⟩, .regular ⟨.polynomial 4,[11, 410, 414, 7, 35],⟨areaIndex (2,5,7),true,(41791/250000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 48, 439, 12, 391],⟨areaIndex (3,5,8),true,(111069/1000000)⟩⟩, .regular ⟨.polynomial 6,[422, 8, 421, 411, 382],⟨areaIndex (4,8,9),true,(4957/40000)⟩⟩,
   .regular ⟨.polynomial 49,[448, 14, 69, 41, 380],⟨areaIndex (0,2,5),true,(98677/1000000)⟩⟩, .regular ⟨.polynomial 50,[0, 407, 440, 15, 40],⟨areaIndex (0,3,5),true,(112359/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[429, 37, 25, 3, 28],⟨areaIndex (1,5,8),true,(41217/250000)⟩⟩, .regular ⟨.polynomial 65,[5, 444, 38, 18, 412, 1, 33],⟨areaIndex (2,5,8),true,(3393/20000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(3393/20000)⟩, ⟨areaIndex (1,5,8),true,(41217/250000)⟩, ⟨areaIndex (0,3,5),true,(112359/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(98677/1000000)⟩, ⟨areaIndex (4,8,9),true,(4957/40000)⟩, ⟨areaIndex (3,5,8),true,(111069/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(41791/250000)⟩, ⟨areaIndex (1,2,7),true,(4057/40000)⟩, ⟨areaIndex (0,2,7),true,(34631/200000)⟩,
   ⟨areaIndex (4,5,9),true,(43249/125000)⟩, ⟨areaIndex (4,5,7),true,(326199/1000000)⟩, ⟨areaIndex (3,5,9),true,(87941/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 56,[55, 37, 410, 26, 14, 445, 335],⟨areaIndex (0,4,8),true,(48809/500000)⟩⟩, .regular ⟨.polynomial 11,[425, 18, 437, 16, 63, 418, 51],⟨areaIndex (0,1,7),true,(17469/100000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 418, 41, 57, 7, 419, 45],⟨areaIndex (3,7,8),true,(114067/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 16, 404, 58, 14, 419, 46],⟨areaIndex (3,8,9),true,(149163/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[59, 68, 421, 15, 425, 13, 53],⟨areaIndex (3,4,7),true,(150679/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 44, 436, 418, 50, 2, 340],⟨areaIndex (1,7,8),true,(139217/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[437, 442, 8, 430, 458, 411, 405],⟨areaIndex (5,7,9),true,(4017/40000)⟩⟩, .regular ⟨.polynomial 17,[26, 408, 9, 418, 10, 3, 342],⟨areaIndex (0,8,9),true,(7829/62500)⟩⟩,
   .regular ⟨.polynomial 18,[6, 444, 432],⟨areaIndex (0,1,9),true,(36069/100000)⟩⟩, .regular ⟨.polynomial 19,[35, 8, 425],⟨areaIndex (0,2,4),true,(102109/250000)⟩⟩,
   .regular ⟨.polynomial 57,[455, 35, 32],⟨areaIndex (0,3,4),false,(31009/50000)⟩⟩, .regular ⟨.polynomial 58,[10, 31, 414],⟨areaIndex (0,4,7),true,(317093/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(317093/1000000)⟩, ⟨areaIndex (0,3,4),false,(31009/50000)⟩, ⟨areaIndex (0,2,4),true,(102109/250000)⟩,
   ⟨areaIndex (0,1,9),true,(36069/100000)⟩, ⟨areaIndex (0,8,9),true,(7829/62500)⟩, ⟨areaIndex (5,7,9),true,(4017/40000)⟩,
   ⟨areaIndex (1,7,8),true,(139217/1000000)⟩, ⟨areaIndex (3,4,7),true,(150679/1000000)⟩, ⟨areaIndex (3,8,9),true,(149163/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(114067/1000000)⟩, ⟨areaIndex (0,1,7),true,(17469/100000)⟩, ⟨areaIndex (0,4,8),true,(48809/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[11, 4, 16],⟨areaIndex (0,4,9),true,(346807/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 443, 434],⟨areaIndex (1,2,3),true,(11497/40000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 438, 414],⟨areaIndex (1,8,9),true,(325217/1000000)⟩⟩, .regular ⟨.polynomial 23,[436, 432, 10],⟨areaIndex (2,3,4),true,(336679/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[437, 429, 13],⟨areaIndex (2,3,8),true,(300067/1000000)⟩⟩, .regular ⟨.polynomial 24,[433, 17, 55],⟨areaIndex (2,4,5),true,(391743/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 430, 11],⟨areaIndex (2,5,9),true,(360589/1000000)⟩⟩, .regular ⟨.polynomial 28,[57, 23, 420],⟨areaIndex (4,5,9),true,(173009/500000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(608257/1000000)⟩⟩, .regular ⟨.polynomial 30,[1],⟨areaIndex (2,5,9),false,(326991/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(639411/1000000)⟩⟩, .support 66 ⟨areaIndex (0,4,5), areaIndex (0,5,8), areaIndex (4,5,8), (1023/1000)⟩ [44, 47] ⟨areaIndex (0,4,5),false,(67969/125000)⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(67969/125000)⟩, ⟨areaIndex (4,5,9),false,(639411/1000000)⟩, ⟨areaIndex (2,5,9),false,(326991/500000)⟩,
   ⟨areaIndex (2,4,9),false,(608257/1000000)⟩, ⟨areaIndex (4,5,9),true,(173009/500000)⟩, ⟨areaIndex (2,5,9),true,(360589/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(391743/1000000)⟩, ⟨areaIndex (2,3,8),true,(300067/1000000)⟩, ⟨areaIndex (2,3,4),true,(336679/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(325217/1000000)⟩, ⟨areaIndex (1,2,3),true,(11497/40000)⟩, ⟨areaIndex (0,4,9),true,(346807/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.support 32 ⟨areaIndex (0,5,7), areaIndex (0,5,8), areaIndex (0,7,8), (1023/1000)⟩ [395, 48] ⟨areaIndex (0,5,7),false,(510667/1000000)⟩, .regular ⟨.polynomial 33,[11],⟨areaIndex (1,2,5),true,(11497/40000)⟩⟩,
   .regular ⟨.polynomial 34,[44],⟨areaIndex (3,4,5),false,(74011/250000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (2,4,5),false,(663321/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10],⟨areaIndex (2,3,4),false,(608257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[427, 453, 465, 27, 16, 455],⟨areaIndex (4,7,9),true,(817/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[427, 13, 475, 56, 32, 48],⟨areaIndex (3,5,8),true,(111363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[425, 443, 467, 39, 68, 31, 432],⟨areaIndex (5,7,8),true,(13027/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[66, 29, 52, 477, 475, 442, 42],⟨areaIndex (4,5,8),true,(129209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[418, 442, 460, 462, 485, 35, 476],⟨areaIndex (0,5,8),true,(95127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[415, 38, 19, 461, 422, 5, 453],⟨areaIndex (2,3,8),false,(114967/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 30, 452, 456, 54, 25],⟨areaIndex (0,2,7),true,(347/2000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(347/2000)⟩, ⟨areaIndex (2,3,8),false,(114967/200000)⟩, ⟨areaIndex (0,5,8),true,(95127/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(129209/1000000)⟩, ⟨areaIndex (5,7,8),true,(13027/125000)⟩, ⟨areaIndex (3,5,8),true,(111363/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(817/6250)⟩, ⟨areaIndex (2,3,4),false,(608257/1000000)⟩, ⟨areaIndex (2,4,5),false,(663321/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(74011/250000)⟩, ⟨areaIndex (1,2,5),true,(11497/40000)⟩, ⟨areaIndex (0,5,7),false,(510667/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 31, 453, 457, 433, 483],⟨areaIndex (0,3,7),false,(59849/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[8, 32, 454, 458, 433, 26],⟨areaIndex (0,4,7),false,(341049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 33, 455, 459, 24, 53],⟨areaIndex (1,2,7),true,(20329/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 34, 456, 460, 10],⟨areaIndex (3,4,7),false,(422257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 35, 457, 461, 375, 450],⟨areaIndex (3,5,7),false,(153857/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 36, 458, 462, 13, 14],⟨areaIndex (4,5,7),false,(505747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[7, 39, 455, 463, 45, 44, 8],⟨areaIndex (0,5,7),true,(98619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 40, 456, 464, 17, 474, 44],⟨areaIndex (1,5,7),true,(17083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 12, 41, 13, 63, 47, 8],⟨areaIndex (0,2,8),true,(218501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 13, 448, 12, 488, 7],⟨areaIndex (0,4,8),false,(399013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[4, 14, 449, 13, 22, 21],⟨areaIndex (0,5,8),false,(435311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 15, 450, 14, 62, 21, 8],⟨areaIndex (1,2,8),true,(1541/8000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(1541/8000)⟩, ⟨areaIndex (0,5,8),false,(435311/1000000)⟩, ⟨areaIndex (0,4,8),false,(399013/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(218501/1000000)⟩, ⟨areaIndex (1,5,7),true,(17083/62500)⟩, ⟨areaIndex (0,5,7),true,(98619/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(505747/1000000)⟩, ⟨areaIndex (3,5,7),false,(153857/250000)⟩, ⟨areaIndex (3,4,7),false,(422257/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(20329/200000)⟩, ⟨areaIndex (0,4,7),false,(341049/500000)⟩, ⟨areaIndex (0,3,7),false,(59849/100000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[6, 16, 451, 15, 21, 8],⟨areaIndex (3,4,8),false,(312037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[7, 17, 452, 16, 7],⟨areaIndex (4,5,8),false,(308531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 451, 54, 17, 38, 7, 486],⟨areaIndex (0,7,8),true,(63341/500000)⟩⟩, .regular ⟨.polynomial 0,[0, 464],⟨areaIndex (0,2,3),true,(181633/250000)⟩⟩,
   .regular ⟨.polynomial 36,[465, 20],⟨areaIndex (2,3,5),true,(352033/500000)⟩⟩, .regular ⟨.polynomial 39,[8, 52, 469],⟨areaIndex (0,2,4),true,(409119/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 484, 475],⟨areaIndex (1,2,3),true,(57529/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 482, 471],⟨areaIndex (1,2,4),true,(3029/8000)⟩⟩,
   .regular ⟨.polynomial 44,[472, 56, 23],⟨areaIndex (2,4,5),true,(391859/1000000)⟩⟩, .regular ⟨.polynomial 45,[474, 469, 27],⟨areaIndex (2,4,9),true,(3959/12500)⟩⟩,
   .regular ⟨.polynomial 60,[27, 55, 26],⟨areaIndex (3,5,7),true,(164823/500000)⟩⟩, .regular ⟨.polynomial 47,[28, 55, 460],⟨areaIndex (3,5,9),true,(176763/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(176763/500000)⟩, ⟨areaIndex (3,5,7),true,(164823/500000)⟩, ⟨areaIndex (2,4,9),true,(3959/12500)⟩,
   ⟨areaIndex (2,4,5),true,(391859/1000000)⟩, ⟨areaIndex (1,2,4),true,(3029/8000)⟩, ⟨areaIndex (1,2,3),true,(57529/200000)⟩,
   ⟨areaIndex (0,2,4),true,(409119/1000000)⟩, ⟨areaIndex (2,3,5),true,(352033/500000)⟩, ⟨areaIndex (0,2,3),true,(181633/250000)⟩,
   ⟨areaIndex (0,7,8),true,(63341/500000)⟩, ⟨areaIndex (4,5,8),false,(308531/1000000)⟩, ⟨areaIndex (3,4,8),false,(312037/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 48,[27, 463, 28],⟨areaIndex (4,5,7),true,(13057/40000)⟩⟩, .regular ⟨.polynomial 61,[28, 65, 462],⟨areaIndex (4,5,9),true,(173067/500000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 479, 8, 483, 33],⟨areaIndex (0,2,7),true,(43409/250000)⟩⟩, .regular ⟨.polynomial 55,[8, 480, 7, 484, 34],⟨areaIndex (1,2,7),true,(101869/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 481, 485, 7, 35],⟨areaIndex (2,5,7),true,(83781/500000)⟩⟩, .regular ⟨.polynomial 5,[67, 48, 510, 12, 462],⟨areaIndex (3,5,8),true,(55687/500000)⟩⟩,
   .regular ⟨.polynomial 6,[493, 8, 492, 482, 453],⟨areaIndex (4,8,9),true,(123939/1000000)⟩⟩, .regular ⟨.polynomial 49,[519, 14, 69, 41, 451],⟨areaIndex (0,2,5),true,(12363/125000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 478, 511, 15, 40],⟨areaIndex (0,3,5),true,(112579/1000000)⟩⟩, .regular ⟨.polynomial 62,[500, 37, 25, 3, 28],⟨areaIndex (1,5,8),true,(165451/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 515, 38, 18, 483, 1, 33],⟨areaIndex (2,5,8),true,(170043/1000000)⟩⟩, .regular ⟨.polynomial 56,[55, 37, 481, 26, 14, 516, 406],⟨areaIndex (0,4,8),true,(48947/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(48947/500000)⟩, ⟨areaIndex (2,5,8),true,(170043/1000000)⟩, ⟨areaIndex (1,5,8),true,(165451/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(112579/1000000)⟩, ⟨areaIndex (0,2,5),true,(12363/125000)⟩, ⟨areaIndex (4,8,9),true,(123939/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(55687/500000)⟩, ⟨areaIndex (2,5,7),true,(83781/500000)⟩, ⟨areaIndex (1,2,7),true,(101869/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(43409/250000)⟩, ⟨areaIndex (4,5,9),true,(173067/500000)⟩, ⟨areaIndex (4,5,7),true,(13057/40000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 11,[496, 18, 508, 16, 63, 489, 51],⟨areaIndex (0,1,7),true,(17559/100000)⟩⟩, .regular ⟨.polynomial 63,[14, 489, 41, 57, 7, 490, 45],⟨areaIndex (3,7,8),true,(114729/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 16, 475, 58, 14, 490, 46],⟨areaIndex (3,8,9),true,(149947/1000000)⟩⟩, .regular ⟨.polynomial 64,[59, 68, 492, 15, 496, 13, 53],⟨areaIndex (3,4,7),true,(30239/200000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 44, 507, 489, 50, 2, 411],⟨areaIndex (1,7,8),true,(139639/1000000)⟩⟩, .regular ⟨.polynomial 16,[508, 513, 8, 501, 529, 482, 476],⟨areaIndex (5,7,9),true,(2009/20000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 479, 9, 489, 10, 3, 413],⟨areaIndex (0,8,9),true,(31369/250000)⟩⟩, .regular ⟨.polynomial 18,[6, 515, 503],⟨areaIndex (0,1,9),true,(36159/100000)⟩⟩,
   .regular ⟨.polynomial 19,[35, 8, 496],⟨areaIndex (0,2,4),true,(81879/200000)⟩⟩, .regular ⟨.polynomial 57,[526, 35, 32],⟨areaIndex (0,3,4),false,(12361/20000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 31, 485],⟨areaIndex (0,4,7),true,(39697/125000)⟩⟩, .regular ⟨.polynomial 20,[11, 4, 16],⟨areaIndex (0,4,9),true,(347309/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(347309/1000000)⟩, ⟨areaIndex (0,4,7),true,(39697/125000)⟩, ⟨areaIndex (0,3,4),false,(12361/20000)⟩,
   ⟨areaIndex (0,2,4),true,(81879/200000)⟩, ⟨areaIndex (0,1,9),true,(36159/100000)⟩, ⟨areaIndex (0,8,9),true,(31369/250000)⟩,
   ⟨areaIndex (5,7,9),true,(2009/20000)⟩, ⟨areaIndex (1,7,8),true,(139639/1000000)⟩, ⟨areaIndex (3,4,7),true,(30239/200000)⟩,
   ⟨areaIndex (3,8,9),true,(149947/1000000)⟩, ⟨areaIndex (3,7,8),true,(114729/1000000)⟩, ⟨areaIndex (0,1,7),true,(17559/100000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 59,[20, 514, 505],⟨areaIndex (1,2,3),true,(287869/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 509, 485],⟨areaIndex (1,8,9),true,(325639/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[507, 503, 10],⟨areaIndex (2,3,4),true,(67439/200000)⟩⟩, .regular ⟨.polynomial 52,[508, 500, 13],⟨areaIndex (2,3,8),true,(300729/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[504, 17, 55],⟨areaIndex (2,4,5),true,(98063/250000)⟩⟩, .regular ⟨.polynomial 26,[24, 501, 11],⟨areaIndex (2,5,9),true,(90253/250000)⟩⟩,
   .regular ⟨.polynomial 28,[57, 23, 491],⟨areaIndex (4,5,9),true,(86537/250000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(151937/250000)⟩⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,5,9),false,(163463/250000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(159747/250000)⟩⟩,
   .support 66 ⟨areaIndex (0,4,5), areaIndex (0,5,8), areaIndex (4,5,8), (1023/1000)⟩ [44, 47] ⟨areaIndex (0,4,5),false,(268533/500000)⟩, .support 32 ⟨areaIndex (0,5,7), areaIndex (0,5,8), areaIndex (0,7,8), (1023/1000)⟩ [466, 48] ⟨areaIndex (0,5,7),false,(506163/1000000)⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(506163/1000000)⟩, ⟨areaIndex (0,4,5),false,(268533/500000)⟩, ⟨areaIndex (4,5,9),false,(159747/250000)⟩,
   ⟨areaIndex (2,5,9),false,(163463/250000)⟩, ⟨areaIndex (2,4,9),false,(151937/250000)⟩, ⟨areaIndex (4,5,9),true,(86537/250000)⟩,
   ⟨areaIndex (2,5,9),true,(90253/250000)⟩, ⟨areaIndex (2,4,5),true,(98063/250000)⟩, ⟨areaIndex (2,3,8),true,(300729/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(67439/200000)⟩, ⟨areaIndex (1,8,9),true,(325639/1000000)⟩, ⟨areaIndex (1,2,3),true,(287869/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 33,[11],⟨areaIndex (1,2,5),true,(287869/1000000)⟩⟩, .regular ⟨.polynomial 34,[44],⟨areaIndex (3,4,5),false,(147967/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (2,4,5),false,(132561/200000)⟩⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (2,3,4),false,(151937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[498, 524, 536, 27, 16, 526],⟨areaIndex (4,7,9),true,(130783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[498, 13, 546, 56, 32, 48],⟨areaIndex (3,5,8),true,(27883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[496, 514, 538, 39, 68, 31, 503],⟨areaIndex (5,7,8),true,(104279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[66, 29, 52, 548, 546, 513, 42],⟨areaIndex (4,5,8),true,(16159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[489, 513, 531, 533, 556, 35, 547],⟨areaIndex (0,5,8),true,(95151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[486, 38, 19, 532, 493, 5, 524],⟨areaIndex (2,3,8),false,(574607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 30, 523, 527, 54, 25],⟨areaIndex (0,2,7),true,(2716/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 31, 524, 528, 504, 554],⟨areaIndex (0,3,7),false,(119649/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(119649/200000)⟩, ⟨areaIndex (0,2,7),true,(2716/15625)⟩, ⟨areaIndex (2,3,8),false,(574607/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(95151/1000000)⟩, ⟨areaIndex (4,5,8),true,(16159/125000)⟩, ⟨areaIndex (5,7,8),true,(104279/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(27883/250000)⟩, ⟨areaIndex (4,7,9),true,(130783/1000000)⟩, ⟨areaIndex (2,3,4),false,(151937/250000)⟩,
   ⟨areaIndex (2,4,5),false,(132561/200000)⟩, ⟨areaIndex (3,4,5),false,(147967/500000)⟩, ⟨areaIndex (1,2,5),true,(287869/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[8, 32, 525, 529, 504, 26],⟨areaIndex (0,4,7),false,(136327/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 33, 526, 530, 24, 53],⟨areaIndex (1,2,7),true,(101989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 34, 527, 531, 10],⟨areaIndex (3,4,7),false,(105437/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 35, 528, 532, 446, 521],⟨areaIndex (3,5,7),false,(38449/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 36, 529, 533, 13, 14],⟨areaIndex (4,5,7),false,(12631/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[7, 39, 526, 534, 45, 44, 8],⟨areaIndex (0,5,7),true,(98721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 40, 527, 535, 17, 545, 44],⟨areaIndex (1,5,7),true,(273973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 12, 41, 13, 63, 47, 8],⟨areaIndex (0,2,8),true,(1751/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 13, 519, 12, 559, 7],⟨areaIndex (0,4,8),false,(199181/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[4, 14, 520, 13, 22, 21],⟨areaIndex (0,5,8),false,(430301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 15, 521, 14, 62, 21, 8],⟨areaIndex (1,2,8),true,(1933/10000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[6, 16, 522, 15, 21, 8],⟨areaIndex (3,4,8),false,(311543/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(311543/1000000)⟩, ⟨areaIndex (1,2,8),true,(1933/10000)⟩, ⟨areaIndex (0,5,8),false,(430301/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(199181/500000)⟩, ⟨areaIndex (0,2,8),true,(1751/8000)⟩, ⟨areaIndex (1,5,7),true,(273973/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(98721/1000000)⟩, ⟨areaIndex (4,5,7),false,(12631/25000)⟩, ⟨areaIndex (3,5,7),false,(38449/62500)⟩,
   ⟨areaIndex (3,4,7),false,(105437/250000)⟩, ⟨areaIndex (1,2,7),true,(101989/1000000)⟩, ⟨areaIndex (0,4,7),false,(136327/200000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[7, 17, 523, 16, 7],⟨areaIndex (4,5,8),false,(307961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 522, 54, 17, 38, 7, 557],⟨areaIndex (0,7,8),true,(25359/200000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 535],⟨areaIndex (0,2,3),true,(145329/200000)⟩⟩, .regular ⟨.polynomial 36,[536, 20],⟨areaIndex (2,3,5),true,(704129/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 52, 540],⟨areaIndex (0,2,4),true,(409769/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 555, 546],⟨areaIndex (1,2,3),true,(287989/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 553, 542],⟨areaIndex (1,2,4),true,(3793/10000)⟩⟩, .regular ⟨.polynomial 44,[543, 56, 23],⟨areaIndex (2,4,5),true,(78463/200000)⟩⟩,
   .regular ⟨.polynomial 45,[545, 540, 27],⟨areaIndex (2,4,9),true,(316783/1000000)⟩⟩, .regular ⟨.polynomial 60,[27, 55, 26],⟨areaIndex (3,5,7),true,(16527/50000)⟩⟩,
   .regular ⟨.polynomial 47,[28, 55, 531],⟨areaIndex (3,5,9),true,(354479/1000000)⟩⟩, .regular ⟨.polynomial 48,[27, 534, 28],⟨areaIndex (4,5,7),true,(326551/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(326551/1000000)⟩, ⟨areaIndex (3,5,9),true,(354479/1000000)⟩, ⟨areaIndex (3,5,7),true,(16527/50000)⟩,
   ⟨areaIndex (2,4,9),true,(316783/1000000)⟩, ⟨areaIndex (2,4,5),true,(78463/200000)⟩, ⟨areaIndex (1,2,4),true,(3793/10000)⟩,
   ⟨areaIndex (1,2,3),true,(287989/1000000)⟩, ⟨areaIndex (0,2,4),true,(409769/1000000)⟩, ⟨areaIndex (2,3,5),true,(704129/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(145329/200000)⟩, ⟨areaIndex (0,7,8),true,(25359/200000)⟩, ⟨areaIndex (4,5,8),false,(307961/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 61,[28, 65, 533],⟨areaIndex (4,5,9),true,(346211/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 550, 8, 554, 33],⟨areaIndex (0,2,7),true,(86949/500000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 551, 7, 555, 34],⟨areaIndex (1,2,7),true,(102111/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 552, 556, 7, 35],⟨areaIndex (2,5,7),true,(83891/500000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 48, 581, 12, 533],⟨areaIndex (3,5,8),true,(111539/1000000)⟩⟩, .regular ⟨.polynomial 6,[564, 8, 563, 553, 524],⟨areaIndex (4,8,9),true,(123947/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[590, 14, 69, 41, 522],⟨areaIndex (0,2,5),true,(3961/40000)⟩⟩, .regular ⟨.polynomial 50,[0, 549, 582, 15, 40],⟨areaIndex (0,3,5),true,(28173/250000)⟩⟩,
   .regular ⟨.polynomial 62,[571, 37, 25, 3, 28],⟨areaIndex (1,5,8),true,(165777/1000000)⟩⟩, .regular ⟨.polynomial 65,[5, 586, 38, 18, 554, 1, 33],⟨areaIndex (2,5,8),true,(170261/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[55, 37, 552, 26, 14, 587, 477],⟨areaIndex (0,4,8),true,(98043/1000000)⟩⟩, .regular ⟨.polynomial 11,[567, 18, 579, 16, 63, 560, 51],⟨areaIndex (0,1,7),true,(88039/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(88039/500000)⟩, ⟨areaIndex (0,4,8),true,(98043/1000000)⟩, ⟨areaIndex (2,5,8),true,(170261/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(165777/1000000)⟩, ⟨areaIndex (0,3,5),true,(28173/250000)⟩, ⟨areaIndex (0,2,5),true,(3961/40000)⟩,
   ⟨areaIndex (4,8,9),true,(123947/1000000)⟩, ⟨areaIndex (3,5,8),true,(111539/1000000)⟩, ⟨areaIndex (2,5,7),true,(83891/500000)⟩,
   ⟨areaIndex (1,2,7),true,(102111/1000000)⟩, ⟨areaIndex (0,2,7),true,(86949/500000)⟩, ⟨areaIndex (4,5,9),true,(346211/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 63,[14, 560, 41, 57, 7, 561, 45],⟨areaIndex (3,7,8),true,(2877/25000)⟩⟩, .regular ⟨.polynomial 12,[8, 16, 546, 58, 14, 561, 46],⟨areaIndex (3,8,9),true,(150359/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[59, 68, 563, 15, 567, 13, 53],⟨areaIndex (3,4,7),true,(18933/125000)⟩⟩, .regular ⟨.polynomial 15,[21, 44, 578, 560, 50, 2, 482],⟨areaIndex (1,7,8),true,(69933/500000)⟩⟩,
   .regular ⟨.polynomial 16,[579, 584, 8, 572, 600, 553, 547],⟨areaIndex (5,7,9),true,(50231/500000)⟩⟩, .regular ⟨.polynomial 17,[26, 550, 9, 560, 10, 3, 484],⟨areaIndex (0,8,9),true,(31397/250000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 586, 574],⟨areaIndex (0,1,9),true,(181039/500000)⟩⟩, .regular ⟨.polynomial 19,[35, 8, 567],⟨areaIndex (0,2,4),true,(204959/500000)⟩⟩,
   .regular ⟨.polynomial 57,[597, 35, 32],⟨areaIndex (0,3,4),false,(123381/200000)⟩⟩, .regular ⟨.polynomial 58,[10, 31, 556],⟨areaIndex (0,4,7),true,(158919/500000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 4, 16],⟨areaIndex (0,4,9),true,(173789/500000)⟩⟩, .regular ⟨.polynomial 59,[20, 585, 576],⟨areaIndex (1,2,3),true,(288111/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(288111/1000000)⟩, ⟨areaIndex (0,4,9),true,(173789/500000)⟩, ⟨areaIndex (0,4,7),true,(158919/500000)⟩,
   ⟨areaIndex (0,3,4),false,(123381/200000)⟩, ⟨areaIndex (0,2,4),true,(204959/500000)⟩, ⟨areaIndex (0,1,9),true,(181039/500000)⟩,
   ⟨areaIndex (0,8,9),true,(31397/250000)⟩, ⟨areaIndex (5,7,9),true,(50231/500000)⟩, ⟨areaIndex (1,7,8),true,(69933/500000)⟩,
   ⟨areaIndex (3,4,7),true,(18933/125000)⟩, ⟨areaIndex (3,8,9),true,(150359/1000000)⟩, ⟨areaIndex (3,7,8),true,(2877/25000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 22,[8, 580, 556],⟨areaIndex (1,8,9),true,(162933/500000)⟩⟩, .regular ⟨.polynomial 23,[578, 574, 10],⟨areaIndex (2,3,4),true,(42183/125000)⟩⟩,
   .regular ⟨.polynomial 52,[579, 571, 13],⟨areaIndex (2,3,8),true,(7527/25000)⟩⟩, .regular ⟨.polynomial 24,[575, 17, 55],⟨areaIndex (2,4,5),true,(392533/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 572, 11],⟨areaIndex (2,5,9),true,(90311/250000)⟩⟩, .regular ⟨.polynomial 28,[57, 23, 562],⟨areaIndex (4,5,9),true,(346219/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(607467/1000000)⟩⟩, .regular ⟨.polynomial 30,[1],⟨areaIndex (2,5,9),false,(653781/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(159689/250000)⟩⟩, .support 66 ⟨areaIndex (0,4,5), areaIndex (0,5,8), areaIndex (4,5,8), (1023/1000)⟩ [44, 47] ⟨areaIndex (0,4,5),false,(265771/500000)⟩,
   .support 32 ⟨areaIndex (0,5,7), areaIndex (0,5,8), areaIndex (0,7,8), (1023/1000)⟩ [537, 48] ⟨areaIndex (0,5,7),false,(125471/250000)⟩, .regular ⟨.polynomial 33,[11],⟨areaIndex (1,2,5),true,(288111/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(288111/1000000)⟩, ⟨areaIndex (0,5,7),false,(125471/250000)⟩, ⟨areaIndex (0,4,5),false,(265771/500000)⟩,
   ⟨areaIndex (4,5,9),false,(159689/250000)⟩, ⟨areaIndex (2,5,9),false,(653781/1000000)⟩, ⟨areaIndex (2,4,9),false,(607467/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(346219/1000000)⟩, ⟨areaIndex (2,5,9),true,(90311/250000)⟩, ⟨areaIndex (2,4,5),true,(392533/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(7527/25000)⟩, ⟨areaIndex (2,3,4),true,(42183/125000)⟩, ⟨areaIndex (1,8,9),true,(162933/500000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 34,[44],⟨areaIndex (3,4,5),false,(295871/1000000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (2,4,5),false,(82817/125000)⟩⟩,
   .regular ⟨.polynomial 35,[10],⟨areaIndex (2,3,4),false,(607467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[569, 595, 607, 27, 16, 597],⟨areaIndex (4,7,9),true,(130817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[569, 13, 617, 56, 32, 48],⟨areaIndex (3,5,8),true,(111621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[567, 585, 609, 39, 68, 31, 574],⟨areaIndex (5,7,8),true,(52157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[66, 29, 52, 619, 617, 584, 42],⟨areaIndex (4,5,8),true,(64653/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[560, 584, 602, 604, 627, 35, 618],⟨areaIndex (0,5,8),true,(95163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[557, 38, 19, 603, 564, 5, 595],⟨areaIndex (2,3,8),false,(574481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 30, 594, 598, 54, 25],⟨areaIndex (0,2,7),true,(174001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 31, 595, 599, 575, 625],⟨areaIndex (0,3,7),false,(59811/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[8, 32, 596, 600, 575, 26],⟨areaIndex (0,4,7),false,(85173/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(85173/125000)⟩, ⟨areaIndex (0,3,7),false,(59811/100000)⟩, ⟨areaIndex (0,2,7),true,(174001/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(574481/1000000)⟩, ⟨areaIndex (0,5,8),true,(95163/1000000)⟩, ⟨areaIndex (4,5,8),true,(64653/500000)⟩,
   ⟨areaIndex (5,7,8),true,(52157/500000)⟩, ⟨areaIndex (3,5,8),true,(111621/1000000)⟩, ⟨areaIndex (4,7,9),true,(130817/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(607467/1000000)⟩, ⟨areaIndex (2,4,5),false,(82817/125000)⟩, ⟨areaIndex (3,4,5),false,(295871/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 33, 597, 601, 24, 53],⟨areaIndex (1,2,7),true,(102177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 34, 598, 602, 10],⟨areaIndex (3,4,7),false,(421467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 35, 599, 603, 517, 592],⟨areaIndex (3,5,7),false,(615049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 36, 600, 604, 13, 14],⟨areaIndex (4,5,7),false,(504971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[7, 39, 597, 605, 45, 44, 8],⟨areaIndex (0,5,7),true,(49387/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 40, 598, 606, 17, 616, 44],⟨areaIndex (1,5,7),true,(34291/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 12, 41, 13, 63, 47, 8],⟨areaIndex (0,2,8),true,(219077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[3, 13, 590, 12, 630, 7],⟨areaIndex (0,4,8),false,(398011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[4, 14, 591, 13, 22, 21],⟨areaIndex (0,5,8),false,(85211/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 15, 592, 14, 62, 21, 8],⟨areaIndex (1,2,8),true,(96833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[6, 16, 593, 15, 21, 8],⟨areaIndex (3,4,8),false,(38909/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[7, 17, 594, 16, 7],⟨areaIndex (4,5,8),false,(307657/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(307657/1000000)⟩, ⟨areaIndex (3,4,8),false,(38909/125000)⟩, ⟨areaIndex (1,2,8),true,(96833/500000)⟩,
   ⟨areaIndex (0,5,8),false,(85211/200000)⟩, ⟨areaIndex (0,4,8),false,(398011/1000000)⟩, ⟨areaIndex (0,2,8),true,(219077/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(34291/125000)⟩, ⟨areaIndex (0,5,7),true,(49387/500000)⟩, ⟨areaIndex (4,5,7),false,(504971/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(615049/1000000)⟩, ⟨areaIndex (3,4,7),false,(421467/1000000)⟩, ⟨areaIndex (1,2,7),true,(102177/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 593, 54, 17, 38, 7, 628],⟨areaIndex (0,7,8),true,(25371/200000)⟩⟩, .regular ⟨.polynomial 0,[0, 606],⟨areaIndex (0,2,3),true,(145341/200000)⟩⟩,
   .regular ⟨.polynomial 36,[607, 20],⟨areaIndex (2,3,5),true,(176041/250000)⟩⟩, .regular ⟨.polynomial 39,[8, 52, 611],⟨areaIndex (0,2,4),true,(10253/25000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 626, 617],⟨areaIndex (1,2,3),true,(288177/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 624, 613],⟨areaIndex (1,2,4),true,(189833/500000)⟩⟩,
   .regular ⟨.polynomial 44,[614, 56, 23],⟨areaIndex (2,4,5),true,(392567/1000000)⟩⟩, .regular ⟨.polynomial 45,[616, 611, 27],⟨areaIndex (2,4,9),true,(316817/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[27, 55, 26],⟨areaIndex (3,5,7),true,(66203/200000)⟩⟩, .regular ⟨.polynomial 47,[28, 55, 602],⟨areaIndex (3,5,9),true,(17749/50000)⟩⟩,
   .regular ⟨.polynomial 48,[27, 605, 28],⟨areaIndex (4,5,7),true,(16331/50000)⟩⟩, .regular ⟨.polynomial 61,[28, 65, 604],⟨areaIndex (4,5,9),true,(346253/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(346253/1000000)⟩, ⟨areaIndex (4,5,7),true,(16331/50000)⟩, ⟨areaIndex (3,5,9),true,(17749/50000)⟩,
   ⟨areaIndex (3,5,7),true,(66203/200000)⟩, ⟨areaIndex (2,4,9),true,(316817/1000000)⟩, ⟨areaIndex (2,4,5),true,(392567/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(189833/500000)⟩, ⟨areaIndex (1,2,3),true,(288177/1000000)⟩, ⟨areaIndex (0,2,4),true,(10253/25000)⟩,
   ⟨areaIndex (2,3,5),true,(176041/250000)⟩, ⟨areaIndex (0,2,3),true,(145341/200000)⟩, ⟨areaIndex (0,7,8),true,(25371/200000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 3,[10, 621, 8, 625, 33],⟨areaIndex (0,2,7),true,(174041/1000000)⟩⟩, .regular ⟨.polynomial 55,[8, 622, 7, 626, 34],⟨areaIndex (1,2,7),true,(102243/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 623, 627, 7, 35],⟨areaIndex (2,5,7),true,(167903/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 48, 652, 12, 604],⟨areaIndex (3,5,8),true,(893/8000)⟩⟩,
   .regular ⟨.polynomial 6,[635, 8, 634, 624, 595],⟨areaIndex (4,8,9),true,(123951/1000000)⟩⟩, .regular ⟨.polynomial 49,[661, 14, 69, 41, 593],⟨areaIndex (0,2,5),true,(6193/62500)⟩⟩,
   .regular ⟨.polynomial 50,[0, 620, 653, 15, 40],⟨areaIndex (0,3,5),true,(7047/62500)⟩⟩, .regular ⟨.polynomial 62,[642, 37, 25, 3, 28],⟨areaIndex (1,5,8),true,(41489/250000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 657, 38, 18, 625, 1, 33],⟨areaIndex (2,5,8),true,(8519/50000)⟩⟩, .regular ⟨.polynomial 56,[55, 37, 623, 26, 14, 658, 548],⟨areaIndex (0,4,8),true,(49061/500000)⟩⟩,
   .regular ⟨.polynomial 11,[638, 18, 650, 16, 63, 631, 51],⟨areaIndex (0,1,7),true,(22043/125000)⟩⟩, .regular ⟨.polynomial 63,[14, 631, 41, 57, 7, 632, 45],⟨areaIndex (3,7,8),true,(23053/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23053/200000)⟩, ⟨areaIndex (0,1,7),true,(22043/125000)⟩, ⟨areaIndex (0,4,8),true,(49061/500000)⟩,
   ⟨areaIndex (2,5,8),true,(8519/50000)⟩, ⟨areaIndex (1,5,8),true,(41489/250000)⟩, ⟨areaIndex (0,3,5),true,(7047/62500)⟩,
   ⟨areaIndex (0,2,5),true,(6193/62500)⟩, ⟨areaIndex (4,8,9),true,(123951/1000000)⟩, ⟨areaIndex (3,5,8),true,(893/8000)⟩,
   ⟨areaIndex (2,5,7),true,(167903/1000000)⟩, ⟨areaIndex (1,2,7),true,(102243/1000000)⟩, ⟨areaIndex (0,2,7),true,(174041/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 12,[8, 16, 617, 58, 14, 632, 46],⟨areaIndex (3,8,9),true,(6023/40000)⟩⟩, .regular ⟨.polynomial 64,[59, 68, 634, 15, 638, 13, 53],⟨areaIndex (3,4,7),true,(30321/200000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 44, 649, 631, 50, 2, 553],⟨areaIndex (1,7,8),true,(34997/250000)⟩⟩, .regular ⟨.polynomial 16,[650, 655, 8, 643, 671, 624, 618],⟨areaIndex (5,7,9),true,(100469/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 621, 9, 631, 10, 3, 555],⟨areaIndex (0,8,9),true,(62823/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 657, 645],⟨areaIndex (0,1,9),true,(45293/125000)⟩⟩,
   .regular ⟨.polynomial 19,[35, 8, 638],⟨areaIndex (0,2,4),true,(410199/1000000)⟩⟩, .regular ⟨.polynomial 67,[18, 659, 635],⟨areaIndex (0,2,9),true,(360041/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[669, 36, 33],⟨areaIndex (0,3,4),false,(616283/1000000)⟩⟩, .regular ⟨.polynomial 58,[11, 32, 628],⟨areaIndex (0,4,7),true,(317977/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 5, 17],⟨areaIndex (0,4,9),true,(347719/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 657, 648],⟨areaIndex (1,2,3),true,(288243/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(288243/1000000)⟩, ⟨areaIndex (0,4,9),true,(347719/1000000)⟩, ⟨areaIndex (0,4,7),true,(317977/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(616283/1000000)⟩, ⟨areaIndex (0,2,9),true,(360041/1000000)⟩, ⟨areaIndex (0,2,4),true,(410199/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(45293/125000)⟩, ⟨areaIndex (0,8,9),true,(62823/500000)⟩, ⟨areaIndex (5,7,9),true,(100469/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(34997/250000)⟩, ⟨areaIndex (3,4,7),true,(30321/200000)⟩, ⟨areaIndex (3,8,9),true,(6023/40000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 22,[9, 652, 628],⟨areaIndex (1,8,9),true,(81497/250000)⟩⟩, .regular ⟨.polynomial 23,[650, 646, 11],⟨areaIndex (2,3,4),true,(67521/200000)⟩⟩,
   .regular ⟨.polynomial 52,[651, 643, 14],⟨areaIndex (2,3,8),true,(60253/200000)⟩⟩, .regular ⟨.polynomial 24,[647, 18, 56],⟨areaIndex (2,4,5),true,(196343/500000)⟩⟩,
   .regular ⟨.polynomial 26,[25, 644, 12],⟨areaIndex (2,5,9),true,(90343/250000)⟩⟩, .regular ⟨.polynomial 68,[25, 17, 59],⟨areaIndex (3,5,7),true,(82801/250000)⟩⟩,
   .regular ⟨.polynomial 28,[59, 25, 635],⟨areaIndex (4,5,9),true,(346257/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,9),false,(303657/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,5,9),false,(653743/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (4,5,9),false,(159657/250000)⟩⟩,
   .support 66 ⟨areaIndex (0,4,5), areaIndex (0,5,8), areaIndex (4,5,8), (1023/1000)⟩ [46, 49] ⟨areaIndex (0,4,5),false,(13181/25000)⟩, .support 32 ⟨areaIndex (0,5,7), areaIndex (0,5,8), areaIndex (0,7,8), (1023/1000)⟩ [610, 50] ⟨areaIndex (0,5,7),false,(249157/500000)⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(249157/500000)⟩, ⟨areaIndex (0,4,5),false,(13181/25000)⟩, ⟨areaIndex (4,5,9),false,(159657/250000)⟩,
   ⟨areaIndex (2,5,9),false,(653743/1000000)⟩, ⟨areaIndex (2,4,9),false,(303657/500000)⟩, ⟨areaIndex (4,5,9),true,(346257/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(82801/250000)⟩, ⟨areaIndex (2,5,9),true,(90343/250000)⟩, ⟨areaIndex (2,4,5),true,(196343/500000)⟩,
   ⟨areaIndex (2,3,8),true,(60253/200000)⟩, ⟨areaIndex (2,3,4),true,(67521/200000)⟩, ⟨areaIndex (1,8,9),true,(81497/250000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 33,[12],⟨areaIndex (1,2,5),true,(288243/1000000)⟩⟩, .regular ⟨.polynomial 34,[46],⟨areaIndex (3,4,5),false,(73959/250000)⟩⟩,
   .regular ⟨.polynomial 35,[12],⟨areaIndex (2,4,5),false,(132479/200000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (2,3,4),false,(303657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[642, 668, 680, 29, 17, 670],⟨areaIndex (4,7,9),true,(26167/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[642, 14, 690, 58, 21, 638],⟨areaIndex (0,8,9),false,(399551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[643, 15, 691, 59, 35, 51],⟨areaIndex (3,5,8),true,(111669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[641, 659, 683, 42, 71, 34, 648],⟨areaIndex (5,7,8),true,(26083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[69, 32, 55, 693, 691, 658, 45],⟨areaIndex (4,5,8),true,(5173/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[634, 658, 676, 678, 701, 38, 692],⟨areaIndex (0,5,8),true,(9517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[631, 41, 21, 677, 638, 6, 669],⟨areaIndex (2,3,8),false,(143603/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 33, 668, 672, 57, 28],⟨areaIndex (0,2,7),true,(174097/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(174097/1000000)⟩, ⟨areaIndex (2,3,8),false,(143603/250000)⟩, ⟨areaIndex (0,5,8),true,(9517/100000)⟩,
   ⟨areaIndex (4,5,8),true,(5173/40000)⟩, ⟨areaIndex (5,7,8),true,(26083/250000)⟩, ⟨areaIndex (3,5,8),true,(111669/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(399551/1000000)⟩, ⟨areaIndex (4,7,9),true,(26167/200000)⟩, ⟨areaIndex (2,3,4),false,(303657/500000)⟩,
   ⟨areaIndex (2,4,5),false,(132479/200000)⟩, ⟨areaIndex (3,4,5),false,(73959/250000)⟩, ⟨areaIndex (1,2,5),true,(288243/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 34, 669, 673, 649, 699],⟨areaIndex (0,3,7),false,(149509/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[9, 35, 670, 674, 649, 28],⟨areaIndex (0,4,7),false,(681247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[10, 36, 671, 675, 26, 56],⟨areaIndex (1,2,7),true,(102279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 37, 672, 676, 60, 23],⟨areaIndex (2,5,7),true,(41991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[12, 38, 673, 677, 12],⟨areaIndex (3,4,7),false,(210657/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 39, 674, 678, 592, 667],⟨areaIndex (3,5,7),false,(24599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 40, 675, 679, 15, 16],⟨areaIndex (4,5,7),false,(126207/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[594, 25, 3, 680, 647, 690],⟨areaIndex (1,3,7),false,(26233/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[9, 44, 673, 681, 50, 49, 10],⟨areaIndex (0,5,7),true,(49401/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[10, 45, 674, 682, 20, 692, 49],⟨areaIndex (1,5,7),true,(274521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[19, 13, 49, 678, 19],⟨areaIndex (2,5,8),false,(44007/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 15, 47, 16, 69, 53, 11],⟨areaIndex (0,2,8),true,(43837/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(43837/200000)⟩, ⟨areaIndex (2,5,8),false,(44007/100000)⟩, ⟨areaIndex (1,5,7),true,(274521/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(49401/500000)⟩, ⟨areaIndex (1,3,7),false,(26233/62500)⟩, ⟨areaIndex (4,5,7),false,(126207/250000)⟩,
   ⟨areaIndex (3,5,7),false,(24599/40000)⟩, ⟨areaIndex (3,4,7),false,(210657/500000)⟩, ⟨areaIndex (2,5,7),true,(41991/250000)⟩,
   ⟨areaIndex (1,2,7),true,(102279/1000000)⟩, ⟨areaIndex (0,4,7),false,(681247/1000000)⟩, ⟨areaIndex (0,3,7),false,(149509/250000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[5, 16, 667, 15, 707, 10],⟨areaIndex (0,4,8),false,(397823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[6, 17, 668, 16, 26, 25],⟨areaIndex (0,5,8),false,(211351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[7, 18, 669, 17, 68, 25, 11],⟨areaIndex (1,2,8),true,(24233/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 19, 670, 18, 25, 10],⟨areaIndex (3,4,8),false,(311127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[9, 20, 671, 19, 678, 10],⟨areaIndex (3,5,8),false,(44421/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[31, 670, 60, 20, 43, 8, 705],⟨areaIndex (0,7,8),true,(15861/125000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 683],⟨areaIndex (0,2,3),true,(363369/500000)⟩⟩, .regular ⟨.polynomial 36,[684, 23],⟨areaIndex (2,3,5),true,(352091/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 58, 688],⟨areaIndex (0,2,4),true,(410307/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 703, 694],⟨areaIndex (1,2,3),true,(288279/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 701, 690],⟨areaIndex (1,2,4),true,(47483/125000)⟩⟩, .regular ⟨.polynomial 69,[13, 699, 55],⟨areaIndex (1,5,9),true,(46799/100000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(46799/100000)⟩, ⟨areaIndex (1,2,4),true,(47483/125000)⟩, ⟨areaIndex (1,2,3),true,(288279/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(410307/1000000)⟩, ⟨areaIndex (2,3,5),true,(352091/500000)⟩, ⟨areaIndex (0,2,3),true,(363369/500000)⟩,
   ⟨areaIndex (0,7,8),true,(15861/125000)⟩, ⟨areaIndex (3,5,8),false,(44421/125000)⟩, ⟨areaIndex (3,4,8),false,(311127/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(24233/125000)⟩, ⟨areaIndex (0,5,8),false,(211351/500000)⟩, ⟨areaIndex (0,4,8),false,(397823/1000000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 44,[692, 63, 27],⟨areaIndex (2,4,5),true,(78541/200000)⟩⟩, .regular ⟨.polynomial 45,[694, 689, 32],⟨areaIndex (2,4,9),true,(63367/200000)⟩⟩,
   .regular ⟨.polynomial 60,[31, 62, 30],⟨areaIndex (3,5,7),true,(165633/500000)⟩⟩, .regular ⟨.polynomial 47,[32, 62, 680],⟨areaIndex (3,5,9),true,(88811/250000)⟩⟩,
   .regular ⟨.polynomial 48,[31, 683, 32],⟨areaIndex (4,5,7),true,(326657/1000000)⟩⟩, .regular ⟨.polynomial 61,[32, 72, 682],⟨areaIndex (4,5,9),true,(86569/250000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 699, 9, 703, 38],⟨areaIndex (0,2,7),true,(174119/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 700, 8, 704, 39],⟨areaIndex (1,2,7),true,(51157/500000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 701, 705, 7, 40],⟨areaIndex (2,5,7),true,(167969/1000000)⟩⟩, .regular ⟨.polynomial 5,[74, 54, 730, 13, 682],⟨areaIndex (3,5,8),true,(11167/100000)⟩⟩,
   .regular ⟨.polynomial 6,[713, 8, 712, 702, 673],⟨areaIndex (4,8,9),true,(123953/1000000)⟩⟩, .regular ⟨.polynomial 49,[739, 15, 76, 46, 671],⟨areaIndex (0,2,5),true,(99123/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(99123/1000000)⟩, ⟨areaIndex (4,8,9),true,(123953/1000000)⟩, ⟨areaIndex (3,5,8),true,(11167/100000)⟩,
   ⟨areaIndex (2,5,7),true,(167969/1000000)⟩, ⟨areaIndex (1,2,7),true,(51157/500000)⟩, ⟨areaIndex (0,2,7),true,(174119/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(86569/250000)⟩, ⟨areaIndex (4,5,7),true,(326657/1000000)⟩, ⟨areaIndex (3,5,9),true,(88811/250000)⟩,
   ⟨areaIndex (3,5,7),true,(165633/500000)⟩, ⟨areaIndex (2,4,9),true,(63367/200000)⟩, ⟨areaIndex (2,4,5),true,(78541/200000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 70,[740, 6, 731, 12, 670],⟨areaIndex (0,5,9),true,(51437/500000)⟩⟩, .regular ⟨.polynomial 50,[1, 699, 732, 17, 46],⟨areaIndex (0,3,5),true,(112783/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[721, 42, 28, 4, 32],⟨areaIndex (1,5,8),true,(166051/1000000)⟩⟩, .regular ⟨.polynomial 65,[6, 736, 43, 20, 704, 1, 38],⟨areaIndex (2,5,8),true,(42611/250000)⟩⟩,
   .regular ⟨.polynomial 56,[62, 42, 702, 28, 15, 737, 627],⟨areaIndex (0,4,8),true,(24541/250000)⟩⟩, .regular ⟨.polynomial 11,[717, 20, 729, 18, 71, 710, 57],⟨areaIndex (0,1,7),true,(22061/125000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 710, 46, 64, 8, 711, 51],⟨areaIndex (3,7,8),true,(115363/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 17, 696, 65, 15, 711, 52],⟨areaIndex (3,8,9),true,(150689/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[66, 76, 713, 16, 717, 14, 59],⟨areaIndex (3,4,7),true,(474/3125)⟩⟩, .regular ⟨.polynomial 15,[23, 49, 728, 710, 56, 2, 632],⟨areaIndex (1,7,8),true,(70027/500000)⟩⟩,
   .regular ⟨.polynomial 16,[729, 734, 8, 722, 750, 703, 697],⟨areaIndex (5,7,9),true,(100473/1000000)⟩⟩, .regular ⟨.polynomial 17,[28, 700, 9, 710, 11, 3, 634],⟨areaIndex (0,8,9),true,(125677/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(125677/1000000)⟩, ⟨areaIndex (5,7,9),true,(100473/1000000)⟩, ⟨areaIndex (1,7,8),true,(70027/500000)⟩,
   ⟨areaIndex (3,4,7),true,(474/3125)⟩, ⟨areaIndex (3,8,9),true,(150689/1000000)⟩, ⟨areaIndex (3,7,8),true,(115363/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(22061/125000)⟩, ⟨areaIndex (0,4,8),true,(24541/250000)⟩, ⟨areaIndex (2,5,8),true,(42611/250000)⟩,
   ⟨areaIndex (1,5,8),true,(166051/1000000)⟩, ⟨areaIndex (0,3,5),true,(112783/1000000)⟩, ⟨areaIndex (0,5,9),true,(51437/500000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 19,[36, 7, 716],⟨areaIndex (0,2,4),true,(410349/1000000)⟩⟩, .regular ⟨.polynomial 67,[18, 737, 713],⟨areaIndex (0,2,9),true,(360119/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[747, 37, 34],⟨areaIndex (0,3,4),false,(12319/20000)⟩⟩, .regular ⟨.polynomial 71,[748, 37, 34],⟨areaIndex (0,3,5),false,(68507/100000)⟩⟩,
   .regular ⟨.polynomial 72,[749, 4, 8],⟨areaIndex (0,3,9),true,(184683/500000)⟩⟩, .regular ⟨.polynomial 20,[12, 5, 18],⟨areaIndex (0,4,9),true,(173897/500000)⟩⟩,
   .regular ⟨.polynomial 73,[40, 60, 707],⟨areaIndex (0,5,9),false,(729253/1000000)⟩⟩, .regular ⟨.polynomial 59,[23, 737, 728],⟨areaIndex (1,2,3),true,(144157/500000)⟩⟩,
   .regular ⟨.polynomial 74,[735, 10, 711],⟨areaIndex (1,4,7),true,(163027/500000)⟩⟩, .regular ⟨.polynomial 75,[47, 733, 10],⟨areaIndex (1,5,9),true,(233997/500000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 734, 710],⟨areaIndex (1,8,9),true,(163027/500000)⟩⟩, .regular ⟨.polynomial 23,[732, 728, 14],⟨areaIndex (2,3,4),true,(4221/12500)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4221/12500)⟩, ⟨areaIndex (1,8,9),true,(163027/500000)⟩, ⟨areaIndex (1,5,9),true,(233997/500000)⟩,
   ⟨areaIndex (1,4,7),true,(163027/500000)⟩, ⟨areaIndex (1,2,3),true,(144157/500000)⟩, ⟨areaIndex (0,5,9),false,(729253/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(173897/500000)⟩, ⟨areaIndex (0,3,9),true,(184683/500000)⟩, ⟨areaIndex (0,3,5),false,(68507/100000)⟩,
   ⟨areaIndex (0,3,4),false,(12319/20000)⟩, ⟨areaIndex (0,2,9),true,(360119/1000000)⟩, ⟨areaIndex (0,2,4),true,(410349/1000000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 52,[733, 725, 17],⟨areaIndex (2,3,8),true,(301363/1000000)⟩⟩, .regular ⟨.polynomial 24,[729, 21, 64],⟨areaIndex (2,4,5),true,(392769/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[29, 726, 15],⟨areaIndex (2,5,9),true,(180721/500000)⟩⟩, .regular ⟨.polynomial 27,[29, 19, 716],⟨areaIndex (3,5,9),true,(355359/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[67, 29, 717],⟨areaIndex (4,5,9),true,(173139/500000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,9),false,(607231/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,5,9),false,(326861/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (4,5,9),false,(319279/500000)⟩⟩,
   .regular ⟨.polynomial 76,[3],⟨areaIndex (3,4,9),false,(531097/1000000)⟩⟩, .regular ⟨.polynomial 33,[13],⟨areaIndex (1,2,5),true,(144157/500000)⟩⟩,
   .regular ⟨.polynomial 34,[50],⟨areaIndex (3,4,5),false,(147909/500000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (2,4,5),false,(8279/12500)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(8279/12500)⟩, ⟨areaIndex (3,4,5),false,(147909/500000)⟩, ⟨areaIndex (1,2,5),true,(144157/500000)⟩,
   ⟨areaIndex (3,4,9),false,(531097/1000000)⟩, ⟨areaIndex (4,5,9),false,(319279/500000)⟩, ⟨areaIndex (2,5,9),false,(326861/500000)⟩,
   ⟨areaIndex (2,4,9),false,(607231/1000000)⟩, ⟨areaIndex (4,5,9),true,(173139/500000)⟩, ⟨areaIndex (3,5,9),true,(355359/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(180721/500000)⟩, ⟨areaIndex (2,4,5),true,(392769/1000000)⟩, ⟨areaIndex (2,3,8),true,(301363/1000000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 35,[10],⟨areaIndex (2,3,4),false,(607231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[723, 749, 761, 31, 19, 751],⟨areaIndex (4,7,9),true,(32711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[723, 13, 771, 62, 723],⟨areaIndex (0,2,8),false,(99253/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[724, 14, 772, 63, 37, 55],⟨areaIndex (3,5,8),true,(111693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, false⟩,[725, 15, 773, 64, 721, 705],⟨areaIndex (3,8,9),false,(110033/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[723, 741, 765, 46, 79, 37, 730],⟨areaIndex (5,7,8),true,(52171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[77, 35, 60, 775, 773, 740, 49],⟨areaIndex (4,5,8),true,(25867/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[718, 747, 758, 64, 717, 13],⟨areaIndex (2,8,9),false,(63541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,7, false⟩,[719, 748, 759, 65, 72, 753, 75],⟨areaIndex (3,7,8),false,(89513/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[718, 742, 760, 762, 785, 43, 776],⟨areaIndex (0,5,8),true,(95173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, false⟩,[715, 8, 758, 25, 717, 13],⟨areaIndex (3,7,9),false,(206893/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[716, 48, 24, 762, 723, 10, 754],⟨areaIndex (2,3,8),false,(919/1600)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(919/1600)⟩, ⟨areaIndex (3,7,9),false,(206893/500000)⟩, ⟨areaIndex (0,5,8),true,(95173/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(89513/250000)⟩, ⟨areaIndex (2,8,9),false,(63541/125000)⟩, ⟨areaIndex (4,5,8),true,(25867/200000)⟩,
   ⟨areaIndex (5,7,8),true,(52171/500000)⟩, ⟨areaIndex (3,8,9),false,(110033/200000)⟩, ⟨areaIndex (3,5,8),true,(111693/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(99253/200000)⟩, ⟨areaIndex (4,7,9),true,(32711/250000)⟩, ⟨areaIndex (2,3,4),false,(607231/1000000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 39, 753, 757, 65, 35],⟨areaIndex (0,2,7),true,(174149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[12, 40, 754, 758, 733, 34],⟨areaIndex (0,4,7),false,(340587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[13, 41, 755, 759, 30, 63],⟨areaIndex (1,2,7),true,(51167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[14, 42, 756, 760, 14],⟨areaIndex (3,4,7),false,(421231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[15, 43, 757, 761, 675, 750],⟨areaIndex (3,5,7),false,(122987/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[16, 44, 758, 762, 17, 18],⟨areaIndex (4,5,7),false,(31547/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,8, false⟩,[17, 45, 759, 763, 79, 14, 11],⟨areaIndex (5,7,8),false,(268359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[7, 48, 756, 764, 21, 774, 52],⟨areaIndex (1,5,7),true,(4291/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[20, 13, 52, 760, 20],⟨areaIndex (2,5,8),false,(87997/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 15, 50, 17, 74, 57, 8],⟨areaIndex (0,2,8),true,(219243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 16, 51, 18, 777, 2],⟨areaIndex (1,5,8),true,(83051/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[5, 17, 750, 16, 790, 9],⟨areaIndex (0,4,8),false,(198861/500000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(198861/500000)⟩, ⟨areaIndex (1,5,8),true,(83051/500000)⟩, ⟨areaIndex (0,2,8),true,(219243/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(87997/200000)⟩, ⟨areaIndex (1,5,7),true,(4291/15625)⟩, ⟨areaIndex (5,7,8),false,(268359/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(31547/62500)⟩, ⟨areaIndex (3,5,7),false,(122987/200000)⟩, ⟨areaIndex (3,4,7),false,(421231/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(51167/500000)⟩, ⟨areaIndex (0,4,7),false,(340587/500000)⟩, ⟨areaIndex (0,2,7),true,(174149/1000000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 18, 751, 17, 73, 26, 9],⟨areaIndex (1,2,8),true,(193971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[7, 19, 752, 18, 7],⟨areaIndex (4,5,8),false,(30741/100000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(30741/100000)⟩, ⟨areaIndex (1,2,8),true,(193971/1000000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(363369/500000)⟩, ⟨areaIndex (0,2,3),false,(2226568541/2500000000)⟩, ⟨areaIndex (0,2,4),true,(410349/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(211490937553/250000000000)⟩, ⟨areaIndex (0,2,5),true,(99123/1000000)⟩, ⟨areaIndex (0,2,5),false,(41641397809/62500000000)⟩,
   ⟨areaIndex (0,2,8),true,(219243/1000000)⟩, ⟨areaIndex (0,2,8),false,(99253/200000)⟩, ⟨areaIndex (0,2,9),true,(360119/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(130550319819/200000000000)⟩, ⟨areaIndex (0,3,4),true,(1294436233/10000000000)⟩, ⟨areaIndex (0,3,4),false,(12319/20000)⟩,
   ⟨areaIndex (0,3,5),true,(112783/1000000)⟩, ⟨areaIndex (0,3,5),false,(68507/100000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(184683/500000)⟩, ⟨areaIndex (0,3,9),false,(251/320)⟩, ⟨areaIndex (0,4,8),true,(24541/250000)⟩,
   ⟨areaIndex (0,4,8),false,(198861/500000)⟩, ⟨areaIndex (0,4,9),true,(173897/500000)⟩, ⟨areaIndex (0,4,9),false,(845312264393/1000000000000)⟩,
   ⟨areaIndex (0,5,8),true,(95173/1000000)⟩, ⟨areaIndex (0,5,9),true,(51437/500000)⟩, ⟨areaIndex (0,5,9),false,(729253/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(125677/1000000)⟩, ⟨areaIndex (1,2,4),true,(47483/125000)⟩,
   ⟨areaIndex (1,2,4),false,(94801/125000)⟩, ⟨areaIndex (1,2,8),true,(193971/1000000)⟩, ⟨areaIndex (1,2,8),false,(71551/125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(42809/62500)⟩, ⟨areaIndex (1,3,5),false,(247139413/250000000)⟩,
   ⟨areaIndex (1,4,5),true,(9598902973/62500000000)⟩, ⟨areaIndex (1,4,5),false,(736107/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(4291/15625)⟩, ⟨areaIndex (1,5,8),true,(83051/500000)⟩,
   ⟨areaIndex (1,5,9),true,(233997/500000)⟩, ⟨areaIndex (1,5,9),false,(47156976389/50000000000)⟩, ⟨areaIndex (1,7,8),true,(70027/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(4221/12500)⟩, ⟨areaIndex (2,3,5),true,(352091/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(392769/1000000)⟩, ⟨areaIndex (2,4,5),false,(8279/12500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(63367/200000)⟩, ⟨areaIndex (2,5,8),true,(42611/250000)⟩,
   ⟨areaIndex (2,5,8),false,(87997/200000)⟩, ⟨areaIndex (2,5,9),true,(180721/500000)⟩, ⟨areaIndex (2,5,9),false,(326861/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),false,(63541/125000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(421231/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(111693/1000000)⟩, ⟨areaIndex (3,5,9),true,(355359/1000000)⟩, ⟨areaIndex (3,7,8),true,(115363/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(89513/250000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(206893/500000)⟩,
   ⟨areaIndex (3,8,9),true,(150689/1000000)⟩, ⟨areaIndex (3,8,9),false,(110033/200000)⟩, ⟨areaIndex (4,5,8),true,(25867/200000)⟩,
   ⟨areaIndex (4,5,8),false,(30741/100000)⟩, ⟨areaIndex (4,5,9),false,(319279/500000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(123953/1000000)⟩, ⟨areaIndex (5,7,8),true,(52171/500000)⟩, ⟨areaIndex (5,7,8),false,(268359/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(100473/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hsub : exported.all (state60.contains) = true := by decide +kernel
  intro e he
  exact hb61 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmmStage2
