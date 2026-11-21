module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(213019/1000000)), ((21139/200000),(78551/200000)), ((21691/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(78551/200000)), ((226711/250000),(1)), ((21133/200000),(7257/40000)), ((593439/1000000),(190803/250000)), ((788513/1000000),(881851/1000000)), ((32887/100000),(683183/1000000)), ((21777/62500),(150429/250000)), ((382269/1000000),(13719/20000)), ((788513/1000000),(1)), ((119863/1000000),(91737/200000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) false, Bracket.fact (0,6,8) false,
   Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) true, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false,
   Bracket.fact (2,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,6),false,(31935773111/200000000000)⟩, ⟨areaIndex (3,7,9),false,(166469242719/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩,
   ⟨areaIndex (3,5,6),false,(79346831/200000000)⟩, ⟨areaIndex (3,4,9),false,(139321502637/250000000000)⟩, ⟨areaIndex (2,4,6),false,(242912980571/500000000000)⟩,
   ⟨areaIndex (2,4,5),false,(54786462779/125000000000)⟩, ⟨areaIndex (2,3,4),false,(662053053/1000000000)⟩, ⟨areaIndex (1,5,9),false,(37711428443/40000000000)⟩,
   ⟨areaIndex (1,5,7),false,(169673005437/200000000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(78551/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(766243704639/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(132398128773/250000000000)⟩, ⟨areaIndex (0,5,7),false,(776149693587/1000000000000)⟩, ⟨areaIndex (0,5,6),false,(6387154209/40000000000)⟩,
   ⟨areaIndex (0,4,5),false,(69135641487/200000000000)⟩, ⟨areaIndex (0,3,6),false,(59197488833/100000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(30950554983/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(347/500)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(74328011011/250000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(92405670979/200000000000)⟩, ⟨areaIndex (1,3,5),true,(157741994567/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(102883298469/200000000000)⟩,
   ⟨areaIndex (0,2,7),true,(51963201161/250000000000)⟩, ⟨areaIndex (0,2,4),true,(494286292699/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(94513533719/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(14575566073/125000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (31935773111/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (166469242719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (806805291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (79346831/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (139321502637/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,6) true false
      [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((1),[2])] (242912980571/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (54786462779/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (662053053/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (37711428443/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (169673005437/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (766243704639/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (132398128773/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (776149693587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,6) false false
      [((1),[5, 6]), ((-1),[0, 6])] (6387154209/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (69135641487/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,6) true false
      [((1),[7]), ((-1),[0]), ((-1),[3, 6]), ((1),[0, 6])] (59197488833/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (30950554983/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207339475071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (74328011011/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,6) true true
      [((-1),[7]), ((1),[1, 7]), ((1),[3, 6]), ((-1),[1, 3])] (92405670979/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (157741994567/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (102883298469/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (51963201161/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (494286292699/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (94513533719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (14575566073/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,6,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,5,6⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,6,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,3,5,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,6,7,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,1,2,4,6⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨6,0,1,4,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 4 1 5 6 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 6 1 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 3 0 4 5 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 3 0 4 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 4 3 5 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 5 0 2 4 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 5 0 4 6 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 3 0 4 7 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 3 1 4 7 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 3 4 5 7 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 6 0 3 4 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 7 0 1 3 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 7 0 1 4 6

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 9 1 2 3 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 6 8 1 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 7 9 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 7 9 2 3 4 6

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,1,5,6)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,5,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,5,6,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,5,6)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,5,6)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,5,6,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (2,5,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (2,5,8,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (3,4,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (3,5,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((-1),[(0,5,8),(0,4,5)]), ((2697/5000),[(0,5,8)]), ((-2697/5000),[(0,4,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 5) (c := 4) (d := 8) (sg := false) (ps := [6]) (i := 0) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,4,5) 6

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,5,8) 6

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,2,3) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,5,8) 6

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,5) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,5,9) 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (3,8,9) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨2,3,5,6,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,0,1,6,7⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 0 4 1 2 5 6

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 4 1 5 6 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 0 6 1 4 5 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 0 8 1 3 5 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 1 5 0 3 8 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 2 3 1 5 7 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 5 7 0 1 4 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 5 8 1 3 4 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,4,5,6)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,5,7) 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (1,5,9) 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 8 1 3 5 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,5,7,8)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (2,3,4,6)

def clause83 : Clause := [(relation83.index facts true).getD []]

def terms84 : SignedPoly := [((-1),[(1,5,8),(1,4,5)]), ((2697/5000),[(1,5,8)]), ((-2697/5000),[(1,4,8)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 1) (b := 5) (c := 4) (d := 8) (sg := false) (ps := [6]) (i := 0) (by decide +kernel)
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation85 : Relation := .fan (3,4,9) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 7 9 1 3 4 5

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (0,1,4,6)

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (0,2,5,6)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (3,6,7,9)

def clause89 : Clause := [(relation89.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   clause84_holds S hs,
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[75, 73, 49],⟨areaIndex (0,2,3),true,(98463/250000)⟩⟩, .regular ⟨.polynomial 1,[24, 73, 68],⟨areaIndex (3,5,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 58, 35],⟨areaIndex (1,4,6),false,(41351/200000)⟩⟩, .regular ⟨.polynomial 3,[66, 58, 63, 61, 15],⟨areaIndex (1,4,7),true,(14173/31250)⟩⟩,
   .regular ⟨.polynomial 4,[67, 57, 63, 62, 16],⟨areaIndex (1,4,9),true,(101877/200000)⟩⟩, .regular ⟨.polynomial 5,[68, 54, 65, 57, 21],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 55, 66, 57, 22],⟨areaIndex (3,5,7),true,(198691/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 56, 67, 57, 23],⟨areaIndex (3,6,7),true,(77457/500000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 46, 67, 47, 21],⟨areaIndex (3,5,9),true,(160521/500000)⟩⟩, .regular ⟨.polynomial 9,[91, 42, 79, 67, 30],⟨areaIndex (1,4,6),true,(115237/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[92, 42, 80, 67, 7],⟨areaIndex (0,4,8),true,(50383/500000)⟩⟩, .regular ⟨.polynomial 11,[74, 44, 1, 50, 22],⟨areaIndex (3,4,6),true,(6843/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(6843/40000)⟩, ⟨areaIndex (0,4,8),true,(50383/500000)⟩, ⟨areaIndex (1,4,6),true,(115237/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(160521/500000)⟩, ⟨areaIndex (3,6,7),true,(77457/500000)⟩, ⟨areaIndex (3,5,7),true,(198691/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(136943/1000000)⟩, ⟨areaIndex (1,4,9),true,(101877/200000)⟩, ⟨areaIndex (1,4,7),true,(14173/31250)⟩,
   ⟨areaIndex (1,4,6),false,(41351/200000)⟩, ⟨areaIndex (3,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,2,3),true,(98463/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[83, 5, 80, 51, 35],⟨areaIndex (4,5,7),true,(34079/250000)⟩⟩, .regular ⟨.polynomial 13,[84, 4, 79, 52, 36],⟨areaIndex (4,5,9),true,(1751/10000)⟩⟩,
   .regular ⟨.polynomial 14,[83, 43, 82, 44, 32],⟨areaIndex (5,6,7),true,(69101/500000)⟩⟩, .regular ⟨.polynomial 15,[83, 42, 82, 43, 32],⟨areaIndex (5,7,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 16,[74, 59, 72, 62, 16],⟨areaIndex (1,2,5),true,(44723/125000)⟩⟩, .regular ⟨.polynomial 17,[37, 14, 87, 73, 50],⟨areaIndex (0,1,6),false,(130997/500000)⟩⟩,
   .regular ⟨.polynomial 18,[79, 61, 74, 68, 21],⟨areaIndex (1,2,6),true,(270989/1000000)⟩⟩, .regular ⟨.polynomial 19,[98, 12, 87, 79, 28],⟨areaIndex (0,3,7),true,(103387/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 46, 60, 56, 21],⟨areaIndex (2,7,8),true,(103911/1000000)⟩⟩, .regular ⟨.polynomial 21,[69, 48, 63, 55, 19],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 22,[99, 63, 88, 86, 30],⟨areaIndex (0,2,9),true,(24107/250000)⟩⟩, .regular ⟨.polynomial 23,[79, 12, 53, 105, 77, 93, 44],⟨areaIndex (1,6,8),true,(6871/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(6871/50000)⟩, ⟨areaIndex (0,2,9),true,(24107/250000)⟩, ⟨areaIndex (2,8,9),true,(51063/500000)⟩,
   ⟨areaIndex (2,7,8),true,(103911/1000000)⟩, ⟨areaIndex (0,3,7),true,(103387/1000000)⟩, ⟨areaIndex (1,2,6),true,(270989/1000000)⟩,
   ⟨areaIndex (0,1,6),false,(130997/500000)⟩, ⟨areaIndex (1,2,5),true,(44723/125000)⟩, ⟨areaIndex (5,7,8),true,(25703/250000)⟩,
   ⟨areaIndex (5,6,7),true,(69101/500000)⟩, ⟨areaIndex (4,5,9),true,(1751/10000)⟩, ⟨areaIndex (4,5,7),true,(34079/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[87, 93, 63, 104, 86, 94, 35],⟨areaIndex (0,3,6),true,(352567/1000000)⟩⟩, .regular ⟨.polynomial 25,[96, 85, 12, 108, 93, 88, 37],⟨areaIndex (0,4,7),true,(7428/15625)⟩⟩,
   .regular ⟨.polynomial 26,[97, 85, 12, 109, 92, 89, 38],⟨areaIndex (0,4,9),true,(534509/1000000)⟩⟩, .regular ⟨.polynomial 27,[54, 90, 61, 85, 18, 84, 37],⟨areaIndex (3,5,8),true,(48701/250000)⟩⟩,
   .regular ⟨.polynomial 28,[104, 84, 73, 109, 98, 11, 39],⟨areaIndex (0,2,6),true,(16739/62500)⟩⟩, .regular ⟨.polynomial 29,[99, 83, 61, 110, 18, 85, 40],⟨areaIndex (0,6,8),true,(22389/200000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 77, 61, 29, 3, 79, 37],⟨areaIndex (0,7,9),true,(49297/250000)⟩⟩, .regular ⟨.polynomial 31,[27, 78, 62, 96, 26, 80, 38],⟨areaIndex (1,7,9),true,(34891/200000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 79, 63, 83, 18, 81, 39],⟨areaIndex (5,7,9),true,(8827/62500)⟩⟩, .regular ⟨.polynomial 33,[107, 76, 72, 4, 104, 83, 56],⟨areaIndex (2,4,6),true,(302651/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[117, 18, 106, 89, 112, 27, 53],⟨areaIndex (1,3,8),true,(8103/62500)⟩⟩, .regular ⟨.polynomial 35,[117, 20, 105, 90, 115, 22, 54],⟨areaIndex (1,4,6),true,(6141/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(6141/50000)⟩, ⟨areaIndex (1,3,8),true,(8103/62500)⟩, ⟨areaIndex (2,4,6),true,(302651/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(8827/62500)⟩, ⟨areaIndex (1,7,9),true,(34891/200000)⟩, ⟨areaIndex (0,7,9),true,(49297/250000)⟩,
   ⟨areaIndex (0,6,8),true,(22389/200000)⟩, ⟨areaIndex (0,2,6),true,(16739/62500)⟩, ⟨areaIndex (3,5,8),true,(48701/250000)⟩,
   ⟨areaIndex (0,4,9),true,(534509/1000000)⟩, ⟨areaIndex (0,4,7),true,(7428/15625)⟩, ⟨areaIndex (0,3,6),true,(352567/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[101, 3, 85, 89, 96, 77, 38],⟨areaIndex (1,2,7),true,(40249/250000)⟩⟩, .regular ⟨.polynomial 37,[100, 67, 76, 13, 95, 74, 49],⟨areaIndex (4,6,8),true,(19573/200000)⟩⟩,
   .regular ⟨.polynomial 38,[77, 78, 84, 73, 89, 69, 45],⟨areaIndex (5,7,9),true,(3877/25000)⟩⟩, .regular ⟨.polynomial 39,[27, 79, 5, 74, 89, 70, 46],⟨areaIndex (6,7,9),true,(2563/15625)⟩⟩,
   .regular ⟨.polynomial 40,[22, 60, 96],⟨areaIndex (0,1,5),false,(328673/1000000)⟩⟩, .regular ⟨.polynomial 41,[21, 10, 76],⟨areaIndex (0,3,9),true,(15743/40000)⟩⟩,
   .regular ⟨.polynomial 42,[63, 110, 29],⟨areaIndex (0,4,7),true,(484637/1000000)⟩⟩, .regular ⟨.polynomial 43,[112, 13, 73],⟨areaIndex (0,5,8),true,(59589/200000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 104, 93],⟨areaIndex (1,2,3),true,(86749/250000)⟩⟩, .regular ⟨.polynomial 45,[26, 101, 88],⟨areaIndex (1,2,5),true,(456989/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[106, 14, 81],⟨areaIndex (1,3,9),true,(72091/200000)⟩⟩, .regular ⟨.polynomial 47,[11, 103, 80],⟨areaIndex (1,4,5),true,(15441/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(15441/50000)⟩, ⟨areaIndex (1,3,9),true,(72091/200000)⟩, ⟨areaIndex (1,2,5),true,(456989/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(86749/250000)⟩, ⟨areaIndex (0,5,8),true,(59589/200000)⟩, ⟨areaIndex (0,4,7),true,(484637/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(15743/40000)⟩, ⟨areaIndex (0,1,5),false,(328673/1000000)⟩, ⟨areaIndex (6,7,9),true,(2563/15625)⟩,
   ⟨areaIndex (5,7,9),true,(3877/25000)⟩, ⟨areaIndex (4,6,8),true,(19573/200000)⟩, ⟨areaIndex (1,2,7),true,(40249/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[104, 24, 78],⟨areaIndex (1,5,8),true,(16171/50000)⟩⟩, .regular ⟨.polynomial 49,[98, 28, 85],⟨areaIndex (2,3,8),true,(289911/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[92, 29, 34],⟨areaIndex (2,5,7),true,(299723/1000000)⟩⟩, .regular ⟨.polynomial 51,[93, 29, 78],⟨areaIndex (2,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 52,[46, 87, 83],⟨areaIndex (3,4,9),true,(322943/1000000)⟩⟩, .regular ⟨.polynomial 53,[46, 88, 14],⟨areaIndex (3,5,9),true,(446771/1000000)⟩⟩,
   .support 54 ⟨areaIndex (0,5,8), areaIndex (0,4,5), areaIndex (0,4,8), (2697/5000)⟩ [10, 75] ⟨areaIndex (0,4,8),true,(26751/250000)⟩, .regular ⟨.polynomial 55,[94],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[79, 28, 12, 128, 14, 122],⟨areaIndex (0,8,9),true,(41313/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[80, 29, 13, 129, 136, 117, 112],⟨areaIndex (1,7,8),true,(161729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[81, 30, 14, 130, 135, 11, 111],⟨areaIndex (1,8,9),true,(49577/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,4,5, false⟩,[81, 96, 29, 131, 130, 98, 92],⟨areaIndex (4,5,8),true,(6111/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(6111/50000)⟩, ⟨areaIndex (1,8,9),true,(49577/200000)⟩, ⟨areaIndex (1,7,8),true,(161729/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(41313/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,8),true,(26751/250000)⟩,
   ⟨areaIndex (3,5,9),true,(446771/1000000)⟩, ⟨areaIndex (3,4,9),true,(322943/1000000)⟩, ⟨areaIndex (2,5,9),true,(144063/500000)⟩,
   ⟨areaIndex (2,5,7),true,(299723/1000000)⟩, ⟨areaIndex (2,3,8),true,(289911/1000000)⟩, ⟨areaIndex (1,5,8),true,(16171/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[81, 93, 129, 130, 139, 56, 115],⟨areaIndex (1,6,7),true,(362591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[82, 94, 130, 131, 139, 118, 12],⟨areaIndex (1,6,8),true,(154991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[80, 92, 32, 131, 130, 46],⟨areaIndex (5,6,7),true,(5597/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[80, 90, 6, 19, 137, 102, 10],⟨areaIndex (3,4,8),true,(215369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[81, 91, 7, 20, 132, 25],⟨areaIndex (5,7,8),true,(125829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[81, 114, 125, 28, 79, 77],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[82, 115, 126, 29, 18, 112, 105],⟨areaIndex (4,5,7),true,(151937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,2,3, true⟩,[81, 110, 123, 48, 83, 11],⟨areaIndex (2,3,6),false,(772753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[81, 4, 125, 33, 148, 43, 138],⟨areaIndex (0,6,8),true,(124503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[3, 6, 8, 125, 150, 137],⟨areaIndex (0,5,6),true,(46789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[4, 5, 12, 21, 4],⟨areaIndex (1,5,8),false,(67651/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[5, 6, 13, 22, 135, 19, 111],⟨areaIndex (2,8,9),true,(131077/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(131077/1000000)⟩, ⟨areaIndex (1,5,8),false,(67651/125000)⟩, ⟨areaIndex (0,5,6),true,(46789/500000)⟩,
   ⟨areaIndex (0,6,8),true,(124503/1000000)⟩, ⟨areaIndex (2,3,6),false,(772753/1000000)⟩, ⟨areaIndex (4,5,7),true,(151937/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (5,7,8),true,(125829/1000000)⟩, ⟨areaIndex (3,4,8),true,(215369/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(5597/40000)⟩, ⟨areaIndex (1,6,8),true,(154991/1000000)⟩, ⟨areaIndex (1,6,7),true,(362591/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 6,5,7, true⟩,[1, 102, 10, 128, 127, 7],⟨areaIndex (5,6,7),true,(140877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[81, 100, 14, 24, 136, 112, 20],⟨areaIndex (3,4,8),true,(13913/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,5, false⟩,[82, 101, 15, 25, 136, 20],⟨areaIndex (3,5,8),true,(28883/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 68, 24, 124, 159, 158, 156],⟨areaIndex (0,1,7),true,(59429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[20, 69, 25, 125, 100, 99],⟨areaIndex (0,5,7),false,(767059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,6, true⟩,[21, 2, 119, 27, 127, 120],⟨areaIndex (2,6,8),true,(50443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,0,1, false⟩,[10, 115, 0, 28, 162, 161, 158],⟨areaIndex (0,1,8),true,(6451/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[85, 19, 121, 123, 103, 100],⟨areaIndex (0,5,8),false,(259991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, false⟩,[86, 20, 122, 124, 94, 91],⟨areaIndex (1,5,8),false,(105991/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,7,9, true⟩,[86, 43, 3, 125, 121, 112, 41],⟨areaIndex (7,8,9),true,(106597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[86, 113, 117, 76, 133, 128, 30],⟨areaIndex (2,5,7),true,(90169/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[87, 114, 118, 77, 33, 127, 11],⟨areaIndex (2,7,8),true,(135217/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(135217/1000000)⟩, ⟨areaIndex (2,5,7),true,(90169/250000)⟩, ⟨areaIndex (7,8,9),true,(106597/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(105991/200000)⟩, ⟨areaIndex (0,5,8),false,(259991/500000)⟩, ⟨areaIndex (0,1,8),true,(6451/62500)⟩,
   ⟨areaIndex (2,6,8),true,(50443/500000)⟩, ⟨areaIndex (0,5,7),false,(767059/1000000)⟩, ⟨areaIndex (0,1,7),true,(59429/500000)⟩,
   ⟨areaIndex (3,5,8),true,(28883/125000)⟩, ⟨areaIndex (3,4,8),true,(13913/62500)⟩, ⟨areaIndex (5,6,7),true,(140877/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[86, 45, 119, 77, 39, 38, 148],⟨areaIndex (1,2,7),true,(91889/500000)⟩⟩, .regular ⟨.polynomial 56,[121, 20],⟨areaIndex (2,3,5),true,(725679/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[156, 16, 119],⟨areaIndex (0,4,5),true,(139789/500000)⟩⟩, .regular ⟨.polynomial 58,[17, 18, 117],⟨areaIndex (0,5,8),true,(311081/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 148, 137],⟨areaIndex (1,2,3),true,(184889/500000)⟩⟩, .regular ⟨.polynomial 60,[145, 27, 119],⟨areaIndex (1,5,8),true,(340991/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[34, 139, 7],⟨areaIndex (3,5,7),false,(113331/250000)⟩⟩, .regular ⟨.polynomial 62,[140, 7, 127],⟨areaIndex (2,3,8),true,(321217/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[134, 20, 119],⟨areaIndex (2,5,9),true,(317077/1000000)⟩⟩, .regular ⟨.polynomial 64,[129, 128, 11],⟨areaIndex (3,8,9),true,(292597/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[178, 160, 175, 71, 118],⟨areaIndex (0,1,9),true,(4737/50000)⟩⟩, .regular ⟨.polynomial 66,[145, 137, 3, 138, 39],⟨areaIndex (2,6,8),true,(3253/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(3253/31250)⟩, ⟨areaIndex (0,1,9),true,(4737/50000)⟩, ⟨areaIndex (3,8,9),true,(292597/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(317077/1000000)⟩, ⟨areaIndex (2,3,8),true,(321217/1000000)⟩, ⟨areaIndex (3,5,7),false,(113331/250000)⟩,
   ⟨areaIndex (1,5,8),true,(340991/1000000)⟩, ⟨areaIndex (1,2,3),true,(184889/500000)⟩, ⟨areaIndex (0,5,8),true,(311081/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(139789/500000)⟩, ⟨areaIndex (2,3,5),true,(725679/1000000)⟩, ⟨areaIndex (1,2,7),true,(91889/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 6,[158, 145, 156, 10, 112],⟨areaIndex (3,5,7),true,(25367/125000)⟩⟩, .regular ⟨.polynomial 67,[178, 24, 165, 153, 31],⟨areaIndex (0,5,6),true,(18737/200000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 33, 166, 128, 18],⟨areaIndex (5,6,7),true,(73397/500000)⟩⟩, .regular ⟨.polynomial 15,[167, 126, 11, 60, 116],⟨areaIndex (5,7,8),true,(8009/62500)⟩⟩,
   .regular ⟨.polynomial 19,[24, 3, 168, 160, 34],⟨areaIndex (0,3,7),true,(106981/1000000)⟩⟩, .regular ⟨.polynomial 68,[161, 18, 156, 150, 10],⟨areaIndex (1,2,7),true,(13523/62500)⟩⟩,
   .regular ⟨.polynomial 69,[56, 172, 145, 184, 158, 178, 123],⟨areaIndex (1,2,6),true,(291177/1000000)⟩⟩, .regular ⟨.polynomial 70,[159, 60, 4, 185, 158, 173, 124],⟨areaIndex (1,6,7),true,(74547/200000)⟩⟩,
   .regular ⟨.polynomial 23,[160, 49, 134, 186, 14, 174, 125],⟨areaIndex (1,6,8),true,(2434/15625)⟩⟩, .regular ⟨.polynomial 71,[45, 185, 15, 175, 162, 7, 116],⟨areaIndex (0,6,8),true,(65933/500000)⟩⟩,
   .regular ⟨.polynomial 72,[9, 27, 161, 178, 166, 18, 118],⟨areaIndex (0,7,8),true,(57777/500000)⟩⟩, .regular ⟨.polynomial 28,[183, 163, 73, 188, 177, 61, 118],⟨areaIndex (0,2,6),true,(59383/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(59383/200000)⟩, ⟨areaIndex (0,7,8),true,(57777/500000)⟩, ⟨areaIndex (0,6,8),true,(65933/500000)⟩,
   ⟨areaIndex (1,6,8),true,(2434/15625)⟩, ⟨areaIndex (1,6,7),true,(74547/200000)⟩, ⟨areaIndex (1,2,6),true,(291177/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(13523/62500)⟩, ⟨areaIndex (0,3,7),true,(106981/1000000)⟩, ⟨areaIndex (5,7,8),true,(8009/62500)⟩,
   ⟨areaIndex (5,6,7),true,(73397/500000)⟩, ⟨areaIndex (0,5,6),true,(18737/200000)⟩, ⟨areaIndex (3,5,7),true,(25367/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 73,[180, 161, 14, 189, 66, 18, 120],⟨areaIndex (0,8,9),true,(114101/500000)⟩⟩, .regular ⟨.polynomial 74,[164, 156, 70, 20, 162, 158, 53],⟨areaIndex (1,7,9),true,(25693/125000)⟩⟩,
   .regular ⟨.polynomial 33,[184, 153, 149, 2, 23, 160, 133],⟨areaIndex (2,4,6),true,(15309/50000)⟩⟩, .regular ⟨.polynomial 35,[193, 12, 181, 166, 191, 44, 34],⟨areaIndex (1,4,6),true,(127637/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[194, 12, 169, 180, 33, 45, 46],⟨areaIndex (0,4,8),true,(58529/500000)⟩⟩, .regular ⟨.polynomial 76,[176, 140, 60, 23, 66, 53, 123],⟨areaIndex (3,5,8),true,(24241/100000)⟩⟩,
   .regular ⟨.polynomial 37,[177, 144, 153, 9, 66, 151, 126],⟨areaIndex (4,6,8),true,(10067/100000)⟩⟩, .regular ⟨.polynomial 38,[154, 155, 161, 150, 29, 146, 122],⟨areaIndex (5,7,9),true,(15953/100000)⟩⟩,
   .regular ⟨.polynomial 77,[186, 18, 149],⟨areaIndex (0,4,5),true,(55937/200000)⟩⟩, .regular ⟨.polynomial 42,[138, 185, 50],⟨areaIndex (0,4,7),true,(250129/500000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 12, 148],⟨areaIndex (0,5,8),true,(318551/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 179, 168],⟨areaIndex (1,2,3),true,(6287/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(6287/15625)⟩, ⟨areaIndex (0,5,8),true,(318551/1000000)⟩, ⟨areaIndex (0,4,7),true,(250129/500000)⟩,
   ⟨areaIndex (0,4,5),true,(55937/200000)⟩, ⟨areaIndex (5,7,9),true,(15953/100000)⟩, ⟨areaIndex (4,6,8),true,(10067/100000)⟩,
   ⟨areaIndex (3,5,8),true,(24241/100000)⟩, ⟨areaIndex (0,4,8),true,(58529/500000)⟩, ⟨areaIndex (1,4,6),true,(127637/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(15309/50000)⟩, ⟨areaIndex (1,7,9),true,(25693/125000)⟩, ⟨areaIndex (0,8,9),true,(114101/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[17, 176, 163],⟨areaIndex (1,2,5),true,(477177/1000000)⟩⟩, .regular ⟨.polynomial 46,[181, 11, 156],⟨areaIndex (1,3,9),true,(48943/125000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 178, 155],⟨areaIndex (1,4,5),true,(313637/1000000)⟩⟩, .regular ⟨.polynomial 48,[179, 18, 153],⟨areaIndex (1,5,8),true,(21361/62500)⟩⟩,
   .regular ⟨.polynomial 53,[27, 159, 8],⟨areaIndex (3,5,9),true,(227733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[148, 11, 6, 197, 49, 185, 180],⟨areaIndex (1,7,8),true,(81813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[149, 12, 7, 198, 31, 4, 179],⟨areaIndex (1,8,9),true,(66371/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,4,5, false⟩,[149, 164, 21, 199, 10, 166, 160],⟨areaIndex (4,5,8),true,(15291/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[149, 161, 30, 198, 49, 185, 4],⟨areaIndex (1,6,8),true,(81339/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[49, 159, 23, 31, 197, 29],⟨areaIndex (5,6,7),true,(147211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[147, 157, 21, 11, 198, 14],⟨areaIndex (5,7,8),true,(131071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[147, 180, 191, 29, 8, 177, 170],⟨areaIndex (4,5,7),true,(152583/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(152583/1000000)⟩, ⟨areaIndex (5,7,8),true,(131071/1000000)⟩, ⟨areaIndex (5,6,7),true,(147211/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(81339/500000)⟩, ⟨areaIndex (4,5,8),true,(15291/125000)⟩, ⟨areaIndex (1,8,9),true,(66371/250000)⟩,
   ⟨areaIndex (1,7,8),true,(81813/500000)⟩, ⟨areaIndex (3,5,9),true,(227733/500000)⟩, ⟨areaIndex (1,5,8),true,(21361/62500)⟩,
   ⟨areaIndex (1,4,5),true,(313637/1000000)⟩, ⟨areaIndex (1,3,9),true,(48943/125000)⟩, ⟨areaIndex (1,2,5),true,(477177/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,2,4, true⟩,[143, 165, 188, 20, 147, 138],⟨areaIndex (2,4,6),false,(482453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[67, 3, 29, 189, 216, 156, 32],⟨areaIndex (0,3,6),false,(582613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[68, 4, 30, 190, 215, 202],⟨areaIndex (0,5,6),true,(23599/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[69, 4, 9, 11, 199, 42, 175],⟨areaIndex (2,8,9),true,(3431/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[55, 166, 7, 192, 199, 175, 62],⟨areaIndex (3,4,6),true,(205987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[145, 164, 10, 13, 200, 176, 84],⟨areaIndex (3,4,8),true,(45417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 41, 55, 187, 222, 221, 219],⟨areaIndex (0,1,7),true,(124117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[83, 42, 56, 188, 163, 162],⟨areaIndex (0,5,7),false,(766571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[84, 43, 57, 189, 155, 153, 17],⟨areaIndex (1,4,7),false,(132067/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,0,1, false⟩,[73, 178, 45, 49, 225, 224, 221],⟨areaIndex (0,1,8),true,(103541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[146, 173, 177, 136, 56, 188, 49],⟨areaIndex (2,5,7),true,(385217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[147, 174, 178, 137, 51, 187, 7],⟨areaIndex (2,7,8),true,(35489/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(35489/250000)⟩, ⟨areaIndex (2,5,7),true,(385217/1000000)⟩, ⟨areaIndex (0,1,8),true,(103541/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(132067/200000)⟩, ⟨areaIndex (0,5,7),false,(766571/1000000)⟩, ⟨areaIndex (0,1,7),true,(124117/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(45417/200000)⟩, ⟨areaIndex (3,4,6),true,(205987/1000000)⟩, ⟨areaIndex (2,8,9),true,(3431/25000)⟩,
   ⟨areaIndex (0,5,6),true,(23599/250000)⟩, ⟨areaIndex (0,3,6),false,(582613/1000000)⟩, ⟨areaIndex (2,4,6),false,(482453/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 56,[180, 13],⟨areaIndex (2,3,5),true,(730921/1000000)⟩⟩, .regular ⟨.polynomial 57,[215, 10, 178],⟨areaIndex (0,4,5),true,(70099/250000)⟩⟩,
   .regular ⟨.polynomial 78,[6, 39, 15],⟨areaIndex (0,5,8),false,(259973/500000)⟩⟩, .regular ⟨.polynomial 58,[12, 41, 177],⟨areaIndex (0,5,8),true,(159631/500000)⟩⟩,
   .regular ⟨.polynomial 60,[204, 19, 178],⟨areaIndex (1,5,8),true,(174339/500000)⟩⟩, .regular ⟨.polynomial 79,[0, 22, 176],⟨areaIndex (1,5,9),true,(353581/500000)⟩⟩,
   .regular ⟨.polynomial 61,[94, 199, 7],⟨areaIndex (3,5,7),false,(428783/1000000)⟩⟩, .regular ⟨.polynomial 62,[200, 7, 187],⟨areaIndex (2,3,8),true,(81989/250000)⟩⟩,
   .regular ⟨.polynomial 63,[194, 16, 179],⟨areaIndex (2,5,9),true,(8081/25000)⟩⟩, .regular ⟨.polynomial 80,[237, 3, 234, 217, 167],⟨areaIndex (0,1,9),true,(9591/100000)⟩⟩,
   .regular ⟨.polynomial 66,[204, 196, 2, 197, 98],⟨areaIndex (2,6,8),true,(104787/1000000)⟩⟩, .regular ⟨.polynomial 6,[217, 204, 215, 10, 171],⟨areaIndex (3,5,7),true,(203639/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(203639/1000000)⟩, ⟨areaIndex (2,6,8),true,(104787/1000000)⟩, ⟨areaIndex (0,1,9),true,(9591/100000)⟩,
   ⟨areaIndex (2,5,9),true,(8081/25000)⟩, ⟨areaIndex (2,3,8),true,(81989/250000)⟩, ⟨areaIndex (3,5,7),false,(428783/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(353581/500000)⟩, ⟨areaIndex (1,5,8),true,(174339/500000)⟩, ⟨areaIndex (0,5,8),true,(159631/500000)⟩,
   ⟨areaIndex (0,5,8),false,(259973/500000)⟩, ⟨areaIndex (0,4,5),true,(70099/250000)⟩, ⟨areaIndex (2,3,5),true,(730921/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[21, 25, 224, 186, 9],⟨areaIndex (5,6,7),true,(18491/125000)⟩⟩, .regular ⟨.polynomial 15,[225, 184, 9, 41, 174],⟨areaIndex (5,7,8),true,(131199/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 2, 226, 218, 92],⟨areaIndex (0,3,7),true,(54187/500000)⟩⟩, .regular ⟨.polynomial 68,[219, 16, 214, 208, 8],⟨areaIndex (1,2,7),true,(117037/500000)⟩⟩,
   .regular ⟨.polynomial 69,[39, 230, 203, 242, 216, 236, 181],⟨areaIndex (1,2,6),true,(9269/31250)⟩⟩, .regular ⟨.polynomial 70,[217, 43, 4, 243, 216, 231, 182],⟨areaIndex (1,6,7),true,(377367/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[6, 20, 217, 234, 222, 14, 174],⟨areaIndex (0,7,8),true,(116463/1000000)⟩⟩, .regular ⟨.polynomial 81,[38, 21, 13, 235, 41, 15, 175],⟨areaIndex (0,8,9),true,(60073/250000)⟩⟩,
   .regular ⟨.polynomial 28,[240, 220, 53, 245, 234, 43, 175],⟨areaIndex (0,2,6),true,(302531/1000000)⟩⟩, .regular ⟨.polynomial 29,[235, 16, 50, 246, 52, 221, 176],⟨areaIndex (0,6,8),true,(67059/500000)⟩⟩,
   .regular ⟨.polynomial 74,[221, 213, 50, 46, 16, 215, 110],⟨areaIndex (1,7,9),true,(5361/25000)⟩⟩, .regular ⟨.polynomial 33,[241, 210, 206, 2, 21, 217, 190],⟨areaIndex (2,4,6),true,(307419/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(307419/1000000)⟩, ⟨areaIndex (1,7,9),true,(5361/25000)⟩, ⟨areaIndex (0,6,8),true,(67059/500000)⟩,
   ⟨areaIndex (0,2,6),true,(302531/1000000)⟩, ⟨areaIndex (0,8,9),true,(60073/250000)⟩, ⟨areaIndex (0,7,8),true,(116463/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(377367/1000000)⟩, ⟨areaIndex (1,2,6),true,(9269/31250)⟩, ⟨areaIndex (1,2,7),true,(117037/500000)⟩,
   ⟨areaIndex (0,3,7),true,(54187/500000)⟩, ⟨areaIndex (5,7,8),true,(131199/1000000)⟩, ⟨areaIndex (5,6,7),true,(18491/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[250, 11, 238, 223, 248, 36, 28],⟨areaIndex (1,4,6),true,(12799/100000)⟩⟩, .regular ⟨.polynomial 75,[251, 11, 226, 237, 27, 37, 103],⟨areaIndex (0,4,8),true,(117681/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[233, 197, 117, 21, 48, 42, 180],⟨areaIndex (3,5,8),true,(31211/125000)⟩⟩, .regular ⟨.polynomial 37,[234, 201, 210, 42, 48, 208, 183],⟨areaIndex (4,6,8),true,(101771/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[211, 212, 218, 207, 27, 203, 179],⟨areaIndex (5,7,9),true,(160267/1000000)⟩⟩, .regular ⟨.polynomial 42,[194, 241, 41],⟨areaIndex (0,4,7),true,(62613/125000)⟩⟩,
   .regular ⟨.polynomial 43,[39, 8, 204],⟨areaIndex (0,5,8),true,(160757/500000)⟩⟩, .regular ⟨.polynomial 82,[35, 12, 17],⟨areaIndex (0,5,8),false,(518909/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 236, 225],⟨areaIndex (1,2,3),true,(210037/500000)⟩⟩, .regular ⟨.polynomial 45,[16, 233, 220],⟨areaIndex (1,2,5),true,(30163/62500)⟩⟩,
   .regular ⟨.polynomial 46,[238, 11, 213],⟨areaIndex (1,3,9),true,(10011/25000)⟩⟩, .regular ⟨.polynomial 47,[10, 235, 212],⟨areaIndex (1,4,5),true,(31399/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(31399/100000)⟩, ⟨areaIndex (1,3,9),true,(10011/25000)⟩, ⟨areaIndex (1,2,5),true,(30163/62500)⟩,
   ⟨areaIndex (1,2,3),true,(210037/500000)⟩, ⟨areaIndex (0,5,8),false,(518909/1000000)⟩, ⟨areaIndex (0,5,8),true,(160757/500000)⟩,
   ⟨areaIndex (0,4,7),true,(62613/125000)⟩, ⟨areaIndex (5,7,9),true,(160267/1000000)⟩, ⟨areaIndex (4,6,8),true,(101771/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(31211/125000)⟩, ⟨areaIndex (0,4,8),true,(117681/1000000)⟩, ⟨areaIndex (1,4,6),true,(12799/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 83,[230, 47, 43],⟨areaIndex (2,3,4),true,(208767/500000)⟩⟩, .regular ⟨.polynomial 53,[25, 216, 8],⟨areaIndex (3,5,9),true,(228453/500000)⟩⟩,
   .support 84 ⟨areaIndex (1,5,8), areaIndex (1,4,5), areaIndex (1,4,8), (2697/5000)⟩ [33, 193] ⟨areaIndex (1,4,8),true,(47397/500000)⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[206, 12, 8, 255, 44, 243, 238],⟨areaIndex (1,7,8),true,(41333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[207, 13, 9, 256, 30, 5, 34],⟨areaIndex (1,8,9),true,(135871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,4,5, false⟩,[51, 222, 19, 257, 39, 224, 218],⟨areaIndex (4,5,8),true,(122913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[207, 219, 51, 256, 44, 3, 37],⟨areaIndex (1,6,8),true,(165451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[11, 217, 21, 52, 255, 29],⟨areaIndex (5,6,7),true,(74123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[205, 215, 24, 13, 14, 56, 219],⟨areaIndex (4,7,8),true,(9523/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[206, 216, 25, 14, 257, 16],⟨areaIndex (5,7,8),true,(131877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[206, 239, 250, 30, 253, 9],⟨areaIndex (3,4,7),true,(68663/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[207, 240, 251, 31, 11, 237, 230],⟨areaIndex (4,5,7),true,(15263/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(15263/100000)⟩, ⟨areaIndex (3,4,7),true,(68663/500000)⟩, ⟨areaIndex (5,7,8),true,(131877/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(9523/62500)⟩, ⟨areaIndex (5,6,7),true,(74123/500000)⟩, ⟨areaIndex (1,6,8),true,(165451/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(122913/1000000)⟩, ⟨areaIndex (1,8,9),true,(135871/500000)⟩, ⟨areaIndex (1,7,8),true,(41333/250000)⟩,
   ⟨areaIndex (1,4,8),true,(47397/500000)⟩, ⟨areaIndex (3,5,9),true,(228453/500000)⟩, ⟨areaIndex (2,3,4),true,(208767/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,2,4, true⟩,[203, 225, 248, 23, 207, 198],⟨areaIndex (2,4,6),false,(482149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, false⟩,[52, 4, 9, 10, 204, 127],⟨areaIndex (1,5,8),false,(528367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[128, 6, 32, 250, 277, 217, 35],⟨areaIndex (0,3,6),false,(72643/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[129, 7, 33, 251, 276, 263],⟨areaIndex (0,5,6),true,(5907/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[130, 6, 12, 47, 260, 43, 236],⟨areaIndex (2,8,9),true,(13893/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[3, 227, 10, 253, 260, 236, 59],⟨areaIndex (3,4,6),true,(41423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[206, 225, 13, 49, 261, 237, 145],⟨areaIndex (3,4,8),true,(7149/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[143, 43, 56, 248, 283, 282, 280],⟨areaIndex (0,1,7),true,(63117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[144, 44, 57, 249, 224, 223],⟨areaIndex (0,5,7),false,(766491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[145, 45, 58, 250, 216, 214, 21],⟨areaIndex (1,4,7),false,(330019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,0,1, false⟩,[134, 239, 47, 50, 286, 285, 282],⟨areaIndex (0,1,8),true,(103611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[207, 234, 238, 12, 58, 249, 50],⟨areaIndex (2,5,7),true,(38761/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(38761/100000)⟩, ⟨areaIndex (0,1,8),true,(103611/1000000)⟩, ⟨areaIndex (1,4,7),false,(330019/500000)⟩,
   ⟨areaIndex (0,5,7),false,(766491/1000000)⟩, ⟨areaIndex (0,1,7),true,(63117/500000)⟩, ⟨areaIndex (3,4,8),true,(7149/31250)⟩,
   ⟨areaIndex (3,4,6),true,(41423/200000)⟩, ⟨areaIndex (2,8,9),true,(13893/100000)⟩, ⟨areaIndex (0,5,6),true,(5907/62500)⟩,
   ⟨areaIndex (0,3,6),false,(72643/125000)⟩, ⟨areaIndex (1,5,8),false,(528367/1000000)⟩, ⟨areaIndex (2,4,6),false,(482149/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[208, 235, 239, 13, 52, 248, 7],⟨areaIndex (2,7,8),true,(143527/1000000)⟩⟩, .regular ⟨.polynomial 56,[241, 15],⟨areaIndex (2,3,5),true,(731727/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[276, 10, 239],⟨areaIndex (0,4,5),true,(4383/15625)⟩⟩, .regular ⟨.polynomial 78,[6, 44, 17],⟨areaIndex (0,5,8),false,(518151/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 42, 238],⟨areaIndex (0,5,8),true,(32163/100000)⟩⟩, .regular ⟨.polynomial 60,[265, 22, 239],⟨areaIndex (1,5,8),true,(351451/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[0, 25, 237],⟨areaIndex (1,5,9),true,(716193/1000000)⟩⟩, .regular ⟨.polynomial 61,[155, 260, 7],⟨areaIndex (3,5,7),false,(42639/100000)⟩⟩,
   .regular ⟨.polynomial 62,[261, 7, 248],⟨areaIndex (2,3,8),true,(329527/1000000)⟩⟩, .regular ⟨.polynomial 63,[255, 16, 240],⟨areaIndex (2,5,9),true,(32493/100000)⟩⟩,
   .regular ⟨.polynomial 85,[23, 249, 245],⟨areaIndex (3,4,9),true,(161663/500000)⟩⟩, .regular ⟨.polynomial 80,[299, 4, 296, 279, 229],⟨areaIndex (0,1,9),true,(3031/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(3031/31250)⟩, ⟨areaIndex (3,4,9),true,(161663/500000)⟩, ⟨areaIndex (2,5,9),true,(32493/100000)⟩,
   ⟨areaIndex (2,3,8),true,(329527/1000000)⟩, ⟨areaIndex (3,5,7),false,(42639/100000)⟩, ⟨areaIndex (1,5,9),true,(716193/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(351451/1000000)⟩, ⟨areaIndex (0,5,8),true,(32163/100000)⟩, ⟨areaIndex (0,5,8),false,(518151/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(4383/15625)⟩, ⟨areaIndex (2,3,5),true,(731727/1000000)⟩, ⟨areaIndex (2,7,8),true,(143527/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 66,[266, 258, 3, 259, 160],⟨areaIndex (2,6,8),true,(26237/250000)⟩⟩, .regular ⟨.polynomial 6,[279, 266, 277, 11, 233],⟨areaIndex (3,5,7),true,(203747/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 28, 286, 248, 10],⟨areaIndex (5,6,7),true,(18577/125000)⟩⟩, .regular ⟨.polynomial 15,[287, 246, 10, 46, 236],⟨areaIndex (5,7,8),true,(65949/500000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 2, 288, 280, 154],⟨areaIndex (0,3,7),true,(108911/1000000)⟩⟩, .regular ⟨.polynomial 68,[281, 17, 276, 270, 9],⟨areaIndex (1,2,7),true,(23591/100000)⟩⟩,
   .regular ⟨.polynomial 69,[44, 292, 265, 304, 278, 298, 243],⟨areaIndex (1,2,6),true,(298069/1000000)⟩⟩, .regular ⟨.polynomial 70,[279, 49, 4, 305, 278, 293, 244],⟨areaIndex (1,6,7),true,(188901/500000)⟩⟩,
   .regular ⟨.polynomial 72,[6, 21, 279, 296, 284, 15, 236],⟨areaIndex (0,7,8),true,(116711/1000000)⟩⟩, .regular ⟨.polynomial 81,[43, 22, 14, 297, 46, 16, 237],⟨areaIndex (0,8,9),true,(245149/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[302, 282, 58, 307, 296, 48, 237],⟨areaIndex (0,2,6),true,(304111/1000000)⟩⟩, .regular ⟨.polynomial 29,[297, 17, 55, 308, 57, 283, 238],⟨areaIndex (0,6,8),true,(135183/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(135183/1000000)⟩, ⟨areaIndex (0,2,6),true,(304111/1000000)⟩, ⟨areaIndex (0,8,9),true,(245149/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(116711/1000000)⟩, ⟨areaIndex (1,6,7),true,(188901/500000)⟩, ⟨areaIndex (1,2,6),true,(298069/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(23591/100000)⟩, ⟨areaIndex (0,3,7),true,(108911/1000000)⟩, ⟨areaIndex (5,7,8),true,(65949/500000)⟩,
   ⟨areaIndex (5,6,7),true,(18577/125000)⟩, ⟨areaIndex (3,5,7),true,(203747/1000000)⟩, ⟨areaIndex (2,6,8),true,(26237/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 74,[283, 275, 55, 51, 17, 277, 172],⟨areaIndex (1,7,9),true,(109411/500000)⟩⟩, .regular ⟨.polynomial 33,[303, 272, 268, 2, 22, 279, 252],⟨areaIndex (2,4,6),true,(307677/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[312, 11, 300, 285, 310, 38, 29],⟨areaIndex (1,4,6),true,(128127/1000000)⟩⟩, .regular ⟨.polynomial 75,[313, 11, 48, 299, 28, 39, 165],⟨areaIndex (0,4,8),true,(119313/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[295, 259, 17, 22, 53, 46, 242],⟨areaIndex (3,5,8),true,(50479/200000)⟩⟩, .regular ⟨.polynomial 37,[296, 263, 272, 46, 53, 270, 245],⟨areaIndex (4,6,8),true,(20413/200000)⟩⟩,
   .regular ⟨.polynomial 86,[273, 5, 54, 269, 296, 265, 247],⟨areaIndex (5,7,9),true,(80197/500000)⟩⟩, .regular ⟨.polynomial 42,[256, 303, 43],⟨areaIndex (0,4,7),true,(500951/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[40, 8, 266],⟨areaIndex (0,5,8),true,(64539/200000)⟩⟩, .regular ⟨.polynomial 82,[36, 12, 17],⟨areaIndex (0,5,8),false,(258941/500000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 298, 287],⟨areaIndex (1,2,3),true,(42191/100000)⟩⟩, .regular ⟨.polynomial 45,[16, 295, 282],⟨areaIndex (1,2,5),true,(484069/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(484069/1000000)⟩, ⟨areaIndex (1,2,3),true,(42191/100000)⟩, ⟨areaIndex (0,5,8),false,(258941/500000)⟩,
   ⟨areaIndex (0,5,8),true,(64539/200000)⟩, ⟨areaIndex (0,4,7),true,(500951/1000000)⟩, ⟨areaIndex (5,7,9),true,(80197/500000)⟩,
   ⟨areaIndex (4,6,8),true,(20413/200000)⟩, ⟨areaIndex (3,5,8),true,(50479/200000)⟩, ⟨areaIndex (0,4,8),true,(119313/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(128127/1000000)⟩, ⟨areaIndex (2,4,6),true,(307677/1000000)⟩, ⟨areaIndex (1,7,9),true,(109411/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[300, 11, 275],⟨areaIndex (1,3,9),true,(202411/500000)⟩⟩, .regular ⟨.polynomial 47,[10, 297, 274],⟨areaIndex (1,4,5),true,(314127/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[292, 49, 44],⟨areaIndex (2,3,4),true,(209483/500000)⟩⟩, .regular ⟨.polynomial 53,[25, 278, 8],⟨areaIndex (3,5,9),true,(457141/1000000)⟩⟩,
   .support 84 ⟨areaIndex (1,5,8), areaIndex (1,4,5), areaIndex (1,4,8), (2697/5000)⟩ [34, 255] ⟨areaIndex (1,4,8),true,(95547/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[268, 12, 8, 317, 45, 305, 300],⟨areaIndex (1,7,8),true,(33207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[269, 13, 9, 318, 30, 5, 35],⟨areaIndex (1,8,9),true,(275283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,4,5, false⟩,[52, 284, 19, 319, 40, 286, 280],⟨areaIndex (4,5,8),true,(123007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[269, 281, 52, 318, 45, 3, 38],⟨areaIndex (1,6,8),true,(166563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[11, 279, 21, 53, 317, 29],⟨areaIndex (5,6,7),true,(148697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[267, 277, 24, 13, 209, 275],⟨areaIndex (0,1,8),false,(286917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[268, 278, 25, 14, 15, 59, 282],⟨areaIndex (4,7,8),true,(30543/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(30543/200000)⟩, ⟨areaIndex (0,1,8),false,(286917/1000000)⟩, ⟨areaIndex (5,6,7),true,(148697/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(166563/1000000)⟩, ⟨areaIndex (4,5,8),true,(123007/1000000)⟩, ⟨areaIndex (1,8,9),true,(275283/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(33207/200000)⟩, ⟨areaIndex (1,4,8),true,(95547/1000000)⟩, ⟨areaIndex (3,5,9),true,(457141/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(209483/500000)⟩, ⟨areaIndex (1,4,5),true,(314127/1000000)⟩, ⟨areaIndex (1,3,9),true,(202411/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[269, 279, 26, 15, 320, 17],⟨areaIndex (5,7,8),true,(66069/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[269, 302, 313, 31, 316, 10],⟨areaIndex (3,4,7),true,(68759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[270, 303, 314, 32, 12, 300, 293],⟨areaIndex (4,5,7),true,(152649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,4, true⟩,[266, 288, 311, 24, 270, 261],⟨areaIndex (2,4,6),false,(482031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, false⟩,[54, 4, 10, 11, 267, 190],⟨areaIndex (1,5,8),false,(131833/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[191, 7, 33, 313, 340, 280, 36],⟨areaIndex (0,3,6),false,(18141/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[192, 8, 34, 314, 339, 326],⟨areaIndex (0,5,6),true,(94563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[193, 6, 13, 49, 323, 45, 299],⟨areaIndex (2,8,9),true,(17433/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[3, 290, 11, 316, 323, 299, 61],⟨areaIndex (3,4,6),true,(41527/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[269, 288, 14, 51, 324, 300, 46],⟨areaIndex (3,4,8),true,(229587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[206, 44, 58, 311, 346, 345, 343],⟨areaIndex (0,1,7),true,(126441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[207, 45, 59, 312, 287, 286],⟨areaIndex (0,5,7),false,(383239/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(383239/500000)⟩, ⟨areaIndex (0,1,7),true,(126441/1000000)⟩, ⟨areaIndex (3,4,8),true,(229587/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(41527/200000)⟩, ⟨areaIndex (2,8,9),true,(17433/125000)⟩, ⟨areaIndex (0,5,6),true,(94563/1000000)⟩,
   ⟨areaIndex (0,3,6),false,(18141/31250)⟩, ⟨areaIndex (1,5,8),false,(131833/250000)⟩, ⟨areaIndex (2,4,6),false,(482031/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(152649/1000000)⟩, ⟨areaIndex (3,4,7),true,(68759/500000)⟩, ⟨areaIndex (5,7,8),true,(66069/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[208, 46, 60, 313, 279, 277, 22],⟨areaIndex (1,4,7),false,(659999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,0,1, false⟩,[197, 302, 48, 52, 349, 348, 345],⟨areaIndex (0,1,8),true,(103627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[270, 297, 301, 12, 60, 312, 52],⟨areaIndex (2,5,7),true,(97041/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[271, 298, 302, 13, 54, 311, 7],⟨areaIndex (2,7,8),true,(143937/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[304, 15],⟨areaIndex (2,3,5),true,(182997/250000)⟩⟩, .regular ⟨.polynomial 57,[339, 10, 302],⟨areaIndex (0,4,5),true,(280563/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[6, 45, 17],⟨areaIndex (0,5,8),false,(517629/1000000)⟩⟩, .regular ⟨.polynomial 58,[12, 43, 301],⟨areaIndex (0,5,8),true,(161373/500000)⟩⟩,
   .regular ⟨.polynomial 60,[328, 23, 302],⟨areaIndex (1,5,8),true,(352563/1000000)⟩⟩, .regular ⟨.polynomial 79,[0, 26, 300],⟨areaIndex (1,5,9),true,(360423/500000)⟩⟩,
   .regular ⟨.polynomial 61,[218, 323, 7],⟨areaIndex (3,5,7),false,(106459/250000)⟩⟩, .regular ⟨.polynomial 62,[324, 7, 311],⟨areaIndex (2,3,8),true,(329937/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(329937/1000000)⟩, ⟨areaIndex (3,5,7),false,(106459/250000)⟩, ⟨areaIndex (1,5,9),true,(360423/500000)⟩,
   ⟨areaIndex (1,5,8),true,(352563/1000000)⟩, ⟨areaIndex (0,5,8),true,(161373/500000)⟩, ⟨areaIndex (0,5,8),false,(517629/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(280563/1000000)⟩, ⟨areaIndex (2,3,5),true,(182997/250000)⟩, ⟨areaIndex (2,7,8),true,(143937/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(97041/250000)⟩, ⟨areaIndex (0,1,8),true,(103627/1000000)⟩, ⟨areaIndex (1,4,7),false,(659999/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 63,[318, 16, 303],⟨areaIndex (2,5,9),true,(40683/125000)⟩⟩, .regular ⟨.polynomial 85,[23, 312, 308],⟨areaIndex (3,4,9),true,(161759/500000)⟩⟩,
   .regular ⟨.polynomial 80,[362, 4, 359, 342, 292],⟨areaIndex (0,1,9),true,(1951/20000)⟩⟩, .regular ⟨.polynomial 66,[329, 321, 3, 322, 223],⟨areaIndex (2,6,8),true,(10499/100000)⟩⟩,
   .regular ⟨.polynomial 6,[342, 329, 340, 11, 296],⟨areaIndex (3,5,7),true,(101891/500000)⟩⟩, .regular ⟨.polynomial 14,[22, 28, 349, 311, 10],⟨areaIndex (5,6,7),true,(148827/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[350, 309, 10, 47, 299],⟨areaIndex (5,7,8),true,(33037/250000)⟩⟩, .regular ⟨.polynomial 19,[20, 2, 351, 343, 217],⟨areaIndex (0,3,7),true,(108967/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[344, 17, 339, 333, 9],⟨areaIndex (1,2,7),true,(118169/500000)⟩⟩, .regular ⟨.polynomial 69,[45, 355, 328, 367, 341, 361, 306],⟨areaIndex (1,2,6),true,(149231/500000)⟩⟩,
   .regular ⟨.polynomial 70,[342, 50, 4, 368, 341, 356, 307],⟨areaIndex (1,6,7),true,(75579/200000)⟩⟩, .regular ⟨.polynomial 72,[6, 21, 342, 359, 347, 15, 299],⟨areaIndex (0,7,8),true,(116823/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(116823/1000000)⟩, ⟨areaIndex (1,6,7),true,(75579/200000)⟩, ⟨areaIndex (1,2,6),true,(149231/500000)⟩,
   ⟨areaIndex (1,2,7),true,(118169/500000)⟩, ⟨areaIndex (0,3,7),true,(108967/1000000)⟩, ⟨areaIndex (5,7,8),true,(33037/250000)⟩,
   ⟨areaIndex (5,6,7),true,(148827/1000000)⟩, ⟨areaIndex (3,5,7),true,(101891/500000)⟩, ⟨areaIndex (2,6,8),true,(10499/100000)⟩,
   ⟨areaIndex (0,1,9),true,(1951/20000)⟩, ⟨areaIndex (3,4,9),true,(161759/500000)⟩, ⟨areaIndex (2,5,9),true,(40683/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 81,[44, 22, 14, 360, 47, 16, 300],⟨areaIndex (0,8,9),true,(123749/500000)⟩⟩, .regular ⟨.polynomial 28,[365, 345, 59, 370, 359, 49, 300],⟨areaIndex (0,2,6),true,(152259/500000)⟩⟩,
   .regular ⟨.polynomial 29,[360, 17, 56, 371, 58, 346, 301],⟨areaIndex (0,6,8),true,(67951/500000)⟩⟩, .regular ⟨.polynomial 74,[346, 338, 56, 52, 17, 340, 235],⟨areaIndex (1,7,9),true,(219683/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[366, 335, 331, 2, 22, 342, 315],⟨areaIndex (2,4,6),true,(3847/12500)⟩⟩, .regular ⟨.polynomial 35,[375, 11, 363, 348, 373, 38, 29],⟨areaIndex (1,4,6),true,(16021/125000)⟩⟩,
   .regular ⟨.polynomial 75,[376, 11, 49, 362, 28, 39, 228],⟨areaIndex (0,4,8),true,(29997/250000)⟩⟩, .regular ⟨.polynomial 76,[358, 322, 17, 22, 54, 47, 305],⟨areaIndex (3,5,8),true,(253551/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[359, 326, 335, 47, 54, 333, 308],⟨areaIndex (4,6,8),true,(51091/500000)⟩⟩, .regular ⟨.polynomial 86,[336, 5, 55, 332, 359, 328, 310],⟨areaIndex (5,7,9),true,(32103/200000)⟩⟩,
   .regular ⟨.polynomial 42,[319, 366, 43],⟨areaIndex (0,4,7),true,(50097/100000)⟩⟩, .regular ⟨.polynomial 43,[40, 8, 329],⟨areaIndex (0,5,8),true,(64693/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(64693/200000)⟩, ⟨areaIndex (0,4,7),true,(50097/100000)⟩, ⟨areaIndex (5,7,9),true,(32103/200000)⟩,
   ⟨areaIndex (4,6,8),true,(51091/500000)⟩, ⟨areaIndex (3,5,8),true,(253551/1000000)⟩, ⟨areaIndex (0,4,8),true,(29997/250000)⟩,
   ⟨areaIndex (1,4,6),true,(16021/125000)⟩, ⟨areaIndex (2,4,6),true,(3847/12500)⟩, ⟨areaIndex (1,7,9),true,(219683/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(67951/500000)⟩, ⟨areaIndex (0,2,6),true,(152259/500000)⟩, ⟨areaIndex (0,8,9),true,(123749/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 82,[36, 12, 17],⟨areaIndex (0,5,8),false,(517507/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 361, 350],⟨areaIndex (1,2,3),true,(211169/500000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 358, 345],⟨areaIndex (1,2,5),true,(242231/500000)⟩⟩, .regular ⟨.polynomial 46,[363, 11, 338],⟨areaIndex (1,3,9),true,(405683/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 360, 337],⟨areaIndex (1,4,5),true,(39271/125000)⟩⟩, .regular ⟨.polynomial 83,[355, 49, 44],⟨areaIndex (2,3,4),true,(104901/250000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 341, 8],⟨areaIndex (3,5,9),true,(457297/1000000)⟩⟩, .support 84 ⟨areaIndex (1,5,8), areaIndex (1,4,5), areaIndex (1,4,8), (2697/5000)⟩ [34, 318] ⟨areaIndex (1,4,8),true,(1917/20000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[331, 12, 8, 380, 45, 368, 363],⟨areaIndex (1,7,8),true,(83069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[332, 13, 9, 381, 30, 5, 35],⟨areaIndex (1,8,9),true,(138327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,4,5, false⟩,[52, 347, 19, 382, 40, 349, 343],⟨areaIndex (4,5,8),true,(15381/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[332, 344, 52, 381, 45, 3, 38],⟨areaIndex (1,6,8),true,(167007/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(167007/1000000)⟩, ⟨areaIndex (4,5,8),true,(15381/125000)⟩, ⟨areaIndex (1,8,9),true,(138327/500000)⟩,
   ⟨areaIndex (1,7,8),true,(83069/500000)⟩, ⟨areaIndex (1,4,8),true,(1917/20000)⟩, ⟨areaIndex (3,5,9),true,(457297/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(104901/250000)⟩, ⟨areaIndex (1,4,5),true,(39271/125000)⟩, ⟨areaIndex (1,3,9),true,(405683/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(242231/500000)⟩, ⟨areaIndex (1,2,3),true,(211169/500000)⟩, ⟨areaIndex (0,5,8),false,(517507/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,0,1, true⟩,[11, 342, 21, 53, 271, 61],⟨areaIndex (0,1,6),false,(130989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 343, 22, 54, 381, 30],⟨areaIndex (5,6,7),true,(2326/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[331, 341, 25, 14, 273, 339],⟨areaIndex (0,1,8),false,(2869/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[332, 342, 26, 15, 16, 60, 346],⟨areaIndex (4,7,8),true,(152881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[333, 343, 27, 16, 384, 18],⟨areaIndex (5,7,8),true,(132323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[333, 366, 377, 32, 380, 11],⟨areaIndex (3,4,7),true,(137603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[334, 367, 378, 33, 13, 364, 357],⟨areaIndex (4,5,7),true,(76327/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,4, true⟩,[330, 352, 375, 25, 334, 325],⟨areaIndex (2,4,6),false,(120499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, false⟩,[55, 4, 11, 12, 331, 254],⟨areaIndex (1,5,8),false,(263519/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[255, 7, 34, 377, 404, 344, 37],⟨areaIndex (0,3,6),false,(580293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[256, 8, 35, 378, 403, 390],⟨areaIndex (0,5,6),true,(47291/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[257, 6, 14, 50, 387, 46, 363],⟨areaIndex (2,8,9),true,(349/2500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(349/2500)⟩, ⟨areaIndex (0,5,6),true,(47291/500000)⟩, ⟨areaIndex (0,3,6),false,(580293/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(263519/500000)⟩, ⟨areaIndex (2,4,6),false,(120499/250000)⟩, ⟨areaIndex (4,5,7),true,(76327/500000)⟩,
   ⟨areaIndex (3,4,7),true,(137603/1000000)⟩, ⟨areaIndex (5,7,8),true,(132323/1000000)⟩, ⟨areaIndex (4,7,8),true,(152881/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(2869/10000)⟩, ⟨areaIndex (5,6,7),true,(2326/15625)⟩, ⟨areaIndex (0,1,6),false,(130989/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[3, 354, 12, 380, 387, 363, 62],⟨areaIndex (3,4,6),true,(51961/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[333, 352, 15, 52, 388, 364, 47],⟨areaIndex (3,4,8),true,(229931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[270, 45, 59, 375, 410, 409, 407],⟨areaIndex (0,1,7),true,(15811/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[271, 46, 60, 376, 351, 350],⟨areaIndex (0,5,7),false,(383237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[272, 47, 61, 377, 343, 341, 23],⟨areaIndex (1,4,7),false,(164997/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,0,1, false⟩,[261, 366, 49, 53, 413, 412, 409],⟨areaIndex (0,1,8),true,(103631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[334, 361, 365, 12, 61, 376, 53],⟨areaIndex (2,5,7),true,(19417/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[335, 362, 366, 13, 55, 375, 7],⟨areaIndex (2,7,8),true,(72023/500000)⟩⟩,
   .regular ⟨.polynomial 56,[368, 15],⟨areaIndex (2,3,5),true,(732173/1000000)⟩⟩, .regular ⟨.polynomial 57,[403, 10, 366],⟨areaIndex (0,4,5),true,(140291/500000)⟩⟩,
   .regular ⟨.polynomial 78,[6, 46, 17],⟨areaIndex (0,5,8),false,(32333/62500)⟩⟩, .regular ⟨.polynomial 58,[12, 44, 365],⟨areaIndex (0,5,8),true,(80871/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(80871/250000)⟩, ⟨areaIndex (0,5,8),false,(32333/62500)⟩, ⟨areaIndex (0,4,5),true,(140291/500000)⟩,
   ⟨areaIndex (2,3,5),true,(732173/1000000)⟩, ⟨areaIndex (2,7,8),true,(72023/500000)⟩, ⟨areaIndex (2,5,7),true,(19417/50000)⟩,
   ⟨areaIndex (0,1,8),true,(103631/1000000)⟩, ⟨areaIndex (1,4,7),false,(164997/250000)⟩, ⟨areaIndex (0,5,7),false,(383237/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15811/125000)⟩, ⟨areaIndex (3,4,8),true,(229931/1000000)⟩, ⟨areaIndex (3,4,6),true,(51961/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 60,[392, 24, 366],⟨areaIndex (1,5,8),true,(353007/1000000)⟩⟩, .regular ⟨.polynomial 79,[0, 27, 364],⟨areaIndex (1,5,9),true,(722661/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[282, 387, 7],⟨areaIndex (3,5,7),false,(21283/50000)⟩⟩, .regular ⟨.polynomial 62,[388, 7, 375],⟨areaIndex (2,3,8),true,(165023/500000)⟩⟩,
   .regular ⟨.polynomial 63,[382, 16, 367],⟨areaIndex (2,5,9),true,(407/1250)⟩⟩, .regular ⟨.polynomial 85,[23, 376, 372],⟨areaIndex (3,4,9),true,(323603/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[426, 4, 423, 406, 356],⟨areaIndex (0,1,9),true,(12221/125000)⟩⟩, .regular ⟨.polynomial 66,[393, 385, 3, 386, 287],⟨areaIndex (2,6,8),true,(105001/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[406, 393, 404, 11, 360],⟨areaIndex (3,5,7),true,(203807/1000000)⟩⟩, .regular ⟨.polynomial 14,[22, 28, 413, 375, 10],⟨areaIndex (5,6,7),true,(18619/125000)⟩⟩,
   .regular ⟨.polynomial 15,[414, 373, 10, 48, 363],⟨areaIndex (5,7,8),true,(132327/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 2, 415, 407, 281],⟨areaIndex (0,3,7),true,(54491/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(54491/500000)⟩, ⟨areaIndex (5,7,8),true,(132327/1000000)⟩, ⟨areaIndex (5,6,7),true,(18619/125000)⟩,
   ⟨areaIndex (3,5,7),true,(203807/1000000)⟩, ⟨areaIndex (2,6,8),true,(105001/1000000)⟩, ⟨areaIndex (0,1,9),true,(12221/125000)⟩,
   ⟨areaIndex (3,4,9),true,(323603/1000000)⟩, ⟨areaIndex (2,5,9),true,(407/1250)⟩, ⟨areaIndex (2,3,8),true,(165023/500000)⟩,
   ⟨areaIndex (3,5,7),false,(21283/50000)⟩, ⟨areaIndex (1,5,9),true,(722661/1000000)⟩, ⟨areaIndex (1,5,8),true,(353007/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 68,[408, 17, 403, 397, 9],⟨areaIndex (1,2,7),true,(118237/500000)⟩⟩, .regular ⟨.polynomial 69,[46, 419, 392, 431, 405, 425, 370],⟨areaIndex (1,2,6),true,(37321/125000)⟩⟩,
   .regular ⟨.polynomial 70,[406, 51, 4, 432, 405, 420, 371],⟨areaIndex (1,6,7),true,(377947/1000000)⟩⟩, .regular ⟨.polynomial 72,[6, 21, 406, 423, 411, 15, 363],⟨areaIndex (0,7,8),true,(23379/200000)⟩⟩,
   .regular ⟨.polynomial 81,[45, 22, 14, 424, 48, 16, 364],⟨areaIndex (0,8,9),true,(248269/1000000)⟩⟩, .regular ⟨.polynomial 28,[429, 409, 60, 434, 423, 50, 364],⟨areaIndex (0,2,6),true,(30463/100000)⟩⟩,
   .regular ⟨.polynomial 29,[424, 17, 57, 435, 59, 410, 365],⟨areaIndex (0,6,8),true,(27239/200000)⟩⟩, .regular ⟨.polynomial 74,[410, 402, 57, 53, 17, 404, 299],⟨areaIndex (1,7,9),true,(220001/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[430, 399, 395, 2, 22, 406, 379],⟨areaIndex (2,4,6),true,(307787/1000000)⟩⟩, .regular ⟨.polynomial 35,[439, 11, 427, 412, 437, 38, 29],⟨areaIndex (1,4,6),true,(12819/100000)⟩⟩,
   .regular ⟨.polynomial 75,[440, 11, 50, 426, 28, 39, 292],⟨areaIndex (0,4,8),true,(7517/62500)⟩⟩, .regular ⟨.polynomial 76,[422, 386, 17, 22, 55, 48, 369],⟨areaIndex (3,5,8),true,(253891/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(253891/1000000)⟩, ⟨areaIndex (0,4,8),true,(7517/62500)⟩, ⟨areaIndex (1,4,6),true,(12819/100000)⟩,
   ⟨areaIndex (2,4,6),true,(307787/1000000)⟩, ⟨areaIndex (1,7,9),true,(220001/1000000)⟩, ⟨areaIndex (0,6,8),true,(27239/200000)⟩,
   ⟨areaIndex (0,2,6),true,(30463/100000)⟩, ⟨areaIndex (0,8,9),true,(248269/1000000)⟩, ⟨areaIndex (0,7,8),true,(23379/200000)⟩,
   ⟨areaIndex (1,6,7),true,(377947/1000000)⟩, ⟨areaIndex (1,2,6),true,(37321/125000)⟩, ⟨areaIndex (1,2,7),true,(118237/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 37,[423, 390, 399, 48, 55, 397, 372],⟨areaIndex (4,6,8),true,(102227/1000000)⟩⟩, .regular ⟨.polynomial 86,[400, 5, 56, 396, 423, 392, 374],⟨areaIndex (5,7,9),true,(160559/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[49, 382, 418],⟨areaIndex (0,1,5),false,(328657/1000000)⟩⟩, .regular ⟨.polynomial 42,[384, 431, 44],⟨areaIndex (0,4,7),true,(20039/40000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 9, 394],⟨areaIndex (0,5,8),true,(323777/1000000)⟩⟩, .regular ⟨.polynomial 82,[37, 13, 18],⟨areaIndex (0,5,8),false,(129313/250000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 426, 415],⟨areaIndex (1,2,3),true,(211237/500000)⟩⟩, .regular ⟨.polynomial 45,[17, 423, 410],⟨areaIndex (1,2,5),true,(60571/125000)⟩⟩,
   .regular ⟨.polynomial 46,[428, 12, 403],⟨areaIndex (1,3,9),true,(406001/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 425, 402],⟨areaIndex (1,4,5),true,(31419/100000)⟩⟩,
   .regular ⟨.polynomial 83,[420, 50, 45],⟨areaIndex (2,3,4),true,(52481/125000)⟩⟩, .regular ⟨.polynomial 53,[26, 406, 9],⟨areaIndex (3,5,9),true,(228683/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(228683/500000)⟩, ⟨areaIndex (2,3,4),true,(52481/125000)⟩, ⟨areaIndex (1,4,5),true,(31419/100000)⟩,
   ⟨areaIndex (1,3,9),true,(406001/1000000)⟩, ⟨areaIndex (1,2,5),true,(60571/125000)⟩, ⟨areaIndex (1,2,3),true,(211237/500000)⟩,
   ⟨areaIndex (0,5,8),false,(129313/250000)⟩, ⟨areaIndex (0,5,8),true,(323777/1000000)⟩, ⟨areaIndex (0,4,7),true,(20039/40000)⟩,
   ⟨areaIndex (0,1,5),false,(328657/1000000)⟩, ⟨areaIndex (5,7,9),true,(160559/1000000)⟩, ⟨areaIndex (4,6,8),true,(102227/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.support 84 ⟨areaIndex (1,5,8), areaIndex (1,4,5), areaIndex (1,4,8), (2697/5000)⟩ [35, 383] ⟨areaIndex (1,4,8),true,(9597/100000)⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[396, 13, 8, 445, 46, 433, 428],⟨areaIndex (1,7,8),true,(33233/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[397, 14, 9, 446, 31, 5, 36],⟨areaIndex (1,8,9),true,(277187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,4,5, false⟩,[53, 412, 20, 447, 41, 414, 408],⟨areaIndex (4,5,8),true,(61531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[397, 409, 53, 446, 46, 3, 39],⟨areaIndex (1,6,8),true,(167183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,1, true⟩,[11, 407, 22, 54, 14, 62],⟨areaIndex (0,1,6),false,(261931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 408, 23, 55, 446, 31],⟨areaIndex (5,6,7),true,(5959/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[396, 406, 26, 14, 16, 404],⟨areaIndex (0,1,8),false,(57377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[397, 407, 27, 15, 16, 61, 411],⟨areaIndex (4,7,8),true,(19117/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[398, 408, 28, 16, 449, 19],⟨areaIndex (5,7,8),true,(33099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[398, 431, 442, 33, 445, 11],⟨areaIndex (3,4,7),true,(34409/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[399, 432, 443, 34, 13, 429, 422],⟨areaIndex (4,5,7),true,(152657/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(152657/1000000)⟩, ⟨areaIndex (3,4,7),true,(34409/250000)⟩, ⟨areaIndex (5,7,8),true,(33099/250000)⟩,
   ⟨areaIndex (4,7,8),true,(19117/125000)⟩, ⟨areaIndex (0,1,8),false,(57377/200000)⟩, ⟨areaIndex (5,6,7),true,(5959/40000)⟩,
   ⟨areaIndex (0,1,6),false,(261931/1000000)⟩, ⟨areaIndex (1,6,8),true,(167183/1000000)⟩, ⟨areaIndex (4,5,8),true,(61531/500000)⟩,
   ⟨areaIndex (1,8,9),true,(277187/1000000)⟩, ⟨areaIndex (1,7,8),true,(33233/200000)⟩, ⟨areaIndex (1,4,8),true,(9597/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,2,4, true⟩,[395, 417, 440, 26, 399, 390],⟨areaIndex (2,4,6),false,(481977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, false⟩,[56, 4, 11, 12, 396, 319],⟨areaIndex (1,5,8),false,(263473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[320, 7, 35, 442, 469, 409, 38],⟨areaIndex (0,3,6),false,(580151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[321, 8, 36, 443, 468, 455],⟨areaIndex (0,5,6),true,(47297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[322, 6, 14, 51, 452, 47, 428],⟨areaIndex (2,8,9),true,(27927/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[3, 419, 12, 445, 452, 428, 63],⟨areaIndex (3,4,6),true,(8317/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[398, 417, 15, 53, 453, 429, 48],⟨areaIndex (3,4,8),true,(230071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[335, 46, 60, 440, 475, 474, 472],⟨areaIndex (0,1,7),true,(15813/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[336, 47, 61, 441, 416, 415],⟨areaIndex (0,5,7),false,(766471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[337, 48, 62, 442, 408, 406, 23],⟨areaIndex (1,4,7),false,(41249/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 8,0,1, false⟩,[326, 431, 50, 54, 478, 477, 474],⟨areaIndex (0,1,8),true,(6477/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[399, 426, 430, 12, 62, 441, 54],⟨areaIndex (2,5,7),true,(77681/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(77681/200000)⟩, ⟨areaIndex (0,1,8),true,(6477/62500)⟩, ⟨areaIndex (1,4,7),false,(41249/62500)⟩,
   ⟨areaIndex (0,5,7),false,(766471/1000000)⟩, ⟨areaIndex (0,1,7),true,(15813/125000)⟩, ⟨areaIndex (3,4,8),true,(230071/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(8317/40000)⟩, ⟨areaIndex (2,8,9),true,(27927/200000)⟩, ⟨areaIndex (0,5,6),true,(47297/500000)⟩,
   ⟨areaIndex (0,3,6),false,(580151/1000000)⟩, ⟨areaIndex (1,5,8),false,(263473/500000)⟩, ⟨areaIndex (2,4,6),false,(481977/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[400, 427, 431, 13, 56, 440, 7],⟨areaIndex (2,7,8),true,(5763/40000)⟩⟩, .regular ⟨.polynomial 56,[433, 15],⟨areaIndex (2,3,5),true,(366123/500000)⟩⟩,
   .regular ⟨.polynomial 57,[468, 10, 431],⟨areaIndex (0,4,5),true,(140297/500000)⟩⟩, .regular ⟨.polynomial 78,[6, 47, 17],⟨areaIndex (0,5,8),false,(25859/50000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 45, 430],⟨areaIndex (0,5,8),true,(323789/1000000)⟩⟩, .regular ⟨.polynomial 60,[457, 24, 431],⟨areaIndex (1,5,8),true,(353183/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[0, 27, 429],⟨areaIndex (1,5,9),true,(72337/100000)⟩⟩, .regular ⟨.polynomial 61,[347, 452, 7],⟨areaIndex (3,5,7),false,(85119/200000)⟩⟩,
   .regular ⟨.polynomial 62,[453, 7, 440],⟨areaIndex (2,3,8),true,(13203/40000)⟩⟩, .regular ⟨.polynomial 63,[447, 16, 432],⟨areaIndex (2,5,9),true,(65127/200000)⟩⟩,
   .regular ⟨.polynomial 85,[23, 441, 437],⟨areaIndex (3,4,9),true,(80909/250000)⟩⟩, .regular ⟨.polynomial 80,[491, 4, 488, 471, 421],⟨areaIndex (0,1,9),true,(97853/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(97853/1000000)⟩, ⟨areaIndex (3,4,9),true,(80909/250000)⟩, ⟨areaIndex (2,5,9),true,(65127/200000)⟩,
   ⟨areaIndex (2,3,8),true,(13203/40000)⟩, ⟨areaIndex (3,5,7),false,(85119/200000)⟩, ⟨areaIndex (1,5,9),true,(72337/100000)⟩,
   ⟨areaIndex (1,5,8),true,(353183/1000000)⟩, ⟨areaIndex (0,5,8),true,(323789/1000000)⟩, ⟨areaIndex (0,5,8),false,(25859/50000)⟩,
   ⟨areaIndex (0,4,5),true,(140297/500000)⟩, ⟨areaIndex (2,3,5),true,(366123/500000)⟩, ⟨areaIndex (2,7,8),true,(5763/40000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 66,[458, 450, 3, 451, 352],⟨areaIndex (2,6,8),true,(26251/250000)⟩⟩, .regular ⟨.polynomial 6,[471, 458, 469, 11, 425],⟨areaIndex (3,5,7),true,(25477/125000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 28, 478, 440, 10],⟨areaIndex (5,6,7),true,(149011/1000000)⟩⟩, .regular ⟨.polynomial 15,[479, 438, 10, 49, 428],⟨areaIndex (5,7,8),true,(66199/500000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 2, 480, 472, 346],⟨areaIndex (0,3,7),true,(108987/1000000)⟩⟩, .regular ⟨.polynomial 68,[473, 17, 468, 462, 9],⟨areaIndex (1,2,7),true,(59131/250000)⟩⟩,
   .regular ⟨.polynomial 69,[46, 484, 457, 496, 470, 490, 435],⟨areaIndex (1,2,6),true,(298597/1000000)⟩⟩, .regular ⟨.polynomial 70,[471, 51, 4, 497, 470, 485, 436],⟨areaIndex (1,6,7),true,(377971/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[6, 21, 471, 488, 476, 15, 428],⟨areaIndex (0,7,8),true,(4677/40000)⟩⟩, .regular ⟨.polynomial 81,[45, 22, 14, 489, 48, 16, 429],⟨areaIndex (0,8,9),true,(248573/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[494, 474, 61, 499, 488, 50, 429],⟨areaIndex (0,2,6),true,(152331/500000)⟩⟩, .regular ⟨.polynomial 29,[489, 17, 58, 500, 60, 475, 430],⟨areaIndex (0,6,8),true,(27263/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(27263/200000)⟩, ⟨areaIndex (0,2,6),true,(152331/500000)⟩, ⟨areaIndex (0,8,9),true,(248573/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(4677/40000)⟩, ⟨areaIndex (1,6,7),true,(377971/1000000)⟩, ⟨areaIndex (1,2,6),true,(298597/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(59131/250000)⟩, ⟨areaIndex (0,3,7),true,(108987/1000000)⟩, ⟨areaIndex (5,7,8),true,(66199/500000)⟩,
   ⟨areaIndex (5,6,7),true,(149011/1000000)⟩, ⟨areaIndex (3,5,7),true,(25477/125000)⟩, ⟨areaIndex (2,6,8),true,(26251/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 74,[475, 467, 58, 53, 17, 469, 364],⟨areaIndex (1,7,9),true,(110059/500000)⟩⟩, .regular ⟨.polynomial 33,[495, 464, 460, 2, 22, 471, 444],⟨areaIndex (2,4,6),true,(1539/5000)⟩⟩,
   .regular ⟨.polynomial 35,[504, 11, 492, 477, 502, 38, 29],⟨areaIndex (1,4,6),true,(128201/1000000)⟩⟩, .regular ⟨.polynomial 75,[505, 11, 50, 491, 28, 39, 357],⟨areaIndex (0,4,8),true,(1881/15625)⟩⟩,
   .regular ⟨.polynomial 76,[487, 451, 17, 22, 55, 48, 434],⟨areaIndex (3,5,8),true,(127011/500000)⟩⟩, .regular ⟨.polynomial 37,[488, 455, 464, 48, 55, 462, 437],⟨areaIndex (4,6,8),true,(51123/500000)⟩⟩,
   .regular ⟨.polynomial 86,[465, 5, 56, 461, 488, 457, 439],⟨areaIndex (5,7,9),true,(2509/15625)⟩⟩, .regular ⟨.polynomial 40,[49, 447, 483],⟨areaIndex (0,1,5),false,(32861/100000)⟩⟩,
   .regular ⟨.polynomial 42,[449, 496, 44],⟨areaIndex (0,4,7),true,(250489/500000)⟩⟩, .regular ⟨.polynomial 43,[41, 9, 459],⟨areaIndex (0,5,8),true,(323909/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[37, 13, 18],⟨areaIndex (0,5,8),false,(129287/250000)⟩⟩, .regular ⟨.polynomial 44,[17, 491, 480],⟨areaIndex (1,2,3),true,(105631/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(105631/250000)⟩, ⟨areaIndex (0,5,8),false,(129287/250000)⟩, ⟨areaIndex (0,5,8),true,(323909/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(250489/500000)⟩, ⟨areaIndex (0,1,5),false,(32861/100000)⟩, ⟨areaIndex (5,7,9),true,(2509/15625)⟩,
   ⟨areaIndex (4,6,8),true,(51123/500000)⟩, ⟨areaIndex (3,5,8),true,(127011/500000)⟩, ⟨areaIndex (0,4,8),true,(1881/15625)⟩,
   ⟨areaIndex (1,4,6),true,(128201/1000000)⟩, ⟨areaIndex (2,4,6),true,(1539/5000)⟩, ⟨areaIndex (1,7,9),true,(110059/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 45,[17, 488, 475],⟨areaIndex (1,2,5),true,(484597/1000000)⟩⟩, .regular ⟨.polynomial 46,[493, 12, 468],⟨areaIndex (1,3,9),true,(203059/500000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 490, 467],⟨areaIndex (1,4,5),true,(314201/1000000)⟩⟩, .regular ⟨.polynomial 83,[485, 50, 45],⟨areaIndex (2,3,4),true,(104987/250000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 471, 9],⟨areaIndex (3,5,9),true,(28587/62500)⟩⟩, .support 84 ⟨areaIndex (1,5,8), areaIndex (1,4,5), areaIndex (1,4,8), (2697/5000)⟩ [35, 448] ⟨areaIndex (1,4,8),true,(48009/500000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[461, 13, 8, 510, 46, 498, 493],⟨areaIndex (1,7,8),true,(83087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[462, 14, 9, 511, 31, 5, 36],⟨areaIndex (1,8,9),true,(69349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,4,5, false⟩,[53, 477, 20, 512, 41, 479, 473],⟨areaIndex (4,5,8),true,(123071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[462, 474, 53, 511, 46, 3, 39],⟨areaIndex (1,6,8),true,(167253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,1, true⟩,[11, 472, 22, 54, 14, 62],⟨areaIndex (0,1,6),false,(65471/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 473, 23, 55, 511, 31],⟨areaIndex (5,6,7),true,(149021/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(149021/1000000)⟩, ⟨areaIndex (0,1,6),false,(65471/250000)⟩, ⟨areaIndex (1,6,8),true,(167253/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(123071/1000000)⟩, ⟨areaIndex (1,8,9),true,(69349/250000)⟩, ⟨areaIndex (1,7,8),true,(83087/500000)⟩,
   ⟨areaIndex (1,4,8),true,(48009/500000)⟩, ⟨areaIndex (3,5,9),true,(28587/62500)⟩, ⟨areaIndex (2,3,4),true,(104987/250000)⟩,
   ⟨areaIndex (1,4,5),true,(314201/1000000)⟩, ⟨areaIndex (1,3,9),true,(203059/500000)⟩, ⟨areaIndex (1,2,5),true,(484597/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[461, 471, 26, 14, 16, 469],⟨areaIndex (0,1,8),false,(286857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[462, 472, 27, 15, 16, 61, 476],⟨areaIndex (4,7,8),true,(152957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[463, 473, 28, 16, 514, 19],⟨areaIndex (5,7,8),true,(132427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[463, 496, 507, 33, 510, 11],⟨areaIndex (3,4,7),true,(137649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[464, 497, 508, 34, 13, 494, 487],⟨areaIndex (4,5,7),true,(76329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,4, true⟩,[460, 482, 505, 26, 464, 455],⟨areaIndex (2,4,6),false,(30123/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, false⟩,[56, 4, 11, 12, 461, 384],⟨areaIndex (1,5,8),false,(8233/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[385, 7, 35, 507, 534, 474, 38],⟨areaIndex (0,3,6),false,(145023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[386, 8, 36, 508, 533, 520],⟨areaIndex (0,5,6),true,(94599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[387, 6, 14, 51, 517, 47, 493],⟨areaIndex (2,8,9),true,(27929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[3, 484, 12, 510, 517, 493, 63],⟨areaIndex (3,4,6),true,(207957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[463, 482, 15, 53, 518, 494, 48],⟨areaIndex (3,4,8),true,(230127/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(230127/1000000)⟩, ⟨areaIndex (3,4,6),true,(207957/1000000)⟩, ⟨areaIndex (2,8,9),true,(27929/200000)⟩,
   ⟨areaIndex (0,5,6),true,(94599/1000000)⟩, ⟨areaIndex (0,3,6),false,(145023/250000)⟩, ⟨areaIndex (1,5,8),false,(8233/15625)⟩,
   ⟨areaIndex (2,4,6),false,(30123/62500)⟩, ⟨areaIndex (4,5,7),true,(76329/500000)⟩, ⟨areaIndex (3,4,7),true,(137649/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(132427/1000000)⟩, ⟨areaIndex (4,7,8),true,(152957/1000000)⟩, ⟨areaIndex (0,1,8),false,(286857/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[400, 46, 60, 505, 540, 539, 537],⟨areaIndex (0,1,7),true,(126509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[401, 47, 61, 506, 481, 480],⟨areaIndex (0,5,7),false,(76647/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[402, 48, 62, 507, 473, 471, 23],⟨areaIndex (1,4,7),false,(659983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 8,0,1, false⟩,[391, 496, 50, 54, 543, 542, 539],⟨areaIndex (0,1,8),true,(103633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[464, 491, 495, 12, 62, 506, 54],⟨areaIndex (2,5,7),true,(194213/500000)⟩⟩, .regular ⟨.polynomial 56,[497, 14],⟨areaIndex (2,3,5),true,(732277/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[532, 9, 495],⟨areaIndex (0,4,5),true,(280599/1000000)⟩⟩, .regular ⟨.polynomial 78,[5, 46, 16],⟨areaIndex (0,5,8),false,(258559/500000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 44, 494],⟨areaIndex (0,5,8),true,(161957/500000)⟩⟩, .regular ⟨.polynomial 60,[521, 23, 495],⟨areaIndex (1,5,8),true,(353253/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[0, 26, 493],⟨areaIndex (1,5,9),true,(723649/1000000)⟩⟩, .regular ⟨.polynomial 61,[411, 516, 6],⟨areaIndex (3,5,7),false,(212787/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(212787/500000)⟩, ⟨areaIndex (1,5,9),true,(723649/1000000)⟩, ⟨areaIndex (1,5,8),true,(353253/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(161957/500000)⟩, ⟨areaIndex (0,5,8),false,(258559/500000)⟩, ⟨areaIndex (0,4,5),true,(280599/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(732277/1000000)⟩, ⟨areaIndex (2,5,7),true,(194213/500000)⟩, ⟨areaIndex (0,1,8),true,(103633/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(659983/1000000)⟩, ⟨areaIndex (0,5,7),false,(76647/100000)⟩, ⟨areaIndex (0,1,7),true,(126509/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 63,[510, 14, 495],⟨areaIndex (2,5,9),true,(65129/200000)⟩⟩, .regular ⟨.polynomial 85,[21, 504, 500],⟨areaIndex (3,4,9),true,(323649/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[554, 3, 551, 534, 484],⟨areaIndex (0,1,9),true,(48943/500000)⟩⟩, .regular ⟨.polynomial 6,[533, 520, 531, 9, 487],⟨areaIndex (3,5,7),true,(203821/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 25, 540, 502, 8],⟨areaIndex (5,6,7),true,(37259/250000)⟩⟩, .regular ⟨.polynomial 15,[541, 500, 8, 46, 490],⟨areaIndex (5,7,8),true,(33107/250000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 2, 542, 534, 408],⟨areaIndex (0,3,7),true,(108989/1000000)⟩⟩, .regular ⟨.polynomial 68,[535, 14, 530, 524, 7],⟨areaIndex (1,2,7),true,(11827/50000)⟩⟩,
   .regular ⟨.polynomial 69,[43, 546, 519, 558, 532, 552, 497],⟨areaIndex (1,2,6),true,(74651/250000)⟩⟩, .regular ⟨.polynomial 70,[533, 48, 4, 559, 532, 547, 498],⟨areaIndex (1,6,7),true,(377981/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[6, 18, 533, 550, 538, 13, 490],⟨areaIndex (0,7,8),true,(58469/500000)⟩⟩, .regular ⟨.polynomial 81,[42, 19, 12, 551, 45, 14, 491],⟨areaIndex (0,8,9),true,(62173/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(62173/250000)⟩, ⟨areaIndex (0,7,8),true,(58469/500000)⟩, ⟨areaIndex (1,6,7),true,(377981/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(74651/250000)⟩, ⟨areaIndex (1,2,7),true,(11827/50000)⟩, ⟨areaIndex (0,3,7),true,(108989/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(33107/250000)⟩, ⟨areaIndex (5,6,7),true,(37259/250000)⟩, ⟨areaIndex (3,5,7),true,(203821/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(48943/500000)⟩, ⟨areaIndex (3,4,9),true,(323649/1000000)⟩, ⟨areaIndex (2,5,9),true,(65129/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 28,[556, 536, 58, 561, 550, 47, 491],⟨areaIndex (0,2,6),true,(9521/31250)⟩⟩, .regular ⟨.polynomial 29,[551, 15, 55, 562, 57, 537, 492],⟨areaIndex (0,6,8),true,(68181/500000)⟩⟩,
   .regular ⟨.polynomial 74,[537, 529, 55, 50, 15, 531, 426],⟨areaIndex (1,7,9),true,(220163/1000000)⟩⟩, .regular ⟨.polynomial 33,[557, 526, 522, 2, 20, 533, 506],⟨areaIndex (2,4,6),true,(61561/200000)⟩⟩,
   .regular ⟨.polynomial 35,[566, 11, 554, 539, 564, 35, 26],⟨areaIndex (1,4,6),true,(64103/500000)⟩⟩, .regular ⟨.polynomial 75,[567, 11, 47, 553, 25, 36, 419],⟨areaIndex (0,4,8),true,(120429/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[549, 513, 16, 20, 52, 45, 496],⟨areaIndex (3,5,8),true,(127037/500000)⟩⟩, .regular ⟨.polynomial 37,[550, 517, 526, 45, 52, 524, 499],⟨areaIndex (4,6,8),true,(51127/500000)⟩⟩,
   .regular ⟨.polynomial 86,[527, 5, 53, 523, 550, 519, 501],⟨areaIndex (5,7,9),true,(160583/1000000)⟩⟩, .regular ⟨.polynomial 40,[46, 509, 545],⟨areaIndex (0,1,5),false,(328563/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[511, 558, 41],⟨areaIndex (0,4,7),true,(500979/1000000)⟩⟩, .regular ⟨.polynomial 43,[38, 9, 521],⟨areaIndex (0,5,8),true,(323961/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(323961/1000000)⟩, ⟨areaIndex (0,4,7),true,(500979/1000000)⟩, ⟨areaIndex (0,1,5),false,(328563/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(160583/1000000)⟩, ⟨areaIndex (4,6,8),true,(51127/500000)⟩, ⟨areaIndex (3,5,8),true,(127037/500000)⟩,
   ⟨areaIndex (0,4,8),true,(120429/1000000)⟩, ⟨areaIndex (1,4,6),true,(64103/500000)⟩, ⟨areaIndex (2,4,6),true,(61561/200000)⟩,
   ⟨areaIndex (1,7,9),true,(220163/1000000)⟩, ⟨areaIndex (0,6,8),true,(68181/500000)⟩, ⟨areaIndex (0,2,6),true,(9521/31250)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 82,[34, 13, 18],⟨areaIndex (0,5,8),false,(32319/62500)⟩⟩, .regular ⟨.polynomial 44,[17, 553, 542],⟨areaIndex (1,2,3),true,(21127/50000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 550, 537],⟨areaIndex (1,2,5),true,(121151/250000)⟩⟩, .regular ⟨.polynomial 46,[555, 12, 530],⟨areaIndex (1,3,9),true,(406163/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 552, 529],⟨areaIndex (1,4,5),true,(157103/500000)⟩⟩, .regular ⟨.polynomial 83,[547, 47, 42],⟨areaIndex (2,3,4),true,(419989/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 533, 9],⟨areaIndex (3,5,9),true,(114351/250000)⟩⟩, .support 84 ⟨areaIndex (1,5,8), areaIndex (1,4,5), areaIndex (1,4,8), (2697/5000)⟩ [33, 510] ⟨areaIndex (1,4,8),true,(96037/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[523, 13, 8, 572, 43, 560, 555],⟨areaIndex (1,7,8),true,(83089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[524, 14, 9, 573, 30, 5, 34],⟨areaIndex (1,8,9),true,(138739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,6), 8,4,5, false⟩,[50, 539, 20, 574, 39, 541, 535],⟨areaIndex (4,5,8),true,(4923/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[524, 536, 50, 573, 43, 3, 37],⟨areaIndex (1,6,8),true,(167281/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(167281/1000000)⟩, ⟨areaIndex (4,5,8),true,(4923/40000)⟩, ⟨areaIndex (1,8,9),true,(138739/500000)⟩,
   ⟨areaIndex (1,7,8),true,(83089/500000)⟩, ⟨areaIndex (1,4,8),true,(96037/1000000)⟩, ⟨areaIndex (3,5,9),true,(114351/250000)⟩,
   ⟨areaIndex (2,3,4),true,(419989/1000000)⟩, ⟨areaIndex (1,4,5),true,(157103/500000)⟩, ⟨areaIndex (1,3,9),true,(406163/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(121151/250000)⟩, ⟨areaIndex (1,2,3),true,(21127/50000)⟩, ⟨areaIndex (0,5,8),false,(32319/62500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,0,1, true⟩,[11, 534, 22, 51, 14, 59],⟨areaIndex (0,1,6),false,(130921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 535, 23, 52, 573, 31],⟨areaIndex (5,6,7),true,(1863/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,1, true⟩,[523, 533, 26, 14, 16, 531],⟨areaIndex (0,1,8),false,(286831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[524, 534, 27, 15, 16, 58, 538],⟨areaIndex (4,7,8),true,(76483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[525, 535, 28, 16, 576, 19],⟨areaIndex (5,7,8),true,(132439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[525, 558, 569, 33, 572, 11],⟨areaIndex (3,4,7),true,(27531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[526, 559, 570, 34, 13, 556, 549],⟨areaIndex (4,5,7),true,(152659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,4, true⟩,[522, 544, 567, 26, 526, 517],⟨areaIndex (2,4,6),false,(120491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, false⟩,[53, 4, 11, 12, 523, 446],⟨areaIndex (1,5,8),false,(526897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,3, true⟩,[447, 7, 35, 569, 596, 536, 38],⟨areaIndex (0,3,6),false,(145017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[448, 8, 36, 570, 595, 582],⟨areaIndex (0,5,6),true,(94601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[449, 6, 14, 49, 579, 46, 555],⟨areaIndex (2,8,9),true,(2182/15625)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(2182/15625)⟩, ⟨areaIndex (0,5,6),true,(94601/1000000)⟩, ⟨areaIndex (0,3,6),false,(145017/250000)⟩,
   ⟨areaIndex (1,5,8),false,(526897/1000000)⟩, ⟨areaIndex (2,4,6),false,(120491/250000)⟩, ⟨areaIndex (4,5,7),true,(152659/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(27531/200000)⟩, ⟨areaIndex (5,7,8),true,(132439/1000000)⟩, ⟨areaIndex (4,7,8),true,(76483/500000)⟩,
   ⟨areaIndex (0,1,8),false,(286831/1000000)⟩, ⟨areaIndex (5,6,7),true,(1863/12500)⟩, ⟨areaIndex (0,1,6),false,(130921/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[3, 546, 12, 572, 579, 555, 60],⟨areaIndex (3,4,6),true,(20797/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[525, 544, 15, 51, 580, 556, 47],⟨areaIndex (3,4,8),true,(230149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[462, 46, 57, 567, 602, 601, 599],⟨areaIndex (0,1,7),true,(126511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[463, 47, 58, 568, 534, 532, 22],⟨areaIndex (1,4,7),false,(329991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[524, 551, 555, 10, 58, 566, 51],⟨areaIndex (2,5,7),true,(194217/500000)⟩⟩, .regular ⟨.polynomial 56,[557, 12],⟨areaIndex (2,3,5),true,(732289/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[592, 7, 555],⟨areaIndex (0,4,5),true,(280601/1000000)⟩⟩, .regular ⟨.polynomial 78,[65, 44, 14],⟨areaIndex (0,5,8),false,(517093/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[9, 42, 554],⟨areaIndex (0,5,8),true,(323963/1000000)⟩⟩, .regular ⟨.polynomial 60,[581, 21, 555],⟨areaIndex (1,5,8),true,(353281/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[0, 24, 553],⟨areaIndex (1,5,9),true,(723759/1000000)⟩⟩, .regular ⟨.polynomial 61,[471, 576, 6],⟨areaIndex (3,5,7),false,(212783/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(212783/500000)⟩, ⟨areaIndex (1,5,9),true,(723759/1000000)⟩, ⟨areaIndex (1,5,8),true,(353281/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(323963/1000000)⟩, ⟨areaIndex (0,5,8),false,(517093/1000000)⟩, ⟨areaIndex (0,4,5),true,(280601/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(732289/1000000)⟩, ⟨areaIndex (2,5,7),true,(194217/500000)⟩, ⟨areaIndex (1,4,7),false,(329991/500000)⟩,
   ⟨areaIndex (0,1,7),true,(126511/1000000)⟩, ⟨areaIndex (3,4,8),true,(230149/1000000)⟩, ⟨areaIndex (3,4,6),true,(20797/100000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 63,[570, 12, 555],⟨areaIndex (2,5,9),true,(20353/62500)⟩⟩, .regular ⟨.polynomial 85,[19, 564, 560],⟨areaIndex (3,4,9),true,(64731/200000)⟩⟩,
   .regular ⟨.polynomial 80,[614, 3, 611, 594, 544],⟨areaIndex (0,1,9),true,(97899/1000000)⟩⟩, .regular ⟨.polynomial 6,[593, 580, 591, 9, 547],⟨areaIndex (3,5,7),true,(101911/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 23, 600, 562, 8],⟨areaIndex (5,6,7),true,(74523/500000)⟩⟩, .regular ⟨.polynomial 68,[593, 12, 588, 582, 5],⟨areaIndex (1,2,7),true,(236547/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[39, 604, 577, 616, 590, 610, 555],⟨areaIndex (1,2,6),true,(149303/500000)⟩⟩, .regular ⟨.polynomial 70,[591, 44, 2, 617, 590, 605, 556],⟨areaIndex (1,6,7),true,(75597/200000)⟩⟩,
   .regular ⟨.polynomial 72,[4, 76, 591, 608, 596, 11, 548],⟨areaIndex (0,7,8),true,(58471/500000)⟩⟩, .regular ⟨.polynomial 81,[38, 77, 10, 609, 41, 12, 549],⟨areaIndex (0,8,9),true,(124369/500000)⟩⟩,
   .regular ⟨.polynomial 28,[614, 594, 54, 619, 608, 43, 549],⟨areaIndex (0,2,6),true,(12187/40000)⟩⟩, .regular ⟨.polynomial 29,[609, 13, 51, 620, 53, 595, 550],⟨areaIndex (0,6,8),true,(136381/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(136381/1000000)⟩, ⟨areaIndex (0,2,6),true,(12187/40000)⟩, ⟨areaIndex (0,8,9),true,(124369/500000)⟩,
   ⟨areaIndex (0,7,8),true,(58471/500000)⟩, ⟨areaIndex (1,6,7),true,(75597/200000)⟩, ⟨areaIndex (1,2,6),true,(149303/500000)⟩,
   ⟨areaIndex (1,2,7),true,(236547/1000000)⟩, ⟨areaIndex (5,6,7),true,(74523/500000)⟩, ⟨areaIndex (3,5,7),true,(101911/500000)⟩,
   ⟨areaIndex (0,1,9),true,(97899/1000000)⟩, ⟨areaIndex (3,4,9),true,(64731/200000)⟩, ⟨areaIndex (2,5,9),true,(20353/62500)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 74,[595, 587, 51, 46, 13, 589, 484],⟨areaIndex (1,7,9),true,(220181/1000000)⟩⟩, .regular ⟨.polynomial 33,[615, 584, 580, 2, 18, 591, 564],⟨areaIndex (2,4,6),true,(307807/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[624, 9, 612, 597, 622, 31, 84],⟨areaIndex (1,4,6),true,(8013/62500)⟩⟩, .regular ⟨.polynomial 75,[625, 34, 43, 611, 83, 32, 477],⟨areaIndex (0,4,8),true,(120447/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[607, 571, 14, 18, 48, 41, 554],⟨areaIndex (3,5,8),true,(50819/200000)⟩⟩, .regular ⟨.polynomial 37,[608, 575, 584, 41, 48, 582, 557],⟨areaIndex (4,6,8),true,(102257/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[585, 5, 49, 581, 608, 577, 559],⟨areaIndex (5,7,9),true,(80293/500000)⟩⟩, .regular ⟨.polynomial 40,[42, 567, 603],⟨areaIndex (0,1,5),false,(328521/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[569, 616, 37],⟨areaIndex (0,4,7),true,(25049/50000)⟩⟩, .regular ⟨.polynomial 43,[34, 9, 579],⟨areaIndex (0,5,8),true,(161991/500000)⟩⟩,
   .regular ⟨.polynomial 82,[92, 13, 41],⟨areaIndex (0,5,8),false,(517089/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 611, 600],⟨areaIndex (1,2,3),true,(422547/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(422547/1000000)⟩, ⟨areaIndex (0,5,8),false,(517089/1000000)⟩, ⟨areaIndex (0,5,8),true,(161991/500000)⟩,
   ⟨areaIndex (0,4,7),true,(25049/50000)⟩, ⟨areaIndex (0,1,5),false,(328521/1000000)⟩, ⟨areaIndex (5,7,9),true,(80293/500000)⟩,
   ⟨areaIndex (4,6,8),true,(102257/1000000)⟩, ⟨areaIndex (3,5,8),true,(50819/200000)⟩, ⟨areaIndex (0,4,8),true,(120447/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(8013/62500)⟩, ⟨areaIndex (2,4,6),true,(307807/1000000)⟩, ⟨areaIndex (1,7,9),true,(220181/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 45,[17, 608, 595],⟨areaIndex (1,2,5),true,(242303/500000)⟩⟩, .regular ⟨.polynomial 46,[613, 12, 588],⟨areaIndex (1,3,9),true,(406181/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 610, 587],⟨areaIndex (1,4,5),true,(9819/31250)⟩⟩, .regular ⟨.polynomial 83,[605, 43, 38],⟨areaIndex (2,3,4),true,(210003/500000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 591, 9],⟨areaIndex (3,5,9),true,(7147/15625)⟩⟩, .support 84 ⟨areaIndex (1,5,8), areaIndex (1,4,5), areaIndex (1,4,8), (2697/5000)⟩ [31, 568] ⟨areaIndex (1,4,8),true,(19209/200000)⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[581, 13, 8, 630, 642, 6, 5],⟨areaIndex (1,2,8),true,(127843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[582, 14, 9, 631, 40, 619, 614],⟨areaIndex (1,7,8),true,(166179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[583, 15, 10, 632, 29, 6, 33],⟨areaIndex (1,8,9),true,(27751/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,6), 8,4,5, false⟩,[47, 598, 21, 633, 38, 600, 594],⟨areaIndex (4,5,8),true,(123077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[583, 595, 47, 632, 102, 4, 36],⟨areaIndex (1,6,8),true,(41823/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,1, true⟩,[12, 593, 23, 48, 15, 56],⟨areaIndex (0,1,6),false,(261809/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,6),false,(261809/1000000)⟩, ⟨areaIndex (1,6,8),true,(41823/250000)⟩, ⟨areaIndex (4,5,8),true,(123077/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(27751/100000)⟩, ⟨areaIndex (1,7,8),true,(166179/1000000)⟩, ⟨areaIndex (1,2,8),true,(127843/500000)⟩,
   ⟨areaIndex (1,4,8),true,(19209/200000)⟩, ⟨areaIndex (3,5,9),true,(7147/15625)⟩, ⟨areaIndex (2,3,4),true,(210003/500000)⟩,
   ⟨areaIndex (1,4,5),true,(9819/31250)⟩, ⟨areaIndex (1,3,9),true,(406181/1000000)⟩, ⟨areaIndex (1,2,5),true,(242303/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[13, 594, 24, 49, 632, 55],⟨areaIndex (5,6,7),true,(149047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[582, 592, 27, 15, 16, 54, 596],⟨areaIndex (4,7,8),true,(152969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[582, 615, 626, 32, 629, 10],⟨areaIndex (3,4,7),true,(137657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[582, 611, 9, 8, 26, 607, 598],⟨areaIndex (7,8,9),true,(27061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, false⟩,[48, 2, 8, 10, 579, 502],⟨areaIndex (1,5,8),false,(526893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[503, 4, 33, 625, 650, 637],⟨areaIndex (0,5,6),true,(47301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 600, 7, 626, 633, 609, 52],⟨areaIndex (3,4,6),true,(8319/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[579, 598, 10, 45, 634, 610, 41],⟨areaIndex (3,4,8),true,(115079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[516, 40, 51, 621, 656, 655, 653],⟨areaIndex (0,1,7),true,(7907/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[517, 41, 52, 622, 588, 586, 18],⟨areaIndex (1,4,7),false,(659981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[578, 605, 609, 7, 52, 620, 45],⟨areaIndex (2,5,7),true,(388437/1000000)⟩⟩, .regular ⟨.polynomial 57,[645, 5, 608],⟨areaIndex (0,4,5),true,(140301/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(140301/500000)⟩, ⟨areaIndex (2,5,7),true,(388437/1000000)⟩, ⟨areaIndex (1,4,7),false,(659981/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(7907/62500)⟩, ⟨areaIndex (3,4,8),true,(115079/500000)⟩, ⟨areaIndex (3,4,6),true,(8319/40000)⟩,
   ⟨areaIndex (0,5,6),true,(47301/500000)⟩, ⟨areaIndex (1,5,8),false,(526893/1000000)⟩, ⟨areaIndex (7,8,9),true,(27061/250000)⟩,
   ⟨areaIndex (3,4,7),true,(137657/1000000)⟩, ⟨areaIndex (4,7,8),true,(152969/1000000)⟩, ⟨areaIndex (5,6,7),true,(149047/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 58,[6, 36, 606],⟨areaIndex (0,5,8),true,(323983/1000000)⟩⟩, .regular ⟨.polynomial 60,[633, 14, 607],⟨areaIndex (1,5,8),true,(88323/250000)⟩⟩,
   .regular ⟨.polynomial 79,[0, 17, 605],⟨areaIndex (1,5,9),true,(361901/500000)⟩⟩, .regular ⟨.polynomial 61,[523, 628, 4],⟨areaIndex (3,5,7),false,(425563/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[13, 615, 611],⟨areaIndex (3,4,9),true,(323657/1000000)⟩⟩, .regular ⟨.polynomial 64,[617, 616, 13],⟨areaIndex (3,8,9),true,(73561/250000)⟩⟩,
   .regular ⟨.polynomial 80,[666, 3, 663, 646, 596],⟨areaIndex (0,1,9),true,(6119/62500)⟩⟩, .regular ⟨.polynomial 68,[643, 8, 638, 632, 3],⟨areaIndex (1,2,7),true,(236549/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[31, 654, 627, 666, 640, 660, 605],⟨areaIndex (1,2,6),true,(298607/1000000)⟩⟩, .regular ⟨.polynomial 81,[28, 125, 6, 657, 31, 8, 597],⟨areaIndex (0,8,9),true,(248757/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[662, 642, 44, 667, 656, 33, 597],⟨areaIndex (0,2,6),true,(76169/250000)⟩⟩, .regular ⟨.polynomial 29,[657, 9, 41, 668, 43, 643, 598],⟨areaIndex (0,6,8),true,(136389/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(136389/1000000)⟩, ⟨areaIndex (0,2,6),true,(76169/250000)⟩, ⟨areaIndex (0,8,9),true,(248757/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(298607/1000000)⟩, ⟨areaIndex (1,2,7),true,(236549/1000000)⟩, ⟨areaIndex (0,1,9),true,(6119/62500)⟩,
   ⟨areaIndex (3,8,9),true,(73561/250000)⟩, ⟨areaIndex (3,4,9),true,(323657/1000000)⟩, ⟨areaIndex (3,5,7),false,(425563/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(361901/500000)⟩, ⟨areaIndex (1,5,8),true,(88323/250000)⟩, ⟨areaIndex (0,5,8),true,(323983/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 74,[643, 635, 41, 36, 9, 637, 532],⟨areaIndex (1,7,9),true,(55047/250000)⟩⟩, .regular ⟨.polynomial 33,[663, 632, 628, 2, 13, 639, 612],⟨areaIndex (2,4,6),true,(9619/31250)⟩⟩,
   .regular ⟨.polynomial 76,[653, 617, 9, 12, 36, 28, 600],⟨areaIndex (3,5,8),true,(31763/125000)⟩⟩, .regular ⟨.polynomial 39,[20, 631, 1, 626, 641, 622, 598],⟨areaIndex (6,7,9),true,(8497/50000)⟩⟩,
   .regular ⟨.polynomial 87,[28, 662, 589],⟨areaIndex (0,1,4),false,(93891/250000)⟩⟩, .regular ⟨.polynomial 88,[6, 23, 636],⟨areaIndex (0,2,5),true,(246139/500000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 6, 624],⟨areaIndex (0,5,8),true,(323991/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 655, 644],⟨areaIndex (1,2,3),true,(422549/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 652, 639],⟨areaIndex (1,2,5),true,(484607/1000000)⟩⟩, .regular ⟨.polynomial 46,[657, 8, 632],⟨areaIndex (1,3,9),true,(101547/250000)⟩⟩,
   .regular ⟨.polynomial 89,[590, 633, 6],⟨areaIndex (3,6,9),true,(208927/500000)⟩⟩, .support 84 ⟨areaIndex (1,5,8), areaIndex (1,4,5), areaIndex (1,4,8), (2697/5000)⟩ [21, 610] ⟨areaIndex (1,4,8),true,(6003/62500)⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(6003/62500)⟩, ⟨areaIndex (3,6,9),true,(208927/500000)⟩, ⟨areaIndex (1,3,9),true,(101547/250000)⟩,
   ⟨areaIndex (1,2,5),true,(484607/1000000)⟩, ⟨areaIndex (1,2,3),true,(422549/1000000)⟩, ⟨areaIndex (0,5,8),true,(323991/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(246139/500000)⟩, ⟨areaIndex (0,1,4),false,(93891/250000)⟩, ⟨areaIndex (6,7,9),true,(8497/50000)⟩,
   ⟨areaIndex (3,5,8),true,(31763/125000)⟩, ⟨areaIndex (2,4,6),true,(9619/31250)⟩, ⟨areaIndex (1,7,9),true,(55047/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[623, 9, 5, 672, 27, 660, 655],⟨areaIndex (1,7,8),true,(8309/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[624, 10, 6, 673, 18, 3, 22],⟨areaIndex (1,8,9),true,(277523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[623, 635, 32, 672, 142, 2, 24],⟨areaIndex (1,6,8),true,(2614/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[620, 630, 17, 8, 54, 92, 634],⟨areaIndex (4,7,8),true,(152971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, false⟩,[30, 0, 3, 4, 615, 538],⟨areaIndex (1,5,8),false,(526889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[0, 635, 2, 661, 668, 644, 33],⟨areaIndex (3,4,6),true,(207977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[614, 633, 4, 28, 669, 645, 25],⟨areaIndex (3,4,8),true,(230161/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(230161/1000000)⟩, ⟨areaIndex (3,4,6),true,(207977/1000000)⟩, ⟨areaIndex (1,5,8),false,(526889/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(152971/1000000)⟩, ⟨areaIndex (1,6,8),true,(2614/15625)⟩, ⟨areaIndex (1,8,9),true,(277523/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(8309/50000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(93891/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(246139/500000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(140301/500000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(47301/500000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(323991/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(422549/1000000)⟩, ⟨areaIndex (1,2,5),true,(484607/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(101547/250000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(88323/250000)⟩, ⟨areaIndex (2,3,6),true,(347/500)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(207977/1000000)⟩, ⟨areaIndex (3,4,8),true,(230161/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(425563/1000000)⟩, ⟨areaIndex (3,6,9),true,(208927/500000)⟩, ⟨areaIndex (3,8,9),true,(73561/250000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩]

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
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllpStage1
