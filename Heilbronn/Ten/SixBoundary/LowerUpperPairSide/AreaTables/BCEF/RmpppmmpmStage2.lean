module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(208777/250000)), ((21139/200000),(563979/1000000)), ((423293/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(574247/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((231989/1000000),(37587/50000)), ((119863/1000000),(81949/125000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(591677/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(377035342597/500000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (2,3,4),false,(432384193/500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(574247/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(229535767057/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(505416031839/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(224621583421/250000000000)⟩, ⟨areaIndex (0,1,9),false,(161875712091/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(35784618059/62500000000)⟩, ⟨areaIndex (0,1,3),false,(218913394567/250000000000)⟩, ⟨areaIndex (0,1,2),false,(80993158157/125000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(28560551909/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (377035342597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (432384193/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (574247/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (229535767057/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (505416031839/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (224621583421/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (161875712091/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (35784618059/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (218913394567/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (80993158157/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (28560551909/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 7 1 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 7 1 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 0 1 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 1 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,2,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,4,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,3,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,8) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (3,4,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 3 7 0 1 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 7 2 3 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 8 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation42 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 1 3 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .affine (0,2,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,2,4,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 8 0 2 3 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,1,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 3 4 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 48, 30],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 0,[9, 51, 31],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 1,[58, 51, 56, 55, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 2,[56, 48, 54, 51, 2],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 33, 57, 44, 7],⟨areaIndex (1,3,9),true,(107279/1000000)⟩⟩, .regular ⟨.polynomial 4,[47, 33, 46, 35, 7],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 35, 46, 37, 9],⟨areaIndex (3,5,9),true,(164207/1000000)⟩⟩, .regular ⟨.polynomial 6,[79, 38, 70, 60, 23],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 7,[61, 33, 55, 38, 9],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 8,[80, 40, 72, 61, 14],⟨areaIndex (0,3,5),true,(2251/20000)⟩⟩,
   .regular ⟨.polynomial 9,[60, 35, 53, 40, 8],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 10,[78, 40, 72, 51, 25],⟨areaIndex (2,4,9),true,(115763/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(115763/1000000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (0,3,5),true,(2251/20000)⟩,
   ⟨areaIndex (1,4,8),true,(130387/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (3,5,9),true,(164207/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,3,9),true,(107279/1000000)⟩, ⟨areaIndex (1,4,7),true,(25833/250000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[65, 72, 43, 82, 4, 77, 19],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩, .regular ⟨.polynomial 12,[66, 70, 42, 83, 8, 0, 17],⟨areaIndex (0,3,7),true,(56697/500000)⟩⟩,
   .regular ⟨.polynomial 13,[67, 46, 43, 69, 9, 52, 18],⟨areaIndex (2,3,7),true,(112339/1000000)⟩⟩, .regular ⟨.polynomial 14,[68, 72, 81, 59, 87, 42, 37],⟨areaIndex (4,7,9),true,(28641/250000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 59, 8, 5, 68, 41, 24],⟨areaIndex (5,8,9),true,(35651/250000)⟩⟩, .regular ⟨.polynomial 16,[87, 3, 68],⟨areaIndex (0,1,3),true,(149697/500000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 9, 48],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩, .regular ⟨.polynomial 18,[15, 63, 3],⟨areaIndex (1,4,9),true,(19431/62500)⟩⟩,
   .regular ⟨.polynomial 19,[14, 57, 50],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 20,[51, 10, 46],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 21,[53],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩,
   ⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (1,4,9),true,(19431/62500)⟩, ⟨areaIndex (1,3,8),false,(335459/500000)⟩,
   ⟨areaIndex (0,1,3),true,(149697/500000)⟩, ⟨areaIndex (5,8,9),true,(35651/250000)⟩, ⟨areaIndex (4,7,9),true,(28641/250000)⟩,
   ⟨areaIndex (2,3,7),true,(112339/1000000)⟩, ⟨areaIndex (0,3,7),true,(56697/500000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[63],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[47, 76, 11, 95, 92, 79, 65],⟨areaIndex (2,7,9),true,(56377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[46, 70, 83, 96, 92, 79, 4],⟨areaIndex (3,4,7),true,(163707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[47, 71, 84, 97, 91, 77, 16],⟨areaIndex (3,7,8),true,(57551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[48, 72, 85, 98, 90, 19, 53],⟨areaIndex (4,7,8),true,(19459/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[48, 14, 15, 97, 92, 68, 60],⟨areaIndex (4,5,7),true,(67863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[47, 4, 87, 98, 20, 71, 23],⟨areaIndex (3,5,7),true,(160131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[48, 5, 88, 99, 90, 66, 14],⟨areaIndex (5,7,8),true,(31143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[48, 62, 94, 96, 99, 72, 20],⟨areaIndex (2,8,9),true,(3621/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[43, 71, 29, 88, 76, 0, 58],⟨areaIndex (7,8,9),true,(5917/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[42, 64, 25, 84, 105, 24, 97],⟨areaIndex (0,5,8),true,(1917/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[43, 65, 26, 85, 30, 13],⟨areaIndex (3,8,9),true,(100179/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(100179/1000000)⟩, ⟨areaIndex (0,5,8),true,(1917/20000)⟩, ⟨areaIndex (7,8,9),true,(5917/50000)⟩,
   ⟨areaIndex (2,8,9),true,(3621/31250)⟩, ⟨areaIndex (5,7,8),true,(31143/250000)⟩, ⟨areaIndex (3,5,7),true,(160131/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(67863/500000)⟩, ⟨areaIndex (4,7,8),true,(19459/200000)⟩, ⟨areaIndex (3,7,8),true,(57551/500000)⟩,
   ⟨areaIndex (3,4,7),true,(163707/500000)⟩, ⟨areaIndex (2,7,9),true,(56377/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[17, 8, 81, 87, 108, 102, 98],⟨areaIndex (0,4,7),true,(378/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[18, 9, 82, 88, 108, 27, 2],⟨areaIndex (0,5,7),true,(12013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[19, 10, 83, 89, 91, 29],⟨areaIndex (1,4,7),true,(114273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[14, 69, 76, 33, 16, 15],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 9, 76, 25, 113, 22, 111],⟨areaIndex (0,1,7),true,(59811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[18, 10, 77, 26, 16, 43],⟨areaIndex (3,4,7),false,(30333/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[2, 10, 75, 78, 19, 70],⟨areaIndex (3,5,7),false,(246349/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, false⟩,[45, 69, 71, 73, 58, 56],⟨areaIndex (0,5,8),false,(340159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[46, 70, 72, 74, 23, 85],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[47, 71, 73, 75, 22, 21],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[48, 72, 74, 76, 86, 34, 80],⟨areaIndex (2,8,9),true,(63121/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 18, 19, 77, 37, 110, 9],⟨areaIndex (0,5,8),true,(96611/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(96611/1000000)⟩, ⟨areaIndex (2,8,9),true,(63121/500000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩,
   ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (0,5,8),false,(340159/500000)⟩, ⟨areaIndex (3,5,7),false,(246349/500000)⟩,
   ⟨areaIndex (3,4,7),false,(30333/50000)⟩, ⟨areaIndex (0,1,7),true,(59811/500000)⟩, ⟨areaIndex (2,5,8),false,(625289/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(114273/1000000)⟩, ⟨areaIndex (0,5,7),true,(12013/125000)⟩, ⟨areaIndex (0,4,7),true,(378/3125)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[49, 73, 12, 78, 56, 43],⟨areaIndex (1,3,8),false,(128049/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[50, 74, 13, 79, 102, 29],⟨areaIndex (1,4,8),true,(134661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[51, 75, 14, 80, 35, 88, 24],⟨areaIndex (2,7,8),true,(49119/500000)⟩⟩, .support 23 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [85, 27] ⟨areaIndex (2,4,9),true,(86453/500000)⟩,
   .regular ⟨.polynomial 24,[97, 23],⟨areaIndex (1,3,4),true,(139429/200000)⟩⟩, .regular ⟨.polynomial 25,[121, 110, 27],⟨areaIndex (0,2,9),true,(149377/500000)⟩⟩,
   .regular ⟨.polynomial 26,[109, 15, 92],⟨areaIndex (1,2,4),true,(300273/1000000)⟩⟩, .regular ⟨.polynomial 27,[110, 100, 4],⟨areaIndex (1,2,8),true,(142119/500000)⟩⟩,
   .regular ⟨.polynomial 28,[107, 101, 28],⟨areaIndex (1,3,8),true,(150551/500000)⟩⟩, .regular ⟨.polynomial 29,[18, 101, 41],⟨areaIndex (1,4,9),true,(321837/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[103, 102, 24],⟨areaIndex (1,8,9),true,(15217/50000)⟩⟩, .regular ⟨.polynomial 31,[14, 96, 89],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,8,9),true,(15217/50000)⟩, ⟨areaIndex (1,4,9),true,(321837/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(150551/500000)⟩, ⟨areaIndex (1,2,8),true,(142119/500000)⟩, ⟨areaIndex (1,2,4),true,(300273/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(149377/500000)⟩, ⟨areaIndex (1,3,4),true,(139429/200000)⟩, ⟨areaIndex (2,4,9),true,(86453/500000)⟩,
   ⟨areaIndex (2,7,8),true,(49119/500000)⟩, ⟨areaIndex (1,4,8),true,(134661/1000000)⟩, ⟨areaIndex (1,3,8),false,(128049/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[98, 96, 30],⟨areaIndex (2,4,5),true,(160863/500000)⟩⟩, .regular ⟨.polynomial 33,[97, 10, 29],⟨areaIndex (2,5,8),true,(31581/100000)⟩⟩,
   .regular ⟨.polynomial 34,[98, 36, 86],⟨areaIndex (2,5,9),true,(149377/500000)⟩⟩, .regular ⟨.polynomial 35,[93, 27, 88],⟨areaIndex (3,4,9),true,(286179/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 59, 118, 11, 68],⟨areaIndex (1,2,3),true,(108517/1000000)⟩⟩, .regular ⟨.polynomial 2,[12, 110, 116, 15, 16],⟨areaIndex (1,4,7),true,(4833/40000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 2, 13, 106, 41],⟨areaIndex (1,3,9),true,(26599/200000)⟩⟩, .regular ⟨.polynomial 36,[10, 3, 0, 97, 75],⟨areaIndex (3,8,9),true,(110183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 96, 109, 98, 70],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 5,[110, 5, 109, 100, 44],⟨areaIndex (3,5,9),true,(50273/250000)⟩⟩,
   .regular ⟨.polynomial 6,[142, 101, 133, 17, 86],⟨areaIndex (1,4,5),true,(1389/12500)⟩⟩, .regular ⟨.polynomial 7,[18, 96, 13, 101, 72],⟨areaIndex (1,4,8),true,(136549/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(136549/1000000)⟩, ⟨areaIndex (1,4,5),true,(1389/12500)⟩, ⟨areaIndex (3,5,9),true,(50273/250000)⟩,
   ⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (3,8,9),true,(110183/1000000)⟩, ⟨areaIndex (1,3,9),true,(26599/200000)⟩,
   ⟨areaIndex (1,4,7),true,(4833/40000)⟩, ⟨areaIndex (1,2,3),true,(108517/1000000)⟩, ⟨areaIndex (3,4,9),true,(286179/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(149377/500000)⟩, ⟨areaIndex (2,5,8),true,(31581/100000)⟩, ⟨areaIndex (2,4,5),true,(160863/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[19, 129, 8, 31, 5, 35, 76],⟨areaIndex (0,3,7),true,(32191/250000)⟩⟩, .regular ⟨.polynomial 37,[139, 109, 46, 142, 0, 12, 50],⟨areaIndex (0,4,7),true,(135677/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 48, 10, 129, 7, 112, 78],⟨areaIndex (2,3,7),true,(65743/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 2, 138, 126, 146, 48, 32],⟨areaIndex (0,1,4),true,(27099/250000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 114, 13, 49, 116, 46, 53],⟨areaIndex (4,7,9),true,(22389/125000)⟩⟩, .regular ⟨.polynomial 40,[13, 15, 25, 105, 117, 103, 52],⟨areaIndex (5,8,9),true,(159649/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 5, 129],⟨areaIndex (0,1,3),true,(170693/500000)⟩⟩, .regular ⟨.polynomial 18,[13, 123, 2],⟨areaIndex (1,4,9),true,(392937/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 117, 110],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩, .regular ⟨.polynomial 20,[111, 13, 106],⟨areaIndex (3,4,9),true,(296183/1000000)⟩⟩,
   .support 41 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [26, 36] ⟨areaIndex (1,2,5),true,(11659/100000)⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(175019/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(175019/250000)⟩, ⟨areaIndex (1,2,5),true,(11659/100000)⟩, ⟨areaIndex (3,4,9),true,(296183/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(74981/250000)⟩, ⟨areaIndex (1,4,9),true,(392937/1000000)⟩, ⟨areaIndex (0,1,3),true,(170693/500000)⟩,
   ⟨areaIndex (5,8,9),true,(159649/1000000)⟩, ⟨areaIndex (4,7,9),true,(22389/125000)⟩, ⟨areaIndex (0,1,4),true,(27099/250000)⟩,
   ⟨areaIndex (2,3,7),true,(65743/500000)⟩, ⟨areaIndex (0,4,7),true,(135677/1000000)⟩, ⟨areaIndex (0,3,7),true,(32191/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[23],⟨areaIndex (2,3,4),false,(339137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[107, 136, 12, 44, 31, 139, 125],⟨areaIndex (2,7,9),true,(28713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[106, 130, 143, 45, 152, 33, 4],⟨areaIndex (3,4,7),true,(65917/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[107, 131, 144, 46, 151, 30, 19],⟨areaIndex (3,7,8),true,(119451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[108, 132, 145, 47, 150, 16, 113],⟨areaIndex (4,7,8),true,(98003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[108, 14, 16, 157, 152, 28, 120],⟨areaIndex (4,5,7),true,(145031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[107, 4, 147, 158, 80, 131, 20],⟨areaIndex (3,5,7),true,(82537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[108, 5, 148, 159, 43, 29, 13],⟨areaIndex (5,7,8),true,(4201/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[102, 130, 26, 147, 33, 45, 117],⟨areaIndex (7,8,9),true,(30877/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[101, 123, 21, 36, 26, 11],⟨areaIndex (3,8,9),true,(113551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[45, 6, 139, 145, 165, 84, 46],⟨areaIndex (0,5,7),true,(24091/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[46, 7, 140, 146, 42, 23],⟨areaIndex (1,4,7),true,(121099/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(121099/1000000)⟩, ⟨areaIndex (0,5,7),true,(24091/250000)⟩, ⟨areaIndex (3,8,9),true,(113551/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(30877/250000)⟩, ⟨areaIndex (5,7,8),true,(4201/31250)⟩, ⟨areaIndex (3,5,7),true,(82537/500000)⟩,
   ⟨areaIndex (4,5,7),true,(145031/1000000)⟩, ⟨areaIndex (4,7,8),true,(98003/1000000)⟩, ⟨areaIndex (3,7,8),true,(119451/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65917/200000)⟩, ⟨areaIndex (2,7,9),true,(28713/250000)⟩, ⟨areaIndex (2,3,4),false,(339137/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 126, 133, 27, 31, 104],⟨areaIndex (1,3,8),false,(126837/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[74, 6, 133, 22, 170, 18, 168],⟨areaIndex (0,1,7),true,(62519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[75, 7, 134, 23, 13, 100],⟨areaIndex (3,4,7),false,(717/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[53, 7, 48, 135, 76, 127],⟨areaIndex (3,5,7),false,(119537/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[102, 126, 128, 130, 19, 141],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[103, 127, 129, 131, 78, 17],⟨areaIndex (2,5,8),false,(602859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[104, 128, 130, 132, 142, 50, 39],⟨areaIndex (2,8,9),true,(138487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 14, 15, 133, 93, 166, 8],⟨areaIndex (0,5,8),true,(19377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[105, 129, 10, 134, 51, 24],⟨areaIndex (1,4,8),true,(146077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[106, 130, 11, 135, 30, 143, 19],⟨areaIndex (2,7,8),true,(20217/200000)⟩⟩,
   .support 23 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [43, 22] ⟨areaIndex (2,4,9),true,(7427/40000)⟩, .regular ⟨.polynomial 24,[152, 18],⟨areaIndex (1,3,4),true,(697853/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(697853/1000000)⟩, ⟨areaIndex (2,4,9),true,(7427/40000)⟩, ⟨areaIndex (2,7,8),true,(20217/200000)⟩,
   ⟨areaIndex (1,4,8),true,(146077/1000000)⟩, ⟨areaIndex (0,5,8),true,(19377/200000)⟩, ⟨areaIndex (2,8,9),true,(138487/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(602859/1000000)⟩, ⟨areaIndex (2,3,8),true,(28499/250000)⟩, ⟨areaIndex (3,5,7),false,(119537/250000)⟩,
   ⟨areaIndex (3,4,7),false,(717/1250)⟩, ⟨areaIndex (0,1,7),true,(62519/500000)⟩, ⟨areaIndex (1,3,8),false,(126837/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[176, 165, 22],⟨areaIndex (0,2,9),true,(75213/250000)⟩⟩, .regular ⟨.polynomial 26,[164, 13, 147],⟨areaIndex (1,2,4),true,(307099/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[161, 155, 22],⟨areaIndex (1,3,8),true,(305451/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 155, 34],⟨areaIndex (1,4,9),true,(393211/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[157, 156, 19],⟨areaIndex (1,8,9),true,(77377/250000)⟩⟩, .regular ⟨.polynomial 31,[12, 150, 143],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩,
   .regular ⟨.polynomial 32,[152, 150, 24],⟨areaIndex (2,4,5),true,(331031/1000000)⟩⟩, .regular ⟨.polynomial 33,[151, 9, 23],⟨areaIndex (2,5,8),true,(328517/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[152, 30, 140],⟨areaIndex (2,5,9),true,(75213/250000)⟩⟩, .regular ⟨.polynomial 35,[147, 23, 142],⟨areaIndex (3,4,9),true,(299551/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 51, 172, 10, 122],⟨areaIndex (1,2,3),true,(739/6250)⟩⟩, .regular ⟨.polynomial 2,[11, 164, 170, 14, 22],⟨areaIndex (1,4,7),true,(61879/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(61879/500000)⟩, ⟨areaIndex (1,2,3),true,(739/6250)⟩, ⟨areaIndex (3,4,9),true,(299551/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(75213/250000)⟩, ⟨areaIndex (2,5,8),true,(328517/1000000)⟩, ⟨areaIndex (2,4,5),true,(331031/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(74999/250000)⟩, ⟨areaIndex (1,8,9),true,(77377/250000)⟩, ⟨areaIndex (1,4,9),true,(393211/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(305451/1000000)⟩, ⟨areaIndex (1,2,4),true,(307099/1000000)⟩, ⟨areaIndex (0,2,9),true,(75213/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[1, 150, 9, 6, 128],⟨areaIndex (2,3,8),true,(114759/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 3, 13, 161, 36],⟨areaIndex (1,3,9),true,(147903/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 4, 0, 152, 130],⟨areaIndex (3,8,9),true,(29423/250000)⟩⟩, .regular ⟨.polynomial 5,[164, 5, 163, 154, 38],⟨areaIndex (3,5,9),true,(5549/25000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 155, 187, 16, 140],⟨areaIndex (1,4,5),true,(22417/200000)⟩⟩, .regular ⟨.polynomial 7,[17, 150, 13, 155, 126],⟨areaIndex (1,4,8),true,(4569/31250)⟩⟩,
   .regular ⟨.polynomial 12,[18, 183, 8, 28, 4, 52, 130],⟨areaIndex (0,3,7),true,(136891/1000000)⟩⟩, .regular ⟨.polynomial 37,[193, 163, 40, 196, 0, 12, 104],⟨areaIndex (0,4,7),true,(2827/20000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 11, 10, 45, 6, 13, 105],⟨areaIndex (1,4,9),true,(203769/500000)⟩⟩, .regular ⟨.polynomial 13,[21, 43, 11, 184, 7, 167, 133],⟨areaIndex (2,3,7),true,(136153/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 3, 193, 181, 201, 43, 30],⟨areaIndex (0,1,4),true,(57141/500000)⟩⟩, .regular ⟨.polynomial 40,[13, 15, 24, 159, 171, 157, 46],⟨areaIndex (5,8,9),true,(36659/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(36659/200000)⟩, ⟨areaIndex (0,1,4),true,(57141/500000)⟩, ⟨areaIndex (2,3,7),true,(136153/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(203769/500000)⟩, ⟨areaIndex (0,4,7),true,(2827/20000)⟩, ⟨areaIndex (0,3,7),true,(136891/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(4569/31250)⟩, ⟨areaIndex (1,4,5),true,(22417/200000)⟩, ⟨areaIndex (3,5,9),true,(5549/25000)⟩,
   ⟨areaIndex (3,8,9),true,(29423/250000)⟩, ⟨areaIndex (1,3,9),true,(147903/1000000)⟩, ⟨areaIndex (2,3,8),true,(114759/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 16,[34, 5, 183],⟨areaIndex (0,1,3),true,(354929/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 170, 163],⟨areaIndex (2,3,4),true,(300759/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[164, 11, 159],⟨areaIndex (3,4,9),true,(75923/250000)⟩⟩, .regular ⟨.polynomial 44,[16],⟨areaIndex (1,2,5),true,(739/6250)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(699241/1000000)⟩⟩, .regular ⟨.polynomial 22,[22],⟨areaIndex (2,3,4),false,(668969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[160, 189, 11, 40, 29, 192, 178],⟨areaIndex (2,7,9),true,(4603/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[159, 183, 196, 41, 205, 31, 4],⟨areaIndex (3,4,7),true,(165471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[160, 184, 197, 42, 204, 29, 17],⟨areaIndex (3,7,8),true,(4849/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[161, 185, 198, 43, 203, 15, 166],⟨areaIndex (4,7,8),true,(99113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[161, 12, 15, 210, 205, 27, 173],⟨areaIndex (4,5,7),true,(74259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[160, 4, 200, 211, 133, 184, 19],⟨areaIndex (3,5,7),true,(16787/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16787/100000)⟩, ⟨areaIndex (4,5,7),true,(74259/500000)⟩, ⟨areaIndex (4,7,8),true,(99113/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4849/40000)⟩, ⟨areaIndex (3,4,7),true,(165471/500000)⟩, ⟨areaIndex (2,7,9),true,(4603/40000)⟩,
   ⟨areaIndex (2,3,4),false,(668969/1000000)⟩, ⟨areaIndex (2,4,5),false,(699241/1000000)⟩, ⟨areaIndex (1,2,5),true,(739/6250)⟩,
   ⟨areaIndex (3,4,9),true,(75923/250000)⟩, ⟨areaIndex (2,3,4),true,(300759/1000000)⟩, ⟨areaIndex (0,1,3),true,(354929/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[161, 5, 201, 212, 40, 28, 12],⟨areaIndex (5,7,8),true,(8719/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[155, 183, 25, 200, 32, 42, 170],⟨areaIndex (7,8,9),true,(63103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[154, 176, 20, 35, 27, 12],⟨areaIndex (2,3,8),true,(5751/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[155, 177, 21, 36, 25, 12],⟨areaIndex (3,8,9),true,(119107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[51, 7, 193, 199, 219, 138, 44],⟨areaIndex (0,5,7),true,(24109/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[52, 8, 194, 200, 41, 23],⟨areaIndex (1,4,7),true,(123777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 180, 187, 3, 31, 158],⟨areaIndex (1,3,8),false,(125843/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[128, 7, 187, 21, 224, 18, 222],⟨areaIndex (0,1,7),true,(25357/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[129, 8, 188, 22, 14, 154],⟨areaIndex (3,4,7),false,(283321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[51, 8, 47, 189, 130, 181],⟨areaIndex (3,5,7),false,(237267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[156, 180, 182, 184, 131, 17],⟨areaIndex (2,5,8),false,(301363/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[157, 181, 183, 185, 195, 48, 38],⟨areaIndex (2,8,9),true,(28171/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(28171/200000)⟩, ⟨areaIndex (2,5,8),false,(301363/500000)⟩, ⟨areaIndex (3,5,7),false,(237267/500000)⟩,
   ⟨areaIndex (3,4,7),false,(283321/500000)⟩, ⟨areaIndex (0,1,7),true,(25357/200000)⟩, ⟨areaIndex (1,3,8),false,(125843/200000)⟩,
   ⟨areaIndex (1,4,7),true,(123777/1000000)⟩, ⟨areaIndex (0,5,7),true,(24109/250000)⟩, ⟨areaIndex (3,8,9),true,(119107/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(5751/50000)⟩, ⟨areaIndex (7,8,9),true,(63103/500000)⟩, ⟨areaIndex (5,7,8),true,(8719/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 14, 15, 186, 146, 219, 7],⟨areaIndex (0,5,8),true,(96983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[158, 182, 9, 187, 49, 28],⟨areaIndex (1,4,8),true,(4629/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[159, 183, 10, 188, 28, 196, 19],⟨areaIndex (2,7,8),true,(5087/50000)⟩⟩, .support 23 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [42, 22] ⟨areaIndex (2,4,9),true,(93557/500000)⟩,
   .regular ⟨.polynomial 24,[205, 18],⟨areaIndex (1,3,4),true,(698963/1000000)⟩⟩, .regular ⟨.polynomial 25,[229, 218, 22],⟨areaIndex (0,2,9),true,(12043/40000)⟩⟩,
   .regular ⟨.polynomial 26,[217, 12, 200],⟨areaIndex (1,2,4),true,(309777/1000000)⟩⟩, .regular ⟨.polynomial 28,[214, 208, 22],⟨areaIndex (1,3,8),true,(12289/40000)⟩⟩,
   .regular ⟨.polynomial 30,[209, 208, 18],⟨areaIndex (1,8,9),true,(156103/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 202, 195],⟨areaIndex (2,3,4),true,(15051/50000)⟩⟩,
   .regular ⟨.polynomial 32,[204, 202, 23],⟨areaIndex (2,4,5),true,(167259/500000)⟩⟩, .regular ⟨.polynomial 33,[203, 8, 22],⟨areaIndex (2,5,8),true,(83561/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(83561/250000)⟩, ⟨areaIndex (2,4,5),true,(167259/500000)⟩, ⟨areaIndex (2,3,4),true,(15051/50000)⟩,
   ⟨areaIndex (1,8,9),true,(156103/500000)⟩, ⟨areaIndex (1,3,8),true,(12289/40000)⟩, ⟨areaIndex (1,2,4),true,(309777/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(12043/40000)⟩, ⟨areaIndex (1,3,4),true,(698963/1000000)⟩, ⟨areaIndex (2,4,9),true,(93557/500000)⟩,
   ⟨areaIndex (2,7,8),true,(5087/50000)⟩, ⟨areaIndex (1,4,8),true,(4629/31250)⟩, ⟨areaIndex (0,5,8),true,(96983/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[204, 29, 192],⟨areaIndex (2,5,9),true,(12043/40000)⟩⟩, .regular ⟨.polynomial 35,[199, 21, 194],⟨areaIndex (3,4,9),true,(305107/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 48, 224, 9, 174],⟨areaIndex (1,2,3),true,(61959/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 216, 222, 13, 20],⟨areaIndex (1,4,7),true,(62601/500000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 202, 8, 6, 180],⟨areaIndex (2,3,8),true,(116297/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 3, 12, 213, 35],⟨areaIndex (1,3,9),true,(76843/500000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 4, 0, 204, 182],⟨areaIndex (3,8,9),true,(30199/250000)⟩⟩, .regular ⟨.polynomial 5,[216, 5, 215, 206, 37],⟨areaIndex (3,5,9),true,(114251/500000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 207, 239, 15, 192],⟨areaIndex (1,4,5),true,(114141/1000000)⟩⟩, .regular ⟨.polynomial 7,[16, 202, 48, 207, 178],⟨areaIndex (1,4,8),true,(148277/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 235, 8, 26, 4, 50, 182],⟨areaIndex (0,3,7),true,(140231/1000000)⟩⟩, .regular ⟨.polynomial 37,[245, 215, 39, 248, 0, 12, 156],⟨areaIndex (0,4,7),true,(143737/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(143737/1000000)⟩, ⟨areaIndex (0,3,7),true,(140231/1000000)⟩, ⟨areaIndex (1,4,8),true,(148277/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(114141/1000000)⟩, ⟨areaIndex (3,5,9),true,(114251/500000)⟩, ⟨areaIndex (3,8,9),true,(30199/250000)⟩,
   ⟨areaIndex (1,3,9),true,(76843/500000)⟩, ⟨areaIndex (2,3,8),true,(116297/1000000)⟩, ⟨areaIndex (1,4,7),true,(62601/500000)⟩,
   ⟨areaIndex (1,2,3),true,(61959/500000)⟩, ⟨areaIndex (3,4,9),true,(305107/1000000)⟩, ⟨areaIndex (2,5,9),true,(12043/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[19, 11, 10, 44, 6, 13, 157],⟨areaIndex (1,4,9),true,(413213/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 42, 11, 236, 7, 219, 185],⟨areaIndex (2,3,7),true,(137649/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 3, 245, 233, 253, 42, 28],⟨areaIndex (0,1,4),true,(23363/200000)⟩⟩, .regular ⟨.polynomial 40,[13, 15, 23, 211, 223, 209, 45],⟨areaIndex (5,8,9),true,(38277/200000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 5, 235],⟨areaIndex (0,1,3),true,(22501/62500)⟩⟩, .regular ⟨.polynomial 19,[12, 222, 215],⟨areaIndex (2,3,4),true,(302297/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[216, 11, 211],⟨areaIndex (3,4,9),true,(76699/250000)⟩⟩, .regular ⟨.polynomial 44,[16],⟨areaIndex (1,2,5),true,(61959/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(697703/1000000)⟩⟩, .regular ⟨.polynomial 22,[22],⟨areaIndex (2,3,4),false,(332741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[212, 241, 11, 38, 28, 244, 230],⟨areaIndex (2,7,9),true,(57549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[211, 235, 248, 39, 257, 30, 4],⟨areaIndex (3,4,7),true,(331609/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(331609/1000000)⟩, ⟨areaIndex (2,7,9),true,(57549/500000)⟩, ⟨areaIndex (2,3,4),false,(332741/500000)⟩,
   ⟨areaIndex (2,4,5),false,(697703/1000000)⟩, ⟨areaIndex (1,2,5),true,(61959/500000)⟩, ⟨areaIndex (3,4,9),true,(76699/250000)⟩,
   ⟨areaIndex (2,3,4),true,(302297/1000000)⟩, ⟨areaIndex (0,1,3),true,(22501/62500)⟩, ⟨areaIndex (5,8,9),true,(38277/200000)⟩,
   ⟨areaIndex (0,1,4),true,(23363/200000)⟩, ⟨areaIndex (2,3,7),true,(137649/1000000)⟩, ⟨areaIndex (1,4,9),true,(413213/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[212, 236, 249, 40, 256, 28, 17],⟨areaIndex (3,7,8),true,(121969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[213, 237, 250, 41, 255, 15, 218],⟨areaIndex (4,7,8),true,(99351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[213, 12, 15, 262, 257, 27, 225],⟨areaIndex (4,5,7),true,(149947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[212, 4, 252, 263, 185, 236, 19],⟨areaIndex (3,5,7),true,(168747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[213, 5, 253, 264, 39, 28, 12],⟨areaIndex (5,7,8),true,(141427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[207, 235, 25, 252, 32, 41, 222],⟨areaIndex (7,8,9),true,(126997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[206, 228, 20, 34, 27, 12],⟨areaIndex (2,3,8),true,(23347/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[207, 229, 21, 35, 25, 12],⟨areaIndex (3,8,9),true,(121377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[49, 7, 245, 251, 271, 190, 43],⟨areaIndex (0,5,7),true,(48239/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[50, 8, 246, 252, 40, 23],⟨areaIndex (1,4,7),true,(15653/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 232, 239, 3, 31, 210],⟨areaIndex (1,3,8),false,(627033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[180, 7, 239, 21, 276, 18, 274],⟨areaIndex (0,1,7),true,(127441/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127441/1000000)⟩, ⟨areaIndex (1,3,8),false,(627033/1000000)⟩, ⟨areaIndex (1,4,7),true,(15653/125000)⟩,
   ⟨areaIndex (0,5,7),true,(48239/500000)⟩, ⟨areaIndex (3,8,9),true,(121377/1000000)⟩, ⟨areaIndex (2,3,8),true,(23347/200000)⟩,
   ⟨areaIndex (7,8,9),true,(126997/1000000)⟩, ⟨areaIndex (5,7,8),true,(141427/1000000)⟩, ⟨areaIndex (3,5,7),true,(168747/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(149947/1000000)⟩, ⟨areaIndex (4,7,8),true,(99351/1000000)⟩, ⟨areaIndex (3,7,8),true,(121969/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[181, 8, 240, 22, 14, 206],⟨areaIndex (3,4,7),false,(282047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[50, 8, 46, 241, 182, 233],⟨areaIndex (3,5,7),false,(473697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[208, 232, 234, 236, 183, 17],⟨areaIndex (2,5,8),false,(602481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[209, 233, 235, 237, 247, 47, 38],⟨areaIndex (2,8,9),true,(141119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 14, 15, 238, 198, 271, 7],⟨areaIndex (0,5,8),true,(12127/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[210, 234, 9, 239, 48, 28],⟨areaIndex (1,4,8),true,(149037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[211, 235, 10, 240, 28, 248, 19],⟨areaIndex (2,7,8),true,(12743/125000)⟩⟩, .support 23 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [42, 22] ⟨areaIndex (2,4,9),true,(187503/1000000)⟩,
   .regular ⟨.polynomial 24,[257, 18],⟨areaIndex (1,3,4),true,(699201/1000000)⟩⟩, .regular ⟨.polynomial 25,[281, 270, 22],⟨areaIndex (0,2,9),true,(150549/500000)⟩⟩,
   .regular ⟨.polynomial 26,[269, 12, 252],⟨areaIndex (1,2,4),true,(38903/125000)⟩⟩, .regular ⟨.polynomial 28,[266, 260, 22],⟨areaIndex (1,3,8),true,(307969/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(307969/1000000)⟩, ⟨areaIndex (1,2,4),true,(38903/125000)⟩, ⟨areaIndex (0,2,9),true,(150549/500000)⟩,
   ⟨areaIndex (1,3,4),true,(699201/1000000)⟩, ⟨areaIndex (2,4,9),true,(187503/1000000)⟩, ⟨areaIndex (2,7,8),true,(12743/125000)⟩,
   ⟨areaIndex (1,4,8),true,(149037/1000000)⟩, ⟨areaIndex (0,5,8),true,(12127/125000)⟩, ⟨areaIndex (2,8,9),true,(141119/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(602481/1000000)⟩, ⟨areaIndex (3,5,7),false,(473697/1000000)⟩, ⟨areaIndex (3,4,7),false,(282047/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[261, 260, 18],⟨areaIndex (1,8,9),true,(312997/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 254, 247],⟨areaIndex (2,3,4),true,(60547/200000)⟩⟩,
   .regular ⟨.polynomial 32,[256, 254, 23],⟨areaIndex (2,4,5),true,(335947/1000000)⟩⟩, .regular ⟨.polynomial 33,[255, 8, 22],⟨areaIndex (2,5,8),true,(336371/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[256, 29, 244],⟨areaIndex (2,5,9),true,(150549/500000)⟩⟩, .regular ⟨.polynomial 35,[251, 21, 246],⟨areaIndex (3,4,9),true,(307377/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 48, 276, 9, 226],⟨areaIndex (1,2,3),true,(63097/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 268, 274, 13, 20],⟨areaIndex (1,4,7),true,(7863/62500)⟩⟩,
   .regular ⟨.polynomial 42,[1, 254, 8, 6, 232],⟨areaIndex (2,3,8),true,(58687/500000)⟩⟩, .regular ⟨.polynomial 3,[2, 3, 12, 265, 35],⟨areaIndex (1,3,9),true,(155999/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 4, 0, 256, 234],⟨areaIndex (3,8,9),true,(122073/1000000)⟩⟩, .regular ⟨.polynomial 5,[268, 5, 267, 258, 37],⟨areaIndex (3,5,9),true,(115559/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(115559/500000)⟩, ⟨areaIndex (3,8,9),true,(122073/1000000)⟩, ⟨areaIndex (1,3,9),true,(155999/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(58687/500000)⟩, ⟨areaIndex (1,4,7),true,(7863/62500)⟩, ⟨areaIndex (1,2,3),true,(63097/500000)⟩,
   ⟨areaIndex (3,4,9),true,(307377/1000000)⟩, ⟨areaIndex (2,5,9),true,(150549/500000)⟩, ⟨areaIndex (2,5,8),true,(336371/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(335947/1000000)⟩, ⟨areaIndex (2,3,4),true,(60547/200000)⟩, ⟨areaIndex (1,8,9),true,(312997/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 6,[45, 259, 291, 15, 244],⟨areaIndex (1,4,5),true,(23/200)⟩⟩, .regular ⟨.polynomial 7,[16, 254, 48, 259, 230],⟨areaIndex (1,4,8),true,(149069/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 287, 8, 26, 4, 50, 234],⟨areaIndex (0,3,7),true,(28317/200000)⟩⟩, .regular ⟨.polynomial 37,[297, 267, 39, 300, 0, 12, 208],⟨areaIndex (0,4,7),true,(144731/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 11, 10, 44, 6, 13, 209],⟨areaIndex (1,4,9),true,(41751/100000)⟩⟩, .regular ⟨.polynomial 13,[20, 42, 11, 288, 7, 271, 237],⟨areaIndex (2,3,7),true,(5527/40000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 3, 297, 285, 305, 42, 28],⟨areaIndex (0,1,4),true,(23547/200000)⟩⟩, .regular ⟨.polynomial 40,[13, 15, 23, 263, 275, 261, 45],⟨areaIndex (5,8,9),true,(48641/250000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 5, 287],⟨areaIndex (0,1,3),true,(181013/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 274, 267],⟨areaIndex (2,3,4),true,(151687/500000)⟩⟩,
   .regular ⟨.polynomial 20,[268, 11, 263],⟨areaIndex (3,4,9),true,(308073/1000000)⟩⟩, .regular ⟨.polynomial 44,[16],⟨areaIndex (1,2,5),true,(63097/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(63097/500000)⟩, ⟨areaIndex (3,4,9),true,(308073/1000000)⟩, ⟨areaIndex (2,3,4),true,(151687/500000)⟩,
   ⟨areaIndex (0,1,3),true,(181013/500000)⟩, ⟨areaIndex (5,8,9),true,(48641/250000)⟩, ⟨areaIndex (0,1,4),true,(23547/200000)⟩,
   ⟨areaIndex (2,3,7),true,(5527/40000)⟩, ⟨areaIndex (1,4,9),true,(41751/100000)⟩, ⟨areaIndex (0,4,7),true,(144731/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(28317/200000)⟩, ⟨areaIndex (1,4,8),true,(149069/1000000)⟩, ⟨areaIndex (1,4,5),true,(23/200)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(348313/500000)⟩⟩, .regular ⟨.polynomial 22,[22],⟨areaIndex (2,3,4),false,(664053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[264, 293, 11, 38, 28, 296, 282],⟨areaIndex (2,7,9),true,(115101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[263, 287, 300, 39, 309, 30, 4],⟨areaIndex (3,4,7),true,(16593/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[264, 288, 301, 40, 308, 28, 17],⟨areaIndex (3,7,8),true,(61139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[265, 289, 302, 41, 307, 15, 270],⟨areaIndex (4,7,8),true,(49721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[265, 12, 15, 314, 309, 27, 277],⟨areaIndex (4,5,7),true,(18817/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[264, 4, 304, 315, 237, 288, 19],⟨areaIndex (3,5,7),true,(84549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[265, 5, 305, 316, 39, 28, 12],⟨areaIndex (5,7,8),true,(71081/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[259, 287, 25, 304, 32, 41, 274],⟨areaIndex (7,8,9),true,(31793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[258, 280, 20, 34, 27, 12],⟨areaIndex (2,3,8),true,(23519/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[259, 281, 21, 35, 25, 12],⟨areaIndex (3,8,9),true,(15289/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(15289/125000)⟩, ⟨areaIndex (2,3,8),true,(23519/200000)⟩, ⟨areaIndex (7,8,9),true,(31793/250000)⟩,
   ⟨areaIndex (5,7,8),true,(71081/500000)⟩, ⟨areaIndex (3,5,7),true,(84549/500000)⟩, ⟨areaIndex (4,5,7),true,(18817/125000)⟩,
   ⟨areaIndex (4,7,8),true,(49721/500000)⟩, ⟨areaIndex (3,7,8),true,(61139/500000)⟩, ⟨areaIndex (3,4,7),true,(16593/50000)⟩,
   ⟨areaIndex (2,7,9),true,(115101/1000000)⟩, ⟨areaIndex (2,3,4),false,(664053/1000000)⟩, ⟨areaIndex (2,4,5),false,(348313/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[49, 7, 297, 303, 323, 242, 43],⟨areaIndex (0,5,7),true,(19299/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[50, 8, 298, 304, 40, 23],⟨areaIndex (1,4,7),true,(125813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 284, 291, 3, 31, 262],⟨areaIndex (1,3,8),false,(626139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[232, 7, 291, 21, 328, 18, 326],⟨areaIndex (0,1,7),true,(1277/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[233, 8, 292, 22, 14, 258],⟨areaIndex (3,4,7),false,(70383/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[50, 8, 46, 293, 234, 285],⟨areaIndex (3,5,7),false,(59169/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[260, 284, 286, 288, 235, 17],⟨areaIndex (2,5,8),false,(602309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[261, 285, 287, 289, 299, 47, 38],⟨areaIndex (2,8,9),true,(28237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 14, 15, 290, 250, 323, 7],⟨areaIndex (0,5,8),true,(97029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[262, 286, 9, 291, 48, 28],⟨areaIndex (1,4,8),true,(29929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[263, 287, 10, 292, 28, 300, 19],⟨areaIndex (2,7,8),true,(20403/200000)⟩⟩, .support 23 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [42, 22] ⟨areaIndex (2,4,9),true,(187693/1000000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(187693/1000000)⟩, ⟨areaIndex (2,7,8),true,(20403/200000)⟩, ⟨areaIndex (1,4,8),true,(29929/200000)⟩,
   ⟨areaIndex (0,5,8),true,(97029/1000000)⟩, ⟨areaIndex (2,8,9),true,(28237/200000)⟩, ⟨areaIndex (2,5,8),false,(602309/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(59169/125000)⟩, ⟨areaIndex (3,4,7),false,(70383/125000)⟩, ⟨areaIndex (0,1,7),true,(1277/10000)⟩,
   ⟨areaIndex (1,3,8),false,(626139/1000000)⟩, ⟨areaIndex (1,4,7),true,(125813/1000000)⟩, ⟨areaIndex (0,5,7),true,(19299/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[309, 18],⟨areaIndex (1,3,4),true,(174823/250000)⟩⟩, .regular ⟨.polynomial 25,[333, 322, 22],⟨areaIndex (0,2,9),true,(301101/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[321, 12, 304],⟨areaIndex (1,2,4),true,(311813/1000000)⟩⟩, .regular ⟨.polynomial 28,[318, 312, 22],⟨areaIndex (1,3,8),true,(154139/500000)⟩⟩,
   .regular ⟨.polynomial 30,[313, 312, 18],⟨areaIndex (1,8,9),true,(78293/250000)⟩⟩, .regular ⟨.polynomial 31,[18, 306, 299],⟨areaIndex (2,3,4),true,(60719/200000)⟩⟩,
   .regular ⟨.polynomial 32,[308, 306, 23],⟨areaIndex (2,4,5),true,(42067/125000)⟩⟩, .regular ⟨.polynomial 33,[307, 8, 22],⟨areaIndex (2,5,8),true,(337177/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[308, 29, 296],⟨areaIndex (2,5,9),true,(301101/1000000)⟩⟩, .regular ⟨.polynomial 35,[303, 21, 298],⟨areaIndex (3,4,9),true,(38539/125000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 48, 328, 9, 278],⟨areaIndex (1,2,3),true,(127111/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 320, 326, 13, 20],⟨areaIndex (1,4,7),true,(31523/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(31523/250000)⟩, ⟨areaIndex (1,2,3),true,(127111/1000000)⟩, ⟨areaIndex (3,4,9),true,(38539/125000)⟩,
   ⟨areaIndex (2,5,9),true,(301101/1000000)⟩, ⟨areaIndex (2,5,8),true,(337177/1000000)⟩, ⟨areaIndex (2,4,5),true,(42067/125000)⟩,
   ⟨areaIndex (2,3,4),true,(60719/200000)⟩, ⟨areaIndex (1,8,9),true,(78293/250000)⟩, ⟨areaIndex (1,3,8),true,(154139/500000)⟩,
   ⟨areaIndex (1,2,4),true,(311813/1000000)⟩, ⟨areaIndex (0,2,9),true,(301101/1000000)⟩, ⟨areaIndex (1,3,4),true,(174823/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 42,[1, 306, 8, 6, 284],⟨areaIndex (2,3,8),true,(117871/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 3, 12, 317, 35],⟨areaIndex (1,3,9),true,(156951/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 4, 0, 308, 286],⟨areaIndex (3,8,9),true,(613/5000)⟩⟩, .regular ⟨.polynomial 5,[320, 5, 319, 310, 37],⟨areaIndex (3,5,9),true,(232201/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 311, 343, 15, 296],⟨areaIndex (1,4,5),true,(7207/62500)⟩⟩, .regular ⟨.polynomial 7,[16, 306, 48, 311, 282],⟨areaIndex (1,4,8),true,(149657/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 339, 8, 26, 4, 50, 286],⟨areaIndex (0,3,7),true,(28429/200000)⟩⟩, .regular ⟨.polynomial 37,[349, 319, 39, 352, 0, 12, 260],⟨areaIndex (0,4,7),true,(145141/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 11, 10, 44, 6, 13, 261],⟨areaIndex (1,4,9),true,(419257/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 42, 11, 340, 7, 323, 289],⟨areaIndex (2,3,7),true,(27677/200000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 3, 349, 337, 357, 42, 28],⟨areaIndex (0,1,4),true,(1181/10000)⟩⟩, .regular ⟨.polynomial 40,[13, 15, 23, 315, 327, 313, 45],⟨areaIndex (5,8,9),true,(97929/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(97929/500000)⟩, ⟨areaIndex (0,1,4),true,(1181/10000)⟩, ⟨areaIndex (2,3,7),true,(27677/200000)⟩,
   ⟨areaIndex (1,4,9),true,(419257/1000000)⟩, ⟨areaIndex (0,4,7),true,(145141/1000000)⟩, ⟨areaIndex (0,3,7),true,(28429/200000)⟩,
   ⟨areaIndex (1,4,8),true,(149657/1000000)⟩, ⟨areaIndex (1,4,5),true,(7207/62500)⟩, ⟨areaIndex (3,5,9),true,(232201/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(613/5000)⟩, ⟨areaIndex (1,3,9),true,(156951/1000000)⟩, ⟨areaIndex (2,3,8),true,(117871/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 16,[32, 5, 339],⟨areaIndex (0,1,3),true,(72569/200000)⟩⟩, .regular ⟨.polynomial 19,[12, 326, 319],⟨areaIndex (2,3,4),true,(303871/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[320, 11, 315],⟨areaIndex (3,4,9),true,(1543/5000)⟩⟩, .regular ⟨.polynomial 44,[16],⟨areaIndex (1,2,5),true,(127111/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(696129/1000000)⟩⟩, .regular ⟨.polynomial 22,[22],⟨areaIndex (2,3,4),false,(82933/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[314, 338, 351, 38, 360, 29, 3],⟨areaIndex (3,4,7),true,(165981/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[315, 339, 352, 39, 359, 27, 16],⟨areaIndex (3,7,8),true,(61203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[316, 340, 353, 40, 358, 14, 321],⟨areaIndex (4,7,8),true,(9951/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[316, 11, 14, 365, 360, 26, 328],⟨areaIndex (4,5,7),true,(7539/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[315, 55, 355, 366, 288, 339, 18],⟨areaIndex (3,5,7),true,(169243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[316, 56, 356, 367, 38, 27, 11],⟨areaIndex (5,7,8),true,(142453/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(142453/1000000)⟩, ⟨areaIndex (3,5,7),true,(169243/1000000)⟩, ⟨areaIndex (4,5,7),true,(7539/50000)⟩,
   ⟨areaIndex (4,7,8),true,(9951/100000)⟩, ⟨areaIndex (3,7,8),true,(61203/500000)⟩, ⟨areaIndex (3,4,7),true,(165981/500000)⟩,
   ⟨areaIndex (2,3,4),false,(82933/125000)⟩, ⟨areaIndex (2,4,5),false,(696129/1000000)⟩, ⟨areaIndex (1,2,5),true,(127111/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(1543/5000)⟩, ⟨areaIndex (2,3,4),true,(303871/1000000)⟩, ⟨areaIndex (0,1,3),true,(72569/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[310, 338, 24, 355, 31, 40, 325],⟨areaIndex (7,8,9),true,(127221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[309, 331, 19, 33, 26, 11],⟨areaIndex (2,3,8),true,(58983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[310, 332, 20, 34, 24, 11],⟨areaIndex (3,8,9),true,(122699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[48, 7, 348, 354, 374, 293, 42],⟨areaIndex (0,5,7),true,(48251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[49, 8, 349, 355, 39, 22],⟨areaIndex (1,4,7),true,(126093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 335, 342, 3, 30, 313],⟨areaIndex (1,3,8),false,(156443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[283, 7, 342, 20, 379, 17, 377],⟨areaIndex (0,1,7),true,(63903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[284, 8, 343, 21, 13, 309],⟨areaIndex (3,4,7),false,(562641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[49, 8, 45, 344, 285, 336],⟨areaIndex (3,5,7),false,(118299/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[311, 335, 337, 339, 286, 16],⟨areaIndex (2,5,8),false,(60223/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[312, 336, 338, 340, 350, 46, 37],⟨areaIndex (2,8,9),true,(4413/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 14, 15, 341, 301, 374, 7],⟨areaIndex (0,5,8),true,(24259/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(24259/250000)⟩, ⟨areaIndex (2,8,9),true,(4413/31250)⟩, ⟨areaIndex (2,5,8),false,(60223/100000)⟩,
   ⟨areaIndex (3,5,7),false,(118299/250000)⟩, ⟨areaIndex (3,4,7),false,(562641/1000000)⟩, ⟨areaIndex (0,1,7),true,(63903/500000)⟩,
   ⟨areaIndex (1,3,8),false,(156443/250000)⟩, ⟨areaIndex (1,4,7),true,(126093/1000000)⟩, ⟨areaIndex (0,5,7),true,(48251/500000)⟩,
   ⟨areaIndex (3,8,9),true,(122699/1000000)⟩, ⟨areaIndex (2,3,8),true,(58983/500000)⟩, ⟨areaIndex (7,8,9),true,(127221/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[313, 337, 9, 342, 47, 27],⟨areaIndex (1,4,8),true,(37473/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[314, 338, 10, 343, 27, 351, 70],⟨areaIndex (2,7,8),true,(102043/1000000)⟩⟩,
   .support 23 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [41, 21] ⟨areaIndex (2,4,9),true,(2934/15625)⟩, .regular ⟨.polynomial 24,[360, 18],⟨areaIndex (1,3,4),true,(4371/6250)⟩⟩,
   .regular ⟨.polynomial 26,[371, 11, 354],⟨areaIndex (1,2,4),true,(312093/1000000)⟩⟩, .regular ⟨.polynomial 28,[368, 362, 21],⟨areaIndex (1,3,8),true,(154203/500000)⟩⟩,
   .regular ⟨.polynomial 30,[363, 362, 17],⟨areaIndex (1,8,9),true,(313221/1000000)⟩⟩, .regular ⟨.polynomial 31,[17, 356, 349],⟨areaIndex (2,3,4),true,(151983/500000)⟩⟩,
   .regular ⟨.polynomial 32,[358, 356, 22],⟨areaIndex (2,4,5),true,(16839/50000)⟩⟩, .regular ⟨.polynomial 33,[357, 7, 21],⟨areaIndex (2,5,8),true,(42187/125000)⟩⟩,
   .regular ⟨.polynomial 35,[352, 19, 347],⟨areaIndex (3,4,9),true,(308699/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 45, 377, 7, 327],⟨areaIndex (1,2,3),true,(127499/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(127499/1000000)⟩, ⟨areaIndex (3,4,9),true,(308699/1000000)⟩, ⟨areaIndex (2,5,8),true,(42187/125000)⟩,
   ⟨areaIndex (2,4,5),true,(16839/50000)⟩, ⟨areaIndex (2,3,4),true,(151983/500000)⟩, ⟨areaIndex (1,8,9),true,(313221/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(154203/500000)⟩, ⟨areaIndex (1,2,4),true,(312093/1000000)⟩, ⟨areaIndex (1,3,4),true,(4371/6250)⟩,
   ⟨areaIndex (2,4,9),true,(2934/15625)⟩, ⟨areaIndex (2,7,8),true,(102043/1000000)⟩, ⟨areaIndex (1,4,8),true,(37473/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 2,[8, 369, 375, 11, 18],⟨areaIndex (1,4,7),true,(31553/250000)⟩⟩, .regular ⟨.polynomial 42,[1, 355, 7, 5, 333],⟨areaIndex (2,3,8),true,(118083/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 3, 10, 366, 32],⟨areaIndex (1,3,9),true,(78677/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 4, 0, 357, 335],⟨areaIndex (3,8,9),true,(6141/50000)⟩⟩,
   .regular ⟨.polynomial 5,[369, 5, 368, 359, 34],⟨areaIndex (3,5,9),true,(4653/20000)⟩⟩, .regular ⟨.polynomial 6,[42, 360, 392, 13, 345],⟨areaIndex (1,4,5),true,(1443/12500)⟩⟩,
   .regular ⟨.polynomial 7,[14, 355, 45, 360, 331],⟨areaIndex (1,4,8),true,(149901/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 388, 8, 24, 4, 47, 335],⟨areaIndex (0,3,7),true,(142381/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[398, 368, 37, 401, 0, 11, 309],⟨areaIndex (0,4,7),true,(4541/31250)⟩⟩, .regular ⟨.polynomial 43,[17, 60, 10, 41, 6, 12, 310],⟨areaIndex (1,4,9),true,(419987/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 91, 11, 389, 7, 372, 338],⟨areaIndex (2,3,7),true,(34619/250000)⟩⟩, .regular ⟨.polynomial 38,[5, 3, 398, 386, 406, 40, 26],⟨areaIndex (0,1,4),true,(23651/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(23651/200000)⟩, ⟨areaIndex (2,3,7),true,(34619/250000)⟩, ⟨areaIndex (1,4,9),true,(419987/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(4541/31250)⟩, ⟨areaIndex (0,3,7),true,(142381/1000000)⟩, ⟨areaIndex (1,4,8),true,(149901/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(1443/12500)⟩, ⟨areaIndex (3,5,9),true,(4653/20000)⟩, ⟨areaIndex (3,8,9),true,(6141/50000)⟩,
   ⟨areaIndex (1,3,9),true,(78677/500000)⟩, ⟨areaIndex (2,3,8),true,(118083/1000000)⟩, ⟨areaIndex (1,4,7),true,(31553/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[13, 14, 21, 364, 376, 362, 42],⟨areaIndex (5,8,9),true,(49097/250000)⟩⟩, .regular ⟨.polynomial 16,[30, 5, 388],⟨areaIndex (0,1,3),true,(363187/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 375, 368],⟨areaIndex (2,3,4),true,(304083/1000000)⟩⟩, .regular ⟨.polynomial 20,[369, 11, 364],⟨areaIndex (3,4,9),true,(15441/50000)⟩⟩,
   .regular ⟨.polynomial 44,[16],⟨areaIndex (1,2,5),true,(127499/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(695917/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21],⟨areaIndex (2,3,4),false,(33161/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[363, 387, 400, 36, 409, 27, 3],⟨areaIndex (3,4,7),true,(332009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[364, 388, 401, 37, 408, 26, 16],⟨areaIndex (3,7,8),true,(122459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[365, 389, 402, 38, 407, 14, 370],⟨areaIndex (4,7,8),true,(49769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[365, 11, 14, 414, 409, 25, 377],⟨areaIndex (4,5,7),true,(150883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[364, 104, 404, 415, 337, 388, 18],⟨areaIndex (3,5,7),true,(169303/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(169303/1000000)⟩, ⟨areaIndex (4,5,7),true,(150883/1000000)⟩, ⟨areaIndex (4,7,8),true,(49769/500000)⟩,
   ⟨areaIndex (3,7,8),true,(122459/1000000)⟩, ⟨areaIndex (3,4,7),true,(332009/1000000)⟩, ⟨areaIndex (2,3,4),false,(33161/50000)⟩,
   ⟨areaIndex (2,4,5),false,(695917/1000000)⟩, ⟨areaIndex (1,2,5),true,(127499/1000000)⟩, ⟨areaIndex (3,4,9),true,(15441/50000)⟩,
   ⟨areaIndex (2,3,4),true,(304083/1000000)⟩, ⟨areaIndex (0,1,3),true,(363187/1000000)⟩, ⟨areaIndex (5,8,9),true,(49097/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[365, 105, 405, 416, 36, 26, 11],⟨areaIndex (5,7,8),true,(35643/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[359, 387, 24, 404, 30, 38, 374],⟨areaIndex (7,8,9),true,(127239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[358, 380, 19, 32, 26, 11],⟨areaIndex (2,3,8),true,(118123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[359, 381, 20, 33, 24, 11],⟨areaIndex (3,8,9),true,(122861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[46, 7, 397, 403, 423, 342, 40],⟨areaIndex (0,5,7),true,(19301/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[47, 8, 398, 404, 37, 22],⟨areaIndex (1,4,7),true,(63107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 384, 391, 3, 30, 362],⟨areaIndex (1,3,8),false,(625619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[332, 7, 391, 20, 428, 17, 426],⟨areaIndex (0,1,7),true,(2557/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[333, 8, 392, 21, 13, 358],⟨areaIndex (3,4,7),false,(112493/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[47, 8, 43, 393, 334, 385],⟨areaIndex (3,5,7),false,(47313/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[360, 384, 386, 388, 335, 16],⟨areaIndex (2,5,8),false,(150549/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[361, 385, 387, 389, 399, 44, 86],⟨areaIndex (2,8,9),true,(141229/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(141229/1000000)⟩, ⟨areaIndex (2,5,8),false,(150549/250000)⟩, ⟨areaIndex (3,5,7),false,(47313/100000)⟩,
   ⟨areaIndex (3,4,7),false,(112493/200000)⟩, ⟨areaIndex (0,1,7),true,(2557/20000)⟩, ⟨areaIndex (1,3,8),false,(625619/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(63107/500000)⟩, ⟨areaIndex (0,5,7),true,(19301/200000)⟩, ⟨areaIndex (3,8,9),true,(122861/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(118123/1000000)⟩, ⟨areaIndex (7,8,9),true,(127239/1000000)⟩, ⟨areaIndex (5,7,8),true,(35643/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 14, 15, 390, 350, 423, 7],⟨areaIndex (0,5,8),true,(97039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[362, 386, 9, 391, 45, 27],⟨areaIndex (1,4,8),true,(74999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[363, 387, 10, 392, 27, 400, 119],⟨areaIndex (2,7,8),true,(20411/200000)⟩⟩, .support 23 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [90, 21] ⟨areaIndex (2,4,9),true,(18781/100000)⟩,
   .regular ⟨.polynomial 24,[409, 18],⟨areaIndex (1,3,4),true,(174847/250000)⟩⟩, .regular ⟨.polynomial 26,[420, 11, 403],⟨areaIndex (1,2,4),true,(156107/500000)⟩⟩,
   .regular ⟨.polynomial 28,[417, 411, 21],⟨areaIndex (1,3,8),true,(308459/1000000)⟩⟩, .regular ⟨.polynomial 30,[412, 411, 17],⟨areaIndex (1,8,9),true,(313239/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 405, 398],⟨areaIndex (2,3,4),true,(304123/1000000)⟩⟩, .regular ⟨.polynomial 32,[407, 405, 22],⟨areaIndex (2,4,5),true,(336883/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[406, 7, 21],⟨areaIndex (2,5,8),true,(337627/1000000)⟩⟩, .regular ⟨.polynomial 35,[401, 19, 396],⟨areaIndex (3,4,9),true,(308861/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(308861/1000000)⟩, ⟨areaIndex (2,5,8),true,(337627/1000000)⟩, ⟨areaIndex (2,4,5),true,(336883/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(304123/1000000)⟩, ⟨areaIndex (1,8,9),true,(313239/1000000)⟩, ⟨areaIndex (1,3,8),true,(308459/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(156107/500000)⟩, ⟨areaIndex (1,3,4),true,(174847/250000)⟩, ⟨areaIndex (2,4,9),true,(18781/100000)⟩,
   ⟨areaIndex (2,7,8),true,(20411/200000)⟩, ⟨areaIndex (1,4,8),true,(74999/500000)⟩, ⟨areaIndex (0,5,8),true,(97039/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 1,[6, 45, 426, 7, 376],⟨areaIndex (1,2,3),true,(7979/62500)⟩⟩, .regular ⟨.polynomial 2,[8, 418, 424, 11, 18],⟨areaIndex (1,4,7),true,(126263/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 404, 7, 5, 382],⟨areaIndex (2,3,8),true,(29543/250000)⟩⟩, .regular ⟨.polynomial 3,[2, 3, 10, 415, 32],⟨areaIndex (1,3,9),true,(39381/250000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 4, 0, 406, 384],⟨areaIndex (3,8,9),true,(122911/1000000)⟩⟩, .regular ⟨.polynomial 5,[418, 5, 417, 408, 34],⟨areaIndex (3,5,9),true,(232837/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 409, 441, 13, 394],⟨areaIndex (1,4,5),true,(57747/500000)⟩⟩, .regular ⟨.polynomial 7,[14, 404, 45, 409, 380],⟨areaIndex (1,4,8),true,(75001/500000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 437, 8, 24, 4, 47, 384],⟨areaIndex (0,3,7),true,(1781/12500)⟩⟩, .regular ⟨.polynomial 37,[447, 417, 37, 450, 0, 11, 358],⟨areaIndex (0,4,7),true,(29077/200000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 109, 10, 41, 6, 12, 359],⟨areaIndex (1,4,9),true,(84059/200000)⟩⟩, .regular ⟨.polynomial 13,[18, 140, 11, 438, 7, 421, 387],⟨areaIndex (2,3,7),true,(69257/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(69257/500000)⟩, ⟨areaIndex (1,4,9),true,(84059/200000)⟩, ⟨areaIndex (0,4,7),true,(29077/200000)⟩,
   ⟨areaIndex (0,3,7),true,(1781/12500)⟩, ⟨areaIndex (1,4,8),true,(75001/500000)⟩, ⟨areaIndex (1,4,5),true,(57747/500000)⟩,
   ⟨areaIndex (3,5,9),true,(232837/1000000)⟩, ⟨areaIndex (3,8,9),true,(122911/1000000)⟩, ⟨areaIndex (1,3,9),true,(39381/250000)⟩,
   ⟨areaIndex (2,3,8),true,(29543/250000)⟩, ⟨areaIndex (1,4,7),true,(126263/1000000)⟩, ⟨areaIndex (1,2,3),true,(7979/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 38,[5, 3, 447, 435, 455, 40, 26],⟨areaIndex (0,1,4),true,(118321/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 14, 21, 413, 425, 411, 42],⟨areaIndex (5,8,9),true,(196609/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 5, 437],⟨areaIndex (0,1,3),true,(36333/100000)⟩⟩, .regular ⟨.polynomial 45,[455, 6, 3],⟨areaIndex (0,2,3),true,(186997/500000)⟩⟩,
   .regular ⟨.polynomial 46,[443, 14, 426],⟨areaIndex (1,2,4),true,(312263/1000000)⟩⟩, .regular ⟨.polynomial 19,[14, 426, 419],⟨areaIndex (2,3,4),true,(76043/250000)⟩⟩,
   .regular ⟨.polynomial 20,[420, 13, 415],⟨areaIndex (3,4,9),true,(308911/1000000)⟩⟩, .regular ⟨.polynomial 44,[18],⟨areaIndex (1,2,5),true,(7979/62500)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(173957/250000)⟩⟩, .regular ⟨.polynomial 22,[23],⟨areaIndex (2,3,4),false,(663117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[414, 438, 451, 38, 460, 29, 3],⟨areaIndex (3,4,7),true,(83007/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[415, 439, 452, 39, 459, 28, 18],⟨areaIndex (3,7,8),true,(122481/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(122481/1000000)⟩, ⟨areaIndex (3,4,7),true,(83007/250000)⟩, ⟨areaIndex (2,3,4),false,(663117/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(173957/250000)⟩, ⟨areaIndex (1,2,5),true,(7979/62500)⟩, ⟨areaIndex (3,4,9),true,(308911/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(76043/250000)⟩, ⟨areaIndex (1,2,4),true,(312263/1000000)⟩, ⟨areaIndex (0,2,3),true,(186997/500000)⟩,
   ⟨areaIndex (0,1,3),true,(36333/100000)⟩, ⟨areaIndex (5,8,9),true,(196609/1000000)⟩, ⟨areaIndex (0,1,4),true,(118321/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[416, 440, 453, 40, 458, 16, 421],⟨areaIndex (4,7,8),true,(99549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[416, 13, 16, 465, 460, 27, 428],⟨areaIndex (4,5,7),true,(75463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[415, 155, 455, 466, 388, 439, 20],⟨areaIndex (3,5,7),true,(10583/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[416, 156, 456, 467, 38, 28, 13],⟨areaIndex (5,7,8),true,(71311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[410, 438, 26, 455, 32, 40, 425],⟨areaIndex (7,8,9),true,(127247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[409, 431, 21, 34, 28, 11],⟨areaIndex (2,3,8),true,(118189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[410, 432, 22, 35, 13, 8],⟨areaIndex (2,4,8),false,(41621/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[411, 433, 23, 36, 27, 12],⟨areaIndex (3,8,9),true,(122929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[49, 8, 449, 455, 475, 394, 43],⟨areaIndex (0,5,7),true,(48253/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[50, 9, 450, 456, 40, 25],⟨areaIndex (1,4,7),true,(15783/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 436, 443, 4, 33, 414],⟨areaIndex (1,3,8),false,(312777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[384, 8, 443, 23, 480, 20, 478],⟨areaIndex (0,1,7),true,(127869/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127869/1000000)⟩, ⟨areaIndex (1,3,8),false,(312777/500000)⟩, ⟨areaIndex (1,4,7),true,(15783/125000)⟩,
   ⟨areaIndex (0,5,7),true,(48253/500000)⟩, ⟨areaIndex (3,8,9),true,(122929/1000000)⟩, ⟨areaIndex (2,4,8),false,(41621/125000)⟩,
   ⟨areaIndex (2,3,8),true,(118189/1000000)⟩, ⟨areaIndex (7,8,9),true,(127247/1000000)⟩, ⟨areaIndex (5,7,8),true,(71311/500000)⟩,
   ⟨areaIndex (3,5,7),true,(10583/62500)⟩, ⟨areaIndex (4,5,7),true,(75463/500000)⟩, ⟨areaIndex (4,7,8),true,(99549/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[385, 9, 444, 24, 14, 410],⟨areaIndex (3,4,7),false,(562391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[50, 9, 46, 445, 386, 437],⟨areaIndex (3,5,7),false,(236551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[412, 436, 438, 440, 387, 17],⟨areaIndex (2,5,8),false,(301091/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[413, 437, 439, 441, 451, 47, 138],⟨areaIndex (2,8,9),true,(70617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 15, 16, 442, 402, 475, 7],⟨areaIndex (0,5,8),true,(1213/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[414, 438, 9, 443, 48, 30],⟨areaIndex (1,4,8),true,(150043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[415, 439, 10, 444, 30, 452, 171],⟨areaIndex (2,7,8),true,(5103/50000)⟩⟩, .support 23 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [142, 22] ⟨areaIndex (2,4,9),true,(7513/40000)⟩,
   .regular ⟨.polynomial 24,[461, 19],⟨areaIndex (1,3,4),true,(699399/1000000)⟩⟩, .regular ⟨.polynomial 26,[472, 11, 455],⟨areaIndex (1,2,4),true,(39033/125000)⟩⟩,
   .regular ⟨.polynomial 28,[469, 463, 22],⟨areaIndex (1,3,8),true,(308481/1000000)⟩⟩, .regular ⟨.polynomial 30,[464, 463, 18],⟨areaIndex (1,8,9),true,(313247/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(313247/1000000)⟩, ⟨areaIndex (1,3,8),true,(308481/1000000)⟩, ⟨areaIndex (1,2,4),true,(39033/125000)⟩,
   ⟨areaIndex (1,3,4),true,(699399/1000000)⟩, ⟨areaIndex (2,4,9),true,(7513/40000)⟩, ⟨areaIndex (2,7,8),true,(5103/50000)⟩,
   ⟨areaIndex (1,4,8),true,(150043/1000000)⟩, ⟨areaIndex (0,5,8),true,(1213/12500)⟩, ⟨areaIndex (2,8,9),true,(70617/500000)⟩,
   ⟨areaIndex (2,5,8),false,(301091/500000)⟩, ⟨areaIndex (3,5,7),false,(236551/500000)⟩, ⟨areaIndex (3,4,7),false,(562391/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 31,[18, 457, 450],⟨areaIndex (2,3,4),true,(304189/1000000)⟩⟩, .regular ⟨.polynomial 32,[459, 457, 23],⟨areaIndex (2,4,5),true,(168463/500000)⟩⟩,
   .regular ⟨.polynomial 33,[458, 7, 22],⟨areaIndex (2,5,8),true,(168841/500000)⟩⟩, .regular ⟨.polynomial 35,[453, 19, 448],⟨areaIndex (3,4,9),true,(308929/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 48, 478, 7, 428],⟨areaIndex (1,2,3),true,(63867/500000)⟩⟩, .regular ⟨.polynomial 2,[8, 470, 476, 11, 18],⟨areaIndex (1,4,7),true,(25257/200000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 456, 7, 5, 434],⟨areaIndex (2,3,8),true,(118209/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 3, 10, 467, 33],⟨areaIndex (1,3,9),true,(39399/250000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 4, 0, 458, 436],⟨areaIndex (3,8,9),true,(2459/20000)⟩⟩, .regular ⟨.polynomial 5,[470, 5, 469, 460, 35],⟨areaIndex (3,5,9),true,(58229/250000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 461, 493, 13, 446],⟨areaIndex (1,4,5),true,(115517/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 456, 48, 461, 432],⟨areaIndex (1,4,8),true,(30009/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(30009/200000)⟩, ⟨areaIndex (1,4,5),true,(115517/1000000)⟩, ⟨areaIndex (3,5,9),true,(58229/250000)⟩,
   ⟨areaIndex (3,8,9),true,(2459/20000)⟩, ⟨areaIndex (1,3,9),true,(39399/250000)⟩, ⟨areaIndex (2,3,8),true,(118209/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(25257/200000)⟩, ⟨areaIndex (1,2,3),true,(63867/500000)⟩, ⟨areaIndex (3,4,9),true,(308929/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(168841/500000)⟩, ⟨areaIndex (2,4,5),true,(168463/500000)⟩, ⟨areaIndex (2,3,4),true,(304189/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 12,[15, 489, 8, 24, 4, 50, 436],⟨areaIndex (0,3,7),true,(71261/500000)⟩⟩, .regular ⟨.polynomial 37,[499, 469, 38, 502, 0, 11, 410],⟨areaIndex (0,4,7),true,(18177/125000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 161, 10, 42, 6, 12, 411],⟨areaIndex (1,4,9),true,(16817/40000)⟩⟩, .regular ⟨.polynomial 13,[18, 192, 11, 490, 7, 473, 439],⟨areaIndex (2,3,7),true,(13853/100000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 3, 499, 487, 507, 41, 26],⟨areaIndex (0,1,4),true,(118349/1000000)⟩⟩, .regular ⟨.polynomial 47,[49, 462, 477, 499, 171, 467, 34],⟨areaIndex (0,3,9),true,(214533/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 15, 22, 466, 478, 464, 44],⟨areaIndex (5,8,9),true,(98351/500000)⟩⟩, .regular ⟨.polynomial 16,[31, 6, 490],⟨areaIndex (0,1,3),true,(363391/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[508, 7, 4],⟨areaIndex (0,2,3),true,(93513/250000)⟩⟩, .regular ⟨.polynomial 46,[496, 15, 479],⟨areaIndex (1,2,4),true,(62457/200000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 479, 472],⟨areaIndex (2,3,4),true,(304209/1000000)⟩⟩, .regular ⟨.polynomial 20,[473, 14, 468],⟨areaIndex (3,4,9),true,(6179/20000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(6179/20000)⟩, ⟨areaIndex (2,3,4),true,(304209/1000000)⟩, ⟨areaIndex (1,2,4),true,(62457/200000)⟩,
   ⟨areaIndex (0,2,3),true,(93513/250000)⟩, ⟨areaIndex (0,1,3),true,(363391/1000000)⟩, ⟨areaIndex (5,8,9),true,(98351/500000)⟩,
   ⟨areaIndex (0,3,9),true,(214533/1000000)⟩, ⟨areaIndex (0,1,4),true,(118349/1000000)⟩, ⟨areaIndex (2,3,7),true,(13853/100000)⟩,
   ⟨areaIndex (1,4,9),true,(16817/40000)⟩, ⟨areaIndex (0,4,7),true,(18177/125000)⟩, ⟨areaIndex (0,3,7),true,(71261/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 44,[19],⟨areaIndex (1,2,5),true,(63867/500000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(695791/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24],⟨areaIndex (2,3,4),false,(331537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[467, 491, 504, 39, 513, 30, 3],⟨areaIndex (3,4,7),true,(83009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[468, 492, 505, 40, 512, 29, 19],⟨areaIndex (3,7,8),true,(122491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[469, 493, 506, 41, 511, 17, 474],⟨areaIndex (4,7,8),true,(49777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[469, 14, 17, 518, 513, 28, 481],⟨areaIndex (4,5,7),true,(30189/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[468, 208, 508, 519, 441, 492, 21],⟨areaIndex (3,5,7),true,(169339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[469, 209, 509, 520, 39, 29, 13],⟨areaIndex (5,7,8),true,(71321/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[463, 491, 27, 508, 33, 41, 478],⟨areaIndex (7,8,9),true,(509/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[462, 484, 22, 35, 29, 11],⟨areaIndex (2,3,8),true,(14777/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[463, 485, 23, 36, 13, 8],⟨areaIndex (2,4,8),false,(13317/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(13317/40000)⟩, ⟨areaIndex (2,3,8),true,(14777/125000)⟩, ⟨areaIndex (7,8,9),true,(509/4000)⟩,
   ⟨areaIndex (5,7,8),true,(71321/500000)⟩, ⟨areaIndex (3,5,7),true,(169339/1000000)⟩, ⟨areaIndex (4,5,7),true,(30189/200000)⟩,
   ⟨areaIndex (4,7,8),true,(49777/500000)⟩, ⟨areaIndex (3,7,8),true,(122491/1000000)⟩, ⟨areaIndex (3,4,7),true,(83009/250000)⟩,
   ⟨areaIndex (2,3,4),false,(331537/500000)⟩, ⟨areaIndex (2,4,5),false,(695791/1000000)⟩, ⟨areaIndex (1,2,5),true,(63867/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[464, 486, 24, 37, 28, 12],⟨areaIndex (3,8,9),true,(122957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[50, 8, 502, 508, 528, 447, 44],⟨areaIndex (0,5,7),true,(96507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 488, 495, 3, 469, 468],⟨areaIndex (1,2,8),false,(81947/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 489, 496, 4, 34, 467],⟨areaIndex (1,3,8),false,(625527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[13, 490, 497, 5, 514, 466, 464],⟨areaIndex (1,8,9),false,(72913/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[438, 9, 497, 25, 534, 21, 532],⟨areaIndex (0,1,7),true,(127877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[51, 9, 47, 498, 439, 490],⟨areaIndex (3,5,7),false,(47309/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[465, 489, 491, 493, 440, 17],⟨areaIndex (2,5,8),false,(9409/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[465, 489, 7, 494, 47, 29],⟨areaIndex (1,4,8),true,(75031/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[466, 490, 8, 495, 29, 503, 222],⟨areaIndex (2,7,8),true,(51031/500000)⟩⟩,
   .support 23 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [193, 20] ⟨areaIndex (2,4,9),true,(187831/1000000)⟩, .regular ⟨.polynomial 24,[512, 17],⟨areaIndex (1,3,4),true,(174851/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(174851/250000)⟩, ⟨areaIndex (2,4,9),true,(187831/1000000)⟩, ⟨areaIndex (2,7,8),true,(51031/500000)⟩,
   ⟨areaIndex (1,4,8),true,(75031/500000)⟩, ⟨areaIndex (2,5,8),false,(9409/15625)⟩, ⟨areaIndex (3,5,7),false,(47309/100000)⟩,
   ⟨areaIndex (0,1,7),true,(127877/1000000)⟩, ⟨areaIndex (1,8,9),false,(72913/100000)⟩, ⟨areaIndex (1,3,8),false,(625527/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(81947/125000)⟩, ⟨areaIndex (0,5,7),true,(96507/1000000)⟩, ⟨areaIndex (3,8,9),true,(122957/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 48,[6, 525, 512],⟨areaIndex (0,1,9),true,(313877/1000000)⟩⟩, .regular ⟨.polynomial 28,[520, 514, 20],⟨areaIndex (1,3,8),true,(308491/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[515, 514, 16],⟨areaIndex (1,8,9),true,(1253/4000)⟩⟩, .regular ⟨.polynomial 31,[16, 508, 501],⟨areaIndex (2,3,4),true,(38027/125000)⟩⟩,
   .regular ⟨.polynomial 32,[510, 508, 21],⟨areaIndex (2,4,5),true,(67389/200000)⟩⟩, .regular ⟨.polynomial 33,[509, 7, 20],⟨areaIndex (2,5,8),true,(42213/125000)⟩⟩,
   .regular ⟨.polynomial 35,[504, 17, 499],⟨areaIndex (3,4,9),true,(308957/1000000)⟩⟩, .regular ⟨.polynomial 1,[33, 47, 529, 7, 479],⟨areaIndex (1,2,3),true,(127763/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 521, 527, 11, 16],⟨areaIndex (1,4,7),true,(63147/500000)⟩⟩, .regular ⟨.polynomial 42,[1, 507, 7, 5, 485],⟨areaIndex (2,3,8),true,(4729/40000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 3, 10, 518, 31],⟨areaIndex (1,3,9),true,(78813/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 4, 0, 509, 487],⟨areaIndex (3,8,9),true,(61483/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(61483/500000)⟩, ⟨areaIndex (1,3,9),true,(78813/500000)⟩, ⟨areaIndex (2,3,8),true,(4729/40000)⟩,
   ⟨areaIndex (1,4,7),true,(63147/500000)⟩, ⟨areaIndex (1,2,3),true,(127763/1000000)⟩, ⟨areaIndex (3,4,9),true,(308957/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(42213/125000)⟩, ⟨areaIndex (2,4,5),true,(67389/200000)⟩, ⟨areaIndex (2,3,4),true,(38027/125000)⟩,
   ⟨areaIndex (1,8,9),true,(1253/4000)⟩, ⟨areaIndex (1,3,8),true,(308491/1000000)⟩, ⟨areaIndex (0,1,9),true,(313877/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 5,[521, 5, 520, 511, 33],⟨areaIndex (3,5,9),true,(58237/250000)⟩⟩, .regular ⟨.polynomial 6,[44, 512, 544, 13, 497],⟨areaIndex (1,4,5),true,(57763/500000)⟩⟩,
   .regular ⟨.polynomial 49,[486, 35, 40, 7, 14],⟨areaIndex (2,4,9),false,(354951/500000)⟩⟩, .regular ⟨.polynomial 7,[15, 508, 48, 513, 484],⟨areaIndex (1,4,8),true,(150063/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 541, 9, 22, 5, 50, 488],⟨areaIndex (0,3,7),true,(7127/50000)⟩⟩, .regular ⟨.polynomial 50,[551, 212, 10, 554, 47, 12, 462],⟨areaIndex (0,4,9),true,(16039/62500)⟩⟩,
   .regular ⟨.polynomial 43,[490, 463, 11, 41, 7, 13, 18],⟨areaIndex (2,5,9),false,(197389/250000)⟩⟩, .regular ⟨.polynomial 43,[19, 214, 12, 42, 8, 14, 464],⟨areaIndex (1,4,9),true,(420481/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 245, 13, 543, 9, 526, 492],⟨areaIndex (2,3,7),true,(17317/125000)⟩⟩, .regular ⟨.polynomial 38,[7, 4, 552, 540, 560, 41, 26],⟨areaIndex (0,1,4),true,(118361/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 528, 217, 42, 530, 39, 467],⟨areaIndex (4,7,9),true,(9409/50000)⟩⟩, .regular ⟨.polynomial 47,[50, 516, 531, 553, 225, 521, 35],⟨areaIndex (0,3,9),true,(214577/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(214577/1000000)⟩, ⟨areaIndex (4,7,9),true,(9409/50000)⟩, ⟨areaIndex (0,1,4),true,(118361/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(17317/125000)⟩, ⟨areaIndex (1,4,9),true,(420481/1000000)⟩, ⟨areaIndex (2,5,9),false,(197389/250000)⟩,
   ⟨areaIndex (0,4,9),true,(16039/62500)⟩, ⟨areaIndex (0,3,7),true,(7127/50000)⟩, ⟨areaIndex (1,4,8),true,(150063/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(354951/500000)⟩, ⟨areaIndex (1,4,5),true,(57763/500000)⟩, ⟨areaIndex (3,5,9),true,(58237/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 40,[17, 18, 25, 520, 532, 518, 45],⟨areaIndex (5,8,9),true,(9837/50000)⟩⟩, .regular ⟨.polynomial 16,[31, 8, 544],⟨areaIndex (0,1,3),true,(363417/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[562, 9, 5],⟨areaIndex (0,2,3),true,(93519/250000)⟩⟩, .regular ⟨.polynomial 46,[550, 18, 533],⟨areaIndex (1,2,4),true,(156147/500000)⟩⟩,
   .regular ⟨.polynomial 17,[504, 26, 526],⟨areaIndex (1,4,8),false,(246407/500000)⟩⟩, .regular ⟨.polynomial 19,[19, 534, 527],⟨areaIndex (2,3,4),true,(12169/40000)⟩⟩,
   .regular ⟨.polynomial 20,[528, 18, 523],⟨areaIndex (3,4,9),true,(154483/500000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,4,5),false,(27831/40000)⟩⟩,
   .regular ⟨.polynomial 22,[27],⟨areaIndex (2,3,4),false,(132611/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[521, 545, 558, 39, 567, 33, 2],⟨areaIndex (3,4,7),true,(8301/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[522, 546, 559, 40, 566, 32, 22],⟨areaIndex (3,7,8),true,(24499/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[523, 547, 560, 41, 565, 19, 528],⟨areaIndex (4,7,8),true,(24889/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24889/250000)⟩, ⟨areaIndex (3,7,8),true,(24499/200000)⟩, ⟨areaIndex (3,4,7),true,(8301/25000)⟩,
   ⟨areaIndex (2,3,4),false,(132611/200000)⟩, ⟨areaIndex (2,4,5),false,(27831/40000)⟩, ⟨areaIndex (3,4,9),true,(154483/500000)⟩,
   ⟨areaIndex (2,3,4),true,(12169/40000)⟩, ⟨areaIndex (1,4,8),false,(246407/500000)⟩, ⟨areaIndex (1,2,4),true,(156147/500000)⟩,
   ⟨areaIndex (0,2,3),true,(93519/250000)⟩, ⟨areaIndex (0,1,3),true,(363417/1000000)⟩, ⟨areaIndex (5,8,9),true,(9837/50000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[523, 15, 19, 572, 567, 31, 535],⟨areaIndex (4,5,7),true,(18869/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[522, 262, 562, 573, 495, 546, 24],⟨areaIndex (3,5,7),true,(169343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[523, 263, 563, 574, 93, 32, 13],⟨areaIndex (5,7,8),true,(2853/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,9, true⟩,[48, 41, 552, 562, 561, 46],⟨areaIndex (1,7,9),false,(49899/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[516, 6, 31, 559, 516],⟨areaIndex (1,4,7),false,(93853/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[517, 539, 25, 39, 30, 10],⟨areaIndex (3,8,9),true,(122969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,9, false⟩,[50, 7, 555, 561, 514, 11, 535],⟨areaIndex (4,7,9),false,(284311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[488, 5, 547, 22, 488],⟨areaIndex (2,3,7),false,(458657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[489, 6, 548, 23, 14, 12],⟨areaIndex (2,4,7),false,(40337/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[490, 7, 549, 24, 12, 515],⟨areaIndex (3,4,7),false,(281173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 9, 550, 552, 14],⟨areaIndex (4,5,7),false,(20391/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[51, 8, 49, 551, 533, 471],⟨areaIndex (0,5,7),false,(314819/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(314819/500000)⟩, ⟨areaIndex (4,5,7),false,(20391/40000)⟩, ⟨areaIndex (3,4,7),false,(281173/500000)⟩,
   ⟨areaIndex (2,4,7),false,(40337/100000)⟩, ⟨areaIndex (2,3,7),false,(458657/1000000)⟩, ⟨areaIndex (4,7,9),false,(284311/500000)⟩,
   ⟨areaIndex (3,8,9),true,(122969/1000000)⟩, ⟨areaIndex (1,4,7),false,(93853/200000)⟩, ⟨areaIndex (1,7,9),false,(49899/100000)⟩,
   ⟨areaIndex (5,7,8),true,(2853/20000)⟩, ⟨areaIndex (3,5,7),true,(169343/1000000)⟩, ⟨areaIndex (4,5,7),true,(18869/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,7, false⟩,[518, 542, 544, 546, 4, 3, 552],⟨areaIndex (2,7,8),false,(36201/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,7, false⟩,[3, 13, 14, 547, 3],⟨areaIndex (3,7,8),false,(36979/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[519, 543, 8, 548, 50, 30],⟨areaIndex (1,4,8),true,(150071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[520, 544, 9, 549, 18, 559],⟨areaIndex (2,3,8),false,(472887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[521, 545, 10, 550, 31, 558, 277],⟨areaIndex (2,7,8),true,(102063/1000000)⟩⟩, .support 23 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [248, 21] ⟨areaIndex (2,4,9),true,(93917/500000)⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(93917/500000)⟩, ⟨areaIndex (2,7,8),true,(102063/1000000)⟩, ⟨areaIndex (2,3,8),false,(472887/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(150071/1000000)⟩, ⟨areaIndex (3,7,8),false,(36979/100000)⟩, ⟨areaIndex (2,7,8),false,(36201/100000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(80993158157/125000000000)⟩, ⟨areaIndex (0,1,3),true,(363417/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(218913394567/250000000000)⟩, ⟨areaIndex (0,1,4),true,(118361/1000000)⟩, ⟨areaIndex (0,1,4),false,(35784618059/62500000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(313877/1000000)⟩, ⟨areaIndex (0,1,9),false,(161875712091/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(93519/250000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(301101/1000000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,3,9),true,(214577/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(16039/62500)⟩, ⟨areaIndex (0,5,7),true,(96507/1000000)⟩, ⟨areaIndex (0,5,7),false,(314819/500000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(127763/1000000)⟩, ⟨areaIndex (1,2,4),true,(156147/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(229535767057/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(174851/250000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(308491/1000000)⟩, ⟨areaIndex (1,3,9),true,(78813/500000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,5),true,(57763/500000)⟩, ⟨areaIndex (1,4,5),false,(574247/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(63147/500000)⟩, ⟨areaIndex (1,4,7),false,(93853/200000)⟩, ⟨areaIndex (1,4,8),true,(150071/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(246407/500000)⟩, ⟨areaIndex (1,4,9),true,(420481/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),false,(49899/100000)⟩, ⟨areaIndex (1,8,9),true,(1253/4000)⟩, ⟨areaIndex (2,3,4),true,(12169/40000)⟩,
   ⟨areaIndex (2,3,4),false,(132611/200000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,8),false,(472887/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(67389/200000)⟩,
   ⟨areaIndex (2,4,5),false,(27831/40000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93917/500000)⟩,
   ⟨areaIndex (2,4,9),false,(354951/500000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(301101/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(197389/250000)⟩, ⟨areaIndex (2,7,8),true,(102063/1000000)⟩, ⟨areaIndex (2,7,8),false,(36201/100000)⟩,
   ⟨areaIndex (2,7,9),true,(115101/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(154483/500000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(24499/200000)⟩, ⟨areaIndex (3,7,8),false,(36979/100000)⟩, ⟨areaIndex (4,5,7),true,(18869/125000)⟩,
   ⟨areaIndex (4,5,7),false,(20391/40000)⟩, ⟨areaIndex (4,5,9),false,(377035342597/500000000000)⟩, ⟨areaIndex (4,7,9),true,(9409/50000)⟩,
   ⟨areaIndex (4,7,9),false,(284311/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmpmStage2
