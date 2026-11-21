module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(308901/500000)), ((21139/200000),(140017/250000)), ((76939/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(140017/250000)), ((502061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(369597/500000)), ((119863/1000000),(543789/1000000)), ((425303/1000000),(907/1000)), ((84699/250000),(867447/1000000)), ((416799/500000),(1)), ((119863/1000000),(160869/250000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(88999483683/125000000000)⟩, ⟨areaIndex (3,5,9),false,(401306193/500000000)⟩, ⟨areaIndex (2,5,9),false,(43142349991/50000000000)⟩,
   ⟨areaIndex (2,4,5),false,(720159869951/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(192844673/200000000)⟩, ⟨areaIndex (1,5,9),false,(48115859791/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(140017/250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(62407680729/125000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(320217803949/500000000000)⟩, ⟨areaIndex (0,1,9),false,(79022648229/125000000000)⟩, ⟨areaIndex (0,1,8),false,(35008229493/50000000000)⟩,
   ⟨areaIndex (0,1,5),false,(123234142329/250000000000)⟩, ⟨areaIndex (0,1,4),false,(140017/250000)⟩, ⟨areaIndex (0,1,3),false,(97471568183/125000000000)⟩,
   ⟨areaIndex (0,1,2),false,(119835362841/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(76055075643/250000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (88999483683/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (401306193/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (43142349991/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (720159869951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (192844673/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48115859791/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (140017/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[1, 13])] (62407680729/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (320217803949/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (79022648229/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (35008229493/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (123234142329/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (140017/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (97471568183/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (119835362841/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (76055075643/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 1 4 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 5 1 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 7 2 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 8 2 3 5 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 1 4 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 9 2 4 5 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 4 0 3 5 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 5 1 3 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 8 0 1 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 9 0 1 3 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 9 0 1 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,4,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,4,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,4,5,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,5,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,4,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (4,5,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (4,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-1),[(1,4,9),(0,1,9)]), ((20164/15625),[(1,4,9)]), ((-20164/15625),[(0,4,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,1,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,1,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,1,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,8) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,2,9) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,5,8) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,4,5) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,4,9) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,5,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (4,5,9) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 7 1 4 5 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 3 7 1 4 8 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,3,4,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation68 : Relation := .fan (1,5,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 8 1 3 5 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 7 8 1 2 3 5

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .fan (0,2,3) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,1,3,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,3,4,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,3,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,2,5,7)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (1,5,7,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def terms80 : SignedPoly := [((-1),[(1,3,9),(3,8,9)]), ((1156/625),[(1,3,9)]), ((-1156/625),[(1,8,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 8)
        (c := 0) (d := 1) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   clause80_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 65, 31],⟨areaIndex (0,5,8),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 54, 35],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 52, 27],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[7, 47, 34],⟨areaIndex (2,5,8),false,(48639/62500)⟩⟩,
   .regular ⟨.polynomial 4,[78, 68, 75, 70, 24],⟨areaIndex (0,5,9),true,(27729/250000)⟩⟩, .regular ⟨.polynomial 5,[82, 59, 79, 63, 25],⟨areaIndex (1,2,5),true,(93861/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 58, 62, 61, 12],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 7,[60, 56, 59, 57, 16],⟨areaIndex (1,8,9),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 0, 57, 55, 6],⟨areaIndex (1,7,9),true,(104407/1000000)⟩⟩, .regular ⟨.polynomial 9,[55, 48, 54, 50, 12],⟨areaIndex (2,3,7),true,(125651/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[86, 44, 75, 65, 24],⟨areaIndex (1,3,8),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 11,[81, 41, 77, 54, 15],⟨areaIndex (0,3,9),true,(53819/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(53819/500000)⟩, ⟨areaIndex (1,3,8),true,(106603/1000000)⟩, ⟨areaIndex (2,3,7),true,(125651/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(104407/1000000)⟩, ⟨areaIndex (1,8,9),true,(101183/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(93861/1000000)⟩, ⟨areaIndex (0,5,9),true,(27729/250000)⟩, ⟨areaIndex (2,5,8),false,(48639/62500)⟩,
   ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,5,8),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 42, 66, 55, 16],⟨areaIndex (1,3,9),true,(48107/500000)⟩⟩, .regular ⟨.polynomial 13,[88, 39, 76, 62, 25],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 39, 64, 47, 20],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 47, 69, 54, 19],⟨areaIndex (1,5,7),true,(18819/200000)⟩⟩,
   .regular ⟨.polynomial 16,[66, 39, 64, 41, 13],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 17,[67, 5, 42, 93, 66, 82, 31],⟨areaIndex (1,8,9),true,(141981/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 92, 68, 84, 7, 81, 27],⟨areaIndex (0,5,8),true,(13581/125000)⟩⟩, .regular ⟨.polynomial 19,[64, 78, 49, 88, 62, 80, 21],⟨areaIndex (0,3,7),true,(7181/62500)⟩⟩,
   .regular ⟨.polynomial 20,[50, 88, 58, 85, 63, 1, 24],⟨areaIndex (0,8,9),true,(59059/500000)⟩⟩, .regular ⟨.polynomial 21,[72, 0, 68, 83, 71, 80, 37],⟨areaIndex (4,7,8),true,(103173/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[64, 81, 61, 84, 63, 17, 37],⟨areaIndex (4,5,7),true,(50399/500000)⟩⟩, .regular ⟨.polynomial 23,[89, 73, 54, 98, 88, 9, 32],⟨areaIndex (0,5,8),true,(54571/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(54571/500000)⟩, ⟨areaIndex (4,5,7),true,(50399/500000)⟩, ⟨areaIndex (4,7,8),true,(103173/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(59059/500000)⟩, ⟨areaIndex (0,3,7),true,(7181/62500)⟩, ⟨areaIndex (0,5,8),true,(13581/125000)⟩,
   ⟨areaIndex (1,8,9),true,(141981/1000000)⟩, ⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (1,5,7),true,(18819/200000)⟩,
   ⟨areaIndex (3,4,8),true,(101183/1000000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (1,3,9),true,(48107/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[53, 18, 71, 69, 13, 63, 20],⟨areaIndex (1,3,7),true,(106891/1000000)⟩⟩, .regular ⟨.polynomial 25,[101, 8, 91, 75, 99, 10, 33],⟨areaIndex (0,4,8),true,(7257/62500)⟩⟩,
   .regular ⟨.polynomial 26,[102, 51, 91, 75, 98, 59, 38],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 27,[81, 86, 93, 18, 101, 55, 47],⟨areaIndex (5,7,9),true,(65609/500000)⟩⟩,
   .regular ⟨.polynomial 28,[101, 87, 19],⟨areaIndex (0,1,9),true,(290407/1000000)⟩⟩, .regular ⟨.polynomial 29,[98, 9, 19],⟨areaIndex (0,2,3),true,(333547/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[95, 6, 61],⟨areaIndex (0,3,5),true,(147571/500000)⟩⟩, .regular ⟨.polynomial 31,[39, 4, 62],⟨areaIndex (1,5,8),false,(382439/500000)⟩⟩,
   .regular ⟨.polynomial 32,[83, 79, 10],⟨areaIndex (1,4,8),true,(289173/1000000)⟩⟩, .regular ⟨.polynomial 33,[39, 15, 58],⟨areaIndex (1,4,8),false,(164831/250000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 40, 59],⟨areaIndex (1,8,9),false,(128033/250000)⟩⟩, .regular ⟨.polynomial 34,[19, 82, 59],⟨areaIndex (1,5,8),true,(56019/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(56019/200000)⟩, ⟨areaIndex (1,8,9),false,(128033/250000)⟩, ⟨areaIndex (1,4,8),false,(164831/250000)⟩,
   ⟨areaIndex (1,4,8),true,(289173/1000000)⟩, ⟨areaIndex (1,5,8),false,(382439/500000)⟩, ⟨areaIndex (0,3,5),true,(147571/500000)⟩,
   ⟨areaIndex (0,2,3),true,(333547/1000000)⟩, ⟨areaIndex (0,1,9),true,(290407/1000000)⟩, ⟨areaIndex (5,7,9),true,(65609/500000)⟩,
   ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (0,4,8),true,(7257/62500)⟩, ⟨areaIndex (1,3,7),true,(106891/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[77, 75, 13],⟨areaIndex (2,4,5),true,(143399/500000)⟩⟩, .regular ⟨.polynomial 36,[76, 73, 9],⟨areaIndex (2,5,9),true,(158609/500000)⟩⟩,
   .regular ⟨.polynomial 37,[23, 67, 16],⟨areaIndex (3,4,7),true,(74339/250000)⟩⟩, .regular ⟨.polynomial 38,[22, 64, 62],⟨areaIndex (4,5,9),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 65, 62],⟨areaIndex (4,7,9),true,(289173/1000000)⟩⟩, .regular ⟨.polynomial 40,[34],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[77],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 41,[88],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (2,3,4),false,(356601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[65, 20, 25, 118, 112, 101, 88],⟨areaIndex (2,7,9),true,(3703/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[63, 93, 106, 119, 34, 33, 73],⟨areaIndex (3,7,9),true,(95371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[63, 38, 106, 120, 16, 101, 77],⟨areaIndex (3,5,7),true,(85679/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(85679/250000)⟩, ⟨areaIndex (3,7,9),true,(95371/1000000)⟩, ⟨areaIndex (2,7,9),true,(3703/31250)⟩,
   ⟨areaIndex (2,3,4),false,(356601/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (4,7,9),true,(289173/1000000)⟩, ⟨areaIndex (4,5,9),true,(57071/200000)⟩,
   ⟨areaIndex (3,4,7),true,(74339/250000)⟩, ⟨areaIndex (2,5,9),true,(158609/500000)⟩, ⟨areaIndex (2,4,5),true,(143399/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[64, 39, 107, 121, 113, 21, 75],⟨areaIndex (3,7,8),true,(4939/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[65, 40, 108, 122, 25, 13, 72],⟨areaIndex (5,7,8),true,(123189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[65, 4, 109, 119, 113, 13, 10],⟨areaIndex (4,5,7),true,(74537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[65, 36, 25, 116, 22, 38, 100],⟨areaIndex (1,8,9),true,(23107/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[66, 37, 26, 117, 111, 5, 11],⟨areaIndex (7,8,9),true,(114817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[66, 84, 29, 118, 23, 98],⟨areaIndex (2,3,8),true,(3393/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[67, 85, 30, 119, 121, 97, 16],⟨areaIndex (2,8,9),true,(27269/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[64, 16, 106, 30, 129, 24, 118],⟨areaIndex (0,5,7),true,(114021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[65, 41, 23, 29, 130, 25, 119],⟨areaIndex (0,5,8),true,(79181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[65, 88, 21, 30, 15, 14],⟨areaIndex (2,5,8),false,(86391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[24, 36, 105, 109, 113, 31],⟨areaIndex (1,3,7),true,(116551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[25, 37, 106, 110, 108, 7],⟨areaIndex (1,7,9),true,(24793/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(24793/200000)⟩, ⟨areaIndex (1,3,7),true,(116551/1000000)⟩, ⟨areaIndex (2,5,8),false,(86391/125000)⟩,
   ⟨areaIndex (0,5,8),true,(79181/500000)⟩, ⟨areaIndex (0,5,7),true,(114021/1000000)⟩, ⟨areaIndex (2,8,9),true,(27269/200000)⟩,
   ⟨areaIndex (2,3,8),true,(3393/31250)⟩, ⟨areaIndex (7,8,9),true,(114817/1000000)⟩, ⟨areaIndex (1,8,9),true,(23107/125000)⟩,
   ⟨areaIndex (4,5,7),true,(74537/500000)⟩, ⟨areaIndex (5,7,8),true,(123189/1000000)⟩, ⟨areaIndex (3,7,8),true,(4939/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[66, 85, 8, 27, 79, 76],⟨areaIndex (0,1,8),false,(275767/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[67, 86, 9, 28, 116, 94],⟨areaIndex (3,4,8),true,(102241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[68, 87, 10, 29, 48, 22],⟨areaIndex (4,5,8),true,(103379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[31, 13, 110, 47, 56, 108, 9],⟨areaIndex (2,3,7),true,(174171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[32, 14, 111, 48, 120, 26, 9],⟨areaIndex (2,7,9),true,(62797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[22, 17, 104, 1, 23, 119],⟨areaIndex (1,5,7),true,(6837/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[23, 18, 105, 2, 21, 22],⟨areaIndex (3,4,7),false,(561879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[24, 19, 106, 3, 24],⟨areaIndex (3,5,7),false,(639829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 18, 105, 107, 145, 142, 140],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 19, 106, 108, 112, 99, 96],⟨areaIndex (3,7,9),true,(29507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 48, 21, 8, 125, 11],⟨areaIndex (1,3,8),true,(28643/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 49, 22, 9, 58, 120, 11],⟨areaIndex (1,8,9),true,(51589/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(51589/250000)⟩, ⟨areaIndex (1,3,8),true,(28643/200000)⟩, ⟨areaIndex (3,7,9),true,(29507/250000)⟩,
   ⟨areaIndex (0,1,7),true,(29507/250000)⟩, ⟨areaIndex (3,5,7),false,(639829/1000000)⟩, ⟨areaIndex (3,4,7),false,(561879/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(6837/62500)⟩, ⟨areaIndex (2,7,9),true,(62797/500000)⟩, ⟨areaIndex (2,3,7),true,(174171/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(103379/1000000)⟩, ⟨areaIndex (3,4,8),true,(102241/1000000)⟩, ⟨areaIndex (0,1,8),false,(275767/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[73, 95, 99, 103, 52, 16, 131],⟨areaIndex (0,7,8),true,(24493/250000)⟩⟩, .support 43 ⟨areaIndex (1,4,9), areaIndex (0,1,9), areaIndex (0,4,9), (20164/15625)⟩ [122, 89] ⟨areaIndex (0,4,9),true,(354027/1000000)⟩,
   .regular ⟨.polynomial 44,[121, 25],⟨areaIndex (1,3,4),true,(69863/100000)⟩⟩, .regular ⟨.polynomial 45,[122, 26],⟨areaIndex (1,3,5),true,(69863/100000)⟩⟩,
   .regular ⟨.polynomial 46,[123, 23],⟨areaIndex (1,4,9),true,(714667/1000000)⟩⟩, .regular ⟨.polynomial 47,[114, 28],⟨areaIndex (2,3,5),true,(69863/100000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 58, 19],⟨areaIndex (0,1,3),true,(13979/40000)⟩⟩, .regular ⟨.polynomial 49,[10, 6, 126],⟨areaIndex (0,1,8),true,(309/1000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 139, 20],⟨areaIndex (0,1,9),true,(334993/1000000)⟩⟩, .regular ⟨.polynomial 51,[150, 8, 118],⟨areaIndex (0,2,8),true,(70993/250000)⟩⟩,
   .regular ⟨.polynomial 52,[151, 141, 17],⟨areaIndex (0,2,9),true,(155797/500000)⟩⟩, .regular ⟨.polynomial 0,[148, 26, 114],⟨areaIndex (0,3,5),true,(172181/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(172181/500000)⟩, ⟨areaIndex (0,2,9),true,(155797/500000)⟩, ⟨areaIndex (0,2,8),true,(70993/250000)⟩,
   ⟨areaIndex (0,1,9),true,(334993/1000000)⟩, ⟨areaIndex (0,1,8),true,(309/1000)⟩, ⟨areaIndex (0,1,3),true,(13979/40000)⟩,
   ⟨areaIndex (2,3,5),true,(69863/100000)⟩, ⟨areaIndex (1,4,9),true,(714667/1000000)⟩, ⟨areaIndex (1,3,5),true,(69863/100000)⟩,
   ⟨areaIndex (1,3,4),true,(69863/100000)⟩, ⟨areaIndex (0,4,9),true,(354027/1000000)⟩, ⟨areaIndex (0,7,8),true,(24493/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 2,[90, 12, 109],⟨areaIndex (1,4,8),false,(594949/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 132, 35],⟨areaIndex (1,5,8),true,(325581/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[127, 125, 35],⟨areaIndex (2,4,5),true,(167537/500000)⟩⟩, .regular ⟨.polynomial 55,[127, 32, 112],⟨areaIndex (2,4,9),true,(64469/200000)⟩⟩,
   .regular ⟨.polynomial 56,[127, 23, 60],⟨areaIndex (2,5,9),true,(87453/250000)⟩⟩, .regular ⟨.polynomial 57,[26, 114, 112],⟨areaIndex (4,5,9),true,(289379/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[164, 13, 9, 76, 95],⟨areaIndex (0,1,4),true,(106257/1000000)⟩⟩, .regular ⟨.polynomial 6,[148, 78, 147, 16, 97],⟨areaIndex (1,2,3),true,(102667/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 139, 21, 143, 7],⟨areaIndex (1,3,7),true,(131593/1000000)⟩⟩, .regular ⟨.polynomial 8,[144, 21, 16, 140, 8],⟨areaIndex (1,7,9),true,(14397/100000)⟩⟩,
   .regular ⟨.polynomial 60,[2, 127, 19, 137, 49],⟨areaIndex (1,3,9),true,(104487/1000000)⟩⟩, .regular ⟨.polynomial 61,[20, 46, 2, 33, 28],⟨areaIndex (1,3,8),true,(73383/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(73383/500000)⟩, ⟨areaIndex (1,3,9),true,(104487/1000000)⟩, ⟨areaIndex (1,7,9),true,(14397/100000)⟩,
   ⟨areaIndex (1,3,7),true,(131593/1000000)⟩, ⟨areaIndex (1,2,3),true,(102667/1000000)⟩, ⟨areaIndex (0,1,4),true,(106257/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(289379/1000000)⟩, ⟨areaIndex (2,5,9),true,(87453/250000)⟩, ⟨areaIndex (2,4,9),true,(64469/200000)⟩,
   ⟨areaIndex (2,4,5),true,(167537/500000)⟩, ⟨areaIndex (1,5,8),true,(325581/1000000)⟩, ⟨areaIndex (1,4,8),false,(594949/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[18, 47, 32, 127, 28],⟨areaIndex (2,3,8),true,(133173/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 7, 160, 20, 109],⟨areaIndex (1,4,5),true,(110451/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 123, 65, 131, 104],⟨areaIndex (3,4,8),true,(51361/500000)⟩⟩, .regular ⟨.polynomial 15,[57, 51, 23, 138, 56],⟨areaIndex (1,5,7),true,(109867/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[67, 123, 14, 125, 65],⟨areaIndex (4,5,8),true,(22327/200000)⟩⟩, .regular ⟨.polynomial 63,[3, 160, 11, 32, 24, 45, 106],⟨areaIndex (0,4,7),true,(32711/250000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 161, 132, 171, 145, 46, 104],⟨areaIndex (0,3,7),true,(117661/1000000)⟩⟩, .regular ⟨.polynomial 20,[133, 21, 14, 168, 146, 46, 60],⟨areaIndex (0,8,9),true,(139457/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[155, 0, 151, 30, 71, 163, 120],⟨areaIndex (4,7,8),true,(1799/15625)⟩⟩, .regular ⟨.polynomial 64,[72, 35, 130, 12, 28, 56, 38],⟨areaIndex (1,8,9),true,(52041/250000)⟩⟩,
   .regular ⟨.polynomial 25,[27, 5, 22, 73, 180, 7, 114],⟨areaIndex (0,4,8),true,(149617/1000000)⟩⟩, .regular ⟨.polynomial 27,[31, 166, 23, 13, 181, 37, 127],⟨areaIndex (5,7,9),true,(80489/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(80489/500000)⟩, ⟨areaIndex (0,4,8),true,(149617/1000000)⟩, ⟨areaIndex (1,8,9),true,(52041/250000)⟩,
   ⟨areaIndex (4,7,8),true,(1799/15625)⟩, ⟨areaIndex (0,8,9),true,(139457/1000000)⟩, ⟨areaIndex (0,3,7),true,(117661/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(32711/250000)⟩, ⟨areaIndex (4,5,8),true,(22327/200000)⟩, ⟨areaIndex (1,5,7),true,(109867/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(51361/500000)⟩, ⟨areaIndex (1,4,5),true,(110451/1000000)⟩, ⟨areaIndex (2,3,8),true,(133173/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 65,[1, 4, 133],⟨areaIndex (0,4,9),true,(191037/500000)⟩⟩, .regular ⟨.polynomial 31,[117, 13, 140],⟨areaIndex (1,5,8),false,(150081/200000)⟩⟩,
   .regular ⟨.polynomial 32,[161, 157, 5],⟨areaIndex (1,4,8),true,(18821/62500)⟩⟩, .regular ⟨.polynomial 33,[117, 5, 136],⟨areaIndex (1,4,8),false,(593141/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 118, 137],⟨areaIndex (1,8,9),false,(500169/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 160, 63],⟨areaIndex (1,5,8),true,(40757/125000)⟩⟩,
   .regular ⟨.polynomial 66,[17, 154, 15],⟨areaIndex (2,3,4),true,(65779/200000)⟩⟩, .regular ⟨.polynomial 37,[16, 66, 10],⟨areaIndex (3,4,7),true,(158319/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 141, 139],⟨areaIndex (4,5,9),true,(59527/200000)⟩⟩, .regular ⟨.polynomial 39,[12, 142, 64],⟨areaIndex (4,7,9),true,(322953/1000000)⟩⟩,
   .support 67 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [38, 6] ⟨areaIndex (0,1,4),true,(1623/12500)⟩, .regular ⟨.polynomial 40,[27],⟨areaIndex (1,2,5),true,(102667/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(102667/1000000)⟩, ⟨areaIndex (0,1,4),true,(1623/12500)⟩, ⟨areaIndex (4,7,9),true,(322953/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(59527/200000)⟩, ⟨areaIndex (3,4,7),true,(158319/500000)⟩, ⟨areaIndex (2,3,4),true,(65779/200000)⟩,
   ⟨areaIndex (1,5,8),true,(40757/125000)⟩, ⟨areaIndex (1,8,9),false,(500169/1000000)⟩, ⟨areaIndex (1,4,8),false,(593141/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(18821/62500)⟩, ⟨areaIndex (1,5,8),false,(150081/200000)⟩, ⟨areaIndex (0,4,9),true,(191037/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[42],⟨areaIndex (3,4,5),false,(30137/100000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (2,4,5),false,(134221/200000)⟩⟩,
   .regular ⟨.polynomial 42,[35],⟨areaIndex (2,3,4),false,(332463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[62, 170, 50, 54, 141, 122],⟨areaIndex (0,5,7),false,(541351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[63, 171, 51, 55, 41, 180, 69],⟨areaIndex (2,7,9),true,(27827/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[141, 31, 184, 56, 41, 49, 155],⟨areaIndex (3,5,7),true,(11113/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[142, 32, 185, 57, 191, 30, 153],⟨areaIndex (3,7,8),true,(100909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[143, 33, 186, 58, 70, 13, 150],⟨areaIndex (5,7,8),true,(14217/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[143, 3, 187, 197, 191, 41, 11],⟨areaIndex (4,5,7),true,(39467/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[143, 30, 22, 194, 188, 59, 11],⟨areaIndex (7,8,9),true,(24521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[139, 14, 181, 37, 204, 46, 193],⟨areaIndex (0,5,7),true,(119139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[140, 32, 20, 35, 205, 47, 194],⟨areaIndex (0,5,8),true,(4441/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4441/25000)⟩, ⟨areaIndex (0,5,7),true,(119139/1000000)⟩, ⟨areaIndex (7,8,9),true,(24521/200000)⟩,
   ⟨areaIndex (4,5,7),true,(39467/250000)⟩, ⟨areaIndex (5,7,8),true,(14217/100000)⟩, ⟨areaIndex (3,7,8),true,(100909/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(11113/31250)⟩, ⟨areaIndex (2,7,9),true,(27827/200000)⟩, ⟨areaIndex (0,5,7),false,(541351/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(332463/500000)⟩, ⟨areaIndex (2,4,5),false,(134221/200000)⟩, ⟨areaIndex (3,4,5),false,(30137/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[140, 163, 18, 36, 12, 89],⟨areaIndex (2,5,8),false,(677731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[21, 28, 180, 184, 58, 37],⟨areaIndex (1,3,7),true,(132551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[22, 29, 181, 185, 57, 28],⟨areaIndex (1,7,9),true,(36173/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[141, 160, 29, 24, 154, 151],⟨areaIndex (0,1,8),false,(109931/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[142, 161, 30, 25, 61, 169],⟨areaIndex (3,4,8),true,(103967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[143, 162, 31, 26, 39, 20],⟨areaIndex (4,5,8),true,(111707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 10, 185, 38, 46, 60, 41],⟨areaIndex (2,3,7),true,(2828/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[96, 13, 178, 0, 19, 63],⟨areaIndex (1,5,7),true,(6993/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[97, 14, 179, 1, 97],⟨areaIndex (3,5,7),false,(39563/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 12, 180, 182, 18, 20],⟨areaIndex (3,4,7),false,(261201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 13, 181, 183, 185, 175, 172],⟨areaIndex (3,7,9),true,(4751/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 15, 180, 182, 220, 217, 63],⟨areaIndex (0,1,7),true,(1533/12500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1533/12500)⟩, ⟨areaIndex (3,7,9),true,(4751/40000)⟩, ⟨areaIndex (3,4,7),false,(261201/500000)⟩,
   ⟨areaIndex (3,5,7),false,(39563/62500)⟩, ⟨areaIndex (1,5,7),true,(6993/62500)⟩, ⟨areaIndex (2,3,7),true,(2828/15625)⟩,
   ⟨areaIndex (4,5,8),true,(111707/1000000)⟩, ⟨areaIndex (3,4,8),true,(103967/1000000)⟩, ⟨areaIndex (0,1,8),false,(109931/200000)⟩,
   ⟨areaIndex (1,7,9),true,(36173/250000)⟩, ⟨areaIndex (1,3,7),true,(132551/1000000)⟩, ⟨areaIndex (2,5,8),false,(677731/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 39, 17, 7, 69, 10],⟨areaIndex (1,3,8),true,(161329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[3, 40, 18, 8, 50, 68, 10],⟨areaIndex (1,8,9),true,(14397/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 41, 19, 9, 189, 58, 21],⟨areaIndex (2,8,9),true,(73241/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 19, 20, 178, 160, 23],⟨areaIndex (0,5,8),false,(34503/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[148, 171, 173, 10, 46, 17, 207],⟨areaIndex (0,7,8),true,(101357/1000000)⟩⟩, .regular ⟨.polynomial 44,[196, 22],⟨areaIndex (1,3,4),true,(700759/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[197, 23],⟨areaIndex (1,3,5),true,(700759/1000000)⟩⟩, .regular ⟨.polynomial 46,[198, 21],⟨areaIndex (1,4,9),true,(144491/200000)⟩⟩,
   .regular ⟨.polynomial 47,[189, 25],⟨areaIndex (2,3,5),true,(700759/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 50, 19],⟨areaIndex (0,1,3),true,(93213/250000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 5, 201],⟨areaIndex (0,1,8),true,(316997/1000000)⟩⟩, .regular ⟨.polynomial 52,[224, 214, 30],⟨areaIndex (0,2,9),true,(65027/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(65027/200000)⟩, ⟨areaIndex (0,1,8),true,(316997/1000000)⟩, ⟨areaIndex (0,1,3),true,(93213/250000)⟩,
   ⟨areaIndex (2,3,5),true,(700759/1000000)⟩, ⟨areaIndex (1,4,9),true,(144491/200000)⟩, ⟨areaIndex (1,3,5),true,(700759/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(700759/1000000)⟩, ⟨areaIndex (0,7,8),true,(101357/1000000)⟩, ⟨areaIndex (0,5,8),false,(34503/50000)⟩,
   ⟨areaIndex (2,8,9),true,(73241/500000)⟩, ⟨areaIndex (1,8,9),true,(14397/62500)⟩, ⟨areaIndex (1,3,8),true,(161329/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[221, 24, 187],⟨areaIndex (0,3,5),true,(9091/25000)⟩⟩, .regular ⟨.polynomial 2,[163, 11, 182],⟨areaIndex (1,4,8),false,(570953/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 205, 30],⟨areaIndex (1,5,8),true,(173529/500000)⟩⟩, .regular ⟨.polynomial 68,[19, 24, 51],⟨areaIndex (1,5,9),true,(208779/500000)⟩⟩,
   .regular ⟨.polynomial 54,[201, 199, 31],⟨areaIndex (2,4,5),true,(85967/250000)⟩⟩, .regular ⟨.polynomial 55,[201, 14, 186],⟨areaIndex (2,4,9),true,(166241/500000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 187, 185],⟨areaIndex (4,5,9),true,(297707/1000000)⟩⟩, .regular ⟨.polynomial 6,[220, 68, 219, 13, 169],⟨areaIndex (1,2,3),true,(10547/100000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 211, 19, 215, 6],⟨areaIndex (1,3,7),true,(140421/1000000)⟩⟩, .regular ⟨.polynomial 8,[216, 19, 13, 212, 7],⟨areaIndex (1,7,9),true,(77599/500000)⟩⟩,
   .regular ⟨.polynomial 60,[2, 199, 16, 209, 43],⟨areaIndex (1,3,9),true,(112763/1000000)⟩⟩, .regular ⟨.polynomial 61,[17, 40, 2, 30, 25],⟨areaIndex (1,3,8),true,(163307/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(163307/1000000)⟩, ⟨areaIndex (1,3,9),true,(112763/1000000)⟩, ⟨areaIndex (1,7,9),true,(77599/500000)⟩,
   ⟨areaIndex (1,3,7),true,(140421/1000000)⟩, ⟨areaIndex (1,2,3),true,(10547/100000)⟩, ⟨areaIndex (4,5,9),true,(297707/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(166241/500000)⟩, ⟨areaIndex (2,4,5),true,(85967/250000)⟩, ⟨areaIndex (1,5,9),true,(208779/500000)⟩,
   ⟨areaIndex (1,5,8),true,(173529/500000)⟩, ⟨areaIndex (1,4,8),false,(570953/1000000)⟩, ⟨areaIndex (0,3,5),true,(9091/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 62,[15, 41, 29, 199, 27],⟨areaIndex (2,3,8),true,(1383/10000)⟩⟩, .regular ⟨.polynomial 13,[50, 6, 232, 17, 181],⟨areaIndex (1,4,5),true,(1879/15625)⟩⟩,
   .regular ⟨.polynomial 14,[20, 195, 59, 203, 176],⟨areaIndex (3,4,8),true,(26047/250000)⟩⟩, .regular ⟨.polynomial 15,[51, 45, 20, 210, 128],⟨areaIndex (1,5,7),true,(56053/500000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 195, 13, 197, 59],⟨areaIndex (4,5,8),true,(120523/1000000)⟩⟩, .regular ⟨.polynomial 63,[3, 232, 10, 29, 21, 42, 178],⟨areaIndex (0,4,7),true,(27801/200000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 233, 204, 243, 217, 43, 176],⟨areaIndex (0,3,7),true,(59221/500000)⟩⟩, .regular ⟨.polynomial 69,[205, 20, 15, 240, 8, 43, 183],⟨areaIndex (0,8,9),true,(4649/31250)⟩⟩,
   .regular ⟨.polynomial 21,[227, 0, 223, 67, 65, 235, 192],⟨areaIndex (4,7,8),true,(15299/125000)⟩⟩, .regular ⟨.polynomial 64,[66, 34, 202, 12, 25, 50, 35],⟨areaIndex (1,8,9),true,(233017/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 5, 21, 67, 252, 7, 186],⟨areaIndex (0,4,8),true,(165761/1000000)⟩⟩, .regular ⟨.polynomial 27,[28, 238, 22, 13, 253, 36, 199],⟨areaIndex (5,7,9),true,(170117/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(170117/1000000)⟩, ⟨areaIndex (0,4,8),true,(165761/1000000)⟩, ⟨areaIndex (1,8,9),true,(233017/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(15299/125000)⟩, ⟨areaIndex (0,8,9),true,(4649/31250)⟩, ⟨areaIndex (0,3,7),true,(59221/500000)⟩,
   ⟨areaIndex (0,4,7),true,(27801/200000)⟩, ⟨areaIndex (4,5,8),true,(120523/1000000)⟩, ⟨areaIndex (1,5,7),true,(56053/500000)⟩,
   ⟨areaIndex (3,4,8),true,(26047/250000)⟩, ⟨areaIndex (1,4,5),true,(1879/15625)⟩, ⟨areaIndex (2,3,8),true,(1383/10000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 65,[1, 4, 205],⟨areaIndex (0,4,9),true,(407529/1000000)⟩⟩, .regular ⟨.polynomial 31,[189, 13, 212],⟨areaIndex (1,5,8),false,(91733/125000)⟩⟩,
   .regular ⟨.polynomial 32,[233, 229, 5],⟨areaIndex (1,4,8),true,(38549/125000)⟩⟩, .regular ⟨.polynomial 33,[189, 5, 208],⟨areaIndex (1,4,8),false,(17759/31250)⟩⟩,
   .regular ⟨.polynomial 33,[1, 190, 209],⟨areaIndex (1,8,9),false,(492913/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 232, 57],⟨areaIndex (1,5,8),true,(86819/250000)⟩⟩,
   .regular ⟨.polynomial 66,[17, 226, 15],⟨areaIndex (2,3,4),true,(5242/15625)⟩⟩, .regular ⟨.polynomial 37,[16, 60, 10],⟨areaIndex (3,4,7),true,(327489/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 213, 211],⟨areaIndex (4,5,9),true,(306523/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 214, 59],⟨areaIndex (4,7,9),true,(337997/1000000)⟩⟩,
   .support 67 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 6] ⟨areaIndex (0,1,4),true,(140901/1000000)⟩, .regular ⟨.polynomial 40,[27],⟨areaIndex (1,2,5),true,(10547/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(10547/100000)⟩, ⟨areaIndex (0,1,4),true,(140901/1000000)⟩, ⟨areaIndex (4,7,9),true,(337997/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(306523/1000000)⟩, ⟨areaIndex (3,4,7),true,(327489/1000000)⟩, ⟨areaIndex (2,3,4),true,(5242/15625)⟩,
   ⟨areaIndex (1,5,8),true,(86819/250000)⟩, ⟨areaIndex (1,8,9),false,(492913/1000000)⟩, ⟨areaIndex (1,4,8),false,(17759/31250)⟩,
   ⟨areaIndex (1,4,8),true,(38549/125000)⟩, ⟨areaIndex (1,5,8),false,(91733/125000)⟩, ⟨areaIndex (0,4,9),true,(407529/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[39],⟨areaIndex (3,4,5),false,(299241/1000000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (2,4,5),false,(10383/15625)⟩⟩,
   .regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(164033/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[59, 242, 46, 51, 213, 47],⟨areaIndex (0,5,7),false,(107391/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[60, 243, 47, 52, 40, 252, 49],⟨areaIndex (2,7,9),true,(144209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[213, 31, 256, 53, 40, 46, 227],⟨areaIndex (3,5,7),true,(361823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[214, 32, 257, 54, 263, 30, 225],⟨areaIndex (3,7,8),true,(51671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[215, 33, 258, 55, 67, 13, 222],⟨areaIndex (5,7,8),true,(30237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[215, 3, 259, 269, 263, 39, 11],⟨areaIndex (4,5,7),true,(32087/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[215, 30, 22, 266, 260, 58, 11],⟨areaIndex (7,8,9),true,(999/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[211, 14, 253, 37, 276, 45, 265],⟨areaIndex (0,5,7),true,(15143/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[212, 32, 20, 35, 277, 46, 266],⟨areaIndex (0,5,8),true,(186327/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(186327/1000000)⟩, ⟨areaIndex (0,5,7),true,(15143/125000)⟩, ⟨areaIndex (7,8,9),true,(999/8000)⟩,
   ⟨areaIndex (4,5,7),true,(32087/200000)⟩, ⟨areaIndex (5,7,8),true,(30237/200000)⟩, ⟨areaIndex (3,7,8),true,(51671/500000)⟩,
   ⟨areaIndex (3,5,7),true,(361823/1000000)⟩, ⟨areaIndex (2,7,9),true,(144209/1000000)⟩, ⟨areaIndex (0,5,7),false,(107391/200000)⟩,
   ⟨areaIndex (2,3,4),false,(164033/250000)⟩, ⟨areaIndex (2,4,5),false,(10383/15625)⟩, ⟨areaIndex (3,4,5),false,(299241/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[212, 235, 18, 36, 12, 161],⟨areaIndex (2,5,8),false,(165579/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[21, 28, 252, 256, 55, 37],⟨areaIndex (1,3,7),true,(141403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[22, 29, 253, 257, 54, 28],⟨areaIndex (1,7,9),true,(78181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[213, 232, 29, 24, 226, 223],⟨areaIndex (0,1,8),false,(547651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[214, 233, 30, 25, 58, 241],⟨areaIndex (3,4,8),true,(52471/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 9, 256, 37, 45, 56, 40],⟨areaIndex (2,3,7),true,(46481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[28, 10, 257, 38, 43, 240, 237],⟨areaIndex (3,7,9),true,(60321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[168, 13, 250, 1, 19, 60],⟨areaIndex (1,5,7),true,(113927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[169, 14, 251, 2, 169],⟨areaIndex (3,5,7),false,(157019/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 12, 252, 254, 18, 20],⟨areaIndex (3,4,7),false,(257179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 251, 253, 291, 288, 59],⟨areaIndex (0,1,7),true,(31113/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 38, 16, 6, 65, 9],⟨areaIndex (1,3,8),true,(84821/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(84821/500000)⟩, ⟨areaIndex (0,1,7),true,(31113/250000)⟩, ⟨areaIndex (3,4,7),false,(257179/500000)⟩,
   ⟨areaIndex (3,5,7),false,(157019/250000)⟩, ⟨areaIndex (1,5,7),true,(113927/1000000)⟩, ⟨areaIndex (3,7,9),true,(60321/500000)⟩,
   ⟨areaIndex (2,3,7),true,(46481/250000)⟩, ⟨areaIndex (3,4,8),true,(52471/500000)⟩, ⟨areaIndex (0,1,8),false,(547651/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(78181/500000)⟩, ⟨areaIndex (1,3,7),true,(141403/1000000)⟩, ⟨areaIndex (2,5,8),false,(165579/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 39, 17, 7, 49, 64, 9],⟨areaIndex (1,8,9),true,(122077/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 40, 18, 8, 260, 55, 20],⟨areaIndex (2,8,9),true,(151563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[5, 18, 19, 249, 231, 22],⟨areaIndex (0,5,8),false,(684507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[219, 242, 244, 46, 45, 16, 278],⟨areaIndex (0,7,8),true,(20537/200000)⟩⟩,
   .regular ⟨.polynomial 44,[267, 21],⟨areaIndex (1,3,4),true,(87899/125000)⟩⟩, .regular ⟨.polynomial 45,[268, 22],⟨areaIndex (1,3,5),true,(87899/125000)⟩⟩,
   .regular ⟨.polynomial 46,[269, 20],⟨areaIndex (1,4,9),true,(28989/40000)⟩⟩, .regular ⟨.polynomial 47,[260, 24],⟨areaIndex (2,3,5),true,(87899/125000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 49, 18],⟨areaIndex (0,1,3),true,(384297/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 5, 272],⟨areaIndex (0,1,8),true,(320137/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[295, 285, 29],⟨areaIndex (0,2,9),true,(330209/1000000)⟩⟩, .regular ⟨.polynomial 0,[292, 23, 258],⟨areaIndex (0,3,5),true,(372327/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(372327/1000000)⟩, ⟨areaIndex (0,2,9),true,(330209/1000000)⟩, ⟨areaIndex (0,1,8),true,(320137/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(384297/1000000)⟩, ⟨areaIndex (2,3,5),true,(87899/125000)⟩, ⟨areaIndex (1,4,9),true,(28989/40000)⟩,
   ⟨areaIndex (1,3,5),true,(87899/125000)⟩, ⟨areaIndex (1,3,4),true,(87899/125000)⟩, ⟨areaIndex (0,7,8),true,(20537/200000)⟩,
   ⟨areaIndex (0,5,8),false,(684507/1000000)⟩, ⟨areaIndex (2,8,9),true,(151563/1000000)⟩, ⟨areaIndex (1,8,9),true,(122077/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 2,[234, 11, 253],⟨areaIndex (1,4,8),false,(557151/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 276, 29],⟨areaIndex (1,5,8),true,(11191/31250)⟩⟩,
   .regular ⟨.polynomial 68,[18, 23, 50],⟨areaIndex (1,5,9),true,(220203/500000)⟩⟩, .regular ⟨.polynomial 54,[272, 270, 30],⟨areaIndex (2,4,5),true,(69287/200000)⟩⟩,
   .regular ⟨.polynomial 6,[289, 65, 288, 11, 238],⟨areaIndex (1,2,3),true,(21661/200000)⟩⟩, .regular ⟨.polynomial 59,[12, 280, 17, 284, 4],⟨areaIndex (1,3,7),true,(72847/500000)⟩⟩,
   .regular ⟨.polynomial 8,[285, 17, 11, 281, 5],⟨areaIndex (1,7,9),true,(6469/40000)⟩⟩, .regular ⟨.polynomial 60,[2, 268, 14, 278, 40],⟨areaIndex (1,3,9),true,(115021/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 37, 2, 27, 22],⟨areaIndex (1,3,8),true,(85503/500000)⟩⟩, .regular ⟨.polynomial 62,[13, 38, 27, 268, 24],⟨areaIndex (2,3,8),true,(143231/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 49, 301, 15, 250],⟨areaIndex (1,4,5),true,(125649/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 264, 56, 272, 245],⟨areaIndex (3,4,8),true,(26299/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26299/250000)⟩, ⟨areaIndex (1,4,5),true,(125649/1000000)⟩, ⟨areaIndex (2,3,8),true,(143231/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(85503/500000)⟩, ⟨areaIndex (1,3,9),true,(115021/1000000)⟩, ⟨areaIndex (1,7,9),true,(6469/40000)⟩,
   ⟨areaIndex (1,3,7),true,(72847/500000)⟩, ⟨areaIndex (1,2,3),true,(21661/200000)⟩, ⟨areaIndex (2,4,5),true,(69287/200000)⟩,
   ⟨areaIndex (1,5,9),true,(220203/500000)⟩, ⟨areaIndex (1,5,8),true,(11191/31250)⟩, ⟨areaIndex (1,4,8),false,(557151/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 15,[48, 42, 18, 279, 197],⟨areaIndex (1,5,7),true,(1784/15625)⟩⟩, .regular ⟨.polynomial 16,[58, 264, 11, 266, 56],⟨areaIndex (4,5,8),true,(15719/125000)⟩⟩,
   .regular ⟨.polynomial 63,[3, 301, 53, 27, 19, 39, 247],⟨areaIndex (0,4,7),true,(71509/500000)⟩⟩, .regular ⟨.polynomial 19,[19, 302, 273, 312, 286, 40, 245],⟨areaIndex (0,3,7),true,(2973/25000)⟩⟩,
   .regular ⟨.polynomial 69,[274, 18, 13, 309, 8, 40, 252],⟨areaIndex (0,8,9),true,(153213/1000000)⟩⟩, .regular ⟨.polynomial 21,[296, 0, 292, 64, 62, 304, 261],⟨areaIndex (4,7,8),true,(63929/500000)⟩⟩,
   .regular ⟨.polynomial 64,[63, 35, 271, 12, 23, 47, 32],⟨areaIndex (1,8,9),true,(244283/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 5, 19, 64, 321, 7, 255],⟨areaIndex (0,4,8),true,(21831/125000)⟩⟩,
   .regular ⟨.polynomial 70,[15, 48, 24, 295, 56, 49, 256],⟨areaIndex (2,7,8),true,(9359/100000)⟩⟩, .regular ⟨.polynomial 27,[27, 308, 21, 14, 323, 38, 269],⟨areaIndex (5,7,9),true,(7019/40000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 5, 275],⟨areaIndex (0,4,9),true,(420861/1000000)⟩⟩, .regular ⟨.polynomial 31,[259, 14, 282],⟨areaIndex (1,5,8),false,(145233/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(145233/200000)⟩, ⟨areaIndex (0,4,9),true,(420861/1000000)⟩, ⟨areaIndex (5,7,9),true,(7019/40000)⟩,
   ⟨areaIndex (2,7,8),true,(9359/100000)⟩, ⟨areaIndex (0,4,8),true,(21831/125000)⟩, ⟨areaIndex (1,8,9),true,(244283/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(63929/500000)⟩, ⟨areaIndex (0,8,9),true,(153213/1000000)⟩, ⟨areaIndex (0,3,7),true,(2973/25000)⟩,
   ⟨areaIndex (0,4,7),true,(71509/500000)⟩, ⟨areaIndex (4,5,8),true,(15719/125000)⟩, ⟨areaIndex (1,5,7),true,(1784/15625)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[303, 299, 6],⟨areaIndex (1,4,8),true,(156929/500000)⟩⟩, .regular ⟨.polynomial 33,[259, 6, 278],⟨areaIndex (1,4,8),false,(278511/500000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 260, 279],⟨areaIndex (1,8,9),false,(487447/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 302, 55],⟨areaIndex (1,5,8),true,(358361/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 296, 16],⟨areaIndex (2,3,4),true,(341427/1000000)⟩⟩, .regular ⟨.polynomial 36,[296, 60, 7],⟨areaIndex (2,5,9),true,(103171/250000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 59, 12],⟨areaIndex (3,4,7),true,(84099/250000)⟩⟩, .regular ⟨.polynomial 38,[17, 284, 282],⟨areaIndex (4,5,9),true,(38969/125000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 285, 58],⟨areaIndex (4,7,9),true,(345733/1000000)⟩⟩, .support 67 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 7] ⟨areaIndex (0,1,4),true,(72911/500000)⟩,
   .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(21661/200000)⟩⟩, .regular ⟨.polynomial 41,[39],⟨areaIndex (3,4,5),false,(37101/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(37101/125000)⟩, ⟨areaIndex (1,2,5),true,(21661/200000)⟩, ⟨areaIndex (0,1,4),true,(72911/500000)⟩,
   ⟨areaIndex (4,7,9),true,(345733/1000000)⟩, ⟨areaIndex (4,5,9),true,(38969/125000)⟩, ⟨areaIndex (3,4,7),true,(84099/250000)⟩,
   ⟨areaIndex (2,5,9),true,(103171/250000)⟩, ⟨areaIndex (2,3,4),true,(341427/1000000)⟩, ⟨areaIndex (1,5,8),true,(358361/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(487447/1000000)⟩, ⟨areaIndex (1,4,8),false,(278511/500000)⟩, ⟨areaIndex (1,4,8),true,(156929/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(658573/1000000)⟩⟩, .regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(130713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[58, 313, 46, 51, 284, 47],⟨areaIndex (0,5,7),false,(133087/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[59, 314, 47, 52, 40, 323, 49],⟨areaIndex (2,7,9),true,(14659/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[284, 33, 327, 53, 40, 46, 298],⟨areaIndex (3,5,7),true,(365277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[285, 34, 328, 54, 334, 32, 296],⟨areaIndex (3,7,8),true,(4179/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[286, 35, 329, 55, 66, 14, 293],⟨areaIndex (5,7,8),true,(19489/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[286, 3, 330, 340, 334, 39, 11],⟨areaIndex (4,5,7),true,(5049/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[286, 32, 24, 337, 331, 61, 11],⟨areaIndex (7,8,9),true,(126377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[282, 14, 324, 39, 347, 45, 336],⟨areaIndex (0,5,7),true,(122047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[283, 34, 21, 37, 348, 46, 337],⟨areaIndex (0,5,8),true,(19103/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[283, 306, 19, 38, 12, 232],⟨areaIndex (2,5,8),false,(327499/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(327499/500000)⟩, ⟨areaIndex (0,5,8),true,(19103/100000)⟩, ⟨areaIndex (0,5,7),true,(122047/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(126377/1000000)⟩, ⟨areaIndex (4,5,7),true,(5049/31250)⟩, ⟨areaIndex (5,7,8),true,(19489/125000)⟩,
   ⟨areaIndex (3,7,8),true,(4179/40000)⟩, ⟨areaIndex (3,5,7),true,(365277/1000000)⟩, ⟨areaIndex (2,7,9),true,(14659/100000)⟩,
   ⟨areaIndex (0,5,7),false,(133087/250000)⟩, ⟨areaIndex (2,3,4),false,(130713/200000)⟩, ⟨areaIndex (2,4,5),false,(658573/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[22, 30, 323, 327, 55, 39],⟨areaIndex (1,3,7),true,(29191/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[23, 31, 324, 328, 54, 30],⟨areaIndex (1,7,9),true,(20223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[284, 303, 31, 25, 297, 294],⟨areaIndex (0,1,8),false,(273371/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[285, 304, 32, 26, 58, 312],⟨areaIndex (3,4,8),true,(26441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 9, 327, 39, 47, 56, 42],⟨areaIndex (2,3,7),true,(189983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[29, 10, 328, 40, 45, 311, 308],⟨areaIndex (3,7,9),true,(121549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[239, 13, 321, 1, 19, 60],⟨areaIndex (1,5,7),true,(2893/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[240, 14, 322, 2, 240],⟨areaIndex (3,5,7),false,(624017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 12, 323, 325, 18, 20],⟨areaIndex (3,4,7),false,(510893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 36, 324, 362, 359, 59],⟨areaIndex (0,1,7),true,(501/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 40, 16, 6, 65, 9],⟨areaIndex (1,3,8),true,(87007/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 41, 17, 7, 51, 64, 9],⟨areaIndex (1,8,9),true,(249383/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(249383/1000000)⟩, ⟨areaIndex (1,3,8),true,(87007/500000)⟩, ⟨areaIndex (0,1,7),true,(501/4000)⟩,
   ⟨areaIndex (3,4,7),false,(510893/1000000)⟩, ⟨areaIndex (3,5,7),false,(624017/1000000)⟩, ⟨areaIndex (1,5,7),true,(2893/25000)⟩,
   ⟨areaIndex (3,7,9),true,(121549/1000000)⟩, ⟨areaIndex (2,3,7),true,(189983/1000000)⟩, ⟨areaIndex (3,4,8),true,(26441/250000)⟩,
   ⟨areaIndex (0,1,8),false,(273371/500000)⟩, ⟨areaIndex (1,7,9),true,(20223/125000)⟩, ⟨areaIndex (1,3,7),true,(29191/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[4, 17, 18, 319, 301, 21],⟨areaIndex (0,5,8),false,(13619/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 18, 19, 320, 332, 31, 21],⟨areaIndex (2,8,9),true,(154509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[290, 313, 315, 48, 47, 16, 349],⟨areaIndex (0,7,8),true,(103327/1000000)⟩⟩, .regular ⟨.polynomial 44,[338, 21],⟨areaIndex (1,3,4),true,(28173/40000)⟩⟩,
   .regular ⟨.polynomial 45,[339, 22],⟨areaIndex (1,3,5),true,(28173/40000)⟩⟩, .regular ⟨.polynomial 46,[340, 20],⟨areaIndex (1,4,9),true,(726227/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[45, 24],⟨areaIndex (2,3,5),true,(140983/200000)⟩⟩, .regular ⟨.polynomial 48,[9, 51, 18],⟨areaIndex (0,1,3),true,(3121/8000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 5, 343],⟨areaIndex (0,1,8),true,(321577/1000000)⟩⟩, .regular ⟨.polynomial 52,[366, 356, 29],⟨areaIndex (0,2,9),true,(33259/100000)⟩⟩,
   .regular ⟨.polynomial 0,[363, 23, 329],⟨areaIndex (0,3,5),true,(37703/100000)⟩⟩, .regular ⟨.polynomial 2,[305, 11, 324],⟨areaIndex (1,4,8),false,(275961/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(275961/500000)⟩, ⟨areaIndex (0,3,5),true,(37703/100000)⟩, ⟨areaIndex (0,2,9),true,(33259/100000)⟩,
   ⟨areaIndex (0,1,8),true,(321577/1000000)⟩, ⟨areaIndex (0,1,3),true,(3121/8000)⟩, ⟨areaIndex (2,3,5),true,(140983/200000)⟩,
   ⟨areaIndex (1,4,9),true,(726227/1000000)⟩, ⟨areaIndex (1,3,5),true,(28173/40000)⟩, ⟨areaIndex (1,3,4),true,(28173/40000)⟩,
   ⟨areaIndex (0,7,8),true,(103327/1000000)⟩, ⟨areaIndex (2,8,9),true,(154509/1000000)⟩, ⟨areaIndex (0,5,8),false,(13619/20000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[17, 347, 29],⟨areaIndex (1,5,8),true,(45579/125000)⟩⟩, .regular ⟨.polynomial 68,[18, 23, 51],⟨areaIndex (1,5,9),true,(452979/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[343, 341, 30],⟨areaIndex (2,4,5),true,(21723/62500)⟩⟩, .regular ⟨.polynomial 6,[360, 67, 359, 11, 309],⟨areaIndex (1,2,3),true,(109127/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 351, 17, 355, 4],⟨areaIndex (1,3,7),true,(148001/1000000)⟩⟩, .regular ⟨.polynomial 8,[356, 17, 11, 352, 5],⟨areaIndex (1,7,9),true,(20549/125000)⟩⟩,
   .regular ⟨.polynomial 60,[2, 339, 14, 349, 40],⟨areaIndex (1,3,9),true,(115751/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 37, 2, 27, 22],⟨areaIndex (1,3,8),true,(174669/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 38, 27, 339, 24],⟨areaIndex (2,3,8),true,(146333/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 49, 372, 15, 321],⟨areaIndex (1,4,5),true,(32097/250000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 335, 57, 343, 316],⟨areaIndex (3,4,8),true,(52941/500000)⟩⟩, .regular ⟨.polynomial 15,[48, 42, 18, 350, 268],⟨areaIndex (1,5,7),true,(28959/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(28959/250000)⟩, ⟨areaIndex (3,4,8),true,(52941/500000)⟩, ⟨areaIndex (1,4,5),true,(32097/250000)⟩,
   ⟨areaIndex (2,3,8),true,(146333/1000000)⟩, ⟨areaIndex (1,3,8),true,(174669/1000000)⟩, ⟨areaIndex (1,3,9),true,(115751/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(20549/125000)⟩, ⟨areaIndex (1,3,7),true,(148001/1000000)⟩, ⟨areaIndex (1,2,3),true,(109127/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(21723/62500)⟩, ⟨areaIndex (1,5,9),true,(452979/1000000)⟩, ⟨areaIndex (1,5,8),true,(45579/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 16,[59, 335, 11, 337, 57],⟨areaIndex (4,5,8),true,(129449/1000000)⟩⟩, .regular ⟨.polynomial 63,[3, 372, 53, 27, 19, 39, 318],⟨areaIndex (0,4,7),true,(2267/15625)⟩⟩,
   .regular ⟨.polynomial 19,[19, 373, 344, 383, 357, 40, 316],⟨areaIndex (0,3,7),true,(119203/1000000)⟩⟩, .regular ⟨.polynomial 69,[345, 18, 13, 380, 8, 40, 323],⟨areaIndex (0,8,9),true,(155487/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[367, 0, 363, 65, 63, 375, 332],⟨areaIndex (4,7,8),true,(130957/1000000)⟩⟩, .regular ⟨.polynomial 64,[64, 35, 342, 12, 23, 47, 32],⟨areaIndex (1,8,9),true,(125061/500000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 5, 19, 65, 392, 7, 326],⟨areaIndex (0,4,8),true,(22557/125000)⟩⟩, .regular ⟨.polynomial 70,[15, 48, 24, 366, 56, 49, 327],⟨areaIndex (2,7,8),true,(47409/500000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 379, 21, 14, 394, 38, 340],⟨areaIndex (5,7,9),true,(177983/1000000)⟩⟩, .regular ⟨.polynomial 65,[2, 5, 346],⟨areaIndex (0,4,9),true,(428943/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[330, 14, 353],⟨areaIndex (1,5,8),false,(361251/500000)⟩⟩, .regular ⟨.polynomial 32,[374, 370, 6],⟨areaIndex (1,4,8),true,(316957/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(316957/1000000)⟩, ⟨areaIndex (1,5,8),false,(361251/500000)⟩, ⟨areaIndex (0,4,9),true,(428943/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(177983/1000000)⟩, ⟨areaIndex (2,7,8),true,(47409/500000)⟩, ⟨areaIndex (0,4,8),true,(22557/125000)⟩,
   ⟨areaIndex (1,8,9),true,(125061/500000)⟩, ⟨areaIndex (4,7,8),true,(130957/1000000)⟩, ⟨areaIndex (0,8,9),true,(155487/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(119203/1000000)⟩, ⟨areaIndex (0,4,7),true,(2267/15625)⟩, ⟨areaIndex (4,5,8),true,(129449/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 33,[330, 6, 349],⟨areaIndex (1,4,8),false,(551183/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 331, 350],⟨areaIndex (1,8,9),false,(121087/250000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 373, 55],⟨areaIndex (1,5,8),true,(91187/250000)⟩⟩, .regular ⟨.polynomial 66,[18, 367, 16],⟨areaIndex (2,3,4),true,(69043/200000)⟩⟩,
   .regular ⟨.polynomial 36,[367, 60, 7],⟨areaIndex (2,5,9),true,(417573/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 59, 12],⟨areaIndex (3,4,7),true,(170657/500000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 355, 353],⟨areaIndex (4,5,9),true,(315449/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 356, 58],⟨areaIndex (4,7,9),true,(175167/500000)⟩⟩,
   .support 67 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 7] ⟨areaIndex (0,1,4),true,(74157/500000)⟩, .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(109127/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[39],⟨areaIndex (3,4,5),false,(59017/200000)⟩⟩, .regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(130957/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(130957/200000)⟩, ⟨areaIndex (3,4,5),false,(59017/200000)⟩, ⟨areaIndex (1,2,5),true,(109127/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(74157/500000)⟩, ⟨areaIndex (4,7,9),true,(175167/500000)⟩, ⟨areaIndex (4,5,9),true,(315449/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(170657/500000)⟩, ⟨areaIndex (2,5,9),true,(417573/1000000)⟩, ⟨areaIndex (2,3,4),true,(69043/200000)⟩,
   ⟨areaIndex (1,5,8),true,(91187/250000)⟩, ⟨areaIndex (1,8,9),false,(121087/250000)⟩, ⟨areaIndex (1,4,8),false,(551183/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(40777/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[58, 384, 46, 51, 355, 48],⟨areaIndex (0,5,7),false,(52959/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[59, 385, 47, 52, 40, 394, 48],⟨areaIndex (2,7,9),true,(36961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[355, 33, 398, 53, 40, 46, 369],⟨areaIndex (3,5,7),true,(367061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[356, 34, 399, 54, 405, 32, 367],⟨areaIndex (3,7,8),true,(52507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[357, 35, 400, 55, 66, 14, 364],⟨areaIndex (5,7,8),true,(39617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[357, 3, 401, 411, 405, 39, 11],⟨areaIndex (4,5,7),true,(162269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[357, 32, 24, 408, 402, 61, 11],⟨areaIndex (7,8,9),true,(127263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[353, 14, 395, 39, 418, 45, 407],⟨areaIndex (0,5,7),true,(15317/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[354, 34, 21, 37, 419, 46, 408],⟨areaIndex (0,5,8),true,(38733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[354, 377, 19, 38, 12, 303],⟨areaIndex (2,5,8),false,(130313/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[22, 30, 394, 398, 55, 39],⟨areaIndex (1,3,7),true,(14831/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(14831/100000)⟩, ⟨areaIndex (2,5,8),false,(130313/200000)⟩, ⟨areaIndex (0,5,8),true,(38733/200000)⟩,
   ⟨areaIndex (0,5,7),true,(15317/125000)⟩, ⟨areaIndex (7,8,9),true,(127263/1000000)⟩, ⟨areaIndex (4,5,7),true,(162269/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(39617/250000)⟩, ⟨areaIndex (3,7,8),true,(52507/500000)⟩, ⟨areaIndex (3,5,7),true,(367061/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(36961/250000)⟩, ⟨areaIndex (0,5,7),false,(52959/100000)⟩, ⟨areaIndex (2,3,4),false,(40777/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[23, 31, 395, 399, 54, 30],⟨areaIndex (1,7,9),true,(164737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[355, 374, 31, 25, 368, 365],⟨areaIndex (0,1,8),false,(546271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[356, 375, 32, 26, 58, 383],⟨areaIndex (3,4,8),true,(26551/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 9, 398, 39, 47, 56, 42],⟨areaIndex (2,3,7),true,(191781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[29, 10, 399, 40, 45, 382, 379],⟨areaIndex (3,7,9),true,(121931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[310, 13, 392, 1, 19, 60],⟨areaIndex (1,5,7),true,(58191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[311, 14, 393, 2, 311],⟨areaIndex (3,5,7),false,(622219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 12, 394, 396, 18, 20],⟨areaIndex (3,4,7),false,(127253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 36, 395, 433, 430, 59],⟨areaIndex (0,1,7),true,(201/1600)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 40, 16, 6, 65, 9],⟨areaIndex (1,3,8),true,(176253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 41, 17, 7, 51, 64, 9],⟨areaIndex (1,8,9),true,(125959/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[4, 17, 18, 390, 372, 21],⟨areaIndex (0,5,8),false,(679199/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(679199/1000000)⟩, ⟨areaIndex (1,8,9),true,(125959/500000)⟩, ⟨areaIndex (1,3,8),true,(176253/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(201/1600)⟩, ⟨areaIndex (3,4,7),false,(127253/250000)⟩, ⟨areaIndex (3,5,7),false,(622219/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(58191/500000)⟩, ⟨areaIndex (3,7,9),true,(121931/1000000)⟩, ⟨areaIndex (2,3,7),true,(191781/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(26551/250000)⟩, ⟨areaIndex (0,1,8),false,(546271/1000000)⟩, ⟨areaIndex (1,7,9),true,(164737/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 18, 19, 391, 403, 31, 21],⟨areaIndex (2,8,9),true,(19497/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[361, 384, 386, 48, 47, 16, 420],⟨areaIndex (0,7,8),true,(103661/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[409, 21],⟨areaIndex (1,3,4),true,(22027/31250)⟩⟩, .regular ⟨.polynomial 45,[410, 22],⟨areaIndex (1,3,5),true,(22027/31250)⟩⟩,
   .regular ⟨.polynomial 46,[411, 20],⟨areaIndex (1,4,9),true,(727113/1000000)⟩⟩, .regular ⟨.polynomial 47,[45, 24],⟨areaIndex (2,3,5),true,(353341/500000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 51, 18],⟨areaIndex (0,1,3),true,(196569/500000)⟩⟩, .regular ⟨.polynomial 49,[10, 5, 414],⟨areaIndex (0,1,8),true,(161143/500000)⟩⟩,
   .regular ⟨.polynomial 52,[437, 427, 29],⟨areaIndex (0,2,9),true,(83461/250000)⟩⟩, .regular ⟨.polynomial 0,[434, 23, 400],⟨areaIndex (0,3,5),true,(75933/200000)⟩⟩,
   .regular ⟨.polynomial 2,[376, 11, 395],⟨areaIndex (1,4,8),false,(549387/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 418, 29],⟨areaIndex (1,5,8),true,(7357/20000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(7357/20000)⟩, ⟨areaIndex (1,4,8),false,(549387/1000000)⟩, ⟨areaIndex (0,3,5),true,(75933/200000)⟩,
   ⟨areaIndex (0,2,9),true,(83461/250000)⟩, ⟨areaIndex (0,1,8),true,(161143/500000)⟩, ⟨areaIndex (0,1,3),true,(196569/500000)⟩,
   ⟨areaIndex (2,3,5),true,(353341/500000)⟩, ⟨areaIndex (1,4,9),true,(727113/1000000)⟩, ⟨areaIndex (1,3,5),true,(22027/31250)⟩,
   ⟨areaIndex (1,3,4),true,(22027/31250)⟩, ⟨areaIndex (0,7,8),true,(103661/1000000)⟩, ⟨areaIndex (2,8,9),true,(19497/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 68,[18, 23, 51],⟨areaIndex (1,5,9),true,(229551/500000)⟩⟩, .regular ⟨.polynomial 54,[414, 412, 30],⟨areaIndex (2,4,5),true,(348269/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[431, 67, 430, 11, 380],⟨areaIndex (1,2,3),true,(109411/1000000)⟩⟩, .regular ⟨.polynomial 59,[12, 422, 17, 426, 4],⟨areaIndex (1,3,7),true,(29831/200000)⟩⟩,
   .regular ⟨.polynomial 8,[427, 17, 11, 423, 5],⟨areaIndex (1,7,9),true,(165729/1000000)⟩⟩, .regular ⟨.polynomial 60,[2, 410, 14, 420, 40],⟨areaIndex (1,3,9),true,(116069/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 37, 2, 27, 22],⟨areaIndex (1,3,8),true,(8827/50000)⟩⟩, .regular ⟨.polynomial 62,[13, 38, 27, 410, 24],⟨areaIndex (2,3,8),true,(147933/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 49, 443, 15, 392],⟨areaIndex (1,4,5),true,(129987/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 406, 57, 414, 387],⟨areaIndex (3,4,8),true,(5313/50000)⟩⟩,
   .regular ⟨.polynomial 15,[48, 42, 18, 421, 339],⟨areaIndex (1,5,7),true,(116437/1000000)⟩⟩, .regular ⟨.polynomial 16,[59, 406, 11, 408, 57],⟨areaIndex (4,5,8),true,(13149/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(13149/100000)⟩, ⟨areaIndex (1,5,7),true,(116437/1000000)⟩, ⟨areaIndex (3,4,8),true,(5313/50000)⟩,
   ⟨areaIndex (1,4,5),true,(129987/1000000)⟩, ⟨areaIndex (2,3,8),true,(147933/1000000)⟩, ⟨areaIndex (1,3,8),true,(8827/50000)⟩,
   ⟨areaIndex (1,3,9),true,(116069/1000000)⟩, ⟨areaIndex (1,7,9),true,(165729/1000000)⟩, ⟨areaIndex (1,3,7),true,(29831/200000)⟩,
   ⟨areaIndex (1,2,3),true,(109411/1000000)⟩, ⟨areaIndex (2,4,5),true,(348269/1000000)⟩, ⟨areaIndex (1,5,9),true,(229551/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 63,[3, 443, 53, 27, 19, 39, 389],⟨areaIndex (0,4,7),true,(18291/125000)⟩⟩, .regular ⟨.polynomial 19,[19, 444, 415, 454, 428, 40, 387],⟨areaIndex (0,3,7),true,(59723/500000)⟩⟩,
   .regular ⟨.polynomial 69,[416, 18, 13, 451, 8, 40, 394],⟨areaIndex (0,8,9),true,(19579/125000)⟩⟩, .regular ⟨.polynomial 21,[438, 0, 434, 65, 63, 446, 403],⟨areaIndex (4,7,8),true,(132771/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[64, 35, 413, 12, 23, 47, 32],⟨areaIndex (1,8,9),true,(253187/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 5, 19, 65, 463, 7, 397],⟨areaIndex (0,4,8),true,(183719/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[15, 48, 24, 437, 56, 49, 398],⟨areaIndex (2,7,8),true,(95457/1000000)⟩⟩, .regular ⟨.polynomial 27,[27, 450, 21, 14, 465, 38, 411],⟨areaIndex (5,7,9),true,(1793/10000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 5, 417],⟨areaIndex (0,4,9),true,(433351/1000000)⟩⟩, .regular ⟨.polynomial 31,[401, 14, 424],⟨areaIndex (1,5,8),false,(720631/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[445, 441, 6],⟨areaIndex (1,4,8),true,(318771/1000000)⟩⟩, .regular ⟨.polynomial 33,[401, 6, 420],⟨areaIndex (1,4,8),false,(274059/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(274059/500000)⟩, ⟨areaIndex (1,4,8),true,(318771/1000000)⟩, ⟨areaIndex (1,5,8),false,(720631/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(433351/1000000)⟩, ⟨areaIndex (5,7,9),true,(1793/10000)⟩, ⟨areaIndex (2,7,8),true,(95457/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(183719/1000000)⟩, ⟨areaIndex (1,8,9),true,(253187/1000000)⟩, ⟨areaIndex (4,7,8),true,(132771/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(19579/125000)⟩, ⟨areaIndex (0,3,7),true,(59723/500000)⟩, ⟨areaIndex (0,4,7),true,(18291/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 33,[1, 402, 421],⟨areaIndex (1,8,9),false,(241267/500000)⟩⟩, .regular ⟨.polynomial 34,[14, 444, 55],⟨areaIndex (1,5,8),true,(73581/200000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 438, 16],⟨areaIndex (2,3,4),true,(347193/1000000)⟩⟩, .regular ⟨.polynomial 36,[438, 60, 7],⟨areaIndex (2,5,9),true,(26259/62500)⟩⟩,
   .regular ⟨.polynomial 37,[18, 59, 12],⟨areaIndex (3,4,7),true,(68809/200000)⟩⟩, .regular ⟨.polynomial 38,[17, 426, 424],⟨areaIndex (4,5,9),true,(31749/100000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 427, 58],⟨areaIndex (4,7,9),true,(176517/500000)⟩⟩, .support 67 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 7] ⟨areaIndex (0,1,4),true,(74803/500000)⟩,
   .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(109411/1000000)⟩⟩, .regular ⟨.polynomial 41,[39],⟨areaIndex (3,4,5),false,(146659/500000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(652807/1000000)⟩⟩, .regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(651731/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(651731/1000000)⟩, ⟨areaIndex (2,4,5),false,(652807/1000000)⟩, ⟨areaIndex (3,4,5),false,(146659/500000)⟩,
   ⟨areaIndex (1,2,5),true,(109411/1000000)⟩, ⟨areaIndex (0,1,4),true,(74803/500000)⟩, ⟨areaIndex (4,7,9),true,(176517/500000)⟩,
   ⟨areaIndex (4,5,9),true,(31749/100000)⟩, ⟨areaIndex (3,4,7),true,(68809/200000)⟩, ⟨areaIndex (2,5,9),true,(26259/62500)⟩,
   ⟨areaIndex (2,3,4),true,(347193/1000000)⟩, ⟨areaIndex (1,5,8),true,(73581/200000)⟩, ⟨areaIndex (1,8,9),false,(241267/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[58, 455, 46, 51, 426, 48],⟨areaIndex (0,5,7),false,(16507/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[59, 456, 47, 52, 40, 465, 48],⟨areaIndex (2,7,9),true,(29697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[426, 33, 469, 53, 40, 46, 440],⟨areaIndex (3,5,7),true,(184019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[427, 34, 470, 54, 476, 32, 438],⟨areaIndex (3,7,8),true,(105289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[428, 35, 471, 55, 66, 14, 435],⟨areaIndex (5,7,8),true,(15983/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[428, 3, 472, 482, 476, 39, 11],⟨areaIndex (4,5,7),true,(162667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[428, 32, 24, 479, 473, 61, 11],⟨areaIndex (7,8,9),true,(127751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[424, 14, 466, 39, 489, 45, 478],⟨areaIndex (0,5,7),true,(12281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[425, 34, 21, 37, 490, 46, 479],⟨areaIndex (0,5,8),true,(9759/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[425, 448, 19, 38, 12, 374],⟨areaIndex (2,5,8),false,(25993/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[22, 30, 465, 469, 55, 39],⟨areaIndex (1,3,7),true,(149549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[23, 31, 466, 470, 54, 30],⟨areaIndex (1,7,9),true,(20791/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(20791/125000)⟩, ⟨areaIndex (1,3,7),true,(149549/1000000)⟩, ⟨areaIndex (2,5,8),false,(25993/40000)⟩,
   ⟨areaIndex (0,5,8),true,(9759/50000)⟩, ⟨areaIndex (0,5,7),true,(12281/100000)⟩, ⟨areaIndex (7,8,9),true,(127751/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(162667/1000000)⟩, ⟨areaIndex (5,7,8),true,(15983/100000)⟩, ⟨areaIndex (3,7,8),true,(105289/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(184019/500000)⟩, ⟨areaIndex (2,7,9),true,(29697/200000)⟩, ⟨areaIndex (0,5,7),false,(16507/31250)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[426, 445, 31, 25, 439, 436],⟨areaIndex (0,1,8),false,(68253/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[427, 446, 32, 26, 58, 454],⟨areaIndex (3,4,8),true,(106449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 9, 469, 39, 47, 56, 42],⟨areaIndex (2,3,7),true,(38543/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[29, 10, 470, 40, 45, 453, 450],⟨areaIndex (3,7,9),true,(3053/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[381, 13, 463, 1, 19, 60],⟨areaIndex (1,5,7),true,(11667/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[382, 14, 464, 2, 382],⟨areaIndex (3,5,7),false,(124257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 12, 465, 467, 18, 20],⟨areaIndex (3,4,7),false,(20313/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 36, 466, 504, 501, 59],⟨areaIndex (0,1,7),true,(62907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 40, 16, 6, 65, 9],⟨areaIndex (1,3,8),true,(177489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 41, 17, 7, 51, 64, 9],⟨areaIndex (1,8,9),true,(253293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[4, 17, 18, 461, 443, 21],⟨areaIndex (0,5,8),false,(678303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 18, 19, 462, 474, 31, 21],⟨areaIndex (2,8,9),true,(78373/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(78373/500000)⟩, ⟨areaIndex (0,5,8),false,(678303/1000000)⟩, ⟨areaIndex (1,8,9),true,(253293/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(177489/1000000)⟩, ⟨areaIndex (0,1,7),true,(62907/500000)⟩, ⟨areaIndex (3,4,7),false,(20313/40000)⟩,
   ⟨areaIndex (3,5,7),false,(124257/200000)⟩, ⟨areaIndex (1,5,7),true,(11667/100000)⟩, ⟨areaIndex (3,7,9),true,(3053/25000)⟩,
   ⟨areaIndex (2,3,7),true,(38543/200000)⟩, ⟨areaIndex (3,4,8),true,(106449/1000000)⟩, ⟨areaIndex (0,1,8),false,(68253/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[432, 455, 457, 48, 47, 16, 491],⟨areaIndex (0,7,8),true,(103859/1000000)⟩⟩, .regular ⟨.polynomial 44,[480, 21],⟨areaIndex (1,3,4),true,(705139/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[481, 22],⟨areaIndex (1,3,5),true,(705139/1000000)⟩⟩, .regular ⟨.polynomial 46,[482, 20],⟨areaIndex (1,4,9),true,(727601/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[45, 24],⟨areaIndex (2,3,5),true,(176899/250000)⟩⟩, .regular ⟨.polynomial 48,[9, 51, 18],⟨areaIndex (0,1,3),true,(394809/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 5, 485],⟨areaIndex (0,1,8),true,(322673/1000000)⟩⟩, .regular ⟨.polynomial 52,[508, 498, 29],⟨areaIndex (0,2,9),true,(66897/200000)⟩⟩,
   .regular ⟨.polynomial 0,[505, 23, 471],⟨areaIndex (0,3,5),true,(19059/50000)⟩⟩, .regular ⟨.polynomial 2,[447, 11, 466],⟨areaIndex (1,4,8),false,(137003/250000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 489, 29],⟨areaIndex (1,5,8),true,(739/2000)⟩⟩, .regular ⟨.polynomial 68,[18, 23, 51],⟨areaIndex (1,5,9),true,(231149/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(231149/500000)⟩, ⟨areaIndex (1,5,8),true,(739/2000)⟩, ⟨areaIndex (1,4,8),false,(137003/250000)⟩,
   ⟨areaIndex (0,3,5),true,(19059/50000)⟩, ⟨areaIndex (0,2,9),true,(66897/200000)⟩, ⟨areaIndex (0,1,8),true,(322673/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(394809/1000000)⟩, ⟨areaIndex (2,3,5),true,(176899/250000)⟩, ⟨areaIndex (1,4,9),true,(727601/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(705139/1000000)⟩, ⟨areaIndex (1,3,4),true,(705139/1000000)⟩, ⟨areaIndex (0,7,8),true,(103859/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 54,[485, 483, 30],⟨areaIndex (2,4,5),true,(348667/1000000)⟩⟩, .regular ⟨.polynomial 6,[502, 67, 501, 11, 451],⟨areaIndex (1,2,3),true,(54769/500000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 493, 17, 497, 4],⟨areaIndex (1,3,7),true,(29957/200000)⟩⟩, .regular ⟨.polynomial 8,[498, 17, 11, 494, 5],⟨areaIndex (1,7,9),true,(166461/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[2, 481, 14, 491, 40],⟨areaIndex (1,3,9),true,(116251/1000000)⟩⟩, .regular ⟨.polynomial 61,[15, 37, 2, 27, 22],⟨areaIndex (1,3,8),true,(44399/250000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 38, 27, 481, 24],⟨areaIndex (2,3,8),true,(148763/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 49, 514, 15, 463],⟨areaIndex (1,4,5),true,(130849/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 477, 57, 485, 458],⟨areaIndex (3,4,8),true,(106477/1000000)⟩⟩, .regular ⟨.polynomial 15,[48, 42, 18, 492, 410],⟨areaIndex (1,5,7),true,(58349/500000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 477, 11, 479, 57],⟨areaIndex (4,5,8),true,(33163/250000)⟩⟩, .regular ⟨.polynomial 63,[3, 514, 53, 27, 19, 39, 460],⟨areaIndex (0,4,7),true,(14701/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(14701/100000)⟩, ⟨areaIndex (4,5,8),true,(33163/250000)⟩, ⟨areaIndex (1,5,7),true,(58349/500000)⟩,
   ⟨areaIndex (3,4,8),true,(106477/1000000)⟩, ⟨areaIndex (1,4,5),true,(130849/1000000)⟩, ⟨areaIndex (2,3,8),true,(148763/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(44399/250000)⟩, ⟨areaIndex (1,3,9),true,(116251/1000000)⟩, ⟨areaIndex (1,7,9),true,(166461/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(29957/200000)⟩, ⟨areaIndex (1,2,3),true,(54769/500000)⟩, ⟨areaIndex (2,4,5),true,(348667/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 19,[19, 515, 486, 525, 499, 40, 458],⟨areaIndex (0,3,7),true,(59787/500000)⟩⟩, .regular ⟨.polynomial 69,[487, 18, 13, 522, 8, 40, 465],⟨areaIndex (0,8,9),true,(31451/200000)⟩⟩,
   .regular ⟨.polynomial 21,[509, 0, 505, 65, 63, 517, 474],⟨areaIndex (4,7,8),true,(66889/500000)⟩⟩, .regular ⟨.polynomial 64,[64, 35, 484, 12, 23, 47, 32],⟨areaIndex (1,8,9),true,(254943/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 5, 19, 65, 534, 7, 468],⟨areaIndex (0,4,8),true,(23201/125000)⟩⟩, .regular ⟨.polynomial 70,[15, 48, 24, 508, 56, 49, 469],⟨areaIndex (2,7,8),true,(3831/40000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 521, 21, 14, 536, 38, 482],⟨areaIndex (5,7,9),true,(36007/200000)⟩⟩, .regular ⟨.polynomial 65,[2, 5, 488],⟨areaIndex (0,4,9),true,(435863/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[472, 14, 495],⟨areaIndex (1,5,8),false,(28783/40000)⟩⟩, .regular ⟨.polynomial 32,[516, 512, 6],⟨areaIndex (1,4,8),true,(159889/500000)⟩⟩,
   .regular ⟨.polynomial 33,[472, 6, 491],⟨areaIndex (1,4,8),false,(273181/500000)⟩⟩, .regular ⟨.polynomial 33,[1, 473, 492],⟨areaIndex (1,8,9),false,(481527/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(481527/1000000)⟩, ⟨areaIndex (1,4,8),false,(273181/500000)⟩, ⟨areaIndex (1,4,8),true,(159889/500000)⟩,
   ⟨areaIndex (1,5,8),false,(28783/40000)⟩, ⟨areaIndex (0,4,9),true,(435863/1000000)⟩, ⟨areaIndex (5,7,9),true,(36007/200000)⟩,
   ⟨areaIndex (2,7,8),true,(3831/40000)⟩, ⟨areaIndex (0,4,8),true,(23201/125000)⟩, ⟨areaIndex (1,8,9),true,(254943/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(66889/500000)⟩, ⟨areaIndex (0,8,9),true,(31451/200000)⟩, ⟨areaIndex (0,3,7),true,(59787/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 34,[14, 515, 55],⟨areaIndex (1,5,8),true,(46191/125000)⟩⟩, .regular ⟨.polynomial 66,[18, 509, 16],⟨areaIndex (2,3,4),true,(4353/12500)⟩⟩,
   .regular ⟨.polynomial 36,[509, 60, 7],⟨areaIndex (2,5,9),true,(5269/12500)⟩⟩, .regular ⟨.polynomial 37,[18, 59, 12],⟨areaIndex (3,4,7),true,(43193/125000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 497, 495],⟨areaIndex (4,5,9),true,(79663/250000)⟩⟩, .regular ⟨.polynomial 39,[14, 498, 58],⟨areaIndex (4,7,9),true,(354529/1000000)⟩⟩,
   .support 67 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 7] ⟨areaIndex (0,1,4),true,(7517/50000)⟩, .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(54769/500000)⟩⟩,
   .regular ⟨.polynomial 41,[39],⟨areaIndex (3,4,5),false,(73101/250000)⟩⟩, .regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(8147/12500)⟩⟩,
   .regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(651333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[58, 526, 46, 51, 497, 48],⟨areaIndex (0,5,7),false,(105503/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(105503/200000)⟩, ⟨areaIndex (2,3,4),false,(651333/1000000)⟩, ⟨areaIndex (2,4,5),false,(8147/12500)⟩,
   ⟨areaIndex (3,4,5),false,(73101/250000)⟩, ⟨areaIndex (1,2,5),true,(54769/500000)⟩, ⟨areaIndex (0,1,4),true,(7517/50000)⟩,
   ⟨areaIndex (4,7,9),true,(354529/1000000)⟩, ⟨areaIndex (4,5,9),true,(79663/250000)⟩, ⟨areaIndex (3,4,7),true,(43193/125000)⟩,
   ⟨areaIndex (2,5,9),true,(5269/12500)⟩, ⟨areaIndex (2,3,4),true,(4353/12500)⟩, ⟨areaIndex (1,5,8),true,(46191/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[59, 527, 47, 52, 40, 536, 48],⟨areaIndex (2,7,9),true,(74409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[497, 33, 540, 53, 40, 46, 511],⟨areaIndex (3,5,7),true,(184297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[498, 34, 541, 54, 547, 32, 509],⟨areaIndex (3,7,8),true,(26361/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[499, 35, 542, 55, 66, 14, 506],⟨areaIndex (5,7,8),true,(32117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[499, 3, 543, 553, 547, 39, 11],⟨areaIndex (4,5,7),true,(81447/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[499, 32, 24, 550, 544, 61, 11],⟨areaIndex (7,8,9),true,(6401/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[495, 14, 537, 39, 560, 45, 549],⟨areaIndex (0,5,7),true,(15371/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[496, 34, 21, 37, 561, 46, 550],⟨areaIndex (0,5,8),true,(49011/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[496, 519, 19, 38, 12, 445],⟨areaIndex (2,5,8),false,(129769/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[22, 30, 536, 540, 55, 39],⟨areaIndex (1,3,7),true,(9391/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[23, 31, 537, 541, 54, 30],⟨areaIndex (1,7,9),true,(33449/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[497, 516, 31, 25, 510, 507],⟨areaIndex (0,1,8),false,(545883/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(545883/1000000)⟩, ⟨areaIndex (1,7,9),true,(33449/200000)⟩, ⟨areaIndex (1,3,7),true,(9391/62500)⟩,
   ⟨areaIndex (2,5,8),false,(129769/200000)⟩, ⟨areaIndex (0,5,8),true,(49011/250000)⟩, ⟨areaIndex (0,5,7),true,(15371/125000)⟩,
   ⟨areaIndex (7,8,9),true,(6401/50000)⟩, ⟨areaIndex (4,5,7),true,(81447/500000)⟩, ⟨areaIndex (5,7,8),true,(32117/200000)⟩,
   ⟨areaIndex (3,7,8),true,(26361/250000)⟩, ⟨areaIndex (3,5,7),true,(184297/500000)⟩, ⟨areaIndex (2,7,9),true,(74409/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[498, 517, 32, 26, 58, 525],⟨areaIndex (3,4,8),true,(53291/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 9, 540, 39, 47, 56, 42],⟨areaIndex (2,3,7),true,(96597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[29, 10, 541, 40, 45, 524, 521],⟨areaIndex (3,7,9),true,(30557/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[452, 13, 534, 1, 19, 60],⟨areaIndex (1,5,7),true,(7301/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[453, 14, 535, 2, 453],⟨areaIndex (3,5,7),false,(310403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 12, 536, 538, 18, 20],⟨areaIndex (3,4,7),false,(507179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 36, 537, 575, 572, 59],⟨areaIndex (0,1,7),true,(125919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 40, 16, 6, 65, 9],⟨areaIndex (1,3,8),true,(2784/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[3, 16, 17, 531, 513, 20],⟨areaIndex (0,5,8),false,(677821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 17, 18, 532, 544, 30, 20],⟨areaIndex (2,8,9),true,(157161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[502, 525, 527, 47, 46, 15, 561],⟨areaIndex (0,7,8),true,(103969/1000000)⟩⟩, .regular ⟨.polynomial 44,[550, 20],⟨areaIndex (1,3,4),true,(352647/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(352647/500000)⟩, ⟨areaIndex (0,7,8),true,(103969/1000000)⟩, ⟨areaIndex (2,8,9),true,(157161/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(677821/1000000)⟩, ⟨areaIndex (1,3,8),true,(2784/15625)⟩, ⟨areaIndex (0,1,7),true,(125919/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(507179/1000000)⟩, ⟨areaIndex (3,5,7),false,(310403/500000)⟩, ⟨areaIndex (1,5,7),true,(7301/62500)⟩,
   ⟨areaIndex (3,7,9),true,(30557/250000)⟩, ⟨areaIndex (2,3,7),true,(96597/500000)⟩, ⟨areaIndex (3,4,8),true,(53291/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 45,[551, 21],⟨areaIndex (1,3,5),true,(352647/500000)⟩⟩, .regular ⟨.polynomial 46,[552, 19],⟨areaIndex (1,4,9),true,(72787/100000)⟩⟩,
   .regular ⟨.polynomial 47,[44, 23],⟨areaIndex (2,3,5),true,(708069/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 50, 17],⟨areaIndex (0,1,3),true,(395749/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 5, 555],⟨areaIndex (0,1,8),true,(40361/125000)⟩⟩, .regular ⟨.polynomial 52,[578, 568, 28],⟨areaIndex (0,2,9),true,(167409/500000)⟩⟩,
   .regular ⟨.polynomial 0,[575, 22, 541],⟨areaIndex (0,3,5),true,(95511/250000)⟩⟩, .regular ⟨.polynomial 53,[15, 558, 27],⟨areaIndex (1,5,8),true,(370401/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 21, 49],⟨areaIndex (1,5,9),true,(14503/31250)⟩⟩, .regular ⟨.polynomial 54,[554, 552, 28],⟨areaIndex (2,4,5),true,(174447/500000)⟩⟩,
   .regular ⟨.polynomial 6,[571, 65, 570, 10, 520],⟨areaIndex (1,2,3),true,(109611/1000000)⟩⟩, .regular ⟨.polynomial 59,[11, 562, 15, 566, 48],⟨areaIndex (1,3,7),true,(150381/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(150381/1000000)⟩, ⟨areaIndex (1,2,3),true,(109611/1000000)⟩, ⟨areaIndex (2,4,5),true,(174447/500000)⟩,
   ⟨areaIndex (1,5,9),true,(14503/31250)⟩, ⟨areaIndex (1,5,8),true,(370401/1000000)⟩, ⟨areaIndex (0,3,5),true,(95511/250000)⟩,
   ⟨areaIndex (0,2,9),true,(167409/500000)⟩, ⟨areaIndex (0,1,8),true,(40361/125000)⟩, ⟨areaIndex (0,1,3),true,(395749/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(708069/1000000)⟩, ⟨areaIndex (1,4,9),true,(72787/100000)⟩, ⟨areaIndex (1,3,5),true,(352647/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 8,[567, 56, 10, 563, 49],⟨areaIndex (1,7,9),true,(167291/1000000)⟩⟩, .regular ⟨.polynomial 60,[2, 550, 13, 560, 38],⟨areaIndex (1,3,9),true,(23271/200000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 35, 2, 25, 20],⟨areaIndex (1,3,8),true,(89117/500000)⟩⟩, .regular ⟨.polynomial 62,[12, 36, 25, 550, 22],⟨areaIndex (2,3,8),true,(149207/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 47, 583, 14, 532],⟨areaIndex (1,4,5),true,(6567/50000)⟩⟩, .regular ⟨.polynomial 14,[17, 546, 55, 554, 527],⟨areaIndex (3,4,8),true,(53299/500000)⟩⟩,
   .regular ⟨.polynomial 15,[46, 40, 17, 561, 479],⟨areaIndex (1,5,7),true,(3651/31250)⟩⟩, .regular ⟨.polynomial 16,[57, 546, 11, 548, 55],⟨areaIndex (4,5,8),true,(66649/500000)⟩⟩,
   .regular ⟨.polynomial 63,[3, 583, 51, 25, 18, 37, 529],⟨areaIndex (0,4,7),true,(73699/500000)⟩⟩, .regular ⟨.polynomial 19,[18, 584, 555, 594, 568, 38, 527],⟨areaIndex (0,3,7),true,(59821/500000)⟩⟩,
   .regular ⟨.polynomial 69,[556, 17, 13, 591, 8, 38, 534],⟨areaIndex (0,8,9),true,(78803/500000)⟩⟩, .regular ⟨.polynomial 21,[578, 0, 574, 63, 61, 586, 543],⟨areaIndex (4,7,8),true,(134347/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(134347/1000000)⟩, ⟨areaIndex (0,8,9),true,(78803/500000)⟩, ⟨areaIndex (0,3,7),true,(59821/500000)⟩,
   ⟨areaIndex (0,4,7),true,(73699/500000)⟩, ⟨areaIndex (4,5,8),true,(66649/500000)⟩, ⟨areaIndex (1,5,7),true,(3651/31250)⟩,
   ⟨areaIndex (3,4,8),true,(53299/500000)⟩, ⟨areaIndex (1,4,5),true,(6567/50000)⟩, ⟨areaIndex (2,3,8),true,(149207/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(89117/500000)⟩, ⟨areaIndex (1,3,9),true,(23271/200000)⟩, ⟨areaIndex (1,7,9),true,(167291/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 64,[62, 33, 553, 12, 22, 45, 30],⟨areaIndex (1,8,9),true,(127983/500000)⟩⟩, .regular ⟨.polynomial 25,[21, 5, 18, 63, 603, 7, 537],⟨areaIndex (0,4,8),true,(18667/100000)⟩⟩,
   .regular ⟨.polynomial 70,[15, 46, 23, 577, 54, 47, 538],⟨areaIndex (2,7,8),true,(19189/200000)⟩⟩, .regular ⟨.polynomial 27,[26, 590, 20, 14, 605, 36, 551],⟨areaIndex (5,7,9),true,(180657/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 5, 557],⟨areaIndex (0,4,9),true,(109319/250000)⟩⟩, .regular ⟨.polynomial 31,[541, 14, 564],⟨areaIndex (1,5,8),false,(718937/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[585, 581, 6],⟨areaIndex (1,4,8),true,(320347/1000000)⟩⟩, .regular ⟨.polynomial 33,[541, 6, 560],⟨areaIndex (1,4,8),false,(545339/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 542, 561],⟨areaIndex (1,8,9),false,(240479/500000)⟩⟩, .regular ⟨.polynomial 34,[14, 584, 53],⟨areaIndex (1,5,8),true,(370417/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 578, 16],⟨areaIndex (2,3,4),true,(69761/200000)⟩⟩, .regular ⟨.polynomial 36,[578, 58, 7],⟨areaIndex (2,5,9),true,(16899/40000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(16899/40000)⟩, ⟨areaIndex (2,3,4),true,(69761/200000)⟩, ⟨areaIndex (1,5,8),true,(370417/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(240479/500000)⟩, ⟨areaIndex (1,4,8),false,(545339/1000000)⟩, ⟨areaIndex (1,4,8),true,(320347/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(718937/1000000)⟩, ⟨areaIndex (0,4,9),true,(109319/250000)⟩, ⟨areaIndex (5,7,9),true,(180657/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(19189/200000)⟩, ⟨areaIndex (0,4,8),true,(18667/100000)⟩, ⟨areaIndex (1,8,9),true,(127983/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 37,[18, 57, 12],⟨areaIndex (3,4,7),true,(346389/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 566, 564],⟨areaIndex (4,5,9),true,(159649/500000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 567, 56],⟨areaIndex (4,7,9),true,(355367/1000000)⟩⟩, .support 67 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [34, 7] ⟨areaIndex (0,1,4),true,(150763/1000000)⟩,
   .regular ⟨.polynomial 40,[29],⟨areaIndex (1,2,5),true,(109611/1000000)⟩⟩, .regular ⟨.polynomial 41,[38],⟨areaIndex (3,4,5),false,(291931/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(130239/200000)⟩⟩, .regular ⟨.polynomial 42,[33],⟨areaIndex (2,3,4),false,(325553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[56, 595, 45, 49, 566, 47],⟨areaIndex (0,5,7),false,(527131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[57, 596, 46, 50, 39, 605, 47],⟨areaIndex (2,7,9),true,(148997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[566, 33, 609, 51, 39, 45, 580],⟨areaIndex (3,5,7),true,(18449/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[567, 34, 610, 52, 616, 32, 578],⟨areaIndex (3,7,8),true,(52769/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(52769/500000)⟩, ⟨areaIndex (3,5,7),true,(18449/50000)⟩, ⟨areaIndex (2,7,9),true,(148997/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(527131/1000000)⟩, ⟨areaIndex (2,3,4),false,(325553/500000)⟩, ⟨areaIndex (2,4,5),false,(130239/200000)⟩,
   ⟨areaIndex (3,4,5),false,(291931/1000000)⟩, ⟨areaIndex (1,2,5),true,(109611/1000000)⟩, ⟨areaIndex (0,1,4),true,(150763/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(355367/1000000)⟩, ⟨areaIndex (4,5,9),true,(159649/500000)⟩, ⟨areaIndex (3,4,7),true,(346389/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[568, 35, 611, 53, 64, 14, 575],⟨areaIndex (5,7,8),true,(80539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[568, 3, 612, 622, 616, 39, 11],⟨areaIndex (4,5,7),true,(8151/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[568, 32, 24, 619, 613, 59, 11],⟨areaIndex (7,8,9),true,(32043/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[564, 14, 606, 39, 629, 44, 618],⟨areaIndex (0,5,7),true,(61529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[565, 34, 21, 37, 630, 45, 619],⟨areaIndex (0,5,8),true,(196537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[565, 588, 19, 38, 12, 514],⟨areaIndex (2,5,8),false,(324127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[22, 30, 605, 609, 54, 39],⟨areaIndex (1,3,7),true,(150673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[23, 31, 606, 610, 53, 30],⟨areaIndex (1,7,9),true,(167779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[566, 585, 31, 25, 579, 576],⟨areaIndex (0,1,8),false,(2729/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[567, 586, 32, 26, 57, 594],⟨areaIndex (3,4,8),true,(106657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 9, 609, 39, 47, 55, 42],⟨areaIndex (2,3,7),true,(9673/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[29, 10, 610, 40, 45, 593, 590],⟨areaIndex (3,7,9),true,(122293/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(122293/1000000)⟩, ⟨areaIndex (2,3,7),true,(9673/50000)⟩, ⟨areaIndex (3,4,8),true,(106657/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(2729/5000)⟩, ⟨areaIndex (1,7,9),true,(167779/1000000)⟩, ⟨areaIndex (1,3,7),true,(150673/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(324127/500000)⟩, ⟨areaIndex (0,5,8),true,(196537/1000000)⟩, ⟨areaIndex (0,5,7),true,(61529/500000)⟩,
   ⟨areaIndex (7,8,9),true,(32043/250000)⟩, ⟨areaIndex (4,5,7),true,(8151/50000)⟩, ⟨areaIndex (5,7,8),true,(80539/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[521, 13, 603, 1, 19, 59],⟨areaIndex (1,5,7),true,(116909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[522, 14, 604, 2, 522],⟨areaIndex (3,5,7),false,(31027/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 12, 605, 607, 18, 20],⟨areaIndex (3,4,7),false,(63353/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 14, 36, 606, 644, 641, 58],⟨areaIndex (0,1,7),true,(6299/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 40, 16, 6, 64, 9],⟨areaIndex (1,3,8),true,(89287/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[3, 16, 17, 600, 582, 20],⟨areaIndex (0,5,8),false,(84693/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 17, 18, 601, 613, 30, 20],⟨areaIndex (2,8,9),true,(157427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[571, 594, 596, 47, 46, 15, 630],⟨areaIndex (0,7,8),true,(104031/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[619, 20],⟨areaIndex (1,3,4),true,(176347/250000)⟩⟩, .regular ⟨.polynomial 45,[620, 21],⟨areaIndex (1,3,5),true,(176347/250000)⟩⟩,
   .regular ⟨.polynomial 46,[621, 19],⟨areaIndex (1,4,9),true,(364011/500000)⟩⟩, .regular ⟨.polynomial 47,[44, 23],⟨areaIndex (2,3,5),true,(708333/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(708333/1000000)⟩, ⟨areaIndex (1,4,9),true,(364011/500000)⟩, ⟨areaIndex (1,3,5),true,(176347/250000)⟩,
   ⟨areaIndex (1,3,4),true,(176347/250000)⟩, ⟨areaIndex (0,7,8),true,(104031/1000000)⟩, ⟨areaIndex (2,8,9),true,(157427/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(84693/125000)⟩, ⟨areaIndex (1,3,8),true,(89287/500000)⟩, ⟨areaIndex (0,1,7),true,(6299/50000)⟩,
   ⟨areaIndex (3,4,7),false,(63353/125000)⟩, ⟨areaIndex (3,5,7),false,(31027/50000)⟩, ⟨areaIndex (1,5,7),true,(116909/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 48,[8, 50, 17],⟨areaIndex (0,1,3),true,(79259/200000)⟩⟩, .regular ⟨.polynomial 49,[9, 5, 624],⟨areaIndex (0,1,8),true,(323011/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[647, 637, 28],⟨areaIndex (0,2,9),true,(334997/1000000)⟩⟩, .regular ⟨.polynomial 0,[644, 22, 610],⟨areaIndex (0,3,5),true,(382537/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 627, 27],⟨areaIndex (1,5,8),true,(370987/1000000)⟩⟩, .regular ⟨.polynomial 68,[16, 21, 49],⟨areaIndex (1,5,9),true,(93069/200000)⟩⟩,
   .regular ⟨.polynomial 54,[623, 621, 28],⟨areaIndex (2,4,5),true,(17451/50000)⟩⟩, .regular ⟨.polynomial 6,[640, 65, 639, 10, 589],⟨areaIndex (1,2,3),true,(54827/500000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 631, 15, 635, 48],⟨areaIndex (1,3,7),true,(150747/1000000)⟩⟩, .regular ⟨.polynomial 8,[636, 56, 10, 632, 49],⟨areaIndex (1,7,9),true,(33561/200000)⟩⟩,
   .regular ⟨.polynomial 60,[2, 619, 13, 629, 38],⟨areaIndex (1,3,9),true,(23283/200000)⟩⟩, .regular ⟨.polynomial 61,[14, 35, 2, 25, 20],⟨areaIndex (1,3,8),true,(178609/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(178609/1000000)⟩, ⟨areaIndex (1,3,9),true,(23283/200000)⟩, ⟨areaIndex (1,7,9),true,(33561/200000)⟩,
   ⟨areaIndex (1,3,7),true,(150747/1000000)⟩, ⟨areaIndex (1,2,3),true,(54827/500000)⟩, ⟨areaIndex (2,4,5),true,(17451/50000)⟩,
   ⟨areaIndex (1,5,9),true,(93069/200000)⟩, ⟨areaIndex (1,5,8),true,(370987/1000000)⟩, ⟨areaIndex (0,3,5),true,(382537/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(334997/1000000)⟩, ⟨areaIndex (0,1,8),true,(323011/1000000)⟩, ⟨areaIndex (0,1,3),true,(79259/200000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 62,[12, 36, 25, 619, 22],⟨areaIndex (2,3,8),true,(149463/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 47, 652, 14, 601],⟨areaIndex (1,4,5),true,(6581/50000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 615, 55, 623, 596],⟨areaIndex (3,4,8),true,(106667/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 40, 17, 630, 548],⟨areaIndex (1,5,7),true,(58459/500000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 615, 11, 617, 55],⟨areaIndex (4,5,8),true,(133679/1000000)⟩⟩, .regular ⟨.polynomial 63,[3, 652, 51, 25, 18, 37, 598],⟨areaIndex (0,4,7),true,(147617/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 653, 624, 663, 637, 38, 596],⟨areaIndex (0,3,7),true,(374/3125)⟩⟩, .regular ⟨.polynomial 69,[625, 17, 13, 660, 8, 38, 603],⟨areaIndex (0,8,9),true,(39457/250000)⟩⟩,
   .regular ⟨.polynomial 21,[647, 0, 643, 63, 61, 655, 612],⟨areaIndex (4,7,8),true,(134671/1000000)⟩⟩, .regular ⟨.polynomial 64,[62, 33, 622, 12, 22, 45, 30],⟨areaIndex (1,8,9),true,(256557/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 5, 18, 63, 672, 7, 606],⟨areaIndex (0,4,8),true,(187281/1000000)⟩⟩, .regular ⟨.polynomial 70,[15, 46, 23, 646, 54, 47, 607],⟨areaIndex (2,7,8),true,(1921/20000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(1921/20000)⟩, ⟨areaIndex (0,4,8),true,(187281/1000000)⟩, ⟨areaIndex (1,8,9),true,(256557/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(134671/1000000)⟩, ⟨areaIndex (0,8,9),true,(39457/250000)⟩, ⟨areaIndex (0,3,7),true,(374/3125)⟩,
   ⟨areaIndex (0,4,7),true,(147617/1000000)⟩, ⟨areaIndex (4,5,8),true,(133679/1000000)⟩, ⟨areaIndex (1,5,7),true,(58459/500000)⟩,
   ⟨areaIndex (3,4,8),true,(106667/1000000)⟩, ⟨areaIndex (1,4,5),true,(6581/50000)⟩, ⟨areaIndex (2,3,8),true,(149463/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 27,[26, 659, 20, 14, 674, 36, 620],⟨areaIndex (5,7,9),true,(90517/500000)⟩⟩, .regular ⟨.polynomial 28,[33, 660, 15],⟨areaIndex (0,1,9),true,(77357/200000)⟩⟩,
   .regular ⟨.polynomial 65,[3, 6, 627],⟨areaIndex (0,4,9),true,(438109/1000000)⟩⟩, .regular ⟨.polynomial 31,[611, 15, 634],⟨areaIndex (1,5,8),false,(359281/500000)⟩⟩,
   .regular ⟨.polynomial 32,[655, 651, 7],⟨areaIndex (1,4,8),true,(320671/1000000)⟩⟩, .regular ⟨.polynomial 33,[611, 7, 630],⟨areaIndex (1,4,8),false,(136187/250000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 612, 631],⟨areaIndex (1,8,9),false,(240317/500000)⟩⟩, .regular ⟨.polynomial 34,[15, 654, 54],⟨areaIndex (1,5,8),true,(92749/250000)⟩⟩,
   .regular ⟨.polynomial 66,[19, 648, 17],⟨areaIndex (2,3,4),true,(34913/100000)⟩⟩, .regular ⟨.polynomial 36,[648, 59, 8],⟨areaIndex (2,5,9),true,(423031/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 58, 13],⟨areaIndex (3,4,7),true,(86719/250000)⟩⟩, .regular ⟨.polynomial 38,[18, 636, 634],⟨areaIndex (4,5,9),true,(319679/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(319679/1000000)⟩, ⟨areaIndex (3,4,7),true,(86719/250000)⟩, ⟨areaIndex (2,5,9),true,(423031/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(34913/100000)⟩, ⟨areaIndex (1,5,8),true,(92749/250000)⟩, ⟨areaIndex (1,8,9),false,(240317/500000)⟩,
   ⟨areaIndex (1,4,8),false,(136187/250000)⟩, ⟨areaIndex (1,4,8),true,(320671/1000000)⟩, ⟨areaIndex (1,5,8),false,(359281/500000)⟩,
   ⟨areaIndex (0,4,9),true,(438109/1000000)⟩, ⟨areaIndex (0,1,9),true,(77357/200000)⟩, ⟨areaIndex (5,7,9),true,(90517/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 39,[15, 637, 57],⟨areaIndex (4,7,9),true,(355843/1000000)⟩⟩, .support 67 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 7] ⟨areaIndex (0,1,4),true,(151007/1000000)⟩,
   .regular ⟨.polynomial 40,[30],⟨areaIndex (1,2,5),true,(54827/500000)⟩⟩, .regular ⟨.polynomial 41,[39],⟨areaIndex (3,4,5),false,(291667/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (2,4,5),false,(65087/100000)⟩⟩, .regular ⟨.polynomial 42,[34],⟨areaIndex (2,3,4),false,(32549/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[57, 665, 46, 50, 636, 48],⟨areaIndex (0,5,7),false,(52691/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[58, 666, 47, 51, 693, 15],⟨areaIndex (1,5,7),false,(443319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[59, 667, 48, 52, 41, 676, 49],⟨areaIndex (2,7,9),true,(29821/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,2, true⟩,[637, 35, 680, 53, 642, 631],⟨areaIndex (1,2,7),false,(26283/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[638, 36, 681, 54, 42, 48, 652],⟨areaIndex (3,5,7),true,(46151/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[639, 37, 682, 55, 688, 35, 650],⟨areaIndex (3,7,8),true,(105593/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(105593/1000000)⟩, ⟨areaIndex (3,5,7),true,(46151/125000)⟩, ⟨areaIndex (1,2,7),false,(26283/62500)⟩,
   ⟨areaIndex (2,7,9),true,(29821/200000)⟩, ⟨areaIndex (1,5,7),false,(443319/1000000)⟩, ⟨areaIndex (0,5,7),false,(52691/100000)⟩,
   ⟨areaIndex (2,3,4),false,(32549/50000)⟩, ⟨areaIndex (2,4,5),false,(65087/100000)⟩, ⟨areaIndex (3,4,5),false,(291667/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(54827/500000)⟩, ⟨areaIndex (0,1,4),true,(151007/1000000)⟩, ⟨areaIndex (4,7,9),true,(355843/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[640, 38, 683, 56, 67, 16, 647],⟨areaIndex (5,7,8),true,(80689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[640, 4, 684, 694, 688, 42, 13],⟨areaIndex (4,5,7),true,(81547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[640, 35, 27, 691, 685, 62, 13],⟨areaIndex (7,8,9),true,(6413/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[636, 16, 678, 42, 701, 47, 690],⟨areaIndex (0,5,7),true,(123109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[637, 37, 23, 40, 702, 48, 691],⟨areaIndex (0,5,8),true,(196819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[637, 660, 21, 41, 14, 586],⟨areaIndex (2,5,8),false,(647907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[24, 33, 677, 681, 57, 42],⟨areaIndex (1,3,7),true,(37729/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[25, 34, 678, 682, 56, 33],⟨areaIndex (1,7,9),true,(21011/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[638, 657, 34, 27, 651, 648],⟨areaIndex (0,1,8),false,(545753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[639, 658, 35, 28, 31, 645],⟨areaIndex (0,8,9),false,(216399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[640, 659, 36, 29, 61, 667],⟨areaIndex (3,4,8),true,(106701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[31, 10, 682, 43, 51, 59, 46],⟨areaIndex (2,3,7),true,(38723/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(38723/200000)⟩, ⟨areaIndex (3,4,8),true,(106701/1000000)⟩, ⟨areaIndex (0,8,9),false,(216399/500000)⟩,
   ⟨areaIndex (0,1,8),false,(545753/1000000)⟩, ⟨areaIndex (1,7,9),true,(21011/125000)⟩, ⟨areaIndex (1,3,7),true,(37729/250000)⟩,
   ⟨areaIndex (2,5,8),false,(647907/1000000)⟩, ⟨areaIndex (0,5,8),true,(196819/1000000)⟩, ⟨areaIndex (0,5,7),true,(123109/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(6413/50000)⟩, ⟨areaIndex (4,5,7),true,(81547/500000)⟩, ⟨areaIndex (5,7,8),true,(80689/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[32, 11, 683, 44, 49, 666, 663],⟨areaIndex (3,7,9),true,(122331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[594, 14, 676, 1, 22, 63],⟨areaIndex (1,5,7),true,(116963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[595, 15, 677, 2, 595],⟨areaIndex (3,5,7),false,(124077/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[22, 13, 678, 680, 21, 23],⟨areaIndex (3,4,7),false,(7916/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 15, 40, 679, 717, 714, 62],⟨areaIndex (0,1,7),true,(25203/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 44, 17, 6, 68, 10],⟨areaIndex (1,3,8),true,(35761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[2, 45, 18, 7, 2],⟨areaIndex (3,4,8),false,(6659/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[4, 18, 19, 674, 656, 24],⟨areaIndex (0,5,8),false,(338691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 19, 20, 675, 687, 34, 23],⟨areaIndex (2,8,9),true,(157583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[645, 668, 670, 52, 51, 17, 704],⟨areaIndex (0,7,8),true,(52033/500000)⟩⟩,
   .regular ⟨.polynomial 44,[693, 22],⟨areaIndex (1,3,4),true,(705443/1000000)⟩⟩, .regular ⟨.polynomial 45,[694, 23],⟨areaIndex (1,3,5),true,(705443/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(705443/1000000)⟩, ⟨areaIndex (1,3,4),true,(705443/1000000)⟩, ⟨areaIndex (0,7,8),true,(52033/500000)⟩,
   ⟨areaIndex (2,8,9),true,(157583/1000000)⟩, ⟨areaIndex (0,5,8),false,(338691/500000)⟩, ⟨areaIndex (3,4,8),false,(6659/25000)⟩,
   ⟨areaIndex (1,3,8),true,(35761/200000)⟩, ⟨areaIndex (0,1,7),true,(25203/200000)⟩, ⟨areaIndex (3,4,7),false,(7916/15625)⟩,
   ⟨areaIndex (3,5,7),false,(124077/200000)⟩, ⟨areaIndex (1,5,7),true,(116963/1000000)⟩, ⟨areaIndex (3,7,9),true,(122331/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 46,[695, 21],⟨areaIndex (1,4,9),true,(72811/100000)⟩⟩, .regular ⟨.polynomial 47,[49, 25],⟨areaIndex (2,3,5),true,(708493/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 55, 19],⟨areaIndex (0,1,3),true,(396611/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 5, 698],⟨areaIndex (0,1,8),true,(323081/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[668, 11, 711],⟨areaIndex (1,7,9),false,(413167/1000000)⟩⟩, .regular ⟨.polynomial 71,[722, 58, 17],⟨areaIndex (0,2,3),true,(81259/200000)⟩⟩,
   .regular ⟨.polynomial 52,[723, 713, 33],⟨areaIndex (0,2,9),true,(67021/200000)⟩⟩, .regular ⟨.polynomial 0,[720, 26, 686],⟨areaIndex (0,3,5),true,(382819/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 703, 31],⟨areaIndex (1,5,8),true,(371341/1000000)⟩⟩, .regular ⟨.polynomial 68,[19, 25, 56],⟨areaIndex (1,5,9),true,(93217/200000)⟩⟩,
   .regular ⟨.polynomial 54,[699, 697, 32],⟨areaIndex (2,4,5),true,(174547/500000)⟩⟩, .regular ⟨.polynomial 56,[698, 38, 58],⟨areaIndex (2,5,9),true,(423139/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(423139/1000000)⟩, ⟨areaIndex (2,4,5),true,(174547/500000)⟩, ⟨areaIndex (1,5,9),true,(93217/200000)⟩,
   ⟨areaIndex (1,5,8),true,(371341/1000000)⟩, ⟨areaIndex (0,3,5),true,(382819/1000000)⟩, ⟨areaIndex (0,2,9),true,(67021/200000)⟩,
   ⟨areaIndex (0,2,3),true,(81259/200000)⟩, ⟨areaIndex (1,7,9),false,(413167/1000000)⟩, ⟨areaIndex (0,1,8),true,(323081/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(396611/1000000)⟩, ⟨areaIndex (2,3,5),true,(708493/1000000)⟩, ⟨areaIndex (1,4,9),true,(72811/100000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 6,[717, 73, 716, 13, 666],⟨areaIndex (1,2,3),true,(54839/500000)⟩⟩, .regular ⟨.polynomial 59,[14, 708, 19, 712, 55],⟨areaIndex (1,3,7),true,(150959/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[713, 64, 13, 709, 56],⟨areaIndex (1,7,9),true,(168103/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 693, 7, 706, 620],⟨areaIndex (0,3,9),true,(20529/125000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 697, 17, 707, 46],⟨areaIndex (1,3,9),true,(116449/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 41, 3, 30, 25],⟨areaIndex (1,3,8),true,(7153/40000)⟩⟩,
   .regular ⟨.polynomial 62,[16, 42, 30, 697, 27],⟨areaIndex (2,3,8),true,(149613/1000000)⟩⟩, .regular ⟨.polynomial 13,[53, 55, 730, 18, 679],⟨areaIndex (1,4,5),true,(16473/125000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 693, 63, 701, 674],⟨areaIndex (3,4,8),true,(53353/500000)⟩⟩, .regular ⟨.polynomial 72,[743, 19, 13, 54, 677],⟨areaIndex (0,2,5),true,(54469/500000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 700, 14, 10, 627],⟨areaIndex (0,5,9),true,(42421/200000)⟩⟩, .regular ⟨.polynomial 15,[56, 48, 23, 710, 628],⟨areaIndex (1,5,7),true,(116969/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(116969/1000000)⟩, ⟨areaIndex (0,5,9),true,(42421/200000)⟩, ⟨areaIndex (0,2,5),true,(54469/500000)⟩,
   ⟨areaIndex (3,4,8),true,(53353/500000)⟩, ⟨areaIndex (1,4,5),true,(16473/125000)⟩, ⟨areaIndex (2,3,8),true,(149613/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7153/40000)⟩, ⟨areaIndex (1,3,9),true,(116449/1000000)⟩, ⟨areaIndex (0,3,9),true,(20529/125000)⟩,
   ⟨areaIndex (1,7,9),true,(168103/1000000)⟩, ⟨areaIndex (1,3,7),true,(150959/1000000)⟩, ⟨areaIndex (1,2,3),true,(54839/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 74,[65, 29, 6, 697, 67],⟨areaIndex (3,8,9),false,(347369/1000000)⟩⟩, .regular ⟨.polynomial 16,[68, 696, 16, 698, 66],⟨areaIndex (4,5,8),true,(1339/10000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 733, 62, 33, 25, 46, 679],⟨areaIndex (0,4,7),true,(4617/31250)⟩⟩, .regular ⟨.polynomial 19,[25, 734, 705, 744, 718, 47, 677],⟨areaIndex (0,3,7),true,(119703/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[706, 24, 18, 741, 11, 47, 684],⟨areaIndex (0,8,9),true,(157957/1000000)⟩⟩, .regular ⟨.polynomial 21,[728, 0, 724, 74, 72, 736, 693],⟨areaIndex (4,7,8),true,(6743/50000)⟩⟩,
   .regular ⟨.polynomial 64,[73, 41, 703, 16, 29, 54, 38],⟨areaIndex (1,8,9),true,(256897/1000000)⟩⟩, .regular ⟨.polynomial 25,[28, 5, 23, 74, 753, 10, 687],⟨areaIndex (0,4,8),true,(187633/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[19, 55, 30, 727, 65, 56, 688],⟨areaIndex (2,7,8),true,(6007/62500)⟩⟩, .regular ⟨.polynomial 27,[33, 740, 25, 18, 755, 44, 701],⟨areaIndex (5,7,9),true,(45313/250000)⟩⟩,
   .regular ⟨.polynomial 75,[41, 6, 20],⟨areaIndex (0,1,3),true,(396677/1000000)⟩⟩, .regular ⟨.polynomial 28,[42, 742, 20],⟨areaIndex (0,1,9),true,(193559/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(193559/500000)⟩, ⟨areaIndex (0,1,3),true,(396677/1000000)⟩, ⟨areaIndex (5,7,9),true,(45313/250000)⟩,
   ⟨areaIndex (2,7,8),true,(6007/62500)⟩, ⟨areaIndex (0,4,8),true,(187633/1000000)⟩, ⟨areaIndex (1,8,9),true,(256897/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6743/50000)⟩, ⟨areaIndex (0,8,9),true,(157957/1000000)⟩, ⟨areaIndex (0,3,7),true,(119703/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(4617/31250)⟩, ⟨areaIndex (4,5,8),true,(1339/10000)⟩, ⟨areaIndex (3,8,9),false,(347369/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 76,[749, 4, 15],⟨areaIndex (0,3,4),true,(387339/1000000)⟩⟩, .regular ⟨.polynomial 77,[750, 51, 12],⟨areaIndex (0,3,9),false,(687167/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[6, 9, 711],⟨areaIndex (0,4,9),true,(43859/100000)⟩⟩, .regular ⟨.polynomial 78,[65, 67, 726],⟨areaIndex (1,2,5),false,(770847/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[696, 22, 719],⟨areaIndex (1,5,8),false,(359173/500000)⟩⟩, .regular ⟨.polynomial 32,[740, 736, 11],⟨areaIndex (1,4,8),true,(16043/50000)⟩⟩,
   .regular ⟨.polynomial 33,[696, 11, 715],⟨areaIndex (1,4,8),false,(68051/125000)⟩⟩, .regular ⟨.polynomial 33,[1, 697, 716],⟨areaIndex (1,8,9),false,(96089/200000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 739, 67],⟨areaIndex (1,5,8),true,(371347/1000000)⟩⟩, .regular ⟨.polynomial 79,[21, 30, 11],⟨areaIndex (1,5,9),true,(116581/250000)⟩⟩,
   .regular ⟨.polynomial 66,[27, 734, 25],⟨areaIndex (2,3,4),true,(349319/1000000)⟩⟩, .regular ⟨.polynomial 37,[26, 71, 17],⟨areaIndex (3,4,7),true,(347159/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(347159/1000000)⟩, ⟨areaIndex (2,3,4),true,(349319/1000000)⟩, ⟨areaIndex (1,5,9),true,(116581/250000)⟩,
   ⟨areaIndex (1,5,8),true,(371347/1000000)⟩, ⟨areaIndex (1,8,9),false,(96089/200000)⟩, ⟨areaIndex (1,4,8),false,(68051/125000)⟩,
   ⟨areaIndex (1,4,8),true,(16043/50000)⟩, ⟨areaIndex (1,5,8),false,(359173/500000)⟩, ⟨areaIndex (1,2,5),false,(770847/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(43859/100000)⟩, ⟨areaIndex (0,3,9),false,(687167/1000000)⟩, ⟨areaIndex (0,3,4),true,(387339/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 38,[22, 721, 719],⟨areaIndex (4,5,9),true,(3199/10000)⟩⟩, .support 67 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [45, 6] ⟨areaIndex (0,1,4),true,(151147/1000000)⟩,
   .regular ⟨.polynomial 40,[37],⟨areaIndex (1,2,5),true,(54839/500000)⟩⟩, .regular ⟨.polynomial 41,[49],⟨areaIndex (3,4,5),false,(291507/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5],⟨areaIndex (2,4,5),false,(650681/1000000)⟩⟩, .regular ⟨.polynomial 42,[42],⟨areaIndex (2,3,4),false,(325453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[69, 749, 56, 61, 720, 58],⟨areaIndex (0,5,7),false,(526781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[70, 750, 57, 62, 48, 759, 58],⟨areaIndex (2,7,9),true,(9323/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[720, 41, 763, 63, 48, 56, 734],⟨areaIndex (3,5,7),true,(18467/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[721, 42, 764, 64, 770, 39, 732],⟨areaIndex (3,7,8),true,(169/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[722, 43, 765, 65, 77, 13, 729],⟨areaIndex (5,7,8),true,(80777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[722, 3, 766, 776, 770, 48, 10],⟨areaIndex (4,5,7),true,(163137/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(163137/1000000)⟩, ⟨areaIndex (5,7,8),true,(80777/500000)⟩, ⟨areaIndex (3,7,8),true,(169/1600)⟩,
   ⟨areaIndex (3,5,7),true,(18467/50000)⟩, ⟨areaIndex (2,7,9),true,(9323/62500)⟩, ⟨areaIndex (0,5,7),false,(526781/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(325453/500000)⟩, ⟨areaIndex (2,4,5),false,(650681/1000000)⟩, ⟨areaIndex (3,4,5),false,(291507/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(54839/500000)⟩, ⟨areaIndex (0,1,4),true,(151147/1000000)⟩, ⟨areaIndex (4,5,9),true,(3199/10000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[717, 12, 759, 46, 782, 52, 771],⟨areaIndex (0,5,7),true,(61569/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[718, 40, 19, 43, 783, 53, 772],⟨areaIndex (0,5,8),true,(196981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[718, 741, 17, 44, 11, 667],⟨areaIndex (2,5,8),false,(323853/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,3, false⟩,[20, 33, 758, 762, 731, 26, 776],⟨areaIndex (0,3,7),false,(53913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[21, 34, 759, 763, 63, 33],⟨areaIndex (1,7,9),true,(84133/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, false⟩,[719, 738, 34, 23, 732, 725],⟨areaIndex (0,4,8),false,(297013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[720, 739, 35, 24, 30, 726],⟨areaIndex (0,8,9),false,(432577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[721, 740, 36, 25, 724, 50],⟨areaIndex (1,3,8),false,(219333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[722, 741, 37, 26, 69, 749],⟨areaIndex (3,4,8),true,(53363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 10, 764, 45, 56, 67, 50],⟨areaIndex (2,3,7),true,(38741/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[675, 13, 757, 0, 675],⟨areaIndex (2,3,7),false,(22233/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[676, 14, 758, 1, 676],⟨areaIndex (3,5,7),false,(124059/200000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(124059/200000)⟩, ⟨areaIndex (2,3,7),false,(22233/50000)⟩, ⟨areaIndex (2,3,7),true,(38741/200000)⟩,
   ⟨areaIndex (3,4,8),true,(53363/500000)⟩, ⟨areaIndex (1,3,8),false,(219333/500000)⟩, ⟨areaIndex (0,8,9),false,(432577/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(297013/500000)⟩, ⟨areaIndex (1,7,9),true,(84133/500000)⟩, ⟨areaIndex (0,3,7),false,(53913/125000)⟩,
   ⟨areaIndex (2,5,8),false,(323853/500000)⟩, ⟨areaIndex (0,5,8),true,(196981/1000000)⟩, ⟨areaIndex (0,5,7),true,(61569/500000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 12, 759, 761, 18, 20],⟨areaIndex (3,4,7),false,(253253/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 14, 40, 760, 798, 795, 69],⟨areaIndex (0,1,7),true,(25207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[1, 44, 16, 5, 1],⟨areaIndex (4,7,8),false,(58831/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[3, 16, 17, 754, 736, 20],⟨areaIndex (0,5,8),false,(84661/125000)⟩⟩,
   .support 80 ⟨areaIndex (1,3,9), areaIndex (3,8,9), areaIndex (1,8,9), (1156/625)⟩ [32, 51] ⟨areaIndex (1,3,9),false,(591541/1000000)⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,3,9),false,(591541/1000000)⟩, ⟨areaIndex (0,5,8),false,(84661/125000)⟩, ⟨areaIndex (4,7,8),false,(58831/200000)⟩,
   ⟨areaIndex (0,1,7),true,(25207/200000)⟩, ⟨areaIndex (3,4,7),false,(253253/500000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(396677/1000000)⟩, ⟨areaIndex (0,1,3),false,(97471568183/125000000000)⟩,
   ⟨areaIndex (0,1,4),true,(151147/1000000)⟩, ⟨areaIndex (0,1,4),false,(140017/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(25207/200000)⟩, ⟨areaIndex (0,1,8),true,(323081/1000000)⟩, ⟨areaIndex (0,1,9),true,(193559/500000)⟩,
   ⟨areaIndex (0,1,9),false,(79022648229/125000000000)⟩, ⟨areaIndex (0,2,5),true,(54469/500000)⟩, ⟨areaIndex (0,2,9),false,(320217803949/500000000000)⟩,
   ⟨areaIndex (0,3,4),true,(387339/1000000)⟩, ⟨areaIndex (0,3,5),true,(382819/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(119703/1000000)⟩, ⟨areaIndex (0,3,7),false,(53913/125000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(20529/125000)⟩, ⟨areaIndex (0,3,9),false,(687167/1000000)⟩, ⟨areaIndex (0,4,7),true,(4617/31250)⟩,
   ⟨areaIndex (0,4,8),true,(187633/1000000)⟩, ⟨areaIndex (0,4,8),false,(297013/500000)⟩, ⟨areaIndex (0,4,9),true,(43859/100000)⟩,
   ⟨areaIndex (0,5,7),true,(61569/500000)⟩, ⟨areaIndex (0,5,7),false,(526781/1000000)⟩, ⟨areaIndex (0,5,8),true,(196981/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(84661/125000)⟩, ⟨areaIndex (0,5,9),true,(42421/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(157957/1000000)⟩, ⟨areaIndex (0,8,9),false,(432577/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(54839/500000)⟩, ⟨areaIndex (1,2,5),false,(770847/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(705443/1000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),true,(705443/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,8),false,(219333/500000)⟩,
   ⟨areaIndex (1,3,9),true,(116449/1000000)⟩, ⟨areaIndex (1,3,9),false,(591541/1000000)⟩, ⟨areaIndex (1,4,5),true,(16473/125000)⟩,
   ⟨areaIndex (1,4,5),false,(140017/250000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(16043/50000)⟩,
   ⟨areaIndex (1,4,9),true,(72811/100000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,9),true,(116581/250000)⟩,
   ⟨areaIndex (1,5,9),false,(48115859791/50000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(84133/500000)⟩,
   ⟨areaIndex (1,7,9),false,(413167/1000000)⟩, ⟨areaIndex (1,8,9),true,(256897/1000000)⟩, ⟨areaIndex (1,8,9),false,(96089/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(38741/200000)⟩, ⟨areaIndex (2,3,7),false,(22233/50000)⟩,
   ⟨areaIndex (2,4,5),true,(174547/500000)⟩, ⟨areaIndex (2,4,5),false,(650681/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),false,(43142349991/50000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(291507/1000000)⟩, ⟨areaIndex (3,5,7),true,(18467/50000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),false,(347369/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(163137/1000000)⟩, ⟨areaIndex (4,5,9),true,(3199/10000)⟩, ⟨areaIndex (4,5,9),false,(88999483683/125000000000)⟩,
   ⟨areaIndex (4,7,8),true,(6743/50000)⟩, ⟨areaIndex (4,7,8),false,(58831/200000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hsub : exported.all (state60.contains) = true := by decide +kernel
  intro e he
  exact hb61 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmpmStage2
