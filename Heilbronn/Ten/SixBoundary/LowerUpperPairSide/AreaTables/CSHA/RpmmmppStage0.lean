module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rpmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((62747/500000),(10351/40000)), ((13293/125000),(486671/1000000)), ((463759/1000000),(419137/500000)), ((63173/125000),(907/1000)), ((163313/1000000),(486671/1000000)), ((828603/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((54741/125000),(835929/1000000)), ((192429/500000),(677373/1000000)), ((176089/1000000),(550777/1000000)), ((250433/500000),(773219/1000000)), ((104393/125000),(1)), ((170087/500000),(733571/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(208215380529/500000000000)⟩, ⟨areaIndex (2,8,9),false,(625658099349/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(876441153389/1000000000000)⟩,
   ⟨areaIndex (2,4,9),false,(378319736333/500000000000)⟩, ⟨areaIndex (2,4,5),false,(546934699391/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(956870413/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(404372761/500000000)⟩, ⟨areaIndex (1,5,9),false,(121458359303/125000000000)⟩, ⟨areaIndex (1,4,5),false,(486671/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(123763751/125000000)⟩, ⟨areaIndex (1,3,4),false,(108108097363/125000000000)⟩, ⟨areaIndex (0,8,9),false,(15248055337/25000000000)⟩,
   ⟨areaIndex (0,5,9),false,(437253/500000)⟩, ⟨areaIndex (0,4,9),false,(20986149129/25000000000)⟩, ⟨areaIndex (0,4,5),false,(212798354763/500000000000)⟩,
   ⟨areaIndex (0,3,8),false,(58083054979/100000000000)⟩, ⟨areaIndex (0,3,5),false,(437253/500000)⟩, ⟨areaIndex (0,3,4),false,(81246502443/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(397074966559/500000000000)⟩, ⟨areaIndex (0,1,9),false,(122461111029/250000000000)⟩, ⟨areaIndex (0,1,5),false,(212798354763/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(486671/1000000)⟩, ⟨areaIndex (0,1,3),false,(22969892359/40000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,4),true,(513329/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(25085110673/250000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(23265080041/250000000000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(25545667907/125000000000)⟩, ⟨areaIndex (0,2,7),true,(171796944197/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(66065715863/250000000000)⟩, ⟨areaIndex (0,2,4),true,(7720221727/20000000000)⟩, ⟨areaIndex (0,2,3),true,(30167140651/100000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (208215380529/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (625658099349/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (876441153389/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (378319736333/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (546934699391/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956870413/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (404372761/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (121458359303/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (486671/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123763751/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (108108097363/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (15248055337/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (437253/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (20986149129/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (212798354763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (58083054979/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (437253/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (81246502443/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (397074966559/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (122461111029/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (212798354763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (486671/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (22969892359/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (513329/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (25085110673/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (23265080041/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (25545667907/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (171796944197/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (66065715863/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7720221727/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30167140651/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,5,7) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,3,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,4,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 3 1 5 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 2 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 3 4 7 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 3 5 7 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 4 5 7 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 7 2 3 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 4 2 5 7 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 4 0 7 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 5 0 3 7 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 1 2 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 4 8 1 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 9 0 1 3 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 0 2 3 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 8 0 3 4 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 8 0 3 4 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 0 4 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 0 1 4 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 8 9 2 3 5 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,1,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,4,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,3,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,4,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,5,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,7,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (1,4,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (1,8,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (2,3,4) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,5,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,8,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 4 3 5 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 4 0 3 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 4 8 1 2 5 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 7 8 2 3 4 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 8 9 0 1 3 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 8 9 0 2 3 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 8 9 0 3 5 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,5,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,3,4,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,3,4,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (2,5,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (2,5,8,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms76 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms77 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation78 : Relation := .fan (0,8,9) 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (1,5,7) 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (1,5,9) 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (2,3,5) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (2,5,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 0 7 1 2 5 9

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 3 5 1 2 4 8

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 4 8 0 1 2 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 5 7 0 4 8 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (1,3,5,7)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (1,5,7,8)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (1,5,7,9)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (2,3,5,7)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (2,3,7,8)

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .fan (1,3,4) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (1,4,5) 8

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 1 8 0 3 4 5

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 4 8 0 1 2 3

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 5 7 0 3 4 8

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (0,3,4,5)

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (2,3,5,8)

def clause104 : Clause := [(relation104.index facts true).getD []]

def terms105 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause105 : Clause := [(terms105.index facts).getD []]

theorem clause105_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause105).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms105 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms105,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation106 : Relation := .fan (0,3,5) 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .fan (0,4,9) 8

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .fan (1,3,5) 7

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .affine (0,3,5,7)

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .fan (0,5,9) 7

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .fan (0,5,9) 8

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .fan (2,4,5) 8

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 0 8 1 2 5 9

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .six 2 5 1 3 7 9

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .six 5 9 1 2 4 8

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .six 8 9 0 3 4 7

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .affine (0,2,4,8)

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .affine (0,4,7,9)

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .affine (0,4,8,9)

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .plucker ⟨0,1,4,8,9⟩

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause133 : Clause := [(relation133.index facts false).getD []]

def relation134 : Relation := .plucker ⟨0,3,5,7,9⟩

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .plucker ⟨3,0,1,2,5⟩

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause136 : Clause := [(relation136.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hs,
   clause76_holds S hs,
   clause77_holds S hs,
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   clause105_holds S hs,
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 30],⟨areaIndex (4,7,8),false,(26577/125000)⟩⟩, .regular ⟨.polynomial 1,[22, 60, 47],⟨areaIndex (0,1,8),false,(300671/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 66, 35],⟨areaIndex (0,4,7),false,(313233/500000)⟩⟩, .regular ⟨.polynomial 3,[60, 58, 27],⟨areaIndex (0,5,7),true,(14317/50000)⟩⟩,
   .regular ⟨.polynomial 4,[78, 70, 77, 75, 22],⟨areaIndex (0,1,3),true,(93627/500000)⟩⟩, .regular ⟨.polynomial 5,[79, 63, 78, 72, 23],⟨areaIndex (0,1,9),true,(153069/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 66, 79, 70, 23],⟨areaIndex (0,1,7),true,(96239/1000000)⟩⟩, .regular ⟨.polynomial 7,[72, 66, 70, 68, 24],⟨areaIndex (0,5,8),true,(27849/250000)⟩⟩,
   .regular ⟨.polynomial 8,[72, 66, 70, 68, 25],⟨areaIndex (0,7,9),true,(891/8000)⟩⟩, .regular ⟨.polynomial 9,[83, 60, 82, 62, 31],⟨areaIndex (1,2,4),true,(64159/500000)⟩⟩,
   .regular ⟨.polynomial 10,[84, 53, 82, 62, 29],⟨areaIndex (1,2,5),true,(18677/125000)⟩⟩, .regular ⟨.polynomial 11,[62, 54, 60, 59, 20],⟨areaIndex (1,4,9),true,(77203/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(77203/200000)⟩, ⟨areaIndex (1,2,5),true,(18677/125000)⟩, ⟨areaIndex (1,2,4),true,(64159/500000)⟩,
   ⟨areaIndex (0,7,9),true,(891/8000)⟩, ⟨areaIndex (0,5,8),true,(27849/250000)⟩, ⟨areaIndex (0,1,7),true,(96239/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(153069/1000000)⟩, ⟨areaIndex (0,1,3),true,(93627/500000)⟩, ⟨areaIndex (0,5,7),true,(14317/50000)⟩,
   ⟨areaIndex (0,4,7),false,(313233/500000)⟩, ⟨areaIndex (0,1,8),false,(300671/1000000)⟩, ⟨areaIndex (4,7,8),false,(26577/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[83, 44, 78, 52, 18],⟨areaIndex (0,3,9),true,(22899/200000)⟩⟩, .regular ⟨.polynomial 13,[83, 59, 72, 3, 34],⟨areaIndex (2,4,8),true,(19657/200000)⟩⟩,
   .regular ⟨.polynomial 14,[80, 60, 73, 65, 35],⟨areaIndex (3,4,8),true,(230713/1000000)⟩⟩, .regular ⟨.polynomial 15,[74, 3, 73, 61, 36],⟨areaIndex (4,8,9),true,(12899/62500)⟩⟩,
   .regular ⟨.polynomial 16,[55, 47, 51, 50, 21],⟨areaIndex (4,5,9),true,(94567/1000000)⟩⟩, .regular ⟨.polynomial 17,[80, 63, 76, 67, 17],⟨areaIndex (0,1,8),true,(15577/125000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 42, 48, 44, 17],⟨areaIndex (3,5,8),true,(70797/500000)⟩⟩, .regular ⟨.polynomial 19,[45, 42, 3, 43, 18],⟨areaIndex (5,8,9),true,(130953/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 43, 11, 0, 31],⟨areaIndex (5,7,9),true,(32433/250000)⟩⟩, .regular ⟨.polynomial 21,[61, 4, 56, 53, 24],⟨areaIndex (3,5,9),true,(24231/250000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 9, 1, 17, 65, 86, 38],⟨areaIndex (1,7,9),true,(138111/1000000)⟩⟩, .regular ⟨.polynomial 23,[60, 10, 2, 94, 58, 87, 39],⟨areaIndex (2,7,9),true,(38771/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(38771/250000)⟩, ⟨areaIndex (1,7,9),true,(138111/1000000)⟩, ⟨areaIndex (3,5,9),true,(24231/250000)⟩,
   ⟨areaIndex (5,7,9),true,(32433/250000)⟩, ⟨areaIndex (5,8,9),true,(130953/1000000)⟩, ⟨areaIndex (3,5,8),true,(70797/500000)⟩,
   ⟨areaIndex (0,1,8),true,(15577/125000)⟩, ⟨areaIndex (4,5,9),true,(94567/1000000)⟩, ⟨areaIndex (4,8,9),true,(12899/62500)⟩,
   ⟨areaIndex (3,4,8),true,(230713/1000000)⟩, ⟨areaIndex (2,4,8),true,(19657/200000)⟩, ⟨areaIndex (0,3,9),true,(22899/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[49, 11, 47, 90, 8, 88, 39],⟨areaIndex (4,7,9),true,(162497/1000000)⟩⟩, .regular ⟨.polynomial 25,[49, 12, 48, 90, 5, 89, 40],⟨areaIndex (5,7,9),true,(7521/50000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 84, 49, 87, 0, 85, 23],⟨areaIndex (5,8,9),true,(13917/100000)⟩⟩, .regular ⟨.polynomial 27,[5, 95, 62, 91, 67, 23, 32],⟨areaIndex (0,7,9),true,(56341/500000)⟩⟩,
   .regular ⟨.polynomial 28,[65, 74, 52, 18, 64, 75, 36],⟨areaIndex (2,7,8),true,(95607/1000000)⟩⟩, .regular ⟨.polynomial 29,[52, 99, 83, 67, 1, 15, 32],⟨areaIndex (0,7,8),true,(48187/500000)⟩⟩,
   .regular ⟨.polynomial 30,[94, 65, 59, 99, 17, 67, 35],⟨areaIndex (0,7,9),true,(126519/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 6, 74, 69, 83, 58, 33],⟨areaIndex (1,4,7),true,(111211/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[85, 58, 73, 78, 21, 17, 41],⟨areaIndex (2,4,8),true,(54369/500000)⟩⟩, .regular ⟨.polynomial 33,[28, 7, 97, 76, 26, 11, 45],⟨areaIndex (1,3,7),true,(116679/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[105, 8, 98, 69, 102, 12, 46],⟨areaIndex (2,3,7),true,(144733/1000000)⟩⟩, .regular ⟨.polynomial 35,[101, 59, 69, 5, 96, 65, 51],⟨areaIndex (4,7,8),true,(93949/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(93949/1000000)⟩, ⟨areaIndex (2,3,7),true,(144733/1000000)⟩, ⟨areaIndex (1,3,7),true,(116679/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(54369/500000)⟩, ⟨areaIndex (1,4,7),true,(111211/1000000)⟩, ⟨areaIndex (0,7,9),true,(126519/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(48187/500000)⟩, ⟨areaIndex (2,7,8),true,(95607/1000000)⟩, ⟨areaIndex (0,7,9),true,(56341/500000)⟩,
   ⟨areaIndex (5,8,9),true,(13917/100000)⟩, ⟨areaIndex (5,7,9),true,(7521/50000)⟩, ⟨areaIndex (4,7,9),true,(162497/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[102, 59, 68, 6, 23, 0, 49],⟨areaIndex (3,7,8),true,(100377/1000000)⟩⟩, .regular ⟨.polynomial 37,[98, 60, 20, 7, 95, 61, 49],⟨areaIndex (4,7,8),true,(47061/500000)⟩⟩,
   .regular ⟨.polynomial 38,[111, 61, 84, 7, 97, 15, 36],⟨areaIndex (4,7,9),true,(168149/1000000)⟩⟩, .regular ⟨.polynomial 39,[80, 62, 76, 67, 4, 12, 40],⟨areaIndex (3,5,7),true,(22103/125000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 99, 86],⟨areaIndex (0,1,4),true,(38827/125000)⟩⟩, .regular ⟨.polynomial 41,[105, 11, 4],⟨areaIndex (0,3,8),true,(289751/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[101, 12, 4],⟨areaIndex (0,4,7),true,(35437/125000)⟩⟩, .regular ⟨.polynomial 43,[35, 13, 67],⟨areaIndex (0,5,7),true,(30077/100000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 13, 67],⟨areaIndex (0,8,9),true,(315893/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 87, 8],⟨areaIndex (1,3,8),true,(38757/125000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 23, 7],⟨areaIndex (1,4,9),true,(417471/1000000)⟩⟩, .regular ⟨.polynomial 47,[14, 83, 73],⟨areaIndex (2,4,5),true,(147369/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(147369/500000)⟩, ⟨areaIndex (1,4,9),true,(417471/1000000)⟩, ⟨areaIndex (1,3,8),true,(38757/125000)⟩,
   ⟨areaIndex (0,8,9),true,(315893/1000000)⟩, ⟨areaIndex (0,5,7),true,(30077/100000)⟩, ⟨areaIndex (0,4,7),true,(35437/125000)⟩,
   ⟨areaIndex (0,3,8),true,(289751/1000000)⟩, ⟨areaIndex (0,1,4),true,(38827/125000)⟩, ⟨areaIndex (3,5,7),true,(22103/125000)⟩,
   ⟨areaIndex (4,7,9),true,(168149/1000000)⟩, ⟨areaIndex (4,7,8),true,(47061/500000)⟩, ⟨areaIndex (3,7,8),true,(100377/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[84, 19, 72],⟨areaIndex (2,5,7),true,(281607/1000000)⟩⟩, .regular ⟨.polynomial 49,[20, 25, 72],⟨areaIndex (2,8,9),true,(343691/1000000)⟩⟩,
   .support 50 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [7, 71] ⟨areaIndex (1,4,7),true,(37157/250000)⟩, .regular ⟨.polynomial 51,[85],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 52,[4],⟨areaIndex (2,3,4),false,(352631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[74, 99, 112, 35, 48, 70],⟨areaIndex (0,3,8),false,(58271/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[75, 100, 113, 36, 74, 68],⟨areaIndex (0,5,8),false,(86067/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[76, 101, 114, 37, 49, 68],⟨areaIndex (0,8,9),false,(489369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[77, 102, 115, 38, 125, 45, 60],⟨areaIndex (2,5,8),false,(258851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[78, 103, 116, 39, 44, 106, 89],⟨areaIndex (3,8,9),true,(97107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[79, 104, 117, 40, 116, 11],⟨areaIndex (4,8,9),true,(42479/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,5, true⟩,[76, 44, 118, 17, 124, 120],⟨areaIndex (0,5,8),true,(28157/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(28157/250000)⟩, ⟨areaIndex (4,8,9),true,(42479/200000)⟩, ⟨areaIndex (3,8,9),true,(97107/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(258851/1000000)⟩, ⟨areaIndex (0,8,9),false,(489369/1000000)⟩, ⟨areaIndex (0,5,8),false,(86067/250000)⟩,
   ⟨areaIndex (0,3,8),false,(58271/125000)⟩, ⟨areaIndex (2,3,4),false,(352631/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,4,7),true,(37157/250000)⟩, ⟨areaIndex (2,8,9),true,(343691/1000000)⟩, ⟨areaIndex (2,5,7),true,(281607/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[76, 20, 16, 124, 54, 109, 103],⟨areaIndex (1,7,9),true,(169059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[77, 21, 17, 125, 128, 101, 96],⟨areaIndex (2,7,9),true,(179431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[8, 25, 32, 126, 78, 7],⟨areaIndex (0,5,7),false,(580423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[9, 26, 33, 127, 128, 44],⟨areaIndex (3,5,7),true,(88841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[77, 5, 19, 123, 23, 58],⟨areaIndex (0,1,8),true,(66923/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[78, 6, 20, 124, 78],⟨areaIndex (4,8,9),false,(430553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[3, 90, 36, 6, 131, 2],⟨areaIndex (3,5,8),true,(36419/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[4, 91, 37, 7, 123, 41],⟨areaIndex (5,8,9),true,(70193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[80, 42, 37, 24, 142, 57, 120],⟨areaIndex (1,2,7),true,(101161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[81, 1, 24, 9, 143, 58, 121],⟨areaIndex (1,2,8),true,(56689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[14, 93, 39, 40, 139, 13, 72],⟨areaIndex (2,5,7),false,(499993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[15, 94, 40, 41, 137, 56, 103],⟨areaIndex (3,4,7),true,(121409/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(121409/500000)⟩, ⟨areaIndex (2,5,7),false,(499993/1000000)⟩, ⟨areaIndex (1,2,8),true,(56689/500000)⟩,
   ⟨areaIndex (1,2,7),true,(101161/1000000)⟩, ⟨areaIndex (5,8,9),true,(70193/500000)⟩, ⟨areaIndex (3,5,8),true,(36419/250000)⟩,
   ⟨areaIndex (4,8,9),false,(430553/1000000)⟩, ⟨areaIndex (0,1,8),true,(66923/500000)⟩, ⟨areaIndex (3,5,7),true,(88841/500000)⟩,
   ⟨areaIndex (0,5,7),false,(580423/1000000)⟩, ⟨areaIndex (2,7,9),true,(179431/1000000)⟩, ⟨areaIndex (1,7,9),true,(169059/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[16, 95, 41, 42, 137, 5, 50],⟨areaIndex (3,5,7),true,(55749/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[17, 96, 42, 43, 131, 14],⟨areaIndex (4,7,9),true,(186799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[18, 97, 43, 44, 130, 6],⟨areaIndex (5,7,9),true,(84091/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[83, 101, 119, 121, 6, 113, 26],⟨areaIndex (2,7,8),true,(130601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[23, 4, 114, 41, 6, 30, 122],⟨areaIndex (1,7,8),true,(64319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[80, 3, 15, 115, 151, 36, 71],⟨areaIndex (0,1,7),true,(151989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 102, 2, 114, 113, 3],⟨areaIndex (5,8,9),true,(10023/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[81, 0, 29, 115, 148, 135],⟨areaIndex (0,5,8),true,(60997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[82, 1, 30, 116, 69, 123],⟨areaIndex (1,5,8),true,(5049/50000)⟩⟩, .regular ⟨.polynomial 0,[44, 43],⟨areaIndex (0,3,4),true,(701349/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[45, 106],⟨areaIndex (0,3,5),true,(700227/1000000)⟩⟩, .regular ⟨.polynomial 54,[46, 107],⟨areaIndex (2,3,5),true,(700227/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(700227/1000000)⟩, ⟨areaIndex (0,3,5),true,(700227/1000000)⟩, ⟨areaIndex (0,3,4),true,(701349/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(5049/50000)⟩, ⟨areaIndex (0,5,8),true,(60997/500000)⟩, ⟨areaIndex (5,8,9),true,(10023/62500)⟩,
   ⟨areaIndex (0,1,7),true,(151989/1000000)⟩, ⟨areaIndex (1,7,8),true,(64319/500000)⟩, ⟨areaIndex (2,7,8),true,(130601/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(84091/500000)⟩, ⟨areaIndex (4,7,9),true,(186799/1000000)⟩, ⟨areaIndex (3,5,7),true,(55749/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 1,[19, 143, 130],⟨areaIndex (0,1,4),true,(159923/500000)⟩⟩, .regular ⟨.polynomial 2,[102, 149, 13],⟨areaIndex (0,4,7),false,(59581/125000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 56, 110],⟨areaIndex (0,5,7),true,(38921/125000)⟩⟩, .regular ⟨.polynomial 55,[36, 26, 13],⟨areaIndex (1,4,9),true,(252243/500000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 27, 111],⟨areaIndex (1,8,9),true,(390697/1000000)⟩⟩, .regular ⟨.polynomial 57,[54, 127, 17],⟨areaIndex (2,3,4),true,(480551/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[126, 14, 114],⟨areaIndex (2,5,7),true,(316601/1000000)⟩⟩, .regular ⟨.polynomial 59,[15, 29, 114],⟨areaIndex (2,8,9),true,(50379/125000)⟩⟩,
   .regular ⟨.polynomial 4,[166, 10, 7, 163, 110],⟨areaIndex (0,1,3),true,(203631/1000000)⟩⟩, .regular ⟨.polynomial 5,[167, 151, 8, 160, 111],⟨areaIndex (0,1,9),true,(8179/50000)⟩⟩,
   .regular ⟨.polynomial 60,[168, 6, 9, 146, 113],⟨areaIndex (1,2,4),true,(19563/125000)⟩⟩, .regular ⟨.polynomial 12,[166, 127, 13, 135, 42],⟨areaIndex (0,3,9),true,(16533/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(16533/125000)⟩, ⟨areaIndex (1,2,4),true,(19563/125000)⟩, ⟨areaIndex (0,1,9),true,(8179/50000)⟩,
   ⟨areaIndex (0,1,3),true,(203631/1000000)⟩, ⟨areaIndex (2,8,9),true,(50379/125000)⟩, ⟨areaIndex (2,5,7),true,(316601/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(480551/1000000)⟩, ⟨areaIndex (1,8,9),true,(390697/1000000)⟩, ⟨areaIndex (1,4,9),true,(252243/500000)⟩,
   ⟨areaIndex (0,5,7),true,(38921/125000)⟩, ⟨areaIndex (0,4,7),false,(59581/125000)⟩, ⟨areaIndex (0,1,4),true,(159923/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[12, 128, 136, 130, 43],⟨areaIndex (3,5,9),true,(104599/1000000)⟩⟩, .regular ⟨.polynomial 15,[156, 9, 155, 143, 118],⟨areaIndex (4,8,9),true,(229023/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 1, 133, 132, 46],⟨areaIndex (4,5,9),true,(2103/20000)⟩⟩, .regular ⟨.polynomial 62,[158, 10, 54, 145, 33],⟨areaIndex (0,1,8),true,(9539/62500)⟩⟩,
   .regular ⟨.polynomial 20,[156, 123, 69, 21, 44],⟨areaIndex (5,7,9),true,(43337/250000)⟩⟩, .regular ⟨.polynomial 23,[10, 5, 0, 172, 136, 165, 117],⟨areaIndex (2,7,9),true,(90743/500000)⟩⟩,
   .regular ⟨.polynomial 24,[64, 6, 125, 20, 4, 166, 48],⟨areaIndex (4,7,9),true,(212313/1000000)⟩⟩, .regular ⟨.polynomial 25,[127, 7, 126, 20, 24, 167, 49],⟨areaIndex (5,7,9),true,(99037/500000)⟩⟩,
   .regular ⟨.polynomial 63,[31, 163, 128, 22, 67, 165, 18],⟨areaIndex (3,5,8),true,(49987/250000)⟩⟩, .regular ⟨.polynomial 26,[129, 163, 128, 166, 1, 164, 19],⟨areaIndex (5,8,9),true,(48053/250000)⟩⟩,
   .regular ⟨.polynomial 64,[170, 73, 69, 176, 64, 144, 53],⟨areaIndex (0,7,8),true,(53743/500000)⟩⟩, .regular ⟨.polynomial 30,[171, 142, 136, 176, 11, 16, 55],⟨areaIndex (0,7,9),true,(18053/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(18053/125000)⟩, ⟨areaIndex (0,7,8),true,(53743/500000)⟩, ⟨areaIndex (5,8,9),true,(48053/250000)⟩,
   ⟨areaIndex (3,5,8),true,(49987/250000)⟩, ⟨areaIndex (5,7,9),true,(99037/500000)⟩, ⟨areaIndex (4,7,9),true,(212313/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(90743/500000)⟩, ⟨areaIndex (5,7,9),true,(43337/250000)⟩, ⟨areaIndex (0,1,8),true,(9539/62500)⟩,
   ⟨areaIndex (4,5,9),true,(2103/20000)⟩, ⟨areaIndex (4,8,9),true,(229023/1000000)⟩, ⟨areaIndex (3,5,9),true,(104599/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 65,[97, 10, 143, 154, 160, 134, 115],⟨areaIndex (2,4,8),true,(55271/500000)⟩⟩, .regular ⟨.polynomial 35,[27, 133, 143, 2, 170, 72, 125],⟨areaIndex (4,7,8),true,(96697/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 133, 142, 3, 14, 0, 123],⟨areaIndex (3,7,8),true,(26211/250000)⟩⟩, .regular ⟨.polynomial 66,[21, 135, 145, 35, 63, 0, 59],⟨areaIndex (4,7,8),true,(19347/200000)⟩⟩,
   .regular ⟨.polynomial 67,[19, 135, 176, 23, 34, 54, 56],⟨areaIndex (1,3,7),true,(71553/500000)⟩⟩, .regular ⟨.polynomial 68,[184, 136, 177, 21, 181, 55, 57],⟨areaIndex (2,3,7),true,(42003/250000)⟩⟩,
   .regular ⟨.polynomial 69,[31, 137, 27, 56, 178, 8, 58],⟨areaIndex (3,5,7),true,(46277/200000)⟩⟩, .regular ⟨.polynomial 40,[15, 174, 161],⟨areaIndex (0,1,4),true,(5291/15625)⟩⟩,
   .regular ⟨.polynomial 42,[175, 9, 4],⟨areaIndex (0,4,7),true,(297221/1000000)⟩⟩, .regular ⟨.polynomial 43,[37, 10, 141],⟨areaIndex (0,5,7),true,(4031/12500)⟩⟩,
   .regular ⟨.polynomial 70,[130, 10, 14],⟨areaIndex (0,5,7),false,(66501/125000)⟩⟩, .regular ⟨.polynomial 44,[12, 11, 142],⟨areaIndex (0,8,9),true,(34491/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(34491/100000)⟩, ⟨areaIndex (0,5,7),false,(66501/125000)⟩, ⟨areaIndex (0,5,7),true,(4031/12500)⟩,
   ⟨areaIndex (0,4,7),true,(297221/1000000)⟩, ⟨areaIndex (0,1,4),true,(5291/15625)⟩, ⟨areaIndex (3,5,7),true,(46277/200000)⟩,
   ⟨areaIndex (2,3,7),true,(42003/250000)⟩, ⟨areaIndex (1,3,7),true,(71553/500000)⟩, ⟨areaIndex (4,7,8),true,(19347/200000)⟩,
   ⟨areaIndex (3,7,8),true,(26211/250000)⟩, ⟨areaIndex (4,7,8),true,(96697/1000000)⟩, ⟨areaIndex (2,4,8),true,(55271/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 71,[7, 69, 48],⟨areaIndex (1,3,4),true,(66819/125000)⟩⟩, .regular ⟨.polynomial 45,[8, 44, 10],⟨areaIndex (1,3,8),true,(94147/250000)⟩⟩,
   .regular ⟨.polynomial 46,[71, 61, 19],⟨areaIndex (1,4,9),true,(53/100)⟩⟩, .regular ⟨.polynomial 72,[9, 161, 51],⟨areaIndex (2,3,4),true,(50383/100000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 160, 150],⟨areaIndex (2,4,5),true,(148271/500000)⟩⟩, .regular ⟨.polynomial 73,[34, 23, 21],⟨areaIndex (2,5,9),true,(696161/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[162, 128, 20],⟨areaIndex (2,8,9),false,(59123/100000)⟩⟩, .regular ⟨.polynomial 49,[51, 25, 150],⟨areaIndex (2,8,9),true,(405087/1000000)⟩⟩,
   .support 75 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [12, 42] ⟨areaIndex (0,1,7),true,(11303/62500)⟩, .support 50 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [12, 150] ⟨areaIndex (1,4,7),true,(9739/62500)⟩,
   .support 76 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [2, 74] ⟨areaIndex (0,2,9),true,(105653/500000)⟩, .regular ⟨.polynomial 52,[7],⟨areaIndex (2,4,5),false,(49617/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(49617/100000)⟩, ⟨areaIndex (0,2,9),true,(105653/500000)⟩, ⟨areaIndex (1,4,7),true,(9739/62500)⟩,
   ⟨areaIndex (0,1,7),true,(11303/62500)⟩, ⟨areaIndex (2,8,9),true,(405087/1000000)⟩, ⟨areaIndex (2,8,9),false,(59123/100000)⟩,
   ⟨areaIndex (2,5,9),true,(696161/1000000)⟩, ⟨areaIndex (2,4,5),true,(148271/500000)⟩, ⟨areaIndex (2,3,4),true,(50383/100000)⟩,
   ⟨areaIndex (1,4,9),true,(53/100)⟩, ⟨areaIndex (1,3,8),true,(94147/250000)⟩, ⟨areaIndex (1,3,4),true,(66819/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 52,[7],⟨areaIndex (2,3,4),false,(351729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[154, 179, 192, 33, 40, 150],⟨areaIndex (0,3,8),false,(231519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[155, 180, 193, 34, 40, 147],⟨areaIndex (0,8,9),false,(487361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[156, 181, 194, 35, 204, 124, 3],⟨areaIndex (2,5,8),false,(7109/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[157, 182, 195, 36, 54, 15],⟨areaIndex (3,4,8),true,(236173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[158, 183, 196, 37, 195, 14],⟨areaIndex (4,8,9),true,(233899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[154, 23, 20, 202, 44, 187, 181],⟨areaIndex (1,7,9),true,(43897/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[155, 24, 21, 203, 8, 179, 13],⟨areaIndex (2,7,9),true,(94223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[153, 37, 32, 23, 214, 45, 192],⟨areaIndex (1,2,7),true,(4157/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[154, 3, 21, 200, 25, 47],⟨areaIndex (0,1,8),true,(31451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[155, 4, 22, 201, 212, 11],⟨areaIndex (0,2,8),true,(182013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[156, 5, 23, 202, 217, 48, 195],⟨areaIndex (1,2,8),true,(29773/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(29773/250000)⟩, ⟨areaIndex (0,2,8),true,(182013/1000000)⟩, ⟨areaIndex (0,1,8),true,(31451/200000)⟩,
   ⟨areaIndex (1,2,7),true,(4157/40000)⟩, ⟨areaIndex (2,7,9),true,(94223/500000)⟩, ⟨areaIndex (1,7,9),true,(43897/250000)⟩,
   ⟨areaIndex (4,8,9),true,(233899/1000000)⟩, ⟨areaIndex (3,4,8),true,(236173/1000000)⟩, ⟨areaIndex (2,5,8),false,(7109/31250)⟩,
   ⟨areaIndex (0,8,9),false,(487361/1000000)⟩, ⟨areaIndex (0,3,8),false,(231519/500000)⟩, ⟨areaIndex (2,3,4),false,(351729/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[157, 6, 24, 203, 157],⟨areaIndex (4,8,9),false,(6274/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[26, 169, 38, 65, 49, 48, 174],⟨areaIndex (3,8,9),true,(102207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[11, 169, 38, 39, 215, 10, 148],⟨areaIndex (2,5,7),false,(233229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[12, 170, 39, 40, 65, 10, 179],⟨areaIndex (3,4,7),true,(50303/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[13, 171, 40, 41, 65, 43, 51],⟨areaIndex (3,5,7),true,(123257/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[157, 175, 68, 195, 8, 187, 58],⟨areaIndex (2,7,8),true,(17227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[17, 2, 188, 36, 6, 28, 196],⟨areaIndex (1,7,8),true,(6991/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[4, 175, 1, 187, 19, 189],⟨areaIndex (2,4,8),false,(279781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[154, 46, 24, 188, 221, 208],⟨areaIndex (0,5,8),true,(32899/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[155, 47, 25, 189, 142, 196],⟨areaIndex (1,5,8),true,(106409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[156, 48, 26, 190, 102, 194],⟨areaIndex (2,3,8),false,(75247/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[28, 178, 15, 5, 12, 35],⟨areaIndex (0,7,8),true,(109029/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(109029/1000000)⟩, ⟨areaIndex (2,3,8),false,(75247/125000)⟩, ⟨areaIndex (1,5,8),true,(106409/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(32899/250000)⟩, ⟨areaIndex (2,4,8),false,(279781/1000000)⟩, ⟨areaIndex (1,7,8),true,(6991/50000)⟩,
   ⟨areaIndex (2,7,8),true,(17227/125000)⟩, ⟨areaIndex (3,5,7),true,(123257/500000)⟩, ⟨areaIndex (3,4,7),true,(50303/200000)⟩,
   ⟨areaIndex (2,5,7),false,(233229/500000)⟩, ⟨areaIndex (3,8,9),true,(102207/1000000)⟩, ⟨areaIndex (4,8,9),false,(6274/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[29, 179, 16, 6, 31, 182, 57],⟨areaIndex (4,5,7),true,(127849/1000000)⟩⟩, .regular ⟨.polynomial 0,[46, 45],⟨areaIndex (0,3,4),true,(708429/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[47, 182],⟨areaIndex (0,3,5),true,(352347/500000)⟩⟩, .regular ⟨.polynomial 77,[47, 182],⟨areaIndex (0,4,9),true,(139317/200000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 219, 206],⟨areaIndex (0,1,4),true,(68651/200000)⟩⟩, .regular ⟨.polynomial 2,[178, 225, 13],⟨areaIndex (0,4,7),false,(467951/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[9, 6, 186],⟨areaIndex (0,5,7),true,(2669/8000)⟩⟩, .regular ⟨.polynomial 78,[7, 55, 186],⟨areaIndex (0,8,9),true,(346453/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[34, 25, 61],⟨areaIndex (1,4,9),true,(21749/40000)⟩⟩, .regular ⟨.polynomial 79,[11, 14, 189],⟨areaIndex (1,5,7),true,(339229/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 27, 62],⟨areaIndex (1,5,9),true,(712891/1000000)⟩⟩, .regular ⟨.polynomial 56,[16, 28, 190],⟨areaIndex (1,8,9),true,(51051/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(51051/125000)⟩, ⟨areaIndex (1,5,9),true,(712891/1000000)⟩, ⟨areaIndex (1,5,7),true,(339229/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(21749/40000)⟩, ⟨areaIndex (0,8,9),true,(346453/1000000)⟩, ⟨areaIndex (0,5,7),true,(2669/8000)⟩,
   ⟨areaIndex (0,4,7),false,(467951/1000000)⟩, ⟨areaIndex (0,1,4),true,(68651/200000)⟩, ⟨areaIndex (0,4,9),true,(139317/200000)⟩,
   ⟨areaIndex (0,3,5),true,(352347/500000)⟩, ⟨areaIndex (0,3,4),true,(708429/1000000)⟩, ⟨areaIndex (4,5,7),true,(127849/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 57,[54, 206, 20],⟨areaIndex (2,3,4),true,(512527/1000000)⟩⟩, .regular ⟨.polynomial 81,[55, 78, 20],⟨areaIndex (2,3,5),true,(731127/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[206, 20, 194],⟨areaIndex (2,5,7),true,(40477/125000)⟩⟩, .regular ⟨.polynomial 82,[0, 31, 67],⟨areaIndex (2,5,9),true,(11099/15625)⟩⟩,
   .regular ⟨.polynomial 82,[174, 1, 32],⟨areaIndex (5,7,9),false,(18209/50000)⟩⟩, .regular ⟨.polynomial 59,[23, 33, 196],⟨areaIndex (2,8,9),true,(209631/500000)⟩⟩,
   .regular ⟨.polynomial 4,[248, 16, 13, 245, 192],⟨areaIndex (0,1,3),true,(26669/125000)⟩⟩, .regular ⟨.polynomial 60,[249, 10, 14, 227, 194],⟨areaIndex (1,2,4),true,(84199/500000)⟩⟩,
   .regular ⟨.polynomial 10,[250, 9, 248, 228, 195],⟨areaIndex (1,2,5),true,(153003/1000000)⟩⟩, .regular ⟨.polynomial 83,[0, 217, 229, 7, 179],⟨areaIndex (1,2,3),true,(18763/200000)⟩⟩,
   .regular ⟨.polynomial 12,[249, 210, 20, 218, 45],⟨areaIndex (0,3,9),true,(133539/1000000)⟩⟩, .regular ⟨.polynomial 61,[9, 211, 219, 213, 46],⟨areaIndex (3,5,9),true,(13619/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(13619/125000)⟩, ⟨areaIndex (0,3,9),true,(133539/1000000)⟩, ⟨areaIndex (1,2,3),true,(18763/200000)⟩,
   ⟨areaIndex (1,2,5),true,(153003/1000000)⟩, ⟨areaIndex (1,2,4),true,(84199/500000)⟩, ⟨areaIndex (0,1,3),true,(26669/125000)⟩,
   ⟨areaIndex (2,8,9),true,(209631/500000)⟩, ⟨areaIndex (5,7,9),false,(18209/50000)⟩, ⟨areaIndex (2,5,9),true,(11099/15625)⟩,
   ⟨areaIndex (2,5,7),true,(40477/125000)⟩, ⟨areaIndex (2,3,5),true,(731127/1000000)⟩, ⟨areaIndex (2,3,4),true,(512527/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 15,[239, 15, 20, 226, 201],⟨areaIndex (4,8,9),true,(29627/125000)⟩⟩, .regular ⟨.polynomial 84,[4, 75, 14, 217, 183],⟨areaIndex (1,5,8),true,(273/2500)⟩⟩,
   .regular ⟨.polynomial 16,[57, 2, 10, 216, 130],⟨areaIndex (4,5,9),true,(13557/125000)⟩⟩, .regular ⟨.polynomial 85,[20, 206, 75, 207, 10],⟨areaIndex (0,7,8),true,(61039/500000)⟩⟩,
   .regular ⟨.polynomial 62,[243, 16, 20, 230, 39],⟨areaIndex (0,1,8),true,(174833/1000000)⟩⟩, .regular ⟨.polynomial 22,[19, 6, 81, 10, 18, 249, 201],⟨areaIndex (1,7,9),true,(175937/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 7, 82, 257, 14, 250, 202],⟨areaIndex (2,7,9),true,(48329/250000)⟩⟩, .regular ⟨.polynomial 24,[75, 8, 210, 29, 6, 251, 53],⟨areaIndex (4,7,9),true,(54447/250000)⟩⟩,
   .regular ⟨.polynomial 25,[212, 9, 211, 29, 82, 252, 54],⟨areaIndex (5,7,9),true,(103481/500000)⟩⟩, .regular ⟨.polynomial 63,[40, 248, 213, 31, 78, 250, 27],⟨areaIndex (3,5,8),true,(105317/500000)⟩⟩,
   .regular ⟨.polynomial 26,[214, 30, 213, 251, 1, 249, 28],⟨areaIndex (5,8,9),true,(12379/62500)⟩⟩, .regular ⟨.polynomial 86,[14, 83, 19, 62, 243, 28, 198],⟨areaIndex (0,2,7),true,(93441/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(93441/500000)⟩, ⟨areaIndex (5,8,9),true,(12379/62500)⟩, ⟨areaIndex (3,5,8),true,(105317/500000)⟩,
   ⟨areaIndex (5,7,9),true,(103481/500000)⟩, ⟨areaIndex (4,7,9),true,(54447/250000)⟩, ⟨areaIndex (2,7,9),true,(48329/250000)⟩,
   ⟨areaIndex (1,7,9),true,(175937/1000000)⟩, ⟨areaIndex (0,1,8),true,(174833/1000000)⟩, ⟨areaIndex (0,7,8),true,(61039/500000)⟩,
   ⟨areaIndex (4,5,9),true,(13557/125000)⟩, ⟨areaIndex (1,5,8),true,(273/2500)⟩, ⟨areaIndex (4,8,9),true,(29627/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[256, 20, 221, 261, 13, 21, 140],⟨areaIndex (0,7,9),true,(147607/1000000)⟩⟩, .regular ⟨.polynomial 87,[17, 3, 239, 23, 49, 227, 202],⟨areaIndex (2,4,8),true,(28921/250000)⟩⟩,
   .regular ⟨.polynomial 88,[268, 13, 246, 253, 63, 240, 42],⟨areaIndex (0,1,9),true,(5623/31250)⟩⟩, .regular ⟨.polynomial 89,[254, 6, 31, 38, 35, 219, 76],⟨areaIndex (4,8,9),true,(120603/500000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 220, 230, 12, 257, 85, 212],⟨areaIndex (4,7,8),true,(99477/1000000)⟩⟩, .regular ⟨.polynomial 36,[39, 220, 229, 13, 18, 0, 210],⟨areaIndex (3,7,8),true,(53917/500000)⟩⟩,
   .regular ⟨.polynomial 66,[29, 222, 232, 48, 73, 0, 146],⟨areaIndex (4,7,8),true,(101939/1000000)⟩⟩, .regular ⟨.polynomial 67,[24, 222, 263, 31, 70, 53, 64],⟨areaIndex (1,3,7),true,(156573/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[271, 223, 264, 26, 8, 54, 65],⟨areaIndex (2,3,7),true,(176763/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 260, 247],⟨areaIndex (0,1,4),true,(360833/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[266, 18, 4],⟨areaIndex (0,3,8),true,(10091/31250)⟩⟩, .regular ⟨.polynomial 42,[262, 19, 4],⟨areaIndex (0,4,7),true,(317017/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(317017/1000000)⟩, ⟨areaIndex (0,3,8),true,(10091/31250)⟩, ⟨areaIndex (0,1,4),true,(360833/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(176763/1000000)⟩, ⟨areaIndex (1,3,7),true,(156573/1000000)⟩, ⟨areaIndex (4,7,8),true,(101939/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(53917/500000)⟩, ⟨areaIndex (4,7,8),true,(99477/1000000)⟩, ⟨areaIndex (4,8,9),true,(120603/500000)⟩,
   ⟨areaIndex (0,1,9),true,(5623/31250)⟩, ⟨areaIndex (2,4,8),true,(28921/250000)⟩, ⟨areaIndex (0,7,9),true,(147607/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 43,[51, 20, 228],⟨areaIndex (0,5,7),true,(173337/500000)⟩⟩, .regular ⟨.polynomial 70,[217, 12, 16],⟨areaIndex (0,5,7),false,(519937/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[1, 13, 17],⟨areaIndex (0,5,9),true,(701243/1000000)⟩⟩, .regular ⟨.polynomial 44,[23, 14, 230],⟨areaIndex (0,8,9),true,(72537/200000)⟩⟩,
   .regular ⟨.polynomial 90,[8, 42, 59],⟨areaIndex (1,3,5),true,(185579/250000)⟩⟩, .regular ⟨.polynomial 45,[9, 58, 11],⟨areaIndex (1,3,8),true,(404227/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[28, 59, 234],⟨areaIndex (1,5,7),true,(17101/50000)⟩⟩, .regular ⟨.polynomial 92,[0, 25, 22],⟨areaIndex (1,5,9),true,(724919/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 250, 64],⟨areaIndex (2,3,4),true,(260639/500000)⟩⟩, .regular ⟨.polynomial 93,[12, 42, 64],⟨areaIndex (2,3,5),true,(747093/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[13, 64, 16],⟨areaIndex (2,3,8),true,(422413/1000000)⟩⟩, .regular ⟨.polynomial 47,[21, 251, 241],⟨areaIndex (2,4,5),true,(75421/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(75421/250000)⟩, ⟨areaIndex (2,3,8),true,(422413/1000000)⟩, ⟨areaIndex (2,3,5),true,(747093/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(260639/500000)⟩, ⟨areaIndex (1,5,9),true,(724919/1000000)⟩, ⟨areaIndex (1,5,7),true,(17101/50000)⟩,
   ⟨areaIndex (1,3,8),true,(404227/1000000)⟩, ⟨areaIndex (1,3,5),true,(185579/250000)⟩, ⟨areaIndex (0,8,9),true,(72537/200000)⟩,
   ⟨areaIndex (0,5,9),true,(701243/1000000)⟩, ⟨areaIndex (0,5,7),false,(519937/1000000)⟩, ⟨areaIndex (0,5,7),true,(173337/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 73,[45, 29, 27],⟨areaIndex (2,5,9),true,(362047/500000)⟩⟩, .regular ⟨.polynomial 49,[67, 30, 240],⟨areaIndex (2,8,9),true,(106033/250000)⟩⟩,
   .support 75 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [16, 56] ⟨areaIndex (0,1,7),true,(195777/1000000)⟩, .support 50 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [15, 240] ⟨areaIndex (1,4,7),true,(83101/500000)⟩,
   .support 76 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [2, 85] ⟨areaIndex (0,2,9),true,(222073/1000000)⟩, .regular ⟨.polynomial 51,[7],⟨areaIndex (3,4,5),false,(252907/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(239361/500000)⟩⟩, .regular ⟨.polynomial 52,[7],⟨areaIndex (2,3,4),false,(174579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[245, 270, 283, 39, 49, 241],⟨areaIndex (0,3,8),false,(461181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[246, 271, 284, 40, 30, 238],⟨areaIndex (0,8,9),false,(96847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[247, 272, 285, 41, 295, 49, 3],⟨areaIndex (2,5,8),false,(216023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[243, 78, 22, 291, 32, 276, 15],⟨areaIndex (1,7,9),true,(46177/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(46177/250000)⟩, ⟨areaIndex (2,5,8),false,(216023/1000000)⟩, ⟨areaIndex (0,8,9),false,(96847/200000)⟩,
   ⟨areaIndex (0,3,8),false,(461181/1000000)⟩, ⟨areaIndex (2,3,4),false,(174579/250000)⟩, ⟨areaIndex (2,4,5),false,(239361/500000)⟩,
   ⟨areaIndex (3,4,5),false,(252907/1000000)⟩, ⟨areaIndex (0,2,9),true,(222073/1000000)⟩, ⟨areaIndex (1,4,7),true,(83101/500000)⟩,
   ⟨areaIndex (0,1,7),true,(195777/1000000)⟩, ⟨areaIndex (2,8,9),true,(106033/250000)⟩, ⟨areaIndex (2,5,9),true,(362047/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[244, 79, 23, 292, 7, 268, 11],⟨areaIndex (2,7,9),true,(98249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[242, 41, 36, 25, 303, 53, 281],⟨areaIndex (1,2,7),true,(106257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[243, 34, 22, 289, 28, 35],⟨areaIndex (0,1,8),true,(175833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[244, 35, 23, 290, 305, 55, 283],⟨areaIndex (1,2,8),true,(5023/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[245, 36, 24, 291, 245],⟨areaIndex (4,8,9),false,(383761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[246, 37, 25, 292, 245, 50],⟨areaIndex (5,8,9),false,(352931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[28, 258, 50, 81, 76, 268, 86],⟨areaIndex (3,4,8),true,(152/625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[29, 259, 51, 82, 56, 55, 264],⟨areaIndex (3,8,9),true,(25999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,5, false⟩,[10, 259, 43, 52, 305, 9, 238],⟨areaIndex (2,5,7),false,(456051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[11, 260, 44, 53, 79, 2, 269],⟨areaIndex (3,4,7),true,(256981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[12, 261, 45, 54, 79, 48, 58],⟨areaIndex (3,5,7),true,(127181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[247, 265, 57, 285, 9, 277, 68],⟨areaIndex (2,7,8),true,(3491/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(3491/25000)⟩, ⟨areaIndex (3,5,7),true,(127181/500000)⟩, ⟨areaIndex (3,4,7),true,(256981/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(456051/1000000)⟩, ⟨areaIndex (3,8,9),true,(25999/250000)⟩, ⟨areaIndex (3,4,8),true,(152/625)⟩,
   ⟨areaIndex (5,8,9),false,(352931/1000000)⟩, ⟨areaIndex (4,8,9),false,(383761/1000000)⟩, ⟨areaIndex (1,2,8),true,(5023/40000)⟩,
   ⟨areaIndex (0,1,8),true,(175833/1000000)⟩, ⟨areaIndex (1,2,7),true,(106257/1000000)⟩, ⟨areaIndex (2,7,9),true,(98249/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[16, 2, 278, 39, 8, 30, 286],⟨areaIndex (1,7,8),true,(36609/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[189, 51, 277, 26, 64, 32],⟨areaIndex (1,5,8),true,(55823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[87, 44, 2, 41, 26, 276, 268],⟨areaIndex (4,5,7),true,(65191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[6, 267, 3, 279, 20, 281],⟨areaIndex (2,4,8),false,(264511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[246, 53, 26, 280, 313, 37],⟨areaIndex (0,5,8),true,(134129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[247, 54, 27, 281, 67, 254, 294],⟨areaIndex (1,3,8),false,(157557/250000)⟩⟩,
   .regular ⟨.polynomial 0,[48, 47],⟨areaIndex (0,3,4),true,(716623/1000000)⟩⟩, .regular ⟨.polynomial 53,[49, 271],⟨areaIndex (0,3,5),true,(176921/250000)⟩⟩,
   .regular ⟨.polynomial 77,[49, 271],⟨areaIndex (0,4,9),true,(701789/1000000)⟩⟩, .regular ⟨.polynomial 1,[18, 308, 295],⟨areaIndex (0,1,4),true,(361833/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[267, 314, 12],⟨areaIndex (0,4,7),false,(92497/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 67, 275],⟨areaIndex (0,5,7),true,(349207/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(349207/1000000)⟩, ⟨areaIndex (0,4,7),false,(92497/200000)⟩, ⟨areaIndex (0,1,4),true,(361833/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(701789/1000000)⟩, ⟨areaIndex (0,3,5),true,(176921/250000)⟩, ⟨areaIndex (0,3,4),true,(716623/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(157557/250000)⟩, ⟨areaIndex (0,5,8),true,(134129/1000000)⟩, ⟨areaIndex (2,4,8),false,(264511/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(65191/500000)⟩, ⟨areaIndex (1,5,8),true,(55823/500000)⟩, ⟨areaIndex (1,7,8),true,(36609/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 95,[52, 32, 14],⟨areaIndex (1,3,4),true,(144939/250000)⟩⟩, .regular ⟨.polynomial 96,[299, 11, 279],⟨areaIndex (1,4,5),true,(148823/500000)⟩⟩,
   .regular ⟨.polynomial 55,[34, 26, 66],⟨areaIndex (1,4,9),true,(284349/500000)⟩⟩, .regular ⟨.polynomial 79,[13, 14, 279],⟨areaIndex (1,5,7),true,(175541/500000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 28, 67],⟨areaIndex (1,5,9),true,(23211/31250)⟩⟩, .regular ⟨.polynomial 56,[16, 29, 280],⟨areaIndex (1,8,9),true,(26509/62500)⟩⟩,
   .regular ⟨.polynomial 57,[57, 296, 20],⟨areaIndex (2,3,4),true,(65843/125000)⟩⟩, .regular ⟨.polynomial 81,[58, 88, 20],⟨areaIndex (2,3,5),true,(754941/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[296, 20, 284],⟨areaIndex (2,5,7),true,(8141/25000)⟩⟩, .regular ⟨.polynomial 82,[0, 32, 72],⟨areaIndex (2,5,9),true,(7291/10000)⟩⟩,
   .regular ⟨.polynomial 59,[22, 33, 285],⟨areaIndex (2,8,9),true,(214569/500000)⟩⟩, .regular ⟨.polynomial 4,[337, 16, 13, 334, 281],⟨areaIndex (0,1,3),true,(221369/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(221369/1000000)⟩, ⟨areaIndex (2,8,9),true,(214569/500000)⟩, ⟨areaIndex (2,5,9),true,(7291/10000)⟩,
   ⟨areaIndex (2,5,7),true,(8141/25000)⟩, ⟨areaIndex (2,3,5),true,(754941/1000000)⟩, ⟨areaIndex (2,3,4),true,(65843/125000)⟩,
   ⟨areaIndex (1,8,9),true,(26509/62500)⟩, ⟨areaIndex (1,5,9),true,(23211/31250)⟩, ⟨areaIndex (1,5,7),true,(175541/500000)⟩,
   ⟨areaIndex (1,4,9),true,(284349/500000)⟩, ⟨areaIndex (1,4,5),true,(148823/500000)⟩, ⟨areaIndex (1,3,4),true,(144939/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 60,[338, 9, 14, 316, 283],⟨areaIndex (1,2,4),true,(176667/1000000)⟩⟩, .regular ⟨.polynomial 10,[339, 8, 337, 317, 284],⟨areaIndex (1,2,5),true,(9917/62500)⟩⟩,
   .regular ⟨.polynomial 83,[0, 306, 318, 6, 268],⟨areaIndex (1,2,3),true,(6059/62500)⟩⟩, .regular ⟨.polynomial 12,[338, 299, 20, 307, 43],⟨areaIndex (0,3,9),true,(135613/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[8, 300, 308, 302, 44],⟨areaIndex (3,5,9),true,(56463/500000)⟩⟩, .regular ⟨.polynomial 97,[22, 15, 290, 47, 279],⟨areaIndex (0,4,5),true,(104313/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 316, 329, 17, 291],⟨areaIndex (3,4,8),true,(24773/100000)⟩⟩, .regular ⟨.polynomial 84,[5, 80, 14, 307, 273],⟨areaIndex (1,5,8),true,(114671/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 3, 10, 306, 220],⟨areaIndex (4,5,9),true,(351/3125)⟩⟩, .regular ⟨.polynomial 62,[332, 15, 65, 319, 40],⟨areaIndex (0,1,8),true,(95339/500000)⟩⟩,
   .regular ⟨.polynomial 62,[333, 16, 66, 320, 272],⟨areaIndex (4,8,9),true,(60843/250000)⟩⟩, .regular ⟨.polynomial 98,[334, 84, 67, 301, 42],⟨areaIndex (0,5,8),true,(13589/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(13589/100000)⟩, ⟨areaIndex (4,8,9),true,(60843/250000)⟩, ⟨areaIndex (0,1,8),true,(95339/500000)⟩,
   ⟨areaIndex (4,5,9),true,(351/3125)⟩, ⟨areaIndex (1,5,8),true,(114671/1000000)⟩, ⟨areaIndex (3,4,8),true,(24773/100000)⟩,
   ⟨areaIndex (0,4,5),true,(104313/1000000)⟩, ⟨areaIndex (3,5,9),true,(56463/500000)⟩, ⟨areaIndex (0,3,9),true,(135613/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(6059/62500)⟩, ⟨areaIndex (1,2,5),true,(9917/62500)⟩, ⟨areaIndex (1,2,4),true,(176667/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 99,[0, 299, 68, 300, 42],⟨areaIndex (0,7,8),true,(65689/500000)⟩⟩, .regular ⟨.polynomial 22,[21, 9, 88, 13, 20, 341, 293],⟨areaIndex (1,7,9),true,(185821/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 10, 89, 349, 16, 342, 294],⟨areaIndex (2,7,9),true,(49857/250000)⟩⟩, .regular ⟨.polynomial 24,[80, 11, 302, 32, 4, 343, 54],⟨areaIndex (4,7,9),true,(55891/250000)⟩⟩,
   .regular ⟨.polynomial 25,[304, 12, 303, 32, 89, 344, 55],⟨areaIndex (5,7,9),true,(52499/250000)⟩⟩, .regular ⟨.polynomial 63,[42, 340, 305, 34, 83, 11, 30],⟨areaIndex (3,5,8),true,(109787/500000)⟩⟩,
   .regular ⟨.polynomial 26,[306, 33, 305, 12, 1, 341, 31],⟨areaIndex (5,8,9),true,(51081/250000)⟩⟩, .regular ⟨.polynomial 86,[17, 90, 21, 64, 335, 31, 290],⟨areaIndex (0,2,7),true,(20443/100000)⟩⟩,
   .regular ⟨.polynomial 100,[37, 12, 36, 330, 62, 282, 38],⟨areaIndex (0,4,5),true,(57081/500000)⟩⟩, .regular ⟨.polynomial 30,[349, 23, 314, 354, 17, 24, 233],⟨areaIndex (0,7,9),true,(9409/62500)⟩⟩,
   .regular ⟨.polynomial 87,[21, 4, 332, 26, 54, 320, 295],⟨areaIndex (2,4,8),true,(30471/250000)⟩⟩, .regular ⟨.polynomial 101,[361, 16, 20, 346, 358, 333, 43],⟨areaIndex (0,1,3),true,(227249/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(227249/1000000)⟩, ⟨areaIndex (2,4,8),true,(30471/250000)⟩, ⟨areaIndex (0,7,9),true,(9409/62500)⟩,
   ⟨areaIndex (0,4,5),true,(57081/500000)⟩, ⟨areaIndex (0,2,7),true,(20443/100000)⟩, ⟨areaIndex (5,8,9),true,(51081/250000)⟩,
   ⟨areaIndex (3,5,8),true,(109787/500000)⟩, ⟨areaIndex (5,7,9),true,(52499/250000)⟩, ⟨areaIndex (4,7,9),true,(55891/250000)⟩,
   ⟨areaIndex (2,7,9),true,(49857/250000)⟩, ⟨areaIndex (1,7,9),true,(185821/1000000)⟩, ⟨areaIndex (0,7,8),true,(65689/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 88,[362, 13, 340, 347, 67, 334, 44],⟨areaIndex (0,1,9),true,(24543/125000)⟩⟩, .regular ⟨.polynomial 102,[42, 313, 348, 50, 86, 46, 83],⟨areaIndex (3,4,8),true,(254653/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[349, 9, 82, 47, 41, 314, 84],⟨areaIndex (4,8,9),true,(254037/1000000)⟩⟩, .regular ⟨.polynomial 35,[44, 315, 325, 14, 6, 93, 307],⟨areaIndex (4,7,8),true,(52129/500000)⟩⟩,
   .regular ⟨.polynomial 36,[45, 315, 324, 15, 24, 0, 305],⟨areaIndex (3,7,8),true,(11079/100000)⟩⟩, .regular ⟨.polynomial 66,[34, 317, 327, 53, 77, 0, 241],⟨areaIndex (4,7,8),true,(52589/500000)⟩⟩,
   .regular ⟨.polynomial 67,[6, 317, 358, 36, 75, 58, 68],⟨areaIndex (1,3,7),true,(167149/1000000)⟩⟩, .regular ⟨.polynomial 68,[366, 318, 359, 32, 11, 59, 69],⟨areaIndex (2,3,7),true,(9213/50000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 355, 342],⟨areaIndex (0,1,4),true,(188339/500000)⟩⟩, .regular ⟨.polynomial 103,[50, 313, 75],⟨areaIndex (0,4,5),false,(41079/100000)⟩⟩,
   .regular ⟨.polynomial 41,[362, 21, 5],⟨areaIndex (0,3,8),true,(5237/15625)⟩⟩, .regular ⟨.polynomial 42,[358, 22, 5],⟨areaIndex (0,4,7),true,(82389/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(82389/250000)⟩, ⟨areaIndex (0,3,8),true,(5237/15625)⟩, ⟨areaIndex (0,4,5),false,(41079/100000)⟩,
   ⟨areaIndex (0,1,4),true,(188339/500000)⟩, ⟨areaIndex (2,3,7),true,(9213/50000)⟩, ⟨areaIndex (1,3,7),true,(167149/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(52589/500000)⟩, ⟨areaIndex (3,7,8),true,(11079/100000)⟩, ⟨areaIndex (4,7,8),true,(52129/500000)⟩,
   ⟨areaIndex (4,8,9),true,(254037/1000000)⟩, ⟨areaIndex (3,4,8),true,(254653/1000000)⟩, ⟨areaIndex (0,1,9),true,(24543/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[24, 23, 324],⟨areaIndex (0,5,7),true,(90067/250000)⟩⟩, .regular ⟨.polynomial 70,[313, 15, 20],⟨areaIndex (0,5,7),false,(256983/500000)⟩⟩,
   .regular ⟨.polynomial 70,[1, 16, 21],⟨areaIndex (0,5,9),true,(90101/125000)⟩⟩, .regular ⟨.polynomial 44,[26, 17, 326],⟨areaIndex (0,8,9),true,(187461/500000)⟩⟩,
   .regular ⟨.polynomial 90,[9, 48, 65],⟨areaIndex (1,3,5),true,(772593/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 64, 12],⟨areaIndex (1,3,8),true,(679/1600)⟩⟩,
   .regular ⟨.polynomial 91,[34, 65, 330],⟨areaIndex (1,5,7),true,(354107/1000000)⟩⟩, .regular ⟨.polynomial 92,[0, 29, 26],⟨areaIndex (1,5,9),true,(187481/250000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 346, 70],⟨areaIndex (2,3,4),true,(534241/1000000)⟩⟩, .regular ⟨.polynomial 93,[13, 48, 70],⟨areaIndex (2,3,5),true,(382131/500000)⟩⟩,
   .regular ⟨.polynomial 104,[258, 346, 28],⟨areaIndex (2,3,8),false,(297213/500000)⟩⟩, .regular ⟨.polynomial 94,[15, 71, 18],⟨areaIndex (2,3,8),true,(43469/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(43469/100000)⟩, ⟨areaIndex (2,3,8),false,(297213/500000)⟩, ⟨areaIndex (2,3,5),true,(382131/500000)⟩,
   ⟨areaIndex (2,3,4),true,(534241/1000000)⟩, ⟨areaIndex (1,5,9),true,(187481/250000)⟩, ⟨areaIndex (1,5,7),true,(354107/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(679/1600)⟩, ⟨areaIndex (1,3,5),true,(772593/1000000)⟩, ⟨areaIndex (0,8,9),true,(187461/500000)⟩,
   ⟨areaIndex (0,5,9),true,(90101/125000)⟩, ⟨areaIndex (0,5,7),false,(256983/500000)⟩, ⟨areaIndex (0,5,7),true,(90067/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[25, 348, 338],⟨areaIndex (2,4,5),true,(76971/250000)⟩⟩, .regular ⟨.polynomial 73,[52, 34, 32],⟨areaIndex (2,5,9),true,(91883/125000)⟩⟩,
   .regular ⟨.polynomial 49,[74, 35, 337],⟨areaIndex (2,8,9),true,(108017/250000)⟩⟩, .support 75 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [18, 64] ⟨areaIndex (0,1,7),true,(103193/500000)⟩,
   .support 50 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [16, 337] ⟨areaIndex (1,4,7),true,(21597/125000)⟩, .support 76 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [2, 91] ⟨areaIndex (0,2,9),true,(227549/1000000)⟩,
   .regular ⟨.polynomial 105,[20],⟨areaIndex (0,1,5),false,(41079/100000)⟩⟩, .regular ⟨.polynomial 51,[9],⟨areaIndex (3,4,5),false,(117869/500000)⟩⟩,
   .regular ⟨.polynomial 52,[11],⟨areaIndex (2,4,5),false,(465759/1000000)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (2,3,4),false,(173029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[343, 368, 381, 48, 34, 339],⟨areaIndex (0,3,8),false,(18341/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[344, 369, 382, 49, 34, 336],⟨areaIndex (0,8,9),false,(4811/10000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(4811/10000)⟩, ⟨areaIndex (0,3,8),false,(18341/40000)⟩, ⟨areaIndex (2,3,4),false,(173029/250000)⟩,
   ⟨areaIndex (2,4,5),false,(465759/1000000)⟩, ⟨areaIndex (3,4,5),false,(117869/500000)⟩, ⟨areaIndex (0,1,5),false,(41079/100000)⟩,
   ⟨areaIndex (0,2,9),true,(227549/1000000)⟩, ⟨areaIndex (1,4,7),true,(21597/125000)⟩, ⟨areaIndex (0,1,7),true,(103193/500000)⟩,
   ⟨areaIndex (2,8,9),true,(108017/250000)⟩, ⟨areaIndex (2,5,9),true,(91883/125000)⟩, ⟨areaIndex (2,4,5),true,(76971/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[340, 85, 23, 388, 35, 373, 16],⟨areaIndex (1,7,9),true,(4823/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[338, 45, 39, 25, 399, 60, 377],⟨areaIndex (1,2,7),true,(27001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[339, 35, 22, 385, 400, 61, 378],⟨areaIndex (1,2,8),true,(2037/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[340, 36, 23, 386, 340],⟨areaIndex (4,8,9),false,(92881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[341, 37, 24, 387, 340, 55],⟨areaIndex (5,8,9),false,(84219/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[27, 353, 52, 53, 61, 60, 358],⟨areaIndex (3,8,9),true,(26451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 353, 44, 53, 83, 40, 362],⟨areaIndex (3,4,7),true,(132067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[7, 354, 45, 54, 83, 49, 62],⟨areaIndex (3,5,7),true,(65317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[341, 0, 25, 37, 384, 372, 18],⟨areaIndex (2,7,9),true,(12587/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[341, 359, 61, 379, 7, 371, 72],⟨areaIndex (2,7,8),true,(140323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[12, 3, 372, 38, 7, 28, 380],⟨areaIndex (1,7,8),true,(151787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[283, 53, 371, 23, 69, 30],⟨areaIndex (1,5,8),true,(117631/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(117631/1000000)⟩, ⟨areaIndex (1,7,8),true,(151787/1000000)⟩, ⟨areaIndex (2,7,8),true,(140323/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12587/62500)⟩, ⟨areaIndex (3,5,7),true,(65317/250000)⟩, ⟨areaIndex (3,4,7),true,(132067/500000)⟩,
   ⟨areaIndex (3,8,9),true,(26451/250000)⟩, ⟨areaIndex (5,8,9),false,(84219/250000)⟩, ⟨areaIndex (4,8,9),false,(92881/250000)⟩,
   ⟨areaIndex (1,2,8),true,(2037/15625)⟩, ⟨areaIndex (1,2,7),true,(27001/250000)⟩, ⟨areaIndex (1,7,9),true,(4823/25000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[284, 54, 372, 24, 27, 15],⟨areaIndex (2,4,8),false,(250469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[26, 44, 3, 41, 24, 371, 363],⟨areaIndex (4,5,7),true,(2661/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[340, 55, 23, 374, 407, 35],⟨areaIndex (0,5,8),true,(138093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[341, 56, 24, 375, 72, 348, 388],⟨areaIndex (1,3,8),false,(621757/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[47, 46],⟨areaIndex (0,3,4),true,(361409/500000)⟩⟩, .regular ⟨.polynomial 2,[358, 405, 10],⟨areaIndex (0,4,7),false,(113833/250000)⟩⟩,
   .regular ⟨.polynomial 106,[406, 41, 10],⟨areaIndex (0,3,5),true,(89317/125000)⟩⟩, .regular ⟨.polynomial 107,[402, 39, 52],⟨areaIndex (0,4,9),true,(721959/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 67, 368],⟨areaIndex (0,5,7),true,(362471/1000000)⟩⟩, .regular ⟨.polynomial 95,[50, 28, 14],⟨areaIndex (1,3,4),true,(604059/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[51, 39, 14],⟨areaIndex (1,3,5),true,(195631/250000)⟩⟩, .regular ⟨.polynomial 96,[393, 11, 373],⟨areaIndex (1,4,5),true,(303631/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(303631/1000000)⟩, ⟨areaIndex (1,3,5),true,(195631/250000)⟩, ⟨areaIndex (1,3,4),true,(604059/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(362471/1000000)⟩, ⟨areaIndex (0,4,9),true,(721959/1000000)⟩, ⟨areaIndex (0,3,5),true,(89317/125000)⟩,
   ⟨areaIndex (0,4,7),false,(113833/250000)⟩, ⟨areaIndex (0,3,4),true,(361409/500000)⟩, ⟨areaIndex (1,3,8),false,(621757/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(138093/1000000)⟩, ⟨areaIndex (4,5,7),true,(2661/20000)⟩, ⟨areaIndex (2,4,8),false,(250469/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 55,[31, 23, 68],⟨areaIndex (1,4,9),true,(29463/50000)⟩⟩, .regular ⟨.polynomial 79,[13, 14, 373],⟨areaIndex (1,5,7),true,(181209/500000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 25, 69],⟨areaIndex (1,5,9),true,(382667/500000)⟩⟩, .regular ⟨.polynomial 56,[16, 26, 374],⟨areaIndex (1,8,9),true,(437707/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[56, 91, 20],⟨areaIndex (2,3,5),true,(24099/31250)⟩⟩, .regular ⟨.polynomial 58,[389, 19, 377],⟨areaIndex (2,5,7),true,(326323/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[0, 21, 73],⟨areaIndex (2,5,9),true,(737711/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 22, 378],⟨areaIndex (2,8,9),true,(86943/200000)⟩⟩,
   .regular ⟨.polynomial 109,[59, 88, 67, 15, 369],⟨areaIndex (0,1,3),true,(229917/1000000)⟩⟩, .regular ⟨.polynomial 60,[431, 8, 60, 409, 376],⟨areaIndex (1,2,4),true,(183389/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[432, 7, 430, 410, 377],⟨areaIndex (1,2,5),true,(2037/12500)⟩⟩, .regular ⟨.polynomial 83,[0, 399, 411, 6, 361],⟨areaIndex (1,2,3),true,(99121/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(99121/1000000)⟩, ⟨areaIndex (1,2,5),true,(2037/12500)⟩, ⟨areaIndex (1,2,4),true,(183389/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(229917/1000000)⟩, ⟨areaIndex (2,8,9),true,(86943/200000)⟩, ⟨areaIndex (2,5,9),true,(737711/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(326323/1000000)⟩, ⟨areaIndex (2,3,5),true,(24099/31250)⟩, ⟨areaIndex (1,8,9),true,(437707/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(382667/500000)⟩, ⟨areaIndex (1,5,7),true,(181209/500000)⟩, ⟨areaIndex (1,4,9),true,(29463/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 12,[431, 392, 19, 400, 38],⟨areaIndex (0,3,9),true,(137661/1000000)⟩⟩, .regular ⟨.polynomial 110,[1, 393, 15, 401, 39],⟨areaIndex (1,3,9),true,(47243/500000)⟩⟩,
   .regular ⟨.polynomial 61,[9, 394, 402, 396, 40],⟨areaIndex (3,5,9),true,(58059/500000)⟩⟩, .regular ⟨.polynomial 111,[20, 15, 44, 43, 372],⟨areaIndex (0,4,5),true,(30329/250000)⟩⟩,
   .regular ⟨.polynomial 112,[5, 82, 17, 400, 312],⟨areaIndex (1,5,8),true,(119687/1000000)⟩⟩, .regular ⟨.polynomial 16,[52, 2, 10, 399, 313],⟨areaIndex (4,5,9),true,(57529/500000)⟩⟩,
   .regular ⟨.polynomial 62,[425, 14, 62, 412, 38],⟨areaIndex (0,1,8),true,(203417/1000000)⟩⟩, .regular ⟨.polynomial 98,[426, 84, 63, 393, 39],⟨areaIndex (0,5,8),true,(144997/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 391, 64, 392, 39],⟨areaIndex (0,7,8),true,(143531/1000000)⟩⟩, .regular ⟨.polynomial 113,[4, 392, 17, 393, 40],⟨areaIndex (1,7,8),true,(153877/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[406, 393, 14, 394, 41],⟨areaIndex (2,7,8),true,(36421/250000)⟩⟩, .regular ⟨.polynomial 22,[21, 10, 90, 14, 20, 435, 387],⟨areaIndex (1,7,9),true,(3873/20000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3873/20000)⟩, ⟨areaIndex (2,7,8),true,(36421/250000)⟩, ⟨areaIndex (1,7,8),true,(153877/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(143531/1000000)⟩, ⟨areaIndex (0,5,8),true,(144997/1000000)⟩, ⟨areaIndex (0,1,8),true,(203417/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(57529/500000)⟩, ⟨areaIndex (1,5,8),true,(119687/1000000)⟩, ⟨areaIndex (0,4,5),true,(30329/250000)⟩,
   ⟨areaIndex (3,5,9),true,(58059/500000)⟩, ⟨areaIndex (1,3,9),true,(47243/500000)⟩, ⟨areaIndex (0,3,9),true,(137661/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 23,[18, 11, 91, 443, 17, 436, 388],⟨areaIndex (2,7,9),true,(202261/1000000)⟩⟩, .regular ⟨.polynomial 24,[79, 12, 396, 32, 82, 437, 50],⟨areaIndex (4,7,9),true,(229707/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[398, 13, 397, 31, 91, 438, 51],⟨areaIndex (5,7,9),true,(13393/62500)⟩⟩, .regular ⟨.polynomial 63,[43, 434, 399, 34, 82, 11, 33],⟨areaIndex (3,5,8),true,(115257/500000)⟩⟩,
   .regular ⟨.polynomial 26,[400, 32, 399, 12, 1, 435, 34],⟨areaIndex (5,8,9),true,(216003/1000000)⟩⟩, .regular ⟨.polynomial 86,[18, 91, 22, 61, 429, 32, 384],⟨areaIndex (0,2,7),true,(216633/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[37, 13, 35, 424, 58, 376, 38],⟨areaIndex (0,4,5),true,(132019/1000000)⟩⟩, .regular ⟨.polynomial 30,[443, 24, 408, 448, 18, 25, 327],⟨areaIndex (0,7,9),true,(76133/500000)⟩⟩,
   .regular ⟨.polynomial 87,[22, 4, 426, 27, 53, 414, 389],⟨areaIndex (2,4,8),true,(7961/62500)⟩⟩, .regular ⟨.polynomial 101,[455, 91, 21, 440, 452, 427, 44],⟨areaIndex (0,1,3),true,(243369/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[456, 91, 434, 441, 64, 428, 45],⟨areaIndex (0,1,9),true,(42669/200000)⟩⟩, .regular ⟨.polynomial 102,[42, 407, 442, 51, 84, 45, 81],⟨areaIndex (3,4,8),true,(26483/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26483/100000)⟩, ⟨areaIndex (0,1,9),true,(42669/200000)⟩, ⟨areaIndex (0,1,3),true,(243369/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(7961/62500)⟩, ⟨areaIndex (0,7,9),true,(76133/500000)⟩, ⟨areaIndex (0,4,5),true,(132019/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(216633/1000000)⟩, ⟨areaIndex (5,8,9),true,(216003/1000000)⟩, ⟨areaIndex (3,5,8),true,(115257/500000)⟩,
   ⟨areaIndex (5,7,9),true,(13393/62500)⟩, ⟨areaIndex (4,7,9),true,(229707/1000000)⟩, ⟨areaIndex (2,7,9),true,(202261/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 89,[443, 9, 80, 46, 40, 408, 82],⟨areaIndex (4,8,9),true,(53293/200000)⟩⟩, .regular ⟨.polynomial 89,[444, 10, 81, 47, 41, 409, 57],⟨areaIndex (0,5,7),true,(92157/250000)⟩⟩,
   .regular ⟨.polynomial 35,[45, 410, 420, 17, 7, 93, 402],⟨areaIndex (4,7,8),true,(108857/1000000)⟩⟩, .regular ⟨.polynomial 36,[46, 410, 419, 18, 26, 0, 400],⟨areaIndex (3,7,8),true,(14229/125000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 411, 22, 19, 44, 412, 400],⟨areaIndex (4,7,8),true,(109701/1000000)⟩⟩, .regular ⟨.polynomial 67,[7, 412, 453, 37, 73, 59, 65],⟨areaIndex (1,3,7),true,(35409/200000)⟩⟩,
   .regular ⟨.polynomial 68,[461, 413, 454, 34, 12, 60, 66],⟨areaIndex (2,3,7),true,(18999/100000)⟩⟩, .regular ⟨.polynomial 40,[24, 450, 437],⟨areaIndex (0,1,4),true,(389417/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[51, 408, 72],⟨areaIndex (0,4,5),false,(193713/500000)⟩⟩, .regular ⟨.polynomial 115,[457, 7, 61],⟨areaIndex (0,3,5),true,(45181/62500)⟩⟩,
   .regular ⟨.polynomial 41,[458, 25, 6],⟨areaIndex (0,3,8),true,(350363/1000000)⟩⟩, .regular ⟨.polynomial 42,[454, 26, 6],⟨areaIndex (0,4,7),true,(43279/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(43279/125000)⟩, ⟨areaIndex (0,3,8),true,(350363/1000000)⟩, ⟨areaIndex (0,3,5),true,(45181/62500)⟩,
   ⟨areaIndex (0,4,5),false,(193713/500000)⟩, ⟨areaIndex (0,1,4),true,(389417/1000000)⟩, ⟨areaIndex (2,3,7),true,(18999/100000)⟩,
   ⟨areaIndex (1,3,7),true,(35409/200000)⟩, ⟨areaIndex (4,7,8),true,(109701/1000000)⟩, ⟨areaIndex (3,7,8),true,(14229/125000)⟩,
   ⟨areaIndex (4,7,8),true,(108857/1000000)⟩, ⟨areaIndex (0,5,7),true,(92157/250000)⟩, ⟨areaIndex (4,8,9),true,(53293/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 43,[28, 27, 420],⟨areaIndex (0,5,7),true,(47691/125000)⟩⟩, .regular ⟨.polynomial 70,[409, 17, 22],⟨areaIndex (0,5,7),false,(31747/62500)⟩⟩,
   .regular ⟨.polynomial 70,[1, 18, 23],⟨areaIndex (0,5,9),true,(374041/500000)⟩⟩, .regular ⟨.polynomial 44,[30, 19, 422],⟨areaIndex (0,8,9),true,(388797/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[10, 50, 68],⟨areaIndex (1,3,5),true,(800731/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 31, 13],⟨areaIndex (1,3,8),true,(222377/500000)⟩⟩,
   .regular ⟨.polynomial 91,[37, 32, 426],⟨areaIndex (1,5,7),true,(91641/250000)⟩⟩, .regular ⟨.polynomial 92,[0, 31, 28],⟨areaIndex (1,5,9),true,(387251/500000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 442, 73],⟨areaIndex (2,3,4),true,(136781/250000)⟩⟩, .regular ⟨.polynomial 93,[14, 51, 73],⟨areaIndex (2,3,5),true,(777581/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[354, 442, 30],⟨areaIndex (2,3,8),false,(291743/500000)⟩⟩, .regular ⟨.polynomial 94,[16, 36, 19],⟨areaIndex (2,3,8),true,(224753/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(224753/500000)⟩, ⟨areaIndex (2,3,8),false,(291743/500000)⟩, ⟨areaIndex (2,3,5),true,(777581/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(136781/250000)⟩, ⟨areaIndex (1,5,9),true,(387251/500000)⟩, ⟨areaIndex (1,5,7),true,(91641/250000)⟩,
   ⟨areaIndex (1,3,8),true,(222377/500000)⟩, ⟨areaIndex (1,3,5),true,(800731/1000000)⟩, ⟨areaIndex (0,8,9),true,(388797/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(374041/500000)⟩, ⟨areaIndex (0,5,7),false,(31747/62500)⟩, ⟨areaIndex (0,5,7),true,(47691/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 47,[27, 444, 434],⟨areaIndex (2,4,5),true,(9793/31250)⟩⟩, .regular ⟨.polynomial 48,[445, 38, 433],⟨areaIndex (2,5,7),true,(82921/250000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 37, 35],⟨areaIndex (2,5,9),true,(748233/1000000)⟩⟩, .regular ⟨.polynomial 74,[447, 413, 34],⟨areaIndex (2,8,9),false,(567439/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[41, 0, 435],⟨areaIndex (2,7,9),false,(65751/200000)⟩⟩, .support 75 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [21, 71] ⟨areaIndex (0,1,7),true,(216089/1000000)⟩,
   .support 50 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [18, 435] ⟨areaIndex (1,4,7),true,(181519/1000000)⟩, .regular ⟨.polynomial 105,[22],⟨areaIndex (0,1,5),false,(193713/500000)⟩⟩,
   .regular ⟨.polynomial 51,[10],⟨areaIndex (3,4,5),false,(222419/1000000)⟩⟩, .regular ⟨.polynomial 52,[12],⟨areaIndex (2,4,5),false,(113219/250000)⟩⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,3,4),false,(21457/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[440, 465, 478, 52, 36, 432],⟨areaIndex (0,8,9),false,(477851/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(477851/1000000)⟩, ⟨areaIndex (2,3,4),false,(21457/31250)⟩, ⟨areaIndex (2,4,5),false,(113219/250000)⟩,
   ⟨areaIndex (3,4,5),false,(222419/1000000)⟩, ⟨areaIndex (0,1,5),false,(193713/500000)⟩, ⟨areaIndex (1,4,7),true,(181519/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(216089/1000000)⟩, ⟨areaIndex (2,7,9),false,(65751/200000)⟩, ⟨areaIndex (2,8,9),false,(567439/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(748233/1000000)⟩, ⟨areaIndex (2,5,7),true,(82921/250000)⟩, ⟨areaIndex (2,4,5),true,(9793/31250)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[436, 88, 23, 484, 37, 58, 16],⟨areaIndex (1,7,9),true,(202313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[434, 36, 21, 480, 29, 38],⟨areaIndex (0,1,8),true,(203997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,3, true⟩,[435, 37, 22, 481, 439, 61],⟨areaIndex (0,3,8),false,(449303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[436, 38, 23, 482, 497, 65, 475],⟨areaIndex (1,2,8),true,(8429/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[437, 39, 24, 483, 437],⟨areaIndex (4,8,9),false,(357649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[438, 40, 25, 484, 437, 59],⟨areaIndex (5,8,9),false,(319297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[28, 450, 57, 58, 65, 63, 455],⟨areaIndex (3,8,9),true,(107709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,8, false⟩,[7, 450, 47, 58, 7],⟨areaIndex (0,7,8),false,(46517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[8, 451, 48, 59, 87, 44, 460],⟨areaIndex (3,4,7),true,(270329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[9, 452, 49, 60, 35, 53, 66],⟨areaIndex (3,5,7),true,(270661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[10, 453, 50, 61, 31, 53],⟨areaIndex (5,7,9),true,(214421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[440, 1, 28, 41, 483, 471, 20],⟨areaIndex (2,7,9),true,(52541/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(52541/250000)⟩, ⟨areaIndex (5,7,9),true,(214421/1000000)⟩, ⟨areaIndex (3,5,7),true,(270661/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(270329/1000000)⟩, ⟨areaIndex (0,7,8),false,(46517/200000)⟩, ⟨areaIndex (3,8,9),true,(107709/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(319297/1000000)⟩, ⟨areaIndex (4,8,9),false,(357649/1000000)⟩, ⟨areaIndex (1,2,8),true,(8429/62500)⟩,
   ⟨areaIndex (0,3,8),false,(449303/1000000)⟩, ⟨areaIndex (0,1,8),true,(203997/1000000)⟩, ⟨areaIndex (1,7,9),true,(202313/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[13, 3, 470, 41, 8, 30, 478],⟨areaIndex (1,7,8),true,(1257/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, false⟩,[14, 4, 471, 42, 381, 15],⟨areaIndex (2,5,7),false,(424251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[382, 4, 24, 43, 74, 443],⟨areaIndex (1,3,7),false,(302993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[383, 5, 25, 44, 16, 18],⟨areaIndex (3,4,7),false,(338293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[384, 60, 472, 28, 77, 35],⟨areaIndex (1,5,8),true,(123519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[30, 49, 66, 46, 28, 471, 463],⟨areaIndex (4,5,7),true,(135993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,3, true⟩,[4, 462, 67, 474, 78, 447, 3],⟨areaIndex (1,3,8),false,(300359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[5, 463, 68, 475, 21, 477],⟨areaIndex (2,4,8),false,(11697/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[6, 464, 69, 476, 442, 27],⟨areaIndex (2,8,9),false,(564259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[7, 465, 70, 477, 32, 3],⟨areaIndex (4,5,8),true,(49253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,5, false⟩,[1, 465, 10, 71, 33, 0, 76],⟨areaIndex (4,5,7),true,(138193/1000000)⟩⟩, .regular ⟨.polynomial 0,[55, 54],⟨areaIndex (0,3,4),true,(730383/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(730383/1000000)⟩, ⟨areaIndex (4,5,7),true,(138193/1000000)⟩, ⟨areaIndex (4,5,8),true,(49253/500000)⟩,
   ⟨areaIndex (2,8,9),false,(564259/1000000)⟩, ⟨areaIndex (2,4,8),false,(11697/50000)⟩, ⟨areaIndex (1,3,8),false,(300359/500000)⟩,
   ⟨areaIndex (4,5,7),true,(135993/1000000)⟩, ⟨areaIndex (1,5,8),true,(123519/1000000)⟩, ⟨areaIndex (3,4,7),false,(338293/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(302993/1000000)⟩, ⟨areaIndex (2,5,7),false,(424251/1000000)⟩, ⟨areaIndex (1,7,8),true,(1257/8000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 1,[22, 503, 490],⟨areaIndex (0,1,4),true,(389997/1000000)⟩⟩, .regular ⟨.polynomial 2,[462, 509, 16],⟨areaIndex (0,4,7),false,(449137/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[510, 49, 16],⟨areaIndex (0,3,5),true,(745189/1000000)⟩⟩, .regular ⟨.polynomial 107,[506, 47, 62],⟨areaIndex (0,4,9),true,(374131/500000)⟩⟩,
   .regular ⟨.polynomial 116,[460, 68, 17],⟨areaIndex (0,5,7),false,(507819/1000000)⟩⟩, .regular ⟨.polynomial 117,[81, 49, 72],⟨areaIndex (0,5,9),true,(749797/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[60, 35, 21],⟨areaIndex (1,3,4),true,(628893/1000000)⟩⟩, .regular ⟨.polynomial 108,[61, 48, 21],⟨areaIndex (1,3,5),true,(81427/100000)⟩⟩,
   .regular ⟨.polynomial 96,[498, 15, 10],⟨areaIndex (1,4,5),true,(12601/40000)⟩⟩, .regular ⟨.polynomial 55,[38, 32, 79],⟨areaIndex (1,4,9),true,(613539/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[17, 21, 478],⟨areaIndex (1,5,7),true,(93411/250000)⟩⟩, .regular ⟨.polynomial 80,[0, 34, 24],⟨areaIndex (1,5,9),true,(395189/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(395189/500000)⟩, ⟨areaIndex (1,5,7),true,(93411/250000)⟩, ⟨areaIndex (1,4,9),true,(613539/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(12601/40000)⟩, ⟨areaIndex (1,3,5),true,(81427/100000)⟩, ⟨areaIndex (1,3,4),true,(628893/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(749797/1000000)⟩, ⟨areaIndex (0,5,7),false,(507819/1000000)⟩, ⟨areaIndex (0,4,9),true,(374131/500000)⟩,
   ⟨areaIndex (0,3,5),true,(745189/1000000)⟩, ⟨areaIndex (0,4,7),false,(449137/1000000)⟩, ⟨areaIndex (0,1,4),true,(389997/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 56,[23, 35, 479],⟨areaIndex (1,8,9),true,(226219/500000)⟩⟩, .regular ⟨.polynomial 81,[66, 47, 27],⟨areaIndex (2,3,5),true,(158467/200000)⟩⟩,
   .regular ⟨.polynomial 118,[77, 494, 16],⟨areaIndex (2,4,5),true,(159441/500000)⟩⟩, .regular ⟨.polynomial 82,[49, 27, 28],⟨areaIndex (2,5,9),true,(756269/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[89, 28, 483],⟨areaIndex (2,8,9),true,(28053/62500)⟩⟩, .regular ⟨.polynomial 119,[16, 11, 480, 68, 474],⟨areaIndex (0,1,5),true,(122271/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[536, 8, 17, 514, 481],⟨areaIndex (1,2,4),true,(190527/1000000)⟩⟩, .regular ⟨.polynomial 10,[537, 7, 1, 515, 482],⟨areaIndex (1,2,5),true,(21659/125000)⟩⟩,
   .regular ⟨.polynomial 83,[0, 504, 516, 6, 466],⟨areaIndex (1,2,3),true,(102461/1000000)⟩⟩, .regular ⟨.polynomial 12,[536, 497, 21, 505, 46],⟨areaIndex (0,3,9),true,(69893/500000)⟩⟩,
   .regular ⟨.polynomial 110,[1, 498, 15, 506, 47],⟨areaIndex (1,3,9),true,(49529/500000)⟩⟩, .regular ⟨.polynomial 61,[9, 499, 507, 501, 48],⟨areaIndex (3,5,9),true,(59957/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(59957/500000)⟩, ⟨areaIndex (1,3,9),true,(49529/500000)⟩, ⟨areaIndex (0,3,9),true,(69893/500000)⟩,
   ⟨areaIndex (1,2,3),true,(102461/1000000)⟩, ⟨areaIndex (1,2,5),true,(21659/125000)⟩, ⟨areaIndex (1,2,4),true,(190527/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(122271/1000000)⟩, ⟨areaIndex (2,8,9),true,(28053/62500)⟩, ⟨areaIndex (2,5,9),true,(756269/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(159441/500000)⟩, ⟨areaIndex (2,3,5),true,(158467/200000)⟩, ⟨areaIndex (1,8,9),true,(226219/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 111,[21, 15, 52, 51, 477],⟨areaIndex (0,4,5),true,(75033/500000)⟩⟩, .regular ⟨.polynomial 112,[5, 93, 17, 505, 417],⟨areaIndex (1,5,8),true,(15941/125000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 2, 10, 504, 418],⟨areaIndex (4,5,9),true,(119703/1000000)⟩⟩, .regular ⟨.polynomial 120,[12, 495, 507, 28, 37],⟨areaIndex (4,5,8),true,(20039/200000)⟩⟩,
   .regular ⟨.polynomial 121,[58, 42, 536, 17, 23],⟨areaIndex (1,3,7),true,(459/2500)⟩⟩, .regular ⟨.polynomial 122,[537, 99, 77, 502, 37],⟨areaIndex (0,7,9),true,(158331/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[533, 17, 74, 520, 49],⟨areaIndex (0,1,8),true,(218747/1000000)⟩⟩, .regular ⟨.polynomial 98,[534, 98, 75, 3, 50],⟨areaIndex (0,5,8),true,(5159/31250)⟩⟩,
   .regular ⟨.polynomial 99,[0, 499, 76, 500, 50],⟨areaIndex (0,7,8),true,(161327/1000000)⟩⟩, .regular ⟨.polynomial 99,[1, 500, 77, 501, 49],⟨areaIndex (5,8,9),true,(221473/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[8, 501, 21, 502, 52],⟨areaIndex (1,7,8),true,(168923/1000000)⟩⟩, .regular ⟨.polynomial 114,[515, 502, 18, 503, 53],⟨areaIndex (2,7,8),true,(157821/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(157821/1000000)⟩, ⟨areaIndex (1,7,8),true,(168923/1000000)⟩, ⟨areaIndex (5,8,9),true,(221473/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(161327/1000000)⟩, ⟨areaIndex (0,5,8),true,(5159/31250)⟩, ⟨areaIndex (0,1,8),true,(218747/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(158331/1000000)⟩, ⟨areaIndex (1,3,7),true,(459/2500)⟩, ⟨areaIndex (4,5,8),true,(20039/200000)⟩,
   ⟨areaIndex (4,5,9),true,(119703/1000000)⟩, ⟨areaIndex (1,5,8),true,(15941/125000)⟩, ⟨areaIndex (0,4,5),true,(75033/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 123,[97, 20, 30, 532, 487],⟨areaIndex (0,2,9),true,(47563/200000)⟩⟩, .regular ⟨.polynomial 24,[92, 15, 504, 37, 96, 545, 58],⟨areaIndex (4,7,9),true,(15029/62500)⟩⟩,
   .regular ⟨.polynomial 25,[506, 16, 505, 35, 4, 546, 59],⟨areaIndex (5,7,9),true,(11451/50000)⟩⟩, .regular ⟨.polynomial 26,[507, 35, 506, 14, 0, 542, 37],⟨areaIndex (5,8,9),true,(29179/125000)⟩⟩,
   .regular ⟨.polynomial 86,[20, 10, 24, 70, 536, 87, 491],⟨areaIndex (0,2,7),true,(232937/1000000)⟩⟩, .regular ⟨.polynomial 124,[21, 85, 25, 10, 537, 9, 492],⟨areaIndex (0,2,8),true,(63847/250000)⟩⟩,
   .regular ⟨.polynomial 100,[42, 16, 39, 532, 69, 484, 47],⟨areaIndex (0,4,5),true,(19887/125000)⟩⟩, .regular ⟨.polynomial 125,[14, 27, 516, 23, 20, 77, 435],⟨areaIndex (1,7,9),true,(207079/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[562, 104, 23, 547, 559, 534, 48],⟨areaIndex (0,1,3),true,(265937/1000000)⟩⟩, .regular ⟨.polynomial 88,[563, 104, 541, 548, 8, 535, 49],⟨areaIndex (0,1,9),true,(237441/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[46, 514, 549, 60, 95, 47, 41],⟨areaIndex (3,4,8),true,(278671/1000000)⟩⟩, .regular ⟨.polynomial 89,[550, 8, 91, 48, 43, 515, 42],⟨areaIndex (4,8,9),true,(284779/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(284779/1000000)⟩, ⟨areaIndex (3,4,8),true,(278671/1000000)⟩, ⟨areaIndex (0,1,9),true,(237441/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(265937/1000000)⟩, ⟨areaIndex (1,7,9),true,(207079/1000000)⟩, ⟨areaIndex (0,4,5),true,(19887/125000)⟩,
   ⟨areaIndex (0,2,8),true,(63847/250000)⟩, ⟨areaIndex (0,2,7),true,(232937/1000000)⟩, ⟨areaIndex (5,8,9),true,(29179/125000)⟩,
   ⟨areaIndex (5,7,9),true,(11451/50000)⟩, ⟨areaIndex (4,7,9),true,(15029/62500)⟩, ⟨areaIndex (0,2,9),true,(47563/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 89,[551, 9, 92, 49, 44, 516, 67],⟨areaIndex (0,5,7),true,(6318/15625)⟩⟩, .regular ⟨.polynomial 126,[30, 9, 539, 33, 69, 22, 500],⟨areaIndex (2,4,8),true,(13477/100000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 517, 558, 37, 80, 67, 74],⟨areaIndex (1,3,7),true,(94259/500000)⟩⟩, .regular ⟨.polynomial 68,[566, 518, 559, 34, 10, 68, 75],⟨areaIndex (2,3,7),true,(198571/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[52, 519, 100, 69, 560, 4, 76],⟨areaIndex (3,4,7),true,(275613/1000000)⟩⟩, .regular ⟨.polynomial 69,[50, 520, 4, 70, 561, 13, 77],⟨areaIndex (3,5,7),true,(140801/500000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 557, 544],⟨areaIndex (0,1,4),true,(404747/1000000)⟩⟩, .regular ⟨.polynomial 128,[13, 558, 5],⟨areaIndex (0,2,4),true,(241579/500000)⟩⟩,
   .regular ⟨.polynomial 115,[564, 7, 2],⟨areaIndex (0,3,5),true,(389477/500000)⟩⟩, .regular ⟨.polynomial 129,[514, 27, 19],⟨areaIndex (0,4,7),false,(440651/1000000)⟩⟩,
   .regular ⟨.polynomial 130,[561, 515, 10],⟨areaIndex (0,8,9),false,(461667/1000000)⟩⟩, .regular ⟨.polynomial 43,[27, 26, 527],⟨areaIndex (0,5,7),true,(83883/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(83883/200000)⟩, ⟨areaIndex (0,8,9),false,(461667/1000000)⟩, ⟨areaIndex (0,4,7),false,(440651/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(389477/500000)⟩, ⟨areaIndex (0,2,4),true,(241579/500000)⟩, ⟨areaIndex (0,1,4),true,(404747/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(140801/500000)⟩, ⟨areaIndex (3,4,7),true,(275613/1000000)⟩, ⟨areaIndex (2,3,7),true,(198571/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(94259/500000)⟩, ⟨areaIndex (2,4,8),true,(13477/100000)⟩, ⟨areaIndex (0,5,7),true,(6318/15625)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 70,[516, 30, 21],⟨areaIndex (0,5,7),false,(97431/200000)⟩⟩, .regular ⟨.polynomial 70,[1, 31, 22],⟨areaIndex (0,5,9),true,(403383/500000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 32, 529],⟨areaIndex (0,8,9),true,(206329/500000)⟩⟩, .regular ⟨.polynomial 44,[30, 4, 530],⟨areaIndex (0,7,9),false,(10367/50000)⟩⟩,
   .regular ⟨.polynomial 91,[38, 29, 532],⟨areaIndex (1,5,7),true,(389451/1000000)⟩⟩, .regular ⟨.polynomial 92,[0, 21, 26],⟨areaIndex (1,5,9),true,(16511/20000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 548, 13],⟨areaIndex (2,3,4),true,(35449/62500)⟩⟩, .regular ⟨.polynomial 93,[15, 101, 13],⟨areaIndex (2,3,5),true,(811857/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 548, 40],⟨areaIndex (2,4,5),true,(65593/200000)⟩⟩, .regular ⟨.polynomial 48,[549, 33, 537],⟨areaIndex (2,5,7),true,(343821/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 82, 31],⟨areaIndex (2,5,9),true,(156601/200000)⟩⟩, .regular ⟨.polynomial 74,[551, 517, 31],⟨areaIndex (2,8,9),false,(55001/100000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(55001/100000)⟩, ⟨areaIndex (2,5,9),true,(156601/200000)⟩, ⟨areaIndex (2,5,7),true,(343821/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(65593/200000)⟩, ⟨areaIndex (2,3,5),true,(811857/1000000)⟩, ⟨areaIndex (2,3,4),true,(35449/62500)⟩,
   ⟨areaIndex (1,5,9),true,(16511/20000)⟩, ⟨areaIndex (1,5,7),true,(389451/1000000)⟩, ⟨areaIndex (0,7,9),false,(10367/50000)⟩,
   ⟨areaIndex (0,8,9),true,(206329/500000)⟩, ⟨areaIndex (0,5,9),true,(403383/500000)⟩, ⟨areaIndex (0,5,7),false,(97431/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 49,[36, 84, 539],⟨areaIndex (2,8,9),true,(92197/200000)⟩⟩, .regular ⟨.polynomial 49,[37, 1, 540],⟨areaIndex (2,7,9),false,(299189/1000000)⟩⟩,
   .support 75 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [19, 16] ⟨areaIndex (0,1,7),true,(57601/250000)⟩, .support 76 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [2, 16] ⟨areaIndex (0,2,9),true,(63237/250000)⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (2,4,5),false,(27051/62500)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (2,3,4),false,(134407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[538, 24, 18, 586, 32, 55, 12],⟨areaIndex (1,7,9),true,(110439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[536, 31, 16, 582, 24, 33],⟨areaIndex (0,1,8),true,(28159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,2, false⟩,[537, 32, 17, 583, 24, 4],⟨areaIndex (0,2,8),true,(4149/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,5, true⟩,[538, 33, 18, 584, 38, 19],⟨areaIndex (0,5,8),true,(41897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,7, false⟩,[21, 550, 49, 0, 7, 17],⟨areaIndex (1,7,8),true,(43239/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,7, false⟩,[22, 551, 50, 1, 42, 13],⟨areaIndex (2,7,8),true,(19791/125000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(19791/125000)⟩, ⟨areaIndex (1,7,8),true,(43239/250000)⟩, ⟨areaIndex (0,5,8),true,(41897/250000)⟩,
   ⟨areaIndex (0,2,8),true,(4149/15625)⟩, ⟨areaIndex (0,1,8),true,(28159/125000)⟩, ⟨areaIndex (1,7,9),true,(110439/500000)⟩,
   ⟨areaIndex (2,3,4),false,(134407/200000)⟩, ⟨areaIndex (2,4,5),false,(27051/62500)⟩, ⟨areaIndex (0,2,9),true,(63237/250000)⟩,
   ⟨areaIndex (0,1,7),true,(57601/250000)⟩, ⟨areaIndex (2,7,9),false,(299189/1000000)⟩, ⟨areaIndex (2,8,9),true,(92197/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[23, 552, 51, 2, 27, 30],⟨areaIndex (3,5,8),true,(12279/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[26, 552, 55, 52, 85, 38, 561],⟨areaIndex (3,4,7),true,(285073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[27, 553, 56, 53, 29, 1, 62],⟨areaIndex (3,5,7),true,(295771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,5,9, true⟩,[28, 554, 57, 54, 25, 47],⟨areaIndex (5,7,9),true,(121287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[541, 1, 23, 37, 584, 572, 17],⟨areaIndex (2,7,9),true,(224377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, false⟩,[11, 3, 571, 37, 481, 12],⟨areaIndex (2,5,7),false,(191073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[482, 3, 20, 38, 482],⟨areaIndex (2,3,7),false,(16713/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[1, 559, 7, 571, 15, 547, 27],⟨areaIndex (0,8,9),false,(437763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[2, 560, 8, 572, 72, 27],⟨areaIndex (1,5,8),true,(27389/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[3, 561, 9, 573, 485, 2],⟨areaIndex (2,3,8),false,(265309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[4, 562, 10, 574, 540, 20],⟨areaIndex (2,8,9),false,(522667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 563, 11, 575, 27, 8],⟨areaIndex (3,5,8),true,(53911/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(53911/200000)⟩, ⟨areaIndex (2,8,9),false,(522667/1000000)⟩, ⟨areaIndex (2,3,8),false,(265309/500000)⟩,
   ⟨areaIndex (1,5,8),true,(27389/200000)⟩, ⟨areaIndex (0,8,9),false,(437763/1000000)⟩, ⟨areaIndex (2,3,7),false,(16713/62500)⟩,
   ⟨areaIndex (2,5,7),false,(191073/500000)⟩, ⟨areaIndex (2,7,9),true,(224377/1000000)⟩, ⟨areaIndex (5,7,9),true,(121287/500000)⟩,
   ⟨areaIndex (3,5,7),true,(295771/1000000)⟩, ⟨areaIndex (3,4,7),true,(285073/1000000)⟩, ⟨areaIndex (3,5,8),true,(12279/50000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 564, 12, 576, 25, 8],⟨areaIndex (5,8,9),true,(249587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[2, 564, 8, 13, 16, 34],⟨areaIndex (0,7,8),true,(172251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[3, 565, 9, 14, 4, 582],⟨areaIndex (2,3,7),false,(49459/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[4, 566, 10, 15, 31, 3, 75],⟨areaIndex (3,5,7),true,(307273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[5, 567, 11, 16, 29, 3],⟨areaIndex (5,7,9),true,(61617/250000)⟩⟩, .regular ⟨.polynomial 1,[21, 604, 591],⟨areaIndex (0,1,4),true,(51409/125000)⟩⟩,
   .regular ⟨.polynomial 106,[610, 42, 2],⟨areaIndex (0,3,5),true,(102461/125000)⟩⟩, .regular ⟨.polynomial 106,[563, 611, 3],⟨areaIndex (0,5,7),false,(474233/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[22, 6, 572],⟨areaIndex (0,5,7),true,(432839/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 7, 573],⟨areaIndex (0,5,8),false,(104491/500000)⟩⟩,
   .regular ⟨.polynomial 116,[1, 76, 5],⟨areaIndex (0,5,9),true,(418819/500000)⟩⟩, .regular ⟨.polynomial 78,[9, 77, 574],⟨areaIndex (0,8,9),true,(211791/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(211791/500000)⟩, ⟨areaIndex (0,5,9),true,(418819/500000)⟩, ⟨areaIndex (0,5,8),false,(104491/500000)⟩,
   ⟨areaIndex (0,5,7),true,(432839/1000000)⟩, ⟨areaIndex (0,5,7),false,(474233/1000000)⟩, ⟨areaIndex (0,3,5),true,(102461/125000)⟩,
   ⟨areaIndex (0,1,4),true,(51409/125000)⟩, ⟨areaIndex (5,7,9),true,(61617/250000)⟩, ⟨areaIndex (3,5,7),true,(307273/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(49459/200000)⟩, ⟨areaIndex (0,7,8),true,(172251/1000000)⟩, ⟨areaIndex (5,8,9),true,(249587/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 78,[16, 10, 575],⟨areaIndex (0,7,9),false,(5391/31250)⟩⟩, .regular ⟨.polynomial 79,[16, 26, 577],⟨areaIndex (1,5,7),true,(402901/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 31, 9],⟨areaIndex (1,5,9),true,(870247/1000000)⟩⟩, .regular ⟨.polynomial 81,[59, 41, 11],⟨areaIndex (2,3,5),true,(169933/200000)⟩⟩,
   .regular ⟨.polynomial 131,[37, 90, 66, 620, 3],⟨areaIndex (0,1,3),true,(157349/500000)⟩⟩, .regular ⟨.polynomial 132,[11, 5, 67, 616, 570],⟨areaIndex (0,1,8),true,(29229/125000)⟩⟩,
   .regular ⟨.polynomial 133,[0, 7, 577, 8, 22],⟨areaIndex (0,1,5),true,(213581/1000000)⟩⟩, .regular ⟨.polynomial 134,[575, 6, 623, 8, 10],⟨areaIndex (0,3,9),false,(21071/125000)⟩⟩,
   .regular ⟨.polynomial 10,[634, 5, 1, 612, 579],⟨areaIndex (1,2,5),true,(205771/1000000)⟩⟩, .regular ⟨.polynomial 83,[0, 601, 613, 5, 563],⟨areaIndex (1,2,3),true,(111993/1000000)⟩⟩,
   .regular ⟨.polynomial 135,[5, 6, 15, 0, 571],⟨areaIndex (0,2,3),true,(14511/40000)⟩⟩, .regular ⟨.polynomial 136,[0, 592, 627, 603, 20],⟨areaIndex (0,3,9),true,(85701/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(85701/500000)⟩, ⟨areaIndex (0,2,3),true,(14511/40000)⟩, ⟨areaIndex (1,2,3),true,(111993/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(205771/1000000)⟩, ⟨areaIndex (0,3,9),false,(21071/125000)⟩, ⟨areaIndex (0,1,5),true,(213581/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(29229/125000)⟩, ⟨areaIndex (0,1,3),true,(157349/500000)⟩, ⟨areaIndex (2,3,5),true,(169933/200000)⟩,
   ⟨areaIndex (1,5,9),true,(870247/1000000)⟩, ⟨areaIndex (1,5,7),true,(402901/1000000)⟩, ⟨areaIndex (0,7,9),false,(5391/31250)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 4)
    (index := areaIndex (0,3,9)) (low := (85701/500000))
    (high := (21071/125000)) hb47
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmmmppStage0
