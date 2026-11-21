module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rpmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmmmpmStage0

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
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(625658099349/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(378319736333/500000000000)⟩, ⟨areaIndex (2,3,5),false,(956870413/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(404372761/500000000)⟩, ⟨areaIndex (1,5,9),false,(121458359303/125000000000)⟩, ⟨areaIndex (1,4,9),false,(437138313697/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(123763751/125000000)⟩, ⟨areaIndex (1,3,4),false,(108108097363/125000000000)⟩, ⟨areaIndex (1,2,4),false,(73193/100000)⟩,
   ⟨areaIndex (1,2,3),false,(66386051/100000000)⟩, ⟨areaIndex (0,8,9),false,(15248055337/25000000000)⟩, ⟨areaIndex (0,5,9),false,(437253/500000)⟩,
   ⟨areaIndex (0,4,9),false,(20986149129/25000000000)⟩, ⟨areaIndex (0,3,8),false,(58083054979/100000000000)⟩, ⟨areaIndex (0,3,5),false,(437253/500000)⟩,
   ⟨areaIndex (0,3,4),false,(81246502443/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(153548684307/1000000000000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(23265080041/250000000000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(25545667907/125000000000)⟩,
   ⟨areaIndex (0,2,7),true,(171796944197/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(66065715863/250000000000)⟩, ⟨areaIndex (0,2,4),true,(7720221727/20000000000)⟩,
   ⟨areaIndex (0,2,3),true,(30167140651/100000000000)⟩, ⟨areaIndex (0,1,9),true,(7977218191/62500000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(56746633843/500000000000)⟩, ⟨areaIndex (0,1,3),true,(2073662777/12500000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (625658099349/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (437138313697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (73193/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (66386051/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (153548684307/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (7977218191/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (56746633843/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (2073662777/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 1 2 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 1 4 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 4 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 4 7 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 5 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 3 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 4 5 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 0 3 5 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 4 0 3 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 7 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 5 0 3 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 4 0 5 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 1 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 9 0 1 3 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 7 0 4 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 0 2 3 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 0 3 4 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 3 4 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 7 8 0 4 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 8 9 0 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 8 9 2 3 5 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,5,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,5,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,7,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,2,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,5,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,3,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,5,7) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,5,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (1,2,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 8 9 0 3 5 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,4,8,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,5,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (1,3,4) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,4,9) 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (1,8,9) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (2,8,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 1 4 0 5 8 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 1 4 5 7 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (1,3,5,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,4,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (1,4,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,3,5,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,5,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,7,8,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def terms80 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .fan (0,4,7) 8

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .fan (0,4,9) 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (1,3,4) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (1,3,5) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (2,3,5) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (2,5,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 0 3 2 5 7 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 1 4 0 2 3 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 1 4 3 5 7 8

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 7 8 1 4 5 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 8 9 0 2 3 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 8 9 1 3 5 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (0,4,7,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (1,3,4,7)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (1,5,7,9)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (0,3,8) 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .fan (1,5,9) 7

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 5 9 0 1 3 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 8 9 1 3 4 7

def clause104 : Clause := [(relation104.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 59, 29],⟨areaIndex (0,4,7),false,(313233/500000)⟩⟩, .regular ⟨.polynomial 1,[15, 60, 28],⟨areaIndex (0,5,7),false,(344253/500000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 56, 60, 58, 17],⟨areaIndex (0,5,8),true,(27849/250000)⟩⟩, .regular ⟨.polynomial 3,[62, 56, 60, 58, 18],⟨areaIndex (0,7,9),true,(891/8000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 32, 65, 43, 7],⟨areaIndex (0,3,9),true,(22899/200000)⟩⟩, .regular ⟨.polynomial 5,[65, 29, 64, 31, 18],⟨areaIndex (3,5,7),true,(12601/100000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 41, 49, 42, 14],⟨areaIndex (4,8,9),true,(12363/100000)⟩⟩, .regular ⟨.polynomial 7,[4, 24, 59, 25, 5],⟨areaIndex (5,8,9),true,(27197/250000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 33, 40, 38, 10],⟨areaIndex (4,5,9),true,(94567/1000000)⟩⟩, .regular ⟨.polynomial 9,[62, 25, 5, 2, 19],⟨areaIndex (4,7,9),true,(25679/200000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 38, 53, 49, 11],⟨areaIndex (1,3,9),true,(96731/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 2, 43, 39, 12],⟨areaIndex (3,5,9),true,(24231/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(24231/250000)⟩, ⟨areaIndex (1,3,9),true,(96731/1000000)⟩, ⟨areaIndex (4,7,9),true,(25679/200000)⟩,
   ⟨areaIndex (4,5,9),true,(94567/1000000)⟩, ⟨areaIndex (5,8,9),true,(27197/250000)⟩, ⟨areaIndex (4,8,9),true,(12363/100000)⟩,
   ⟨areaIndex (3,5,7),true,(12601/100000)⟩, ⟨areaIndex (0,3,9),true,(22899/200000)⟩, ⟨areaIndex (0,7,9),true,(891/8000)⟩,
   ⟨areaIndex (0,5,8),true,(27849/250000)⟩, ⟨areaIndex (0,5,7),false,(344253/500000)⟩, ⟨areaIndex (0,4,7),false,(313233/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 70, 48, 83, 56, 78, 27],⟨areaIndex (1,2,8),true,(9333/62500)⟩⟩, .regular ⟨.polynomial 13,[59, 71, 33, 84, 57, 73, 28],⟨areaIndex (1,5,8),true,(151157/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 9, 4, 85, 57, 73, 29],⟨areaIndex (1,7,9),true,(144973/1000000)⟩⟩, .regular ⟨.polynomial 15,[35, 10, 7, 76, 6, 73, 29],⟨areaIndex (4,8,9),true,(128679/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 11, 32, 77, 0, 75, 29],⟨areaIndex (4,7,9),true,(18757/125000)⟩⟩, .regular ⟨.polynomial 17,[35, 12, 33, 77, 9, 76, 30],⟨areaIndex (5,7,9),true,(146871/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 72, 36, 79, 42, 74, 17],⟨areaIndex (3,5,8),true,(67773/500000)⟩⟩, .regular ⟨.polynomial 19,[37, 72, 35, 75, 1, 73, 18],⟨areaIndex (5,8,9),true,(138643/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[80, 64, 1, 90, 78, 66, 27],⟨areaIndex (0,5,8),true,(141947/1000000)⟩⟩, .regular ⟨.polynomial 21,[80, 64, 44, 91, 16, 66, 28],⟨areaIndex (0,7,9),true,(61883/500000)⟩⟩,
   .regular ⟨.polynomial 22,[38, 87, 73, 59, 0, 58, 23],⟨areaIndex (0,7,8),true,(1939/20000)⟩⟩, .regular ⟨.polynomial 23,[82, 55, 46, 87, 18, 57, 25],⟨areaIndex (0,7,9),true,(126519/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(126519/1000000)⟩, ⟨areaIndex (0,7,8),true,(1939/20000)⟩, ⟨areaIndex (0,7,9),true,(61883/500000)⟩,
   ⟨areaIndex (0,5,8),true,(141947/1000000)⟩, ⟨areaIndex (5,8,9),true,(138643/1000000)⟩, ⟨areaIndex (3,5,8),true,(67773/500000)⟩,
   ⟨areaIndex (5,7,9),true,(146871/1000000)⟩, ⟨areaIndex (4,7,9),true,(18757/125000)⟩, ⟨areaIndex (4,8,9),true,(128679/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(144973/1000000)⟩, ⟨areaIndex (1,5,8),true,(151157/1000000)⟩, ⟨areaIndex (1,2,8),true,(9333/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3, 52, 4, 85, 75, 54, 35],⟨areaIndex (3,4,8),true,(154791/1000000)⟩⟩, .regular ⟨.polynomial 25,[96, 45, 85, 69, 94, 0, 31],⟨areaIndex (0,4,8),true,(23827/250000)⟩⟩,
   .regular ⟨.polynomial 26,[97, 9, 85, 69, 94, 54, 38],⟨areaIndex (1,3,7),true,(29211/250000)⟩⟩, .regular ⟨.polynomial 27,[1, 9, 78, 48, 80, 45, 25],⟨areaIndex (4,8,9),true,(75879/500000)⟩⟩,
   .regular ⟨.polynomial 28,[94, 10, 87, 60, 91, 16, 39],⟨areaIndex (2,3,7),true,(143509/1000000)⟩⟩, .regular ⟨.polynomial 29,[90, 47, 59, 6, 85, 53, 43],⟨areaIndex (4,7,8),true,(9401/100000)⟩⟩,
   .regular ⟨.polynomial 30,[91, 46, 58, 7, 25, 0, 42],⟨areaIndex (3,7,8),true,(100449/1000000)⟩⟩, .regular ⟨.polynomial 31,[87, 47, 22, 8, 84, 49, 42],⟨areaIndex (4,7,8),true,(11773/125000)⟩⟩,
   .regular ⟨.polynomial 32,[93, 48, 87, 54, 91, 4, 42],⟨areaIndex (3,4,7),true,(171501/1000000)⟩⟩, .regular ⟨.polynomial 33,[73, 49, 67, 55, 4, 13, 33],⟨areaIndex (3,5,7),true,(176431/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[93, 11, 3],⟨areaIndex (0,3,8),true,(290399/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 12, 3],⟨areaIndex (0,4,7),true,(143221/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(143221/500000)⟩, ⟨areaIndex (0,3,8),true,(290399/1000000)⟩, ⟨areaIndex (3,5,7),true,(176431/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(171501/1000000)⟩, ⟨areaIndex (4,7,8),true,(11773/125000)⟩, ⟨areaIndex (3,7,8),true,(100449/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(9401/100000)⟩, ⟨areaIndex (2,3,7),true,(143509/1000000)⟩, ⟨areaIndex (4,8,9),true,(75879/500000)⟩,
   ⟨areaIndex (1,3,7),true,(29211/250000)⟩, ⟨areaIndex (0,4,8),true,(23827/250000)⟩, ⟨areaIndex (3,4,8),true,(154791/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[15, 13, 54],⟨areaIndex (0,5,7),true,(331897/1000000)⟩⟩, .regular ⟨.polynomial 37,[48, 13, 19],⟨areaIndex (0,5,7),false,(150279/250000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 14, 54],⟨areaIndex (0,8,9),true,(316469/1000000)⟩⟩, .regular ⟨.polynomial 39,[26, 83, 75],⟨areaIndex (1,2,4),true,(10479/31250)⟩⟩,
   .regular ⟨.polynomial 40,[13, 81, 9],⟨areaIndex (1,3,8),true,(310293/1000000)⟩⟩, .regular ⟨.polynomial 41,[27, 82, 59],⟨areaIndex (1,5,7),true,(337157/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[83, 27, 58],⟨areaIndex (1,8,9),true,(330973/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 74, 12],⟨areaIndex (2,3,8),true,(168479/500000)⟩⟩,
   .regular ⟨.polynomial 44,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 45,[83],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[61, 13, 10, 105, 113, 35, 89],⟨areaIndex (1,7,9),true,(171621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[61, 13, 10, 106, 109, 86, 79],⟨areaIndex (2,7,9),true,(179381/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(179381/1000000)⟩, ⟨areaIndex (1,7,9),true,(171621/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),true,(168479/500000)⟩, ⟨areaIndex (1,8,9),true,(330973/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(337157/1000000)⟩, ⟨areaIndex (1,3,8),true,(310293/1000000)⟩, ⟨areaIndex (1,2,4),true,(10479/31250)⟩,
   ⟨areaIndex (0,8,9),true,(316469/1000000)⟩, ⟨areaIndex (0,5,7),false,(150279/250000)⟩, ⟨areaIndex (0,5,7),true,(331897/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[60, 20, 9, 22, 120, 8, 97],⟨areaIndex (1,2,8),true,(184357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[11, 67, 26, 28, 110, 79, 16],⟨areaIndex (3,4,8),true,(204519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[12, 68, 27, 29, 110, 16],⟨areaIndex (3,5,8),true,(18629/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[13, 69, 28, 30, 46, 39, 74],⟨areaIndex (3,8,9),true,(48479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[14, 70, 29, 31, 105, 43, 35],⟨areaIndex (4,8,9),true,(200409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[15, 71, 30, 32, 105, 35],⟨areaIndex (5,8,9),true,(35513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[65, 36, 30, 17, 123, 58],⟨areaIndex (1,5,7),false,(163071/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,9, true⟩,[66, 1, 16, 34, 66],⟨areaIndex (0,8,9),false,(590507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 72, 32, 33, 117, 6, 84],⟨areaIndex (3,4,7),true,(105773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[64, 7, 101, 16, 126, 117, 113],⟨areaIndex (0,5,8),true,(157647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[63, 5, 15, 102, 129, 73, 53],⟨areaIndex (0,3,8),false,(244797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[64, 6, 16, 103, 126, 71],⟨areaIndex (0,8,9),false,(528469/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(528469/1000000)⟩, ⟨areaIndex (0,3,8),false,(244797/500000)⟩, ⟨areaIndex (0,5,8),true,(157647/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(105773/500000)⟩, ⟨areaIndex (0,8,9),false,(590507/1000000)⟩, ⟨areaIndex (1,5,7),false,(163071/250000)⟩,
   ⟨areaIndex (5,8,9),true,(35513/250000)⟩, ⟨areaIndex (4,8,9),true,(200409/1000000)⟩, ⟨areaIndex (3,8,9),true,(48479/500000)⟩,
   ⟨areaIndex (3,5,8),true,(18629/125000)⟩, ⟨areaIndex (3,4,8),true,(204519/1000000)⟩, ⟨areaIndex (1,2,8),true,(184357/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[65, 7, 17, 104, 65],⟨areaIndex (1,8,9),false,(145217/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[66, 8, 18, 105, 70, 15, 100],⟨areaIndex (2,3,8),false,(310657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 80, 103, 48, 110, 92, 5],⟨areaIndex (3,4,8),true,(206159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 79, 16, 104, 111, 0, 91],⟨areaIndex (3,4,7),true,(3479/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[3, 80, 17, 105, 111, 13, 52],⟨areaIndex (3,5,7),true,(103957/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,5,9, true⟩,[4, 81, 18, 106, 107, 11],⟨areaIndex (5,7,9),true,(153083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 1, 100, 37, 138, 137, 135],⟨areaIndex (0,1,7),true,(57711/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[22, 16, 100, 23, 139, 138, 136],⟨areaIndex (0,1,8),true,(50237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 37, 99, 39, 106, 98, 88],⟨areaIndex (4,5,7),true,(12307/100000)⟩⟩, .regular ⟨.polynomial 46,[38, 37],⟨areaIndex (0,3,4),true,(701483/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[39, 88],⟨areaIndex (0,3,5),true,(700299/1000000)⟩⟩, .regular ⟨.polynomial 48,[39, 87],⟨areaIndex (0,4,9),true,(347017/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(347017/500000)⟩, ⟨areaIndex (0,3,5),true,(700299/1000000)⟩, ⟨areaIndex (0,3,4),true,(701483/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(12307/100000)⟩, ⟨areaIndex (0,1,8),true,(50237/500000)⟩, ⟨areaIndex (0,1,7),true,(57711/500000)⟩,
   ⟨areaIndex (5,7,9),true,(153083/1000000)⟩, ⟨areaIndex (3,5,7),true,(103957/500000)⟩, ⟨areaIndex (3,4,7),true,(3479/15625)⟩,
   ⟨areaIndex (3,4,8),true,(206159/1000000)⟩, ⟨areaIndex (2,3,8),false,(310657/500000)⟩, ⟨areaIndex (1,8,9),false,(145217/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[41, 40],⟨areaIndex (1,3,4),true,(701483/1000000)⟩⟩, .regular ⟨.polynomial 50,[41, 89],⟨areaIndex (1,4,9),true,(347017/500000)⟩⟩,
   .regular ⟨.polynomial 51,[43, 92],⟨areaIndex (2,3,5),true,(700299/1000000)⟩⟩, .regular ⟨.polynomial 0,[90, 134, 11],⟨areaIndex (0,4,7),false,(49681/100000)⟩⟩,
   .regular ⟨.polynomial 1,[90, 135, 11],⟨areaIndex (0,5,7),false,(71699/125000)⟩⟩, .regular ⟨.polynomial 52,[19, 54, 95],⟨areaIndex (0,5,7),true,(347597/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[89, 0, 54],⟨areaIndex (5,7,9),false,(40039/100000)⟩⟩, .regular ⟨.polynomial 54,[30, 123, 115],⟨areaIndex (1,2,4),true,(370357/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 69, 129, 7, 85],⟨areaIndex (1,2,3),true,(28899/250000)⟩⟩, .regular ⟨.polynomial 4,[147, 109, 11, 120, 35],⟨areaIndex (0,3,9),true,(64697/500000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 110, 9, 121, 36],⟨areaIndex (1,3,9),true,(6587/62500)⟩⟩, .regular ⟨.polynomial 57,[8, 111, 122, 113, 37],⟨areaIndex (3,5,9),true,(4093/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(4093/40000)⟩, ⟨areaIndex (1,3,9),true,(6587/62500)⟩, ⟨areaIndex (0,3,9),true,(64697/500000)⟩,
   ⟨areaIndex (1,2,3),true,(28899/250000)⟩, ⟨areaIndex (1,2,4),true,(370357/1000000)⟩, ⟨areaIndex (5,7,9),false,(40039/100000)⟩,
   ⟨areaIndex (0,5,7),true,(347597/1000000)⟩, ⟨areaIndex (0,5,7),false,(71699/125000)⟩, ⟨areaIndex (0,4,7),false,(49681/100000)⟩,
   ⟨areaIndex (2,3,5),true,(700299/1000000)⟩, ⟨areaIndex (1,4,9),true,(347017/500000)⟩, ⟨areaIndex (1,3,4),true,(701483/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 58,[154, 21, 14, 128, 91],⟨areaIndex (0,4,8),true,(25621/250000)⟩⟩, .regular ⟨.polynomial 7,[27, 19, 137, 103, 8],⟨areaIndex (5,8,9),true,(38649/250000)⟩⟩,
   .regular ⟨.polynomial 8,[124, 2, 118, 116, 41],⟨areaIndex (4,5,9),true,(20527/200000)⟩⟩, .regular ⟨.polynomial 59,[9, 103, 63, 105, 8],⟨areaIndex (0,7,8),true,(27531/250000)⟩⟩,
   .regular ⟨.polynomial 60,[46, 104, 41, 106, 9],⟨areaIndex (1,7,8),true,(4727/40000)⟩⟩, .regular ⟨.polynomial 61,[123, 105, 41, 107, 10],⟨areaIndex (2,7,8),true,(106469/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 55, 126, 161, 134, 156, 105],⟨areaIndex (1,2,8),true,(23237/125000)⟩⟩, .regular ⟨.polynomial 13,[137, 56, 111, 162, 135, 20, 106],⟨areaIndex (1,5,8),true,(9627/62500)⟩⟩,
   .regular ⟨.polynomial 16,[60, 10, 108, 22, 39, 151, 33],⟨areaIndex (4,7,9),true,(196209/1000000)⟩⟩, .regular ⟨.polynomial 17,[111, 11, 109, 22, 7, 152, 34],⟨areaIndex (5,7,9),true,(23371/125000)⟩⟩,
   .regular ⟨.polynomial 18,[29, 9, 112, 24, 63, 150, 18],⟨areaIndex (3,5,8),true,(96509/500000)⟩⟩, .regular ⟨.polynomial 19,[113, 23, 111, 151, 1, 10, 19],⟨areaIndex (5,8,9),true,(46477/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(46477/250000)⟩, ⟨areaIndex (3,5,8),true,(96509/500000)⟩, ⟨areaIndex (5,7,9),true,(23371/125000)⟩,
   ⟨areaIndex (4,7,9),true,(196209/1000000)⟩, ⟨areaIndex (1,5,8),true,(9627/62500)⟩, ⟨areaIndex (1,2,8),true,(23237/125000)⟩,
   ⟨areaIndex (2,7,8),true,(106469/1000000)⟩, ⟨areaIndex (1,7,8),true,(4727/40000)⟩, ⟨areaIndex (0,7,8),true,(27531/250000)⟩,
   ⟨areaIndex (4,5,9),true,(20527/200000)⟩, ⟨areaIndex (5,8,9),true,(38649/250000)⟩, ⟨areaIndex (0,4,8),true,(25621/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[155, 128, 119, 160, 14, 130, 51],⟨areaIndex (0,7,9),true,(69029/500000)⟩⟩, .regular ⟨.polynomial 26,[168, 4, 156, 23, 30, 125, 109],⟨areaIndex (1,3,7),true,(32113/250000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 4, 59, 29, 26, 116, 21],⟨areaIndex (4,8,9),true,(42767/200000)⟩⟩, .regular ⟨.polynomial 28,[165, 5, 158, 131, 162, 15, 110],⟨areaIndex (2,3,7),true,(79201/500000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 118, 130, 12, 156, 69, 114],⟨areaIndex (4,7,8),true,(97/1000)⟩⟩, .regular ⟨.polynomial 30,[31, 117, 129, 13, 19, 0, 113],⟨areaIndex (3,7,8),true,(104867/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[31, 118, 24, 50, 161, 6, 42],⟨areaIndex (3,5,7),true,(13733/62500)⟩⟩, .regular ⟨.polynomial 34,[162, 15, 1],⟨areaIndex (0,3,8),true,(307991/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 16, 3],⟨areaIndex (0,4,7),true,(38701/125000)⟩⟩, .regular ⟨.polynomial 63,[20, 117, 6],⟨areaIndex (0,8,9),false,(523127/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[48, 18, 124],⟨areaIndex (0,5,7),true,(360771/1000000)⟩⟩, .regular ⟨.polynomial 37,[118, 10, 13],⟨areaIndex (0,5,7),false,(13737/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(13737/25000)⟩, ⟨areaIndex (0,5,7),true,(360771/1000000)⟩, ⟨areaIndex (0,8,9),false,(523127/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(38701/125000)⟩, ⟨areaIndex (0,3,8),true,(307991/1000000)⟩, ⟨areaIndex (3,5,7),true,(13733/62500)⟩,
   ⟨areaIndex (3,7,8),true,(104867/1000000)⟩, ⟨areaIndex (4,7,8),true,(97/1000)⟩, ⟨areaIndex (2,3,7),true,(79201/500000)⟩,
   ⟨areaIndex (4,8,9),true,(42767/200000)⟩, ⟨areaIndex (1,3,7),true,(32113/250000)⟩, ⟨areaIndex (0,7,9),true,(69029/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[20, 11, 124],⟨areaIndex (0,8,9),true,(170591/500000)⟩⟩, .regular ⟨.polynomial 39,[18, 153, 145],⟨areaIndex (1,2,4),true,(46487/125000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 21, 8],⟨areaIndex (1,3,8),true,(175747/500000)⟩⟩, .regular ⟨.polynomial 41,[19, 22, 129],⟨areaIndex (1,5,7),true,(365207/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 65, 128],⟨areaIndex (1,8,9),true,(95699/250000)⟩⟩, .regular ⟨.polynomial 64,[146, 23, 131],⟨areaIndex (2,5,7),true,(292469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[129, 50, 9, 173, 181, 31, 40],⟨areaIndex (1,7,9),true,(178867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[129, 12, 8, 174, 177, 154, 147],⟨areaIndex (2,7,9),true,(36979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[128, 17, 7, 31, 188, 6, 165],⟨areaIndex (1,2,8),true,(206353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[129, 18, 8, 32, 128, 30],⟨areaIndex (5,8,9),false,(92649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[10, 136, 30, 60, 48, 148, 54],⟨areaIndex (3,4,8),true,(7287/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[11, 137, 31, 61, 37, 35, 142],⟨areaIndex (3,8,9),true,(25257/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(25257/250000)⟩, ⟨areaIndex (3,4,8),true,(7287/31250)⟩, ⟨areaIndex (5,8,9),false,(92649/250000)⟩,
   ⟨areaIndex (1,2,8),true,(206353/1000000)⟩, ⟨areaIndex (2,7,9),true,(36979/200000)⟩, ⟨areaIndex (1,7,9),true,(178867/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(292469/1000000)⟩, ⟨areaIndex (1,8,9),true,(95699/250000)⟩, ⟨areaIndex (1,5,7),true,(365207/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(175747/500000)⟩, ⟨areaIndex (1,2,4),true,(46487/125000)⟩, ⟨areaIndex (0,8,9),true,(170591/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 138, 32, 62, 48, 33, 27],⟨areaIndex (4,8,9),true,(28697/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,5, false⟩,[15, 137, 24, 33, 50, 26, 37],⟨areaIndex (3,5,7),true,(46513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[129, 3, 166, 11, 191, 51, 178],⟨areaIndex (0,5,8),true,(19791/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[128, 2, 10, 167, 194, 138, 41],⟨areaIndex (0,3,8),false,(45537/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[129, 3, 11, 168, 191, 136],⟨areaIndex (0,8,9),false,(248103/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[130, 4, 12, 169, 130],⟨areaIndex (1,8,9),false,(551701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[131, 5, 13, 170, 135, 80, 165],⟨areaIndex (2,3,8),false,(38713/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 143, 12, 38, 54, 8, 155],⟨areaIndex (3,4,7),true,(12051/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[83, 6, 14, 28, 200, 199, 197],⟨areaIndex (0,1,7),true,(14563/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[2, 27, 39, 29, 167, 159, 149],⟨areaIndex (4,5,7),true,(12449/100000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 29],⟨areaIndex (0,3,4),true,(708717/1000000)⟩⟩, .regular ⟨.polynomial 47,[29, 149],⟨areaIndex (0,3,5),true,(704717/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(704717/1000000)⟩, ⟨areaIndex (0,3,4),true,(708717/1000000)⟩, ⟨areaIndex (4,5,7),true,(12449/100000)⟩,
   ⟨areaIndex (0,1,7),true,(14563/125000)⟩, ⟨areaIndex (3,4,7),true,(12051/50000)⟩, ⟨areaIndex (2,3,8),false,(38713/62500)⟩,
   ⟨areaIndex (1,8,9),false,(551701/1000000)⟩, ⟨areaIndex (0,8,9),false,(248103/500000)⟩, ⟨areaIndex (0,3,8),false,(45537/100000)⟩,
   ⟨areaIndex (0,5,8),true,(19791/125000)⟩, ⟨areaIndex (3,5,7),true,(46513/200000)⟩, ⟨areaIndex (4,8,9),true,(28697/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 48,[31, 148],⟨areaIndex (0,4,9),true,(13937/20000)⟩⟩, .regular ⟨.polynomial 49,[31, 32],⟨areaIndex (1,3,4),true,(708717/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 152],⟨areaIndex (2,3,5),true,(704717/1000000)⟩⟩, .regular ⟨.polynomial 0,[150, 194, 7],⟨areaIndex (0,4,7),false,(239223/500000)⟩⟩,
   .regular ⟨.polynomial 1,[150, 195, 14],⟨areaIndex (0,5,7),false,(548941/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 49, 155],⟨areaIndex (0,5,7),true,(90363/250000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 182, 174],⟨areaIndex (1,2,4),true,(392353/1000000)⟩⟩, .regular ⟨.polynomial 65,[146, 41, 11],⟨areaIndex (1,4,7),false,(495393/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[184, 27, 19],⟨areaIndex (1,4,9),true,(176343/250000)⟩⟩, .regular ⟨.polynomial 67,[52, 26, 157],⟨areaIndex (1,8,9),true,(195021/500000)⟩⟩,
   .regular ⟨.polynomial 68,[52, 26, 158],⟨areaIndex (2,8,9),true,(96091/250000)⟩⟩, .regular ⟨.polynomial 55,[4, 60, 192, 9, 148],⟨areaIndex (1,2,3),true,(61343/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(61343/500000)⟩, ⟨areaIndex (2,8,9),true,(96091/250000)⟩, ⟨areaIndex (1,8,9),true,(195021/500000)⟩,
   ⟨areaIndex (1,4,9),true,(176343/250000)⟩, ⟨areaIndex (1,4,7),false,(495393/1000000)⟩, ⟨areaIndex (1,2,4),true,(392353/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(90363/250000)⟩, ⟨areaIndex (0,5,7),false,(548941/1000000)⟩, ⟨areaIndex (0,4,7),false,(239223/500000)⟩,
   ⟨areaIndex (2,3,5),true,(704717/1000000)⟩, ⟨areaIndex (1,3,4),true,(708717/1000000)⟩, ⟨areaIndex (0,4,9),true,(13937/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 4,[210, 172, 13, 183, 98],⟨areaIndex (0,3,9),true,(130327/1000000)⟩⟩, .regular ⟨.polynomial 56,[1, 173, 11, 184, 99],⟨areaIndex (1,3,9),true,(2681/25000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 174, 185, 176, 100],⟨areaIndex (3,5,9),true,(20579/200000)⟩⟩, .regular ⟨.polynomial 58,[217, 28, 16, 191, 154],⟨areaIndex (0,4,8),true,(106809/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[186, 1, 180, 178, 103],⟨areaIndex (4,5,9),true,(102811/1000000)⟩⟩, .regular ⟨.polynomial 69,[26, 165, 40, 167, 31],⟨areaIndex (0,7,8),true,(2507/20000)⟩⟩,
   .regular ⟨.polynomial 70,[58, 166, 8, 168, 32],⟨areaIndex (1,7,8),true,(136533/1000000)⟩⟩, .regular ⟨.polynomial 71,[184, 167, 8, 169, 33],⟨areaIndex (2,7,8),true,(119793/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[198, 48, 172, 223, 196, 20, 167],⟨areaIndex (1,5,8),true,(157863/1000000)⟩⟩, .regular ⟨.polynomial 16,[52, 8, 169, 22, 32, 212, 29],⟨areaIndex (4,7,9),true,(54847/250000)⟩⟩,
   .regular ⟨.polynomial 17,[172, 9, 170, 22, 58, 213, 30],⟨areaIndex (5,7,9),true,(52127/250000)⟩⟩, .regular ⟨.polynomial 18,[33, 7, 173, 24, 53, 211, 19],⟨areaIndex (3,5,8),true,(8403/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(8403/40000)⟩, ⟨areaIndex (5,7,9),true,(52127/250000)⟩, ⟨areaIndex (4,7,9),true,(54847/250000)⟩,
   ⟨areaIndex (1,5,8),true,(157863/1000000)⟩, ⟨areaIndex (2,7,8),true,(119793/1000000)⟩, ⟨areaIndex (1,7,8),true,(136533/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(2507/20000)⟩, ⟨areaIndex (4,5,9),true,(102811/1000000)⟩, ⟨areaIndex (0,4,8),true,(106809/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(20579/200000)⟩, ⟨areaIndex (1,3,9),true,(2681/25000)⟩, ⟨areaIndex (0,3,9),true,(130327/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[174, 23, 172, 212, 1, 8, 20],⟨areaIndex (5,8,9),true,(200089/1000000)⟩⟩, .regular ⟨.polynomial 72,[0, 227, 48, 203, 209, 201, 162],⟨areaIndex (0,5,8),true,(159719/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[176, 17, 174, 204, 3, 202, 18],⟨areaIndex (5,8,9),true,(50097/250000)⟩⟩, .regular ⟨.polynomial 23,[218, 191, 182, 223, 14, 45, 114],⟨areaIndex (0,7,9),true,(140281/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[231, 6, 219, 19, 31, 188, 172],⟨areaIndex (1,3,7),true,(134409/1000000)⟩⟩, .regular ⟨.polynomial 27,[13, 6, 52, 31, 28, 179, 24],⟨areaIndex (4,8,9),true,(118001/500000)⟩⟩,
   .regular ⟨.polynomial 28,[228, 7, 221, 194, 225, 15, 173],⟨areaIndex (2,3,7),true,(33189/200000)⟩⟩, .regular ⟨.polynomial 29,[32, 181, 193, 13, 219, 61, 177],⟨areaIndex (4,7,8),true,(49929/500000)⟩⟩,
   .regular ⟨.polynomial 30,[33, 180, 192, 14, 19, 0, 176],⟨areaIndex (3,7,8),true,(107907/1000000)⟩⟩, .regular ⟨.polynomial 62,[33, 181, 27, 45, 224, 6, 40],⟨areaIndex (3,5,7),true,(60807/250000)⟩⟩,
   .regular ⟨.polynomial 34,[225, 16, 1],⟨areaIndex (0,3,8),true,(326257/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 17, 3],⟨areaIndex (0,4,7),true,(332017/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(332017/1000000)⟩, ⟨areaIndex (0,3,8),true,(326257/1000000)⟩, ⟨areaIndex (3,5,7),true,(60807/250000)⟩,
   ⟨areaIndex (3,7,8),true,(107907/1000000)⟩, ⟨areaIndex (4,7,8),true,(49929/500000)⟩, ⟨areaIndex (2,3,7),true,(33189/200000)⟩,
   ⟨areaIndex (4,8,9),true,(118001/500000)⟩, ⟨areaIndex (1,3,7),true,(134409/1000000)⟩, ⟨areaIndex (0,7,9),true,(140281/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(50097/250000)⟩, ⟨areaIndex (0,5,8),true,(159719/1000000)⟩, ⟨areaIndex (5,8,9),true,(200089/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[10, 18, 186],⟨areaIndex (0,5,7),true,(378069/1000000)⟩⟩, .regular ⟨.polynomial 37,[180, 9, 14],⟨areaIndex (0,5,7),false,(525717/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 10, 15],⟨areaIndex (0,5,9),true,(363429/500000)⟩⟩, .regular ⟨.polynomial 38,[21, 11, 187],⟨areaIndex (0,8,9),true,(358631/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[11, 60, 6],⟨areaIndex (1,3,5),true,(185711/250000)⟩⟩, .regular ⟨.polynomial 40,[12, 22, 8],⟨areaIndex (1,3,8),true,(378849/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[218, 23, 10],⟨areaIndex (1,4,7),true,(329391/1000000)⟩⟩, .regular ⟨.polynomial 76,[0, 60, 21],⟨areaIndex (1,4,9),true,(363823/500000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 25, 194],⟨areaIndex (1,5,7),true,(96849/250000)⟩⟩, .regular ⟨.polynomial 42,[26, 62, 193],⟨areaIndex (1,8,9),true,(1021/2500)⟩⟩,
   .regular ⟨.polynomial 77,[133, 211, 22],⟨areaIndex (2,3,8),false,(24157/40000)⟩⟩, .regular ⟨.polynomial 64,[212, 27, 197],⟨areaIndex (2,5,7),true,(305793/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(305793/1000000)⟩, ⟨areaIndex (2,3,8),false,(24157/40000)⟩, ⟨areaIndex (1,8,9),true,(1021/2500)⟩,
   ⟨areaIndex (1,5,7),true,(96849/250000)⟩, ⟨areaIndex (1,4,9),true,(363823/500000)⟩, ⟨areaIndex (1,4,7),true,(329391/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(378849/1000000)⟩, ⟨areaIndex (1,3,5),true,(185711/250000)⟩, ⟨areaIndex (0,8,9),true,(358631/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(363429/500000)⟩, ⟨areaIndex (0,5,7),false,(525717/1000000)⟩, ⟨areaIndex (0,5,7),true,(378069/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 78,[0, 64, 25],⟨areaIndex (2,5,9),true,(174799/250000)⟩⟩, .regular ⟨.polynomial 79,[29, 65, 197],⟨areaIndex (2,8,9),true,(49711/125000)⟩⟩,
   .support 80 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 57] ⟨areaIndex (0,2,9),true,(204789/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[198, 55, 15, 242, 250, 37, 7],⟨areaIndex (1,7,9),true,(92153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[198, 18, 15, 243, 1, 223, 3],⟨areaIndex (2,7,9),true,(94279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[197, 31, 25, 17, 255, 190],⟨areaIndex (1,4,7),false,(470023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[198, 24, 14, 38, 258, 47, 235],⟨areaIndex (1,2,8),true,(22089/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[199, 25, 15, 39, 198, 38],⟨areaIndex (5,8,9),false,(43213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[18, 206, 38, 30, 57, 218, 60],⟨areaIndex (3,4,8),true,(246891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[19, 207, 39, 31, 44, 42, 212],⟨areaIndex (3,8,9),true,(50981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[20, 208, 40, 32, 57, 41, 36],⟨areaIndex (4,8,9),true,(121657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[198, 2, 235, 17, 261, 60],⟨areaIndex (0,4,8),true,(108607/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(108607/1000000)⟩, ⟨areaIndex (4,8,9),true,(121657/500000)⟩, ⟨areaIndex (3,8,9),true,(50981/500000)⟩,
   ⟨areaIndex (3,4,8),true,(246891/1000000)⟩, ⟨areaIndex (5,8,9),false,(43213/125000)⟩, ⟨areaIndex (1,2,8),true,(22089/100000)⟩,
   ⟨areaIndex (1,4,7),false,(470023/1000000)⟩, ⟨areaIndex (2,7,9),true,(94279/500000)⟩, ⟨areaIndex (1,7,9),true,(92153/500000)⟩,
   ⟨areaIndex (0,2,9),true,(204789/1000000)⟩, ⟨areaIndex (2,8,9),true,(49711/125000)⟩, ⟨areaIndex (2,5,9),true,(174799/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[197, 1, 14, 236, 263, 207, 47],⟨areaIndex (0,3,8),false,(439897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[198, 2, 15, 237, 262, 249, 22],⟨areaIndex (0,5,8),true,(160453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[199, 3, 16, 238, 261, 206],⟨areaIndex (0,8,9),false,(48101/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[200, 4, 17, 239, 200],⟨areaIndex (1,8,9),false,(537963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,1,8, false⟩,[0, 212, 12, 45, 0],⟨areaIndex (1,7,8),false,(260657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[1, 213, 13, 46, 63, 8, 225],⟨areaIndex (3,4,7),true,(63041/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[2, 214, 14, 47, 25, 42, 51],⟨areaIndex (3,5,7),true,(50049/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[154, 0, 19, 36, 271, 270, 268],⟨areaIndex (0,1,7),true,(4703/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[21, 35, 48, 37, 238, 230, 220],⟨areaIndex (4,5,7),true,(126233/1000000)⟩⟩, .regular ⟨.polynomial 46,[36, 37],⟨areaIndex (0,3,4),true,(142923/200000)⟩⟩,
   .regular ⟨.polynomial 0,[217, 261, 4],⟨areaIndex (0,4,7),false,(233651/500000)⟩⟩, .regular ⟨.polynomial 1,[262, 34, 4],⟨areaIndex (0,3,5),true,(360657/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(360657/500000)⟩, ⟨areaIndex (0,4,7),false,(233651/500000)⟩, ⟨areaIndex (0,3,4),true,(142923/200000)⟩,
   ⟨areaIndex (4,5,7),true,(126233/1000000)⟩, ⟨areaIndex (0,1,7),true,(4703/40000)⟩, ⟨areaIndex (3,5,7),true,(50049/200000)⟩,
   ⟨areaIndex (3,4,7),true,(63041/250000)⟩, ⟨areaIndex (1,7,8),false,(260657/1000000)⟩, ⟨areaIndex (1,8,9),false,(537963/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(48101/100000)⟩, ⟨areaIndex (0,5,8),true,(160453/1000000)⟩, ⟨areaIndex (0,3,8),false,(439897/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 81,[12, 54, 40],⟨areaIndex (0,4,7),true,(66763/200000)⟩⟩, .regular ⟨.polynomial 82,[13, 33, 14],⟨areaIndex (0,4,9),true,(88819/125000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 56, 224],⟨areaIndex (0,5,7),true,(378803/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 47, 52],⟨areaIndex (0,5,9),true,(90949/125000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 252, 244],⟨areaIndex (1,2,4),true,(40689/100000)⟩⟩, .regular ⟨.polynomial 83,[35, 253, 20],⟨areaIndex (1,3,4),true,(35937/50000)⟩⟩,
   .regular ⟨.polynomial 84,[49, 33, 11],⟨areaIndex (1,3,5),true,(15441/20000)⟩⟩, .regular ⟨.polynomial 66,[255, 33, 20],⟨areaIndex (1,4,9),true,(372357/500000)⟩⟩,
   .regular ⟨.polynomial 67,[61, 28, 228],⟨areaIndex (1,8,9),true,(413839/1000000)⟩⟩, .regular ⟨.polynomial 85,[50, 33, 14],⟨areaIndex (2,3,5),true,(721983/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[34, 29, 59],⟨areaIndex (2,5,9),true,(702859/1000000)⟩⟩, .regular ⟨.polynomial 68,[63, 30, 231],⟨areaIndex (2,8,9),true,(401351/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(401351/1000000)⟩, ⟨areaIndex (2,5,9),true,(702859/1000000)⟩, ⟨areaIndex (2,3,5),true,(721983/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(413839/1000000)⟩, ⟨areaIndex (1,4,9),true,(372357/500000)⟩, ⟨areaIndex (1,3,5),true,(15441/20000)⟩,
   ⟨areaIndex (1,3,4),true,(35937/50000)⟩, ⟨areaIndex (1,2,4),true,(40689/100000)⟩, ⟨areaIndex (0,5,9),true,(90949/125000)⟩,
   ⟨areaIndex (0,5,7),true,(378803/1000000)⟩, ⟨areaIndex (0,4,9),true,(88819/125000)⟩, ⟨areaIndex (0,4,7),true,(66763/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 55,[7, 70, 265, 6, 221],⟨areaIndex (1,2,3),true,(31591/250000)⟩⟩, .regular ⟨.polynomial 4,[283, 245, 15, 256, 171],⟨areaIndex (0,3,9),true,(8193/62500)⟩⟩,
   .regular ⟨.polynomial 56,[1, 246, 8, 257, 172],⟨areaIndex (1,3,9),true,(109007/1000000)⟩⟩, .regular ⟨.polynomial 57,[5, 247, 258, 249, 173],⟨areaIndex (3,5,9),true,(52561/500000)⟩⟩,
   .regular ⟨.polynomial 58,[290, 31, 18, 264, 227],⟨areaIndex (0,4,8),true,(54621/500000)⟩⟩, .regular ⟨.polynomial 8,[259, 1, 6, 251, 176],⟨areaIndex (4,5,9),true,(26101/250000)⟩⟩,
   .regular ⟨.polynomial 69,[28, 238, 50, 240, 34],⟨areaIndex (0,7,8),true,(69821/500000)⟩⟩, .regular ⟨.polynomial 70,[70, 239, 10, 241, 35],⟨areaIndex (1,7,8),true,(153797/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[71, 240, 11, 242, 27],⟨areaIndex (5,8,9),true,(203977/1000000)⟩⟩, .regular ⟨.polynomial 71,[258, 241, 9, 243, 37],⟨areaIndex (2,7,8),true,(33247/250000)⟩⟩,
   .regular ⟨.polynomial 13,[272, 59, 246, 297, 270, 22, 241],⟨areaIndex (1,5,8),true,(32643/200000)⟩⟩, .regular ⟨.polynomial 87,[47, 9, 72, 293, 12, 286, 241],⟨areaIndex (2,7,9),true,(192511/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(192511/1000000)⟩, ⟨areaIndex (1,5,8),true,(32643/200000)⟩, ⟨areaIndex (2,7,8),true,(33247/250000)⟩,
   ⟨areaIndex (5,8,9),true,(203977/1000000)⟩, ⟨areaIndex (1,7,8),true,(153797/1000000)⟩, ⟨areaIndex (0,7,8),true,(69821/500000)⟩,
   ⟨areaIndex (4,5,9),true,(26101/250000)⟩, ⟨areaIndex (0,4,8),true,(54621/500000)⟩, ⟨areaIndex (3,5,9),true,(52561/500000)⟩,
   ⟨areaIndex (1,3,9),true,(109007/1000000)⟩, ⟨areaIndex (0,3,9),true,(8193/62500)⟩, ⟨areaIndex (1,2,3),true,(31591/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[64, 10, 244, 26, 37, 287, 35],⟨areaIndex (4,7,9),true,(58069/250000)⟩⟩, .regular ⟨.polynomial 17,[247, 11, 245, 25, 4, 288, 36],⟨areaIndex (5,7,9),true,(55833/250000)⟩⟩,
   .regular ⟨.polynomial 19,[248, 24, 246, 286, 0, 9, 27],⟨areaIndex (5,8,9),true,(212139/1000000)⟩⟩, .regular ⟨.polynomial 88,[297, 56, 68, 301, 290, 22, 238],⟨areaIndex (0,2,7),true,(180423/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[1, 302, 60, 278, 24, 276, 237],⟨areaIndex (0,5,8),true,(167921/1000000)⟩⟩, .regular ⟨.polynomial 89,[34, 277, 251, 23, 68, 279, 47],⟨areaIndex (3,5,8),true,(226977/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[252, 22, 250, 280, 4, 278, 48],⟨areaIndex (5,8,9),true,(221921/1000000)⟩⟩, .regular ⟨.polynomial 23,[294, 20, 258, 299, 17, 55, 190],⟨areaIndex (0,7,9),true,(448/3125)⟩⟩,
   .regular ⟨.polynomial 26,[307, 7, 295, 24, 36, 264, 248],⟨areaIndex (1,3,7),true,(141433/1000000)⟩⟩, .regular ⟨.polynomial 27,[16, 7, 65, 36, 31, 255, 67],⟨areaIndex (4,8,9),true,(129109/500000)⟩⟩,
   .regular ⟨.polynomial 29,[36, 256, 268, 15, 294, 73, 252],⟨areaIndex (4,7,8),true,(102329/1000000)⟩⟩, .regular ⟨.polynomial 30,[37, 255, 267, 16, 21, 0, 251],⟨areaIndex (3,7,8),true,(5531/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(5531/50000)⟩, ⟨areaIndex (4,7,8),true,(102329/1000000)⟩, ⟨areaIndex (4,8,9),true,(129109/500000)⟩,
   ⟨areaIndex (1,3,7),true,(141433/1000000)⟩, ⟨areaIndex (0,7,9),true,(448/3125)⟩, ⟨areaIndex (5,8,9),true,(221921/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(226977/1000000)⟩, ⟨areaIndex (0,5,8),true,(167921/1000000)⟩, ⟨areaIndex (0,2,7),true,(180423/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(212139/1000000)⟩, ⟨areaIndex (5,7,9),true,(55833/250000)⟩, ⟨areaIndex (4,7,9),true,(58069/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 90,[286, 256, 18, 16, 28, 258, 244],⟨areaIndex (4,7,8),true,(102499/1000000)⟩⟩, .regular ⟨.polynomial 91,[307, 257, 300, 25, 9, 51, 46],⟨areaIndex (2,3,7),true,(174169/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[40, 258, 37, 52, 301, 4, 47],⟨areaIndex (3,4,7),true,(5177/20000)⟩⟩, .regular ⟨.polynomial 92,[32, 259, 66, 53, 6, 8, 47],⟨areaIndex (3,5,7),true,(66309/250000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 21, 3],⟨areaIndex (0,4,7),true,(351383/1000000)⟩⟩, .regular ⟨.polynomial 93,[0, 9, 16],⟨areaIndex (0,4,9),true,(727019/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[25, 258, 8],⟨areaIndex (0,8,9),false,(235993/500000)⟩⟩, .regular ⟨.polynomial 36,[14, 24, 265],⟨areaIndex (0,5,7),true,(400563/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[259, 12, 18],⟨areaIndex (0,5,7),false,(253907/500000)⟩⟩, .regular ⟨.polynomial 37,[1, 260, 13],⟨areaIndex (5,7,9),false,(330583/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 14, 266],⟨areaIndex (0,8,9),true,(188001/500000)⟩⟩, .regular ⟨.polynomial 94,[14, 76, 8],⟨areaIndex (1,3,4),true,(364837/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(364837/500000)⟩, ⟨areaIndex (0,8,9),true,(188001/500000)⟩, ⟨areaIndex (5,7,9),false,(330583/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(253907/500000)⟩, ⟨areaIndex (0,5,7),true,(400563/1000000)⟩, ⟨areaIndex (0,8,9),false,(235993/500000)⟩,
   ⟨areaIndex (0,4,9),true,(727019/1000000)⟩, ⟨areaIndex (0,4,7),true,(351383/1000000)⟩, ⟨areaIndex (3,5,7),true,(66309/250000)⟩,
   ⟨areaIndex (3,4,7),true,(5177/20000)⟩, ⟨areaIndex (2,3,7),true,(174169/1000000)⟩, ⟨areaIndex (4,7,8),true,(102499/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 74,[15, 75, 8],⟨areaIndex (1,3,5),true,(158813/200000)⟩⟩, .regular ⟨.polynomial 40,[16, 29, 13],⟨areaIndex (1,3,8),true,(8117/20000)⟩⟩,
   .regular ⟨.polynomial 75,[298, 30, 13],⟨areaIndex (1,4,7),true,(21831/62500)⟩⟩, .regular ⟨.polynomial 76,[0, 71, 26],⟨areaIndex (1,4,9),true,(382939/500000)⟩⟩,
   .regular ⟨.polynomial 41,[29, 32, 274],⟨areaIndex (1,5,7),true,(102503/250000)⟩⟩, .regular ⟨.polynomial 95,[0, 73, 27],⟨areaIndex (1,5,9),true,(16353/20000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 74, 274],⟨areaIndex (1,8,9),true,(431103/1000000)⟩⟩, .regular ⟨.polynomial 77,[214, 292, 25],⟨areaIndex (2,3,8),false,(587023/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[293, 34, 278],⟨areaIndex (2,5,7),true,(79747/250000)⟩⟩, .regular ⟨.polynomial 78,[0, 33, 31],⟨areaIndex (2,5,9),true,(734831/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[36, 34, 278],⟨areaIndex (2,8,9),true,(418499/1000000)⟩⟩, .support 80 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 16] ⟨areaIndex (0,2,9),true,(112707/500000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(112707/500000)⟩, ⟨areaIndex (2,8,9),true,(418499/1000000)⟩, ⟨areaIndex (2,5,9),true,(734831/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(79747/250000)⟩, ⟨areaIndex (2,3,8),false,(587023/1000000)⟩, ⟨areaIndex (1,8,9),true,(431103/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(16353/20000)⟩, ⟨areaIndex (1,5,7),true,(102503/250000)⟩, ⟨areaIndex (1,4,9),true,(382939/500000)⟩,
   ⟨areaIndex (1,4,7),true,(21831/62500)⟩, ⟨areaIndex (1,3,8),true,(8117/20000)⟩, ⟨areaIndex (1,3,5),true,(158813/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[279, 21, 19, 323, 331, 45, 8],⟨areaIndex (1,7,9),true,(190131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[279, 21, 17, 324, 1, 304, 3],⟨areaIndex (2,7,9),true,(25177/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,5, true⟩,[280, 22, 18, 325, 280],⟨areaIndex (3,5,7),false,(380943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,5,9, false⟩,[279, 29, 16, 46, 278, 45],⟨areaIndex (5,8,9),false,(40279/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[19, 286, 45, 35, 66, 298, 25],⟨areaIndex (3,4,8),true,(261683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[20, 287, 46, 36, 51, 49, 292],⟨areaIndex (3,8,9),true,(25827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[21, 288, 47, 37, 24, 48, 41],⟨areaIndex (4,8,9),true,(32589/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[278, 2, 315, 17, 341, 69],⟨areaIndex (0,4,8),true,(111183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[277, 1, 13, 316, 343, 287, 54],⟨areaIndex (0,3,8),false,(420347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[278, 2, 14, 317, 278],⟨areaIndex (1,8,9),false,(104113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,9, false⟩,[279, 3, 15, 318, 279],⟨areaIndex (4,8,9),false,(175087/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,1,8, false⟩,[1, 291, 10, 51, 1],⟨areaIndex (1,7,8),false,(118717/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(118717/500000)⟩, ⟨areaIndex (4,8,9),false,(175087/500000)⟩, ⟨areaIndex (1,8,9),false,(104113/200000)⟩,
   ⟨areaIndex (0,3,8),false,(420347/1000000)⟩, ⟨areaIndex (0,4,8),true,(111183/1000000)⟩, ⟨areaIndex (4,8,9),true,(32589/125000)⟩,
   ⟨areaIndex (3,8,9),true,(25827/250000)⟩, ⟨areaIndex (3,4,8),true,(261683/1000000)⟩, ⟨areaIndex (5,8,9),false,(40279/125000)⟩,
   ⟨areaIndex (3,5,7),false,(380943/1000000)⟩, ⟨areaIndex (2,7,9),true,(25177/125000)⟩, ⟨areaIndex (1,7,9),true,(190131/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[2, 292, 11, 52, 24, 7, 304],⟨areaIndex (3,4,7),true,(4193/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[3, 293, 12, 53, 24, 43, 57],⟨areaIndex (3,5,7),true,(272709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,8, true⟩,[4, 294, 13, 54, 322, 3],⟨areaIndex (4,7,8),false,(143103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,5,9, true⟩,[5, 295, 14, 55, 21, 44],⟨areaIndex (5,7,9),true,(227129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[235, 2, 19, 38, 352, 351, 349],⟨areaIndex (0,1,7),true,(29659/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[21, 41, 55, 39, 319, 311, 301],⟨areaIndex (4,5,7),true,(2561/20000)⟩⟩,
   .regular ⟨.polynomial 46,[42, 41],⟨areaIndex (0,3,4),true,(719969/1000000)⟩⟩, .regular ⟨.polynomial 1,[342, 35, 5],⟨areaIndex (0,3,5),true,(11973/15625)⟩⟩,
   .regular ⟨.polynomial 96,[11, 343, 44],⟨areaIndex (0,7,8),false,(216727/1000000)⟩⟩, .regular ⟨.polynomial 82,[13, 34, 14],⟨areaIndex (0,4,9),true,(747897/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[297, 50, 6],⟨areaIndex (0,5,7),false,(504017/1000000)⟩⟩, .regular ⟨.polynomial 83,[33, 331, 18],⟨areaIndex (1,3,4),true,(760533/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(760533/1000000)⟩, ⟨areaIndex (0,5,7),false,(504017/1000000)⟩, ⟨areaIndex (0,4,9),true,(747897/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(216727/1000000)⟩, ⟨areaIndex (0,3,5),true,(11973/15625)⟩, ⟨areaIndex (0,3,4),true,(719969/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(2561/20000)⟩, ⟨areaIndex (0,1,7),true,(29659/250000)⟩, ⟨areaIndex (5,7,9),true,(227129/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(143103/1000000)⟩, ⟨areaIndex (3,5,7),true,(272709/1000000)⟩, ⟨areaIndex (3,4,7),true,(4193/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 66,[332, 29, 17],⟨areaIndex (1,4,9),true,(156963/200000)⟩⟩, .regular ⟨.polynomial 97,[32, 24, 9],⟨areaIndex (1,5,9),true,(103409/125000)⟩⟩,
   .regular ⟨.polynomial 67,[66, 25, 306],⟨areaIndex (1,8,9),true,(6827/15625)⟩⟩, .regular ⟨.polynomial 85,[49, 30, 13],⟨areaIndex (2,3,5),true,(382933/500000)⟩⟩,
   .regular ⟨.polynomial 86,[31, 26, 12],⟨areaIndex (2,5,9),true,(747533/1000000)⟩⟩, .regular ⟨.polynomial 4,[359, 321, 10, 332, 247],⟨areaIndex (0,3,9),true,(65889/500000)⟩⟩,
   .regular ⟨.polynomial 57,[2, 322, 333, 324, 248],⟨areaIndex (3,5,9),true,(55391/500000)⟩⟩, .regular ⟨.polynomial 8,[333, 0, 2, 325, 250],⟨areaIndex (4,5,9),true,(55363/500000)⟩⟩,
   .regular ⟨.polynomial 98,[355, 16, 48, 319, 29],⟨areaIndex (0,7,9),true,(153239/1000000)⟩⟩, .regular ⟨.polynomial 59,[49, 313, 0, 315, 47],⟨areaIndex (0,7,8),true,(38949/250000)⟩⟩,
   .regular ⟨.polynomial 99,[21, 316, 58, 16, 31],⟨areaIndex (4,7,8),true,(12837/125000)⟩⟩, .regular ⟨.polynomial 100,[231, 28, 48, 343, 25],⟨areaIndex (0,4,8),true,(117493/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(117493/1000000)⟩, ⟨areaIndex (4,7,8),true,(12837/125000)⟩, ⟨areaIndex (0,7,8),true,(38949/250000)⟩,
   ⟨areaIndex (0,7,9),true,(153239/1000000)⟩, ⟨areaIndex (4,5,9),true,(55363/500000)⟩, ⟨areaIndex (3,5,9),true,(55391/500000)⟩,
   ⟨areaIndex (0,3,9),true,(65889/500000)⟩, ⟨areaIndex (2,5,9),true,(747533/1000000)⟩, ⟨areaIndex (2,3,5),true,(382933/500000)⟩,
   ⟨areaIndex (1,8,9),true,(6827/15625)⟩, ⟨areaIndex (1,5,9),true,(103409/125000)⟩, ⟨areaIndex (1,4,9),true,(156963/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 101,[0, 318, 2, 320, 21],⟨areaIndex (0,5,8),true,(35521/200000)⟩⟩, .regular ⟨.polynomial 69,[0, 317, 50, 319, 33],⟨areaIndex (0,7,8),true,(159777/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 318, 51, 320, 17],⟨areaIndex (5,8,9),true,(237559/1000000)⟩⟩, .regular ⟨.polynomial 102,[347, 0, 12, 323, 28],⟨areaIndex (1,5,8),true,(179131/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 320, 13, 322, 36],⟨areaIndex (1,7,8),true,(177801/1000000)⟩⟩, .regular ⟨.polynomial 70,[1, 321, 14, 323, 29],⟨areaIndex (5,8,9),true,(120651/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 12, 322, 23, 35, 365, 33],⟨areaIndex (4,7,9),true,(124583/500000)⟩⟩, .regular ⟨.polynomial 17,[325, 13, 323, 23, 1, 366, 34],⟨areaIndex (5,7,9),true,(63019/250000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 0, 57, 26, 22, 326, 21],⟨areaIndex (4,8,9),true,(292289/1000000)⟩⟩, .regular ⟨.polynomial 103,[380, 1, 368, 19, 28, 14, 320],⟨areaIndex (1,3,7),true,(18853/125000)⟩⟩,
   .regular ⟨.polynomial 90,[356, 326, 14, 5, 21, 328, 314],⟨areaIndex (4,7,8),true,(110073/1000000)⟩⟩, .regular ⟨.polynomial 104,[23, 327, 56, 41, 1, 2, 37],⟨areaIndex (3,4,7),true,(2319/8000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(2319/8000)⟩, ⟨areaIndex (4,7,8),true,(110073/1000000)⟩, ⟨areaIndex (1,3,7),true,(18853/125000)⟩,
   ⟨areaIndex (4,8,9),true,(292289/1000000)⟩, ⟨areaIndex (5,7,9),true,(63019/250000)⟩, ⟨areaIndex (4,7,9),true,(124583/500000)⟩,
   ⟨areaIndex (5,8,9),true,(120651/500000)⟩, ⟨areaIndex (1,7,8),true,(177801/1000000)⟩, ⟨areaIndex (1,5,8),true,(179131/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(237559/1000000)⟩, ⟨areaIndex (0,7,8),true,(159777/1000000)⟩, ⟨areaIndex (0,5,8),true,(35521/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 35,[12, 10, 1],⟨areaIndex (0,4,7),true,(387343/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 325, 4],⟨areaIndex (0,8,9),false,(13427/31250)⟩⟩,
   .regular ⟨.polynomial 38,[12, 0, 330],⟨areaIndex (0,7,9),false,(176887/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(176887/1000000)⟩, ⟨areaIndex (0,8,9),false,(13427/31250)⟩, ⟨areaIndex (0,4,7),true,(387343/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,3,4), 7,7,9, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,3,4),false,(81246502443/100000000000)⟩, ⟨areaIndex (3,4,7),true,(2319/8000)⟩, ⟨areaIndex (0,4,7),true,(387343/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(176887/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(124583/500000)⟩]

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
  have hsub : zeroInputs.all (state26.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-44726846465059/81246502443000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RpmmmpmStage0
