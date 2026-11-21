module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmppppp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppppStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((35319/250000),(280057/500000)), ((5611/50000),(113003/500000)), ((509189/1000000),(38329/50000)), ((701853/1000000),(907/1000)), ((5611/50000),(113003/500000)), ((707647/1000000),(968011/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((524931/1000000),(382323/500000)), ((151439/1000000),(11623/25000)), ((14077/40000),(602969/1000000)), ((431557/1000000),(393337/500000)), ((229589/250000),(1)), ((511851/1000000),(358499/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(249433113043/500000000000)⟩, ⟨areaIndex (2,5,9),false,(840197941543/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(387718489531/500000000000)⟩,
   ⟨areaIndex (2,3,9),false,(193943475839/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(936944869921/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(850861883/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(46992116057/50000000000)⟩, ⟨areaIndex (1,5,7),false,(341864433543/500000000000)⟩, ⟨areaIndex (1,4,9),false,(44389/50000)⟩,
   ⟨areaIndex (1,4,5),false,(113003/500000)⟩, ⟨areaIndex (1,3,4),false,(44389/50000)⟩, ⟨areaIndex (1,2,9),false,(5864685141/12500000000)⟩,
   ⟨areaIndex (1,2,5),false,(15835691949/25000000000)⟩, ⟨areaIndex (1,2,4),false,(16359/25000)⟩, ⟨areaIndex (1,2,3),false,(14837613/25000000)⟩,
   ⟨areaIndex (0,3,4),false,(39790802453/50000000000)⟩, ⟨areaIndex (0,1,4),false,(113003/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(124918641341/1000000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(151405199389/250000000000)⟩, ⟨areaIndex (1,5,8),true,(37328134787/200000000000)⟩, ⟨areaIndex (1,4,9),true,(13847/20000)⟩,
   ⟨areaIndex (1,4,7),true,(11957/40000)⟩, ⟨areaIndex (1,4,5),true,(5611/50000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(176584380309/250000000000)⟩, ⟨areaIndex (1,3,4),true,(386997/500000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(283183/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(143420552767/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(426715642053/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(42831897189/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(10209197547/50000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (249433113043/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (840197941543/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (387718489531/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (193943475839/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (936944869921/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (850861883/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (46992116057/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (341864433543/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (44389/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (113003/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (44389/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (5864685141/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (15835691949/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (16359/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (14837613/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (39790802453/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (113003/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (124918641341/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (151405199389/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (37328134787/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (13847/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false true
      [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1])] (11957/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (5611/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (176584380309/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (386997/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (283183/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (143420552767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (426715642053/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (42831897189/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (10209197547/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,2,4,5,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 1 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 9 2 3 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 1 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 4 7 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 4 2 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 7 2 5 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 8 0 2 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 8 2 3 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 9 2 4 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 2 4 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 8 9 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,5,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,4,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (4,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((-1),[(2,3,4),(2,4,9)]), ((-897/1000),[(2,3,4)]), ((897/1000),[(3,4,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 4) (b := 2) (c := 9) (d := 3) (sg := true) (ps := [7, 8]) (i := 2) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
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

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,3,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,5,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,8,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,4,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 8 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 8 1 3 4 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (3,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .fan (1,2,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,2,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 8 1 3 5 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,4,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,7,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .plucker ⟨9,1,2,4,7⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,2,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,3,4,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,3,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,3,5,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (5,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 39, 35],⟨areaIndex (3,4,7),false,(332431/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 36, 30],⟨areaIndex (4,7,9),false,(589437/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 34, 31],⟨areaIndex (5,7,9),false,(327099/500000)⟩⟩, .regular ⟨.polynomial 3,[64, 56, 62, 59, 19],⟨areaIndex (0,2,5),true,(78151/500000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 45, 51, 49, 12],⟨areaIndex (1,3,7),true,(56197/500000)⟩⟩, .regular ⟨.polynomial 5,[41, 33, 39, 36, 7],⟨areaIndex (2,5,8),true,(64089/500000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 35, 39, 36, 6],⟨areaIndex (2,4,7),true,(73357/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 36, 38, 37, 7],⟨areaIndex (2,5,7),true,(19159/125000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 33, 3, 34, 7],⟨areaIndex (1,3,9),true,(61993/500000)⟩⟩, .regular ⟨.polynomial 9,[54, 28, 53, 29, 7],⟨areaIndex (1,4,8),true,(156401/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 29, 43, 30, 8],⟨areaIndex (2,4,8),true,(26529/200000)⟩⟩, .regular ⟨.polynomial 11,[70, 38, 64, 59, 20],⟨areaIndex (0,3,5),true,(164461/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(164461/500000)⟩, ⟨areaIndex (2,4,8),true,(26529/200000)⟩, ⟨areaIndex (1,4,8),true,(156401/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(61993/500000)⟩, ⟨areaIndex (2,5,7),true,(19159/125000)⟩, ⟨areaIndex (2,4,7),true,(73357/500000)⟩,
   ⟨areaIndex (2,5,8),true,(64089/500000)⟩, ⟨areaIndex (1,3,7),true,(56197/500000)⟩, ⟨areaIndex (0,2,5),true,(78151/500000)⟩,
   ⟨areaIndex (5,7,9),false,(327099/500000)⟩, ⟨areaIndex (4,7,9),false,(589437/1000000)⟩, ⟨areaIndex (3,4,7),false,(332431/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[71, 34, 65, 55, 21],⟨areaIndex (0,5,8),true,(11507/100000)⟩⟩, .regular ⟨.polynomial 13,[46, 31, 41, 34, 14],⟨areaIndex (4,8,9),true,(107699/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 68, 0, 74, 58, 69, 29],⟨areaIndex (1,8,9),true,(63409/500000)⟩⟩, .regular ⟨.polynomial 15,[54, 0, 45, 6, 53, 56, 26],⟨areaIndex (3,7,8),true,(105017/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[71, 49, 40, 72, 70, 5, 21],⟨areaIndex (0,8,9),true,(24341/200000)⟩⟩, .regular ⟨.polynomial 17,[42, 69, 58, 57, 8, 10, 19],⟨areaIndex (1,3,7),true,(70327/500000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 49, 35, 54, 4, 10, 16],⟨areaIndex (2,5,8),true,(39303/250000)⟩⟩, .regular ⟨.polynomial 19,[0, 45, 37, 59, 47, 46, 20],⟨areaIndex (3,4,8),true,(125101/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 13, 48, 43, 51, 40, 18],⟨areaIndex (2,5,8),true,(35333/200000)⟩⟩, .regular ⟨.polynomial 21,[78, 43, 9, 10, 17, 1, 25],⟨areaIndex (0,4,8),true,(10979/100000)⟩⟩,
   .regular ⟨.polynomial 22,[62, 40, 48, 1, 59, 44, 24],⟨areaIndex (3,5,8),true,(57787/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 41, 43, 54, 53, 44, 20],⟨areaIndex (2,4,8),true,(26547/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(26547/200000)⟩, ⟨areaIndex (3,5,8),true,(57787/500000)⟩, ⟨areaIndex (0,4,8),true,(10979/100000)⟩,
   ⟨areaIndex (2,5,8),true,(35333/200000)⟩, ⟨areaIndex (3,4,8),true,(125101/1000000)⟩, ⟨areaIndex (2,5,8),true,(39303/250000)⟩,
   ⟨areaIndex (1,3,7),true,(70327/500000)⟩, ⟨areaIndex (0,8,9),true,(24341/200000)⟩, ⟨areaIndex (3,7,8),true,(105017/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(63409/500000)⟩, ⟨areaIndex (4,8,9),true,(107699/1000000)⟩, ⟨areaIndex (0,5,8),true,(11507/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[60, 41, 45, 54, 55, 44, 26],⟨areaIndex (5,7,8),true,(13671/125000)⟩⟩, .regular ⟨.polynomial 25,[65, 43, 52, 53, 61, 49, 29],⟨areaIndex (4,8,9),true,(54489/500000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 9, 44],⟨areaIndex (0,5,9),true,(13191/40000)⟩⟩, .regular ⟨.polynomial 27,[78, 9, 66],⟨areaIndex (1,2,3),true,(163327/500000)⟩⟩,
   .regular ⟨.polynomial 28,[33, 67, 21],⟨areaIndex (3,4,7),false,(152787/250000)⟩⟩, .regular ⟨.polynomial 29,[68, 59, 13],⟨areaIndex (2,3,8),true,(291017/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 32, 59],⟨areaIndex (4,7,9),false,(535723/1000000)⟩⟩, .regular ⟨.polynomial 31,[51, 5, 48],⟨areaIndex (4,7,9),true,(147489/500000)⟩⟩,
   .support 32 ⟨areaIndex (2,3,4), areaIndex (2,4,9), areaIndex (3,4,9), (897/1000)⟩ [72, 34] ⟨areaIndex (3,4,9),true,(23513/250000)⟩, .regular ⟨.polynomial 33,[5],⟨areaIndex (1,2,5),true,(163327/500000)⟩⟩,
   .regular ⟨.polynomial 34,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[75],⟨areaIndex (2,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(163327/500000)⟩,
   ⟨areaIndex (3,4,9),true,(23513/250000)⟩, ⟨areaIndex (4,7,9),true,(147489/500000)⟩, ⟨areaIndex (4,7,9),false,(535723/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(291017/1000000)⟩, ⟨areaIndex (3,4,7),false,(152787/250000)⟩, ⟨areaIndex (1,2,3),true,(163327/500000)⟩,
   ⟨areaIndex (0,5,9),true,(13191/40000)⟩, ⟨areaIndex (4,8,9),true,(54489/500000)⟩, ⟨areaIndex (5,7,8),true,(13671/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[51, 16, 14, 91, 96, 85],⟨areaIndex (1,3,8),true,(122547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[52, 17, 15, 92, 95, 28, 81],⟨areaIndex (1,8,9),true,(197847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[49, 67, 79, 89, 1, 8, 62],⟨areaIndex (3,7,8),true,(138107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[49, 19, 29, 2, 80, 64, 7],⟨areaIndex (7,8,9),true,(1511/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[46, 58, 2, 83, 89, 67, 7],⟨areaIndex (3,4,8),true,(32119/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[46, 0, 17, 11, 7, 89, 87],⟨areaIndex (1,5,8),true,(1963/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[47, 1, 18, 12, 47],⟨areaIndex (2,3,8),false,(139383/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 4, 73, 82, 9, 91, 1],⟨areaIndex (1,5,7),true,(214/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[46, 12, 73, 37, 45, 65],⟨areaIndex (5,7,9),false,(569311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[47, 19, 73, 21, 41, 98, 18],⟨areaIndex (0,5,8),true,(71213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[46, 6, 75, 76, 42, 0, 19],⟨areaIndex (0,5,7),true,(90357/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[47, 7, 76, 77, 23, 80],⟨areaIndex (2,4,7),true,(77061/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(77061/500000)⟩, ⟨areaIndex (0,5,7),true,(90357/500000)⟩, ⟨areaIndex (0,5,8),true,(71213/500000)⟩,
   ⟨areaIndex (5,7,9),false,(569311/1000000)⟩, ⟨areaIndex (1,5,7),true,(214/625)⟩, ⟨areaIndex (2,3,8),false,(139383/250000)⟩,
   ⟨areaIndex (1,5,8),true,(1963/8000)⟩, ⟨areaIndex (3,4,8),true,(32119/200000)⟩, ⟨areaIndex (7,8,9),true,(1511/12500)⟩,
   ⟨areaIndex (3,7,8),true,(138107/1000000)⟩, ⟨areaIndex (1,8,9),true,(197847/1000000)⟩, ⟨areaIndex (1,3,8),true,(122547/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[48, 8, 77, 78, 27, 79],⟨areaIndex (2,5,7),true,(162311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[20, 69, 10, 8, 37, 102, 2],⟨areaIndex (0,5,8),true,(3039/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[21, 70, 11, 9, 98, 96, 6],⟨areaIndex (1,5,8),true,(131557/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[20, 11, 25, 71, 3, 84],⟨areaIndex (2,4,8),true,(37957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[21, 12, 26, 72, 88, 3, 83],⟨areaIndex (2,5,8),true,(46263/200000)⟩⟩, .regular ⟨.polynomial 36,[83, 28],⟨areaIndex (2,5,9),true,(354609/500000)⟩⟩,
   .regular ⟨.polynomial 37,[109, 4, 31],⟨areaIndex (0,3,5),true,(90131/250000)⟩⟩, .regular ⟨.polynomial 38,[5, 38, 73],⟨areaIndex (0,5,9),true,(73331/200000)⟩⟩,
   .regular ⟨.polynomial 0,[61, 95, 8],⟨areaIndex (3,4,7),false,(30187/50000)⟩⟩, .regular ⟨.polynomial 39,[96, 87, 18],⟨areaIndex (2,3,8),true,(324107/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[60, 10, 87],⟨areaIndex (4,7,9),false,(105663/200000)⟩⟩, .regular ⟨.polynomial 40,[89, 88, 19],⟨areaIndex (2,8,9),true,(959/3125)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(959/3125)⟩, ⟨areaIndex (4,7,9),false,(105663/200000)⟩, ⟨areaIndex (2,3,8),true,(324107/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(30187/50000)⟩, ⟨areaIndex (0,5,9),true,(73331/200000)⟩, ⟨areaIndex (0,3,5),true,(90131/250000)⟩,
   ⟨areaIndex (2,5,9),true,(354609/500000)⟩, ⟨areaIndex (2,5,8),true,(46263/200000)⟩, ⟨areaIndex (2,4,8),true,(37957/250000)⟩,
   ⟨areaIndex (1,5,8),true,(131557/500000)⟩, ⟨areaIndex (0,5,8),true,(3039/20000)⟩, ⟨areaIndex (2,5,7),true,(162311/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[19, 21, 80],⟨areaIndex (3,4,7),true,(195851/500000)⟩⟩, .regular ⟨.polynomial 42,[27, 94, 111, 97, 62],⟨areaIndex (1,2,4),true,(62259/200000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 91, 95, 92, 62],⟨areaIndex (2,4,7),true,(157681/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 92, 9, 93, 63],⟨areaIndex (2,5,7),true,(21917/125000)⟩⟩,
   .regular ⟨.polynomial 8,[113, 89, 46, 31, 7],⟨areaIndex (1,3,9),true,(141137/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 39, 98, 85, 6],⟨areaIndex (2,4,8),true,(154691/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[125, 12, 10, 32, 72],⟨areaIndex (0,2,5),true,(98807/500000)⟩⟩, .regular ⟨.polynomial 16,[122, 100, 91, 123, 121, 1, 72],⟨areaIndex (0,8,9),true,(62057/500000)⟩⟩,
   .regular ⟨.polynomial 17,[93, 6, 109, 108, 3, 5, 70],⟨areaIndex (1,3,7),true,(74633/500000)⟩⟩, .regular ⟨.polynomial 21,[126, 91, 14, 3, 2, 28, 34],⟨areaIndex (0,4,8),true,(140231/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 92, 118, 4, 36, 29, 35],⟨areaIndex (1,4,8),true,(211799/1000000)⟩⟩, .regular ⟨.polynomial 45,[120, 89, 38, 20, 6, 93, 79],⟨areaIndex (3,5,8),true,(123739/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(123739/1000000)⟩, ⟨areaIndex (1,4,8),true,(211799/1000000)⟩, ⟨areaIndex (0,4,8),true,(140231/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(74633/500000)⟩, ⟨areaIndex (0,8,9),true,(62057/500000)⟩, ⟨areaIndex (0,2,5),true,(98807/500000)⟩,
   ⟨areaIndex (2,4,8),true,(154691/1000000)⟩, ⟨areaIndex (1,3,9),true,(141137/1000000)⟩, ⟨areaIndex (2,5,7),true,(21917/125000)⟩,
   ⟨areaIndex (2,4,7),true,(157681/1000000)⟩, ⟨areaIndex (1,2,4),true,(62259/200000)⟩, ⟨areaIndex (3,4,7),true,(195851/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[9, 90, 92, 18, 102, 93, 27],⟨areaIndex (2,4,8),true,(39201/250000)⟩⟩, .regular ⟨.polynomial 24,[109, 33, 94, 103, 19, 93, 75],⟨areaIndex (5,7,8),true,(23137/200000)⟩⟩,
   .regular ⟨.polynomial 25,[114, 92, 101, 14, 110, 98, 39],⟨areaIndex (4,8,9),true,(57717/500000)⟩⟩, .regular ⟨.polynomial 26,[25, 7, 93],⟨areaIndex (0,5,9),true,(46133/125000)⟩⟩,
   .regular ⟨.polynomial 27,[127, 7, 115],⟨areaIndex (1,2,3),true,(167633/500000)⟩⟩, .regular ⟨.polynomial 28,[82, 116, 14],⟨areaIndex (3,4,7),false,(600181/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 39, 4],⟨areaIndex (3,5,7),true,(377531/1000000)⟩⟩, .regular ⟨.polynomial 31,[99, 4, 39],⟨areaIndex (4,7,9),true,(164657/500000)⟩⟩,
   .support 47 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [22, 94] ⟨areaIndex (1,3,8),true,(17009/125000)⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (1,2,5),true,(167633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[97, 41, 12, 137, 140, 17, 126],⟨areaIndex (1,8,9),true,(52911/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[94, 112, 124, 134, 2, 25, 107],⟨areaIndex (3,7,8),true,(147347/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(147347/1000000)⟩, ⟨areaIndex (1,8,9),true,(52911/250000)⟩, ⟨areaIndex (1,2,5),true,(167633/500000)⟩,
   ⟨areaIndex (1,3,8),true,(17009/125000)⟩, ⟨areaIndex (4,7,9),true,(164657/500000)⟩, ⟨areaIndex (3,5,7),true,(377531/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(600181/1000000)⟩, ⟨areaIndex (1,2,3),true,(167633/500000)⟩, ⟨areaIndex (0,5,9),true,(46133/125000)⟩,
   ⟨areaIndex (4,8,9),true,(57717/500000)⟩, ⟨areaIndex (5,7,8),true,(23137/200000)⟩, ⟨areaIndex (2,4,8),true,(39201/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[94, 43, 13, 3, 125, 109, 4],⟨areaIndex (7,8,9),true,(6461/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[91, 103, 2, 34, 134, 112, 52],⟨areaIndex (3,4,8),true,(4017/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[91, 25, 23, 125, 123, 119],⟨areaIndex (2,7,9),true,(93089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[92, 26, 24, 126, 52, 114],⟨areaIndex (3,5,7),false,(125923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[93, 2, 15, 30, 6, 136, 134],⟨areaIndex (1,5,8),true,(263829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[94, 3, 16, 31, 94],⟨areaIndex (2,3,8),false,(266689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[55, 11, 26, 129, 13, 8],⟨areaIndex (1,2,7),true,(24797/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 7, 121, 130, 9, 139, 2],⟨areaIndex (1,5,7),true,(360719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[94, 12, 5, 29, 94],⟨areaIndex (4,7,9),false,(524667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[95, 13, 6, 30, 94, 114],⟨areaIndex (5,7,9),false,(557321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[96, 19, 34, 21, 27, 147, 18],⟨areaIndex (0,5,8),true,(164397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[95, 10, 8, 125, 28, 0, 19],⟨areaIndex (0,5,7),true,(42231/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(42231/200000)⟩, ⟨areaIndex (0,5,8),true,(164397/1000000)⟩, ⟨areaIndex (5,7,9),false,(557321/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(524667/1000000)⟩, ⟨areaIndex (1,5,7),true,(360719/1000000)⟩, ⟨areaIndex (1,2,7),true,(24797/250000)⟩,
   ⟨areaIndex (2,3,8),false,(266689/500000)⟩, ⟨areaIndex (1,5,8),true,(263829/1000000)⟩, ⟨areaIndex (3,5,7),false,(125923/200000)⟩,
   ⟨areaIndex (2,7,9),true,(93089/1000000)⟩, ⟨areaIndex (3,4,8),true,(4017/25000)⟩, ⟨areaIndex (7,8,9),true,(6461/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[96, 11, 9, 126, 23, 129],⟨areaIndex (2,4,7),true,(158637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[97, 12, 10, 127, 44, 43],⟨areaIndex (2,5,7),true,(175377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[20, 118, 14, 12, 146, 144, 6],⟨areaIndex (1,5,8),true,(33851/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[6, 14, 24, 119, 152, 3, 23],⟨areaIndex (0,5,8),true,(167929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[7, 15, 25, 120, 3, 133],⟨areaIndex (2,4,8),true,(157917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[8, 16, 26, 121, 137, 3, 47],⟨areaIndex (2,5,8),true,(23959/100000)⟩⟩,
   .regular ⟨.polynomial 36,[132, 28],⟨areaIndex (2,5,9),true,(143107/200000)⟩⟩, .regular ⟨.polynomial 37,[158, 3, 31],⟨areaIndex (0,3,5),true,(96167/250000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 36, 122],⟨areaIndex (0,5,9),true,(385043/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 36, 144],⟨areaIndex (1,2,3),true,(170727/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 147, 19],⟨areaIndex (1,2,9),true,(285277/1000000)⟩⟩, .regular ⟨.polynomial 0,[112, 146, 10],⟨areaIndex (3,4,7),false,(23969/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(23969/40000)⟩, ⟨areaIndex (1,2,9),true,(285277/1000000)⟩, ⟨areaIndex (1,2,3),true,(170727/500000)⟩,
   ⟨areaIndex (0,5,9),true,(385043/1000000)⟩, ⟨areaIndex (0,3,5),true,(96167/250000)⟩, ⟨areaIndex (2,5,9),true,(143107/200000)⟩,
   ⟨areaIndex (2,5,8),true,(23959/100000)⟩, ⟨areaIndex (2,4,8),true,(157917/1000000)⟩, ⟨areaIndex (0,5,8),true,(167929/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(33851/125000)⟩, ⟨areaIndex (2,5,7),true,(175377/1000000)⟩, ⟨areaIndex (2,4,7),true,(158637/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[147, 138, 24],⟨areaIndex (2,3,8),true,(333347/1000000)⟩⟩, .regular ⟨.polynomial 1,[111, 12, 22],⟨areaIndex (4,7,9),false,(523711/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[140, 23, 25],⟨areaIndex (2,8,9),true,(315309/1000000)⟩⟩, .regular ⟨.polynomial 41,[25, 27, 131],⟨areaIndex (3,4,7),true,(401027/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 14, 30, 151, 77],⟨areaIndex (1,2,7),true,(251/2500)⟩⟩, .regular ⟨.polynomial 42,[31, 146, 6, 149, 114],⟨areaIndex (1,2,4),true,(159671/500000)⟩⟩,
   .regular ⟨.polynomial 51,[153, 147, 151, 17, 119],⟨areaIndex (2,7,9),true,(46597/500000)⟩⟩, .regular ⟨.polynomial 6,[14, 0, 148, 145, 115],⟨areaIndex (2,4,7),true,(79439/500000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 1, 13, 146, 116],⟨areaIndex (2,5,7),true,(3563/20000)⟩⟩, .regular ⟨.polynomial 8,[166, 142, 48, 84, 9],⟨areaIndex (1,3,9),true,(2243/15625)⟩⟩,
   .regular ⟨.polynomial 10,[2, 43, 151, 138, 8],⟨areaIndex (2,4,8),true,(79129/500000)⟩⟩, .regular ⟨.polynomial 43,[178, 16, 14, 37, 125],⟨areaIndex (0,2,5),true,(104079/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(104079/500000)⟩, ⟨areaIndex (2,4,8),true,(79129/500000)⟩, ⟨areaIndex (1,3,9),true,(2243/15625)⟩,
   ⟨areaIndex (2,5,7),true,(3563/20000)⟩, ⟨areaIndex (2,4,7),true,(79439/500000)⟩, ⟨areaIndex (2,7,9),true,(46597/500000)⟩,
   ⟨areaIndex (1,2,4),true,(159671/500000)⟩, ⟨areaIndex (1,2,7),true,(251/2500)⟩, ⟨areaIndex (3,4,7),true,(401027/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(315309/1000000)⟩, ⟨areaIndex (4,7,9),false,(523711/1000000)⟩, ⟨areaIndex (2,3,8),true,(333347/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[175, 153, 144, 176, 174, 1, 125],⟨areaIndex (0,8,9),true,(15563/125000)⟩⟩, .regular ⟨.polynomial 17,[146, 7, 162, 161, 3, 5, 123],⟨areaIndex (1,3,7),true,(4717/31250)⟩⟩,
   .regular ⟨.polynomial 21,[179, 144, 18, 3, 2, 36, 87],⟨areaIndex (0,4,8),true,(36937/250000)⟩⟩, .regular ⟨.polynomial 52,[171, 143, 31, 37, 1, 145, 35],⟨areaIndex (1,4,8),true,(43737/200000)⟩⟩,
   .regular ⟨.polynomial 45,[173, 142, 91, 25, 6, 146, 132],⟨areaIndex (3,5,8),true,(124807/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 143, 145, 22, 155, 146, 31],⟨areaIndex (2,4,8),true,(161431/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[162, 41, 147, 156, 23, 146, 128],⟨areaIndex (5,7,8),true,(58893/500000)⟩⟩, .regular ⟨.polynomial 25,[167, 145, 154, 16, 163, 151, 92],⟨areaIndex (4,8,9),true,(58149/500000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 7, 146],⟨areaIndex (0,5,9),true,(385433/1000000)⟩⟩, .regular ⟨.polynomial 27,[16, 7, 168],⟨areaIndex (1,2,3),true,(43043/125000)⟩⟩,
   .regular ⟨.polynomial 28,[135, 169, 14],⟨areaIndex (3,4,7),false,(74873/125000)⟩⟩, .regular ⟨.polynomial 53,[5, 133, 3],⟨areaIndex (2,8,9),false,(124427/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(124427/250000)⟩, ⟨areaIndex (3,4,7),false,(74873/125000)⟩, ⟨areaIndex (1,2,3),true,(43043/125000)⟩,
   ⟨areaIndex (0,5,9),true,(385433/1000000)⟩, ⟨areaIndex (4,8,9),true,(58149/500000)⟩, ⟨areaIndex (5,7,8),true,(58893/500000)⟩,
   ⟨areaIndex (2,4,8),true,(161431/1000000)⟩, ⟨areaIndex (3,5,8),true,(124807/1000000)⟩, ⟨areaIndex (1,4,8),true,(43737/200000)⟩,
   ⟨areaIndex (0,4,8),true,(36937/250000)⟩, ⟨areaIndex (1,3,7),true,(4717/31250)⟩, ⟨areaIndex (0,8,9),true,(15563/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 54,[162, 17, 47],⟨areaIndex (2,8,9),true,(157707/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 49, 6],⟨areaIndex (3,5,7),true,(19497/50000)⟩⟩,
   .regular ⟨.polynomial 31,[154, 6, 49],⟨areaIndex (4,7,9),true,(169259/500000)⟩⟩, .support 47 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [26, 149] ⟨areaIndex (1,3,8),true,(8747/62500)⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (1,2,5),true,(43043/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[152, 51, 14, 192, 195, 19, 181],⟨areaIndex (1,8,9),true,(213293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[149, 23, 179, 25, 2, 29, 162],⟨areaIndex (3,7,8),true,(149967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[149, 53, 15, 3, 180, 164, 4],⟨areaIndex (7,8,9),true,(16463/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[146, 158, 2, 41, 189, 167, 107],⟨areaIndex (3,4,8),true,(160689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[146, 29, 25, 180, 178, 174],⟨areaIndex (2,7,9),true,(4661/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[147, 1, 16, 33, 147],⟨areaIndex (2,3,8),false,(264371/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[108, 9, 26, 182, 13, 6],⟨areaIndex (1,2,7),true,(51471/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(51471/500000)⟩, ⟨areaIndex (2,3,8),false,(264371/500000)⟩, ⟨areaIndex (2,7,9),true,(4661/50000)⟩,
   ⟨areaIndex (3,4,8),true,(160689/1000000)⟩, ⟨areaIndex (7,8,9),true,(16463/125000)⟩, ⟨areaIndex (3,7,8),true,(149967/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(213293/1000000)⟩, ⟨areaIndex (1,2,5),true,(43043/125000)⟩, ⟨areaIndex (1,3,8),true,(8747/62500)⟩,
   ⟨areaIndex (4,7,9),true,(169259/500000)⟩, ⟨areaIndex (3,5,7),true,(19497/50000)⟩, ⟨areaIndex (2,8,9),true,(157707/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 5, 174, 183, 7, 192, 45],⟨areaIndex (1,5,7),true,(368269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[147, 10, 3, 29, 147],⟨areaIndex (4,7,9),false,(523339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[148, 11, 4, 30, 147, 167],⟨areaIndex (5,7,9),false,(277933/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[149, 19, 14, 21, 27, 200, 18],⟨areaIndex (0,5,8),true,(171149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[149, 166, 15, 46, 113, 185],⟨areaIndex (2,3,8),false,(521447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[17, 9, 7, 179, 29, 1, 20],⟨areaIndex (0,5,7),true,(110491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[18, 10, 8, 180, 24, 183],⟨areaIndex (2,4,7),true,(79957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[19, 11, 9, 181, 49, 48],⟨areaIndex (2,5,7),true,(178577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[21, 172, 13, 11, 200, 198, 7],⟨areaIndex (1,5,8),true,(136577/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[7, 13, 25, 173, 206, 3, 24],⟨areaIndex (0,5,8),true,(173407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[8, 14, 26, 174, 190, 2, 51],⟨areaIndex (2,5,8),true,(120899/500000)⟩⟩, .regular ⟨.polynomial 36,[185, 28],⟨areaIndex (2,5,9),true,(179409/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(179409/250000)⟩, ⟨areaIndex (2,5,8),true,(120899/500000)⟩, ⟨areaIndex (0,5,8),true,(173407/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(136577/500000)⟩, ⟨areaIndex (2,5,7),true,(178577/1000000)⟩, ⟨areaIndex (2,4,7),true,(79957/500000)⟩,
   ⟨areaIndex (0,5,7),true,(110491/500000)⟩, ⟨areaIndex (2,3,8),false,(521447/1000000)⟩, ⟨areaIndex (0,5,8),true,(171149/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(277933/500000)⟩, ⟨areaIndex (4,7,9),false,(523339/1000000)⟩, ⟨areaIndex (1,5,7),true,(368269/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[211, 2, 31],⟨areaIndex (0,3,5),true,(195607/500000)⟩⟩, .regular ⟨.polynomial 38,[3, 36, 175],⟨areaIndex (0,5,9),true,(390911/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 36, 197],⟨areaIndex (1,2,3),true,(173443/500000)⟩⟩, .regular ⟨.polynomial 49,[15, 200, 17],⟨areaIndex (1,2,9),true,(144581/500000)⟩⟩,
   .regular ⟨.polynomial 0,[165, 199, 9],⟨areaIndex (3,4,7),false,(149487/250000)⟩⟩, .regular ⟨.polynomial 39,[200, 191, 22],⟨areaIndex (2,3,8),true,(335967/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[192, 20, 22],⟨areaIndex (2,8,9),true,(79481/250000)⟩⟩, .regular ⟨.polynomial 41,[22, 24, 183],⟨areaIndex (3,4,7),true,(50457/125000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 12, 27, 203, 129],⟨areaIndex (1,2,7),true,(20721/200000)⟩⟩, .regular ⟨.polynomial 42,[28, 198, 5, 201, 166],⟨areaIndex (1,2,4),true,(163709/500000)⟩⟩,
   .regular ⟨.polynomial 51,[205, 199, 203, 15, 171],⟨areaIndex (2,7,9),true,(93333/1000000)⟩⟩, .regular ⟨.polynomial 6,[41, 0, 200, 197, 35],⟨areaIndex (2,4,7),true,(3199/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(3199/20000)⟩, ⟨areaIndex (2,7,9),true,(93333/1000000)⟩, ⟨areaIndex (1,2,4),true,(163709/500000)⟩,
   ⟨areaIndex (1,2,7),true,(20721/200000)⟩, ⟨areaIndex (3,4,7),true,(50457/125000)⟩, ⟨areaIndex (2,8,9),true,(79481/250000)⟩,
   ⟨areaIndex (2,3,8),true,(335967/1000000)⟩, ⟨areaIndex (3,4,7),false,(149487/250000)⟩, ⟨areaIndex (1,2,9),true,(144581/500000)⟩,
   ⟨areaIndex (1,2,3),true,(173443/500000)⟩, ⟨areaIndex (0,5,9),true,(390911/1000000)⟩, ⟨areaIndex (0,3,5),true,(195607/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 7,[13, 1, 12, 198, 36],⟨areaIndex (2,5,7),true,(89719/500000)⟩⟩, .regular ⟨.polynomial 8,[218, 194, 47, 136, 8],⟨areaIndex (1,3,9),true,(72061/500000)⟩⟩,
   .regular ⟨.polynomial 43,[229, 14, 12, 33, 176],⟨areaIndex (0,2,5),true,(42847/200000)⟩⟩, .regular ⟨.polynomial 16,[226, 204, 195, 227, 225, 45, 176],⟨areaIndex (0,8,9),true,(124851/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[197, 6, 213, 212, 2, 4, 174],⟨areaIndex (1,3,7),true,(152229/1000000)⟩⟩, .regular ⟨.polynomial 21,[230, 195, 16, 47, 2, 32, 138],⟨areaIndex (0,4,8),true,(75669/500000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 196, 222, 48, 37, 33, 139],⟨areaIndex (1,4,8),true,(22229/100000)⟩⟩, .regular ⟨.polynomial 45,[224, 193, 142, 22, 5, 197, 183],⟨areaIndex (3,5,8),true,(25023/200000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 194, 196, 20, 206, 197, 29],⟨areaIndex (2,4,8),true,(32477/200000)⟩⟩, .regular ⟨.polynomial 24,[213, 37, 198, 207, 21, 197, 179],⟨areaIndex (5,7,8),true,(59219/500000)⟩⟩,
   .regular ⟨.polynomial 25,[218, 196, 205, 15, 214, 202, 143],⟨areaIndex (4,8,9),true,(116567/1000000)⟩⟩, .regular ⟨.polynomial 26,[25, 7, 197],⟨areaIndex (0,5,9),true,(195629/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(195629/500000)⟩, ⟨areaIndex (4,8,9),true,(116567/1000000)⟩, ⟨areaIndex (5,7,8),true,(59219/500000)⟩,
   ⟨areaIndex (2,4,8),true,(32477/200000)⟩, ⟨areaIndex (3,5,8),true,(25023/200000)⟩, ⟨areaIndex (1,4,8),true,(22229/100000)⟩,
   ⟨areaIndex (0,4,8),true,(75669/500000)⟩, ⟨areaIndex (1,3,7),true,(152229/1000000)⟩, ⟨areaIndex (0,8,9),true,(124851/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(42847/200000)⟩, ⟨areaIndex (1,3,9),true,(72061/500000)⟩, ⟨areaIndex (2,5,7),true,(89719/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[15, 7, 219],⟨areaIndex (1,2,3),true,(174417/500000)⟩⟩, .regular ⟨.polynomial 28,[186, 220, 13],⟨areaIndex (3,4,7),false,(74739/125000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 184, 3],⟨areaIndex (2,8,9),false,(99297/200000)⟩⟩, .regular ⟨.polynomial 54,[213, 16, 43],⟨areaIndex (2,8,9),true,(318037/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 45, 6],⟨areaIndex (3,5,7),true,(4919/12500)⟩⟩, .regular ⟨.polynomial 31,[205, 6, 45],⟨areaIndex (4,7,9),true,(341271/1000000)⟩⟩,
   .support 47 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [24, 200] ⟨areaIndex (1,3,8),true,(35263/250000)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (1,2,5),true,(174417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[203, 47, 14, 243, 246, 18, 232],⟨areaIndex (1,8,9),true,(213681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[200, 22, 230, 24, 2, 27, 213],⟨areaIndex (3,7,8),true,(150719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[200, 49, 15, 3, 231, 215, 4],⟨areaIndex (7,8,9),true,(26489/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[197, 209, 2, 38, 240, 218, 158],⟨areaIndex (3,4,8),true,(160691/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(160691/1000000)⟩, ⟨areaIndex (7,8,9),true,(26489/200000)⟩, ⟨areaIndex (3,7,8),true,(150719/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(213681/1000000)⟩, ⟨areaIndex (1,2,5),true,(174417/500000)⟩, ⟨areaIndex (1,3,8),true,(35263/250000)⟩,
   ⟨areaIndex (4,7,9),true,(341271/1000000)⟩, ⟨areaIndex (3,5,7),true,(4919/12500)⟩, ⟨areaIndex (2,8,9),true,(318037/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(99297/200000)⟩, ⟨areaIndex (3,4,7),false,(74739/125000)⟩, ⟨areaIndex (1,2,3),true,(174417/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[197, 28, 24, 231, 229, 225],⟨areaIndex (2,7,9),true,(93337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[158, 8, 24, 232, 12, 5],⟨areaIndex (1,2,7),true,(5239/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[45, 4, 224, 233, 6, 242, 41],⟨areaIndex (1,5,7),true,(186143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[197, 9, 2, 27, 197],⟨areaIndex (4,7,9),false,(10443/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[198, 10, 3, 28, 197, 217],⟨areaIndex (5,7,9),false,(138641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[199, 18, 13, 20, 26, 250, 17],⟨areaIndex (0,5,8),true,(173683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[199, 216, 14, 43, 163, 235],⟨areaIndex (2,3,8),false,(518819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[16, 8, 6, 229, 28, 1, 19],⟨areaIndex (0,5,7),true,(28157/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[17, 9, 7, 230, 23, 233],⟨areaIndex (2,4,7),true,(6421/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[18, 10, 8, 231, 46, 45],⟨areaIndex (2,5,7),true,(89941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[20, 222, 12, 10, 250, 248, 7],⟨areaIndex (1,5,8),true,(274523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[7, 12, 24, 223, 256, 3, 23],⟨areaIndex (0,5,8),true,(5489/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(5489/31250)⟩, ⟨areaIndex (1,5,8),true,(274523/1000000)⟩, ⟨areaIndex (2,5,7),true,(89941/500000)⟩,
   ⟨areaIndex (2,4,7),true,(6421/40000)⟩, ⟨areaIndex (0,5,7),true,(28157/125000)⟩, ⟨areaIndex (2,3,8),false,(518819/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(173683/1000000)⟩, ⟨areaIndex (5,7,9),false,(138641/250000)⟩, ⟨areaIndex (4,7,9),false,(10443/20000)⟩,
   ⟨areaIndex (1,5,7),true,(186143/500000)⟩, ⟨areaIndex (1,2,7),true,(5239/50000)⟩, ⟨areaIndex (2,7,9),true,(93337/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[8, 13, 25, 224, 240, 2, 48],⟨areaIndex (2,5,8),true,(242757/1000000)⟩⟩, .regular ⟨.polynomial 36,[235, 27],⟨areaIndex (2,5,9),true,(44893/62500)⟩⟩,
   .regular ⟨.polynomial 37,[261, 2, 30],⟨areaIndex (0,3,5),true,(393763/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 35, 225],⟨areaIndex (0,5,9),true,(393499/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 35, 247],⟨areaIndex (1,2,3),true,(350009/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 250, 16],⟨areaIndex (1,2,9),true,(291117/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[215, 249, 9],⟨areaIndex (3,4,7),false,(597337/1000000)⟩⟩, .regular ⟨.polynomial 39,[250, 241, 21],⟨areaIndex (2,3,8),true,(336719/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[242, 19, 21],⟨areaIndex (2,8,9),true,(159391/500000)⟩⟩, .regular ⟨.polynomial 41,[21, 23, 233],⟨areaIndex (3,4,7),true,(40441/100000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 12, 26, 253, 179],⟨areaIndex (1,2,7),true,(105183/1000000)⟩⟩, .regular ⟨.polynomial 42,[27, 248, 5, 251, 216],⟨areaIndex (1,2,4),true,(165709/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(165709/500000)⟩, ⟨areaIndex (1,2,7),true,(105183/1000000)⟩, ⟨areaIndex (3,4,7),true,(40441/100000)⟩,
   ⟨areaIndex (2,8,9),true,(159391/500000)⟩, ⟨areaIndex (2,3,8),true,(336719/1000000)⟩, ⟨areaIndex (3,4,7),false,(597337/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(291117/1000000)⟩, ⟨areaIndex (1,2,3),true,(350009/1000000)⟩, ⟨areaIndex (0,5,9),true,(393499/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(393763/1000000)⟩, ⟨areaIndex (2,5,9),true,(44893/62500)⟩, ⟨areaIndex (2,5,8),true,(242757/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 51,[255, 249, 253, 15, 221],⟨areaIndex (2,7,9),true,(467/5000)⟩⟩, .regular ⟨.polynomial 6,[40, 0, 250, 247, 34],⟨areaIndex (2,4,7),true,(80273/500000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 1, 12, 248, 35],⟨areaIndex (2,5,7),true,(36043/200000)⟩⟩, .regular ⟨.polynomial 55,[276, 243, 274, 256, 20],⟨areaIndex (0,3,9),true,(2329/25000)⟩⟩,
   .regular ⟨.polynomial 8,[269, 245, 47, 187, 9],⟨areaIndex (1,3,9),true,(18059/125000)⟩⟩, .regular ⟨.polynomial 43,[280, 15, 13, 33, 227],⟨areaIndex (0,2,5),true,(27141/125000)⟩⟩,
   .regular ⟨.polynomial 16,[277, 255, 246, 278, 2, 45, 227],⟨areaIndex (0,8,9),true,(62493/500000)⟩⟩, .regular ⟨.polynomial 17,[248, 7, 264, 263, 2, 5, 225],⟨areaIndex (1,3,7),true,(38223/250000)⟩⟩,
   .regular ⟨.polynomial 21,[281, 246, 17, 47, 2, 32, 189],⟨areaIndex (0,4,8),true,(152719/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 247, 273, 48, 37, 33, 190],⟨areaIndex (1,4,8),true,(224149/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[275, 244, 193, 23, 5, 248, 234],⟨areaIndex (3,5,8),true,(125297/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 245, 247, 21, 257, 248, 30],⟨areaIndex (2,4,8),true,(6519/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(6519/40000)⟩, ⟨areaIndex (3,5,8),true,(125297/1000000)⟩, ⟨areaIndex (1,4,8),true,(224149/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(152719/1000000)⟩, ⟨areaIndex (1,3,7),true,(38223/250000)⟩, ⟨areaIndex (0,8,9),true,(62493/500000)⟩,
   ⟨areaIndex (0,2,5),true,(27141/125000)⟩, ⟨areaIndex (1,3,9),true,(18059/125000)⟩, ⟨areaIndex (0,3,9),true,(2329/25000)⟩,
   ⟨areaIndex (2,5,7),true,(36043/200000)⟩, ⟨areaIndex (2,4,7),true,(80273/500000)⟩, ⟨areaIndex (2,7,9),true,(467/5000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[264, 37, 249, 258, 22, 248, 230],⟨areaIndex (5,7,8),true,(23727/200000)⟩⟩, .regular ⟨.polynomial 25,[269, 247, 256, 16, 265, 253, 194],⟨areaIndex (4,8,9),true,(23331/200000)⟩⟩,
   .regular ⟨.polynomial 26,[26, 7, 248],⟨areaIndex (0,5,9),true,(196817/500000)⟩⟩, .regular ⟨.polynomial 27,[16, 7, 270],⟨areaIndex (1,2,3),true,(14043/40000)⟩⟩,
   .regular ⟨.polynomial 28,[237, 271, 14],⟨areaIndex (3,4,7),false,(149329/250000)⟩⟩, .regular ⟨.polynomial 53,[5, 235, 3],⟨areaIndex (2,8,9),false,(495807/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[264, 17, 43],⟨areaIndex (2,8,9),true,(63769/200000)⟩⟩, .regular ⟨.polynomial 46,[8, 45, 6],⟨areaIndex (3,5,7),true,(394651/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[256, 6, 45],⟨areaIndex (4,7,9),true,(3421/10000)⟩⟩, .support 47 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [25, 251] ⟨areaIndex (1,3,8),true,(141367/1000000)⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (1,2,5),true,(14043/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[254, 47, 14, 294, 297, 18, 283],⟨areaIndex (1,8,9),true,(1337/6250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(1337/6250)⟩, ⟨areaIndex (1,2,5),true,(14043/40000)⟩, ⟨areaIndex (1,3,8),true,(141367/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(3421/10000)⟩, ⟨areaIndex (3,5,7),true,(394651/1000000)⟩, ⟨areaIndex (2,8,9),true,(63769/200000)⟩,
   ⟨areaIndex (2,8,9),false,(495807/1000000)⟩, ⟨areaIndex (3,4,7),false,(149329/250000)⟩, ⟨areaIndex (1,2,3),true,(14043/40000)⟩,
   ⟨areaIndex (0,5,9),true,(196817/500000)⟩, ⟨areaIndex (4,8,9),true,(23331/200000)⟩, ⟨areaIndex (5,7,8),true,(23727/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[251, 23, 281, 25, 2, 28, 264],⟨areaIndex (3,7,8),true,(75469/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[251, 49, 15, 3, 282, 266, 4],⟨areaIndex (7,8,9),true,(26533/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[248, 260, 2, 39, 291, 269, 209],⟨areaIndex (3,4,8),true,(160693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[248, 29, 25, 282, 280, 276],⟨areaIndex (2,7,9),true,(46701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[209, 8, 25, 283, 12, 5],⟨areaIndex (1,2,7),true,(52877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[46, 4, 275, 284, 6, 293, 42],⟨areaIndex (1,5,7),true,(187099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[248, 9, 2, 28, 248],⟨areaIndex (4,7,9),false,(521489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[249, 10, 3, 29, 248, 268],⟨areaIndex (5,7,9),false,(6923/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[249, 266, 13, 43, 213, 285],⟨areaIndex (2,3,8),false,(258839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[15, 7, 5, 279, 27, 45, 18],⟨areaIndex (0,5,7),true,(45527/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[16, 8, 6, 280, 22, 283],⟨areaIndex (2,4,7),true,(160877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[17, 9, 7, 281, 46, 45],⟨areaIndex (2,5,7),true,(90231/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(90231/500000)⟩, ⟨areaIndex (2,4,7),true,(160877/1000000)⟩, ⟨areaIndex (0,5,7),true,(45527/200000)⟩,
   ⟨areaIndex (2,3,8),false,(258839/500000)⟩, ⟨areaIndex (5,7,9),false,(6923/12500)⟩, ⟨areaIndex (4,7,9),false,(521489/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(187099/500000)⟩, ⟨areaIndex (1,2,7),true,(52877/500000)⟩, ⟨areaIndex (2,7,9),true,(46701/500000)⟩,
   ⟨areaIndex (3,4,8),true,(160693/1000000)⟩, ⟨areaIndex (7,8,9),true,(26533/200000)⟩, ⟨areaIndex (3,7,8),true,(75469/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[19, 272, 11, 9, 300, 298, 6],⟨areaIndex (1,5,8),true,(172/625)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[6, 11, 23, 273, 306, 3, 22],⟨areaIndex (0,5,8),true,(176731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[7, 12, 24, 274, 290, 2, 48],⟨areaIndex (2,5,8),true,(121581/500000)⟩⟩, .regular ⟨.polynomial 36,[285, 26],⟨areaIndex (2,5,9),true,(143697/200000)⟩⟩,
   .regular ⟨.polynomial 37,[311, 2, 29],⟨areaIndex (0,3,5),true,(98757/250000)⟩⟩, .regular ⟨.polynomial 38,[3, 34, 275],⟨areaIndex (0,5,9),true,(394717/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 34, 297],⟨areaIndex (1,2,3),true,(175823/500000)⟩⟩, .regular ⟨.polynomial 49,[14, 300, 15],⟨areaIndex (1,2,9),true,(73039/250000)⟩⟩,
   .regular ⟨.polynomial 0,[265, 299, 9],⟨areaIndex (3,4,7),false,(119397/200000)⟩⟩, .regular ⟨.polynomial 39,[300, 291, 20],⟨areaIndex (2,3,8),true,(168469/500000)⟩⟩,
   .regular ⟨.polynomial 40,[292, 18, 20],⟨areaIndex (2,8,9),true,(319067/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 22, 283],⟨areaIndex (3,4,7),true,(404631/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(404631/1000000)⟩, ⟨areaIndex (2,8,9),true,(319067/1000000)⟩, ⟨areaIndex (2,3,8),true,(168469/500000)⟩,
   ⟨areaIndex (3,4,7),false,(119397/200000)⟩, ⟨areaIndex (1,2,9),true,(73039/250000)⟩, ⟨areaIndex (1,2,3),true,(175823/500000)⟩,
   ⟨areaIndex (0,5,9),true,(394717/1000000)⟩, ⟨areaIndex (0,3,5),true,(98757/250000)⟩, ⟨areaIndex (2,5,9),true,(143697/200000)⟩,
   ⟨areaIndex (2,5,8),true,(121581/500000)⟩, ⟨areaIndex (0,5,8),true,(176731/1000000)⟩, ⟨areaIndex (1,5,8),true,(172/625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 50,[5, 12, 25, 303, 229],⟨areaIndex (1,2,7),true,(105963/1000000)⟩⟩, .regular ⟨.polynomial 42,[26, 298, 5, 301, 266],⟨areaIndex (1,2,4),true,(333423/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[305, 299, 303, 15, 271],⟨areaIndex (2,7,9),true,(46719/500000)⟩⟩, .regular ⟨.polynomial 6,[39, 0, 300, 297, 33],⟨areaIndex (2,4,7),true,(160889/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 1, 12, 298, 34],⟨areaIndex (2,5,7),true,(180593/1000000)⟩⟩, .regular ⟨.polynomial 8,[318, 294, 45, 236, 8],⟨areaIndex (1,3,9),true,(72331/500000)⟩⟩,
   .regular ⟨.polynomial 43,[329, 14, 12, 31, 276],⟨areaIndex (0,2,5),true,(218541/1000000)⟩⟩, .regular ⟨.polynomial 17,[296, 5, 312, 311, 1, 3, 273],⟨areaIndex (1,3,7),true,(38309/250000)⟩⟩,
   .regular ⟨.polynomial 21,[329, 294, 15, 44, 1, 29, 237],⟨areaIndex (0,4,8),true,(153453/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 295, 321, 45, 34, 30, 238],⟨areaIndex (1,4,8),true,(9007/40000)⟩⟩,
   .regular ⟨.polynomial 45,[323, 292, 241, 21, 4, 296, 282],⟨areaIndex (3,5,8),true,(125389/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 293, 295, 19, 305, 296, 27],⟨areaIndex (2,4,8),true,(163279/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(163279/1000000)⟩, ⟨areaIndex (3,5,8),true,(125389/1000000)⟩, ⟨areaIndex (1,4,8),true,(9007/40000)⟩,
   ⟨areaIndex (0,4,8),true,(153453/1000000)⟩, ⟨areaIndex (1,3,7),true,(38309/250000)⟩, ⟨areaIndex (0,2,5),true,(218541/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(72331/500000)⟩, ⟨areaIndex (2,5,7),true,(180593/1000000)⟩, ⟨areaIndex (2,4,7),true,(160889/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(46719/500000)⟩, ⟨areaIndex (1,2,4),true,(333423/1000000)⟩, ⟨areaIndex (1,2,7),true,(105963/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[312, 34, 297, 306, 20, 296, 278],⟨areaIndex (5,7,8),true,(59347/500000)⟩⟩, .regular ⟨.polynomial 25,[317, 295, 304, 14, 313, 301, 242],⟨areaIndex (4,8,9),true,(29171/250000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 6, 317],⟨areaIndex (1,2,3),true,(352199/1000000)⟩⟩, .regular ⟨.polynomial 28,[284, 318, 11],⟨areaIndex (3,4,7),false,(596973/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 282, 2],⟨areaIndex (2,8,9),false,(247737/500000)⟩⟩, .regular ⟨.polynomial 54,[311, 14, 39],⟨areaIndex (2,8,9),true,(319103/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 41, 5],⟨areaIndex (3,5,7),true,(395021/1000000)⟩⟩, .regular ⟨.polynomial 31,[303, 5, 41],⟨areaIndex (4,7,9),true,(342349/1000000)⟩⟩,
   .support 47 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [22, 298] ⟨areaIndex (1,3,8),true,(141459/1000000)⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (1,2,5),true,(352199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[301, 43, 13, 341, 344, 16, 330],⟨areaIndex (1,8,9),true,(214049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[298, 20, 328, 22, 2, 25, 311],⟨areaIndex (3,7,8),true,(37751/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(37751/250000)⟩, ⟨areaIndex (1,8,9),true,(214049/1000000)⟩, ⟨areaIndex (1,2,5),true,(352199/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(141459/1000000)⟩, ⟨areaIndex (4,7,9),true,(342349/1000000)⟩, ⟨areaIndex (3,5,7),true,(395021/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(319103/1000000)⟩, ⟨areaIndex (2,8,9),false,(247737/500000)⟩, ⟨areaIndex (3,4,7),false,(596973/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(352199/1000000)⟩, ⟨areaIndex (4,8,9),true,(29171/250000)⟩, ⟨areaIndex (5,7,8),true,(59347/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[298, 45, 14, 3, 329, 313, 4],⟨areaIndex (7,8,9),true,(132731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[295, 307, 2, 36, 338, 316, 256],⟨areaIndex (3,4,8),true,(80347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[295, 26, 22, 329, 327, 323],⟨areaIndex (2,7,9),true,(292/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[256, 8, 22, 330, 12, 5],⟨areaIndex (1,2,7),true,(106239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[43, 4, 322, 331, 6, 340, 39],⟨areaIndex (1,5,7),true,(375113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[295, 9, 2, 25, 295],⟨areaIndex (4,7,9),false,(130277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[296, 10, 3, 26, 295, 315],⟨areaIndex (5,7,9),false,(553423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[296, 313, 13, 40, 260, 332],⟨areaIndex (2,3,8),false,(129299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[15, 7, 5, 326, 20, 329],⟨areaIndex (2,4,7),true,(32211/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[16, 8, 6, 327, 42, 41],⟨areaIndex (2,5,7),true,(45179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[18, 318, 10, 8, 346, 344, 5],⟨areaIndex (1,5,8),true,(275541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[5, 10, 21, 319, 335, 1, 43],⟨areaIndex (2,5,8),true,(243343/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(243343/1000000)⟩, ⟨areaIndex (1,5,8),true,(275541/1000000)⟩, ⟨areaIndex (2,5,7),true,(45179/250000)⟩,
   ⟨areaIndex (2,4,7),true,(32211/200000)⟩, ⟨areaIndex (2,3,8),false,(129299/250000)⟩, ⟨areaIndex (5,7,9),false,(553423/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(130277/250000)⟩, ⟨areaIndex (1,5,7),true,(375113/1000000)⟩, ⟨areaIndex (1,2,7),true,(106239/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(292/3125)⟩, ⟨areaIndex (3,4,8),true,(80347/500000)⟩, ⟨areaIndex (7,8,9),true,(132731/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[330, 23],⟨areaIndex (2,5,9),true,(44909/62500)⟩⟩, .regular ⟨.polynomial 48,[9, 29, 340],⟨areaIndex (1,2,3),true,(14099/40000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 343, 11],⟨areaIndex (1,2,9),true,(292679/1000000)⟩⟩, .regular ⟨.polynomial 0,[308, 342, 6],⟨areaIndex (3,4,7),false,(596807/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[343, 334, 16],⟨areaIndex (2,3,8),true,(84251/250000)⟩⟩, .regular ⟨.polynomial 40,[335, 14, 16],⟨areaIndex (2,8,9),true,(319171/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 8, 20, 345, 271],⟨areaIndex (1,2,7),true,(53171/500000)⟩⟩, .regular ⟨.polynomial 42,[21, 340, 4, 343, 308],⟨areaIndex (1,2,4),true,(334429/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[347, 341, 345, 11, 313],⟨areaIndex (2,7,9),true,(46729/500000)⟩⟩, .regular ⟨.polynomial 6,[33, 0, 342, 339, 28],⟨areaIndex (2,4,7),true,(161061/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 1, 9, 340, 29],⟨areaIndex (2,5,7),true,(18077/100000)⟩⟩, .regular ⟨.polynomial 8,[360, 336, 39, 278, 7],⟨areaIndex (1,3,9),true,(144759/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(144759/1000000)⟩, ⟨areaIndex (2,5,7),true,(18077/100000)⟩, ⟨areaIndex (2,4,7),true,(161061/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(46729/500000)⟩, ⟨areaIndex (1,2,4),true,(334429/1000000)⟩, ⟨areaIndex (1,2,7),true,(53171/500000)⟩,
   ⟨areaIndex (2,8,9),true,(319171/1000000)⟩, ⟨areaIndex (2,3,8),true,(84251/250000)⟩, ⟨areaIndex (3,4,7),false,(596807/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(292679/1000000)⟩, ⟨areaIndex (1,2,3),true,(14099/40000)⟩, ⟨areaIndex (2,5,9),true,(44909/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[337, 4, 353, 352, 0, 2, 314],⟨areaIndex (1,3,7),true,(2397/15625)⟩⟩, .regular ⟨.polynomial 44,[11, 335, 361, 37, 27, 23, 278],⟨areaIndex (1,4,8),true,(7053/31250)⟩⟩,
   .regular ⟨.polynomial 45,[363, 332, 281, 15, 2, 336, 322],⟨areaIndex (3,5,8),true,(25087/200000)⟩⟩, .regular ⟨.polynomial 23,[5, 333, 335, 14, 345, 336, 20],⟨areaIndex (2,4,8),true,(163441/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[352, 27, 337, 346, 15, 336, 318],⟨areaIndex (5,7,8),true,(14839/125000)⟩⟩, .regular ⟨.polynomial 25,[357, 335, 344, 11, 353, 341, 282],⟨areaIndex (4,8,9),true,(58347/500000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 5, 357],⟨areaIndex (1,2,3),true,(1411/4000)⟩⟩, .regular ⟨.polynomial 28,[324, 358, 9],⟨areaIndex (3,4,7),false,(596801/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 322, 11],⟨areaIndex (4,7,9),false,(260459/500000)⟩⟩, .regular ⟨.polynomial 53,[5, 323, 3],⟨areaIndex (2,8,9),false,(247651/500000)⟩⟩,
   .regular ⟨.polynomial 54,[352, 13, 33],⟨areaIndex (2,8,9),true,(319189/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 35, 6],⟨areaIndex (3,5,7),true,(395151/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(395151/1000000)⟩, ⟨areaIndex (2,8,9),true,(319189/1000000)⟩, ⟨areaIndex (2,8,9),false,(247651/500000)⟩,
   ⟨areaIndex (4,7,9),false,(260459/500000)⟩, ⟨areaIndex (3,4,7),false,(596801/1000000)⟩, ⟨areaIndex (1,2,3),true,(1411/4000)⟩,
   ⟨areaIndex (4,8,9),true,(58347/500000)⟩, ⟨areaIndex (5,7,8),true,(14839/125000)⟩, ⟨areaIndex (2,4,8),true,(163441/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(25087/200000)⟩, ⟨areaIndex (1,4,8),true,(7053/31250)⟩, ⟨areaIndex (1,3,7),true,(2397/15625)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[344, 6, 35],⟨areaIndex (4,7,9),true,(13697/40000)⟩⟩, .support 47 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [20, 339] ⟨areaIndex (1,3,8),true,(141487/1000000)⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (1,2,5),true,(1411/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[338, 18, 368, 20, 1, 22, 351],⟨areaIndex (3,7,8),true,(6041/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[338, 38, 14, 2, 369, 353, 3],⟨areaIndex (7,8,9),true,(132751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[294, 5, 18, 368, 10, 2],⟨areaIndex (1,2,7),true,(53237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[34, 2, 360, 369, 3, 378, 31],⟨areaIndex (1,5,7),true,(7511/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[333, 6, 22, 21, 332, 352],⟨areaIndex (5,7,9),false,(110643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[333, 350, 9, 32, 297, 369],⟨areaIndex (2,3,8),false,(516981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[11, 4, 24, 363, 17, 366],⟨areaIndex (2,4,7),true,(161147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[12, 5, 25, 364, 34, 33],⟨areaIndex (2,5,7),true,(5651/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[15, 355, 7, 45, 383, 381, 4],⟨areaIndex (1,5,8),true,(55141/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(55141/200000)⟩, ⟨areaIndex (2,5,7),true,(5651/31250)⟩, ⟨areaIndex (2,4,7),true,(161147/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(516981/1000000)⟩, ⟨areaIndex (5,7,9),false,(110643/200000)⟩, ⟨areaIndex (1,5,7),true,(7511/20000)⟩,
   ⟨areaIndex (1,2,7),true,(53237/500000)⟩, ⟨areaIndex (7,8,9),true,(132751/1000000)⟩, ⟨areaIndex (3,7,8),true,(6041/40000)⟩,
   ⟨areaIndex (1,2,5),true,(1411/4000)⟩, ⟨areaIndex (1,3,8),true,(141487/1000000)⟩, ⟨areaIndex (4,7,9),true,(13697/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[15, 7, 18, 356, 372, 1, 35],⟨areaIndex (2,5,8),true,(7607/31250)⟩⟩, .regular ⟨.polynomial 36,[367, 20],⟨areaIndex (2,5,9),true,(359281/500000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 25, 377],⟨areaIndex (1,2,3),true,(176441/500000)⟩⟩, .regular ⟨.polynomial 49,[9, 380, 30],⟨areaIndex (1,2,9),true,(73233/250000)⟩⟩,
   .regular ⟨.polynomial 0,[345, 379, 6],⟨areaIndex (3,4,7),false,(119343/200000)⟩⟩, .regular ⟨.polynomial 39,[380, 371, 13],⟨areaIndex (2,3,8),true,(13481/40000)⟩⟩,
   .regular ⟨.polynomial 40,[372, 33, 13],⟨areaIndex (2,8,9),true,(319209/1000000)⟩⟩, .regular ⟨.polynomial 50,[4, 8, 16, 382, 308],⟨areaIndex (1,2,7),true,(26631/250000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 377, 4, 380, 345],⟨areaIndex (1,2,4),true,(167461/500000)⟩⟩, .regular ⟨.polynomial 51,[384, 378, 382, 11, 350],⟨areaIndex (2,7,9),true,(23367/250000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 0, 379, 376, 24],⟨areaIndex (2,4,7),true,(161151/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 1, 9, 377, 25],⟨areaIndex (2,5,7),true,(22607/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(22607/125000)⟩, ⟨areaIndex (2,4,7),true,(161151/1000000)⟩, ⟨areaIndex (2,7,9),true,(23367/250000)⟩,
   ⟨areaIndex (1,2,4),true,(167461/500000)⟩, ⟨areaIndex (1,2,7),true,(26631/250000)⟩, ⟨areaIndex (2,8,9),true,(319209/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(13481/40000)⟩, ⟨areaIndex (3,4,7),false,(119343/200000)⟩, ⟨areaIndex (1,2,9),true,(73233/250000)⟩,
   ⟨areaIndex (1,2,3),true,(176441/500000)⟩, ⟨areaIndex (2,5,9),true,(359281/500000)⟩, ⟨areaIndex (2,5,8),true,(7607/31250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 8,[397, 373, 35, 315, 7],⟨areaIndex (1,3,9),true,(144809/1000000)⟩⟩, .regular ⟨.polynomial 17,[374, 4, 390, 389, 0, 2, 351],⟨areaIndex (1,3,7),true,(30699/200000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 372, 398, 34, 23, 60, 315],⟨areaIndex (1,4,8),true,(225961/1000000)⟩⟩, .regular ⟨.polynomial 45,[400, 369, 318, 15, 2, 373, 359],⟨areaIndex (3,5,8),true,(62729/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 370, 372, 14, 382, 373, 20],⟨areaIndex (2,4,8),true,(163521/1000000)⟩⟩, .regular ⟨.polynomial 24,[389, 24, 374, 383, 15, 373, 355],⟨areaIndex (5,7,8),true,(59359/500000)⟩⟩,
   .regular ⟨.polynomial 25,[394, 372, 381, 11, 390, 378, 319],⟨areaIndex (4,8,9),true,(58349/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 5, 394],⟨areaIndex (1,2,3),true,(353019/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[361, 395, 9],⟨areaIndex (3,4,7),false,(596711/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 359, 11],⟨areaIndex (4,7,9),false,(260409/500000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 360, 3],⟨areaIndex (2,8,9),false,(247609/500000)⟩⟩, .regular ⟨.polynomial 54,[389, 13, 30],⟨areaIndex (2,8,9),true,(319219/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(319219/1000000)⟩, ⟨areaIndex (2,8,9),false,(247609/500000)⟩, ⟨areaIndex (4,7,9),false,(260409/500000)⟩,
   ⟨areaIndex (3,4,7),false,(596711/1000000)⟩, ⟨areaIndex (1,2,3),true,(353019/1000000)⟩, ⟨areaIndex (4,8,9),true,(58349/500000)⟩,
   ⟨areaIndex (5,7,8),true,(59359/500000)⟩, ⟨areaIndex (2,4,8),true,(163521/1000000)⟩, ⟨areaIndex (3,5,8),true,(62729/500000)⟩,
   ⟨areaIndex (1,4,8),true,(225961/1000000)⟩, ⟨areaIndex (1,3,7),true,(30699/200000)⟩, ⟨areaIndex (1,3,9),true,(144809/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 46,[8, 32, 6],⟨areaIndex (3,5,7),true,(395201/1000000)⟩⟩, .regular ⟨.polynomial 31,[381, 6, 32],⟨areaIndex (4,7,9),true,(342449/1000000)⟩⟩,
   .support 47 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [20, 376] ⟨areaIndex (1,3,8),true,(17687/125000)⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (1,2,5),true,(353019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[375, 18, 405, 20, 1, 22, 388],⟨areaIndex (3,7,8),true,(151031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[375, 75, 14, 2, 406, 390, 3],⟨areaIndex (7,8,9),true,(132757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[331, 5, 18, 405, 10, 2],⟨areaIndex (1,2,7),true,(106589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[34, 2, 397, 406, 3, 415, 31],⟨areaIndex (1,5,7),true,(187879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[370, 6, 22, 21, 369, 389],⟨areaIndex (5,7,9),false,(110621/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[370, 387, 9, 32, 334, 406],⟨areaIndex (2,3,8),false,(129221/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[11, 4, 24, 400, 17, 403],⟨areaIndex (2,4,7),true,(161193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[12, 5, 25, 401, 34, 33],⟨areaIndex (2,5,7),true,(180887/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(180887/1000000)⟩, ⟨areaIndex (2,4,7),true,(161193/1000000)⟩, ⟨areaIndex (2,3,8),false,(129221/250000)⟩,
   ⟨areaIndex (5,7,9),false,(110621/200000)⟩, ⟨areaIndex (1,5,7),true,(187879/500000)⟩, ⟨areaIndex (1,2,7),true,(106589/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(132757/1000000)⟩, ⟨areaIndex (3,7,8),true,(151031/1000000)⟩, ⟨areaIndex (1,2,5),true,(353019/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(17687/125000)⟩, ⟨areaIndex (4,7,9),true,(342449/1000000)⟩, ⟨areaIndex (3,5,7),true,(395201/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[15, 392, 7, 82, 420, 418, 4],⟨areaIndex (1,5,8),true,(137893/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[15, 7, 18, 393, 409, 1, 35],⟨areaIndex (2,5,8),true,(243463/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[404, 20],⟨areaIndex (2,5,9),true,(89821/125000)⟩⟩, .regular ⟨.polynomial 48,[8, 25, 414],⟨areaIndex (1,2,3),true,(88271/250000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 417, 30],⟨areaIndex (1,2,9),true,(293057/1000000)⟩⟩, .regular ⟨.polynomial 0,[382, 416, 6],⟨areaIndex (3,4,7),false,(596669/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[417, 408, 13],⟨areaIndex (2,3,8),true,(337031/1000000)⟩⟩, .regular ⟨.polynomial 40,[409, 33, 13],⟨areaIndex (2,8,9),true,(12769/40000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 8, 16, 419, 345],⟨areaIndex (1,2,7),true,(53307/500000)⟩⟩, .regular ⟨.polynomial 42,[17, 414, 4, 417, 382],⟨areaIndex (1,2,4),true,(335163/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[421, 415, 419, 11, 387],⟨areaIndex (2,7,9),true,(93473/1000000)⟩⟩, .regular ⟨.polynomial 6,[30, 0, 416, 413, 24],⟨areaIndex (2,4,7),true,(32239/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(32239/200000)⟩, ⟨areaIndex (2,7,9),true,(93473/1000000)⟩, ⟨areaIndex (1,2,4),true,(335163/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(53307/500000)⟩, ⟨areaIndex (2,8,9),true,(12769/40000)⟩, ⟨areaIndex (2,3,8),true,(337031/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(596669/1000000)⟩, ⟨areaIndex (1,2,9),true,(293057/1000000)⟩, ⟨areaIndex (1,2,3),true,(88271/250000)⟩,
   ⟨areaIndex (2,5,9),true,(89821/125000)⟩, ⟨areaIndex (2,5,8),true,(243463/1000000)⟩, ⟨areaIndex (1,5,8),true,(137893/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 7,[10, 1, 9, 414, 25],⟨areaIndex (2,5,7),true,(90449/500000)⟩⟩, .regular ⟨.polynomial 8,[434, 410, 35, 352, 7],⟨areaIndex (1,3,9),true,(144833/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[411, 4, 427, 426, 0, 2, 388],⟨areaIndex (1,3,7),true,(153537/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 409, 435, 34, 23, 97, 352],⟨areaIndex (1,4,8),true,(56523/250000)⟩⟩,
   .regular ⟨.polynomial 45,[437, 406, 355, 15, 2, 410, 396],⟨areaIndex (3,5,8),true,(125469/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 407, 409, 14, 419, 410, 20],⟨areaIndex (2,4,8),true,(163561/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[426, 24, 411, 420, 15, 410, 392],⟨areaIndex (5,7,8),true,(118719/1000000)⟩⟩, .regular ⟨.polynomial 25,[431, 409, 418, 11, 427, 415, 356],⟨areaIndex (4,8,9),true,(1167/10000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 5, 431],⟨areaIndex (1,2,3),true,(353151/1000000)⟩⟩, .regular ⟨.polynomial 28,[398, 432, 9],⟨areaIndex (3,4,7),false,(596667/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 396, 11],⟨areaIndex (4,7,9),false,(520769/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 397, 3],⟨areaIndex (2,8,9),false,(61897/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(61897/125000)⟩, ⟨areaIndex (4,7,9),false,(520769/1000000)⟩, ⟨areaIndex (3,4,7),false,(596667/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(353151/1000000)⟩, ⟨areaIndex (4,8,9),true,(1167/10000)⟩, ⟨areaIndex (5,7,8),true,(118719/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(163561/1000000)⟩, ⟨areaIndex (3,5,8),true,(125469/1000000)⟩, ⟨areaIndex (1,4,8),true,(56523/250000)⟩,
   ⟨areaIndex (1,3,7),true,(153537/1000000)⟩, ⟨areaIndex (1,3,9),true,(144833/1000000)⟩, ⟨areaIndex (2,5,7),true,(90449/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 54,[426, 13, 30],⟨areaIndex (2,8,9),true,(31923/100000)⟩⟩, .regular ⟨.polynomial 46,[8, 32, 6],⟨areaIndex (3,5,7),true,(395219/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[418, 6, 32],⟨areaIndex (4,7,9),true,(342457/1000000)⟩⟩, .support 47 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [20, 413] ⟨areaIndex (1,3,8),true,(70749/500000)⟩,
   .regular ⟨.polynomial 33,[7],⟨areaIndex (1,2,5),true,(353151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[412, 18, 442, 20, 1, 22, 425],⟨areaIndex (3,7,8),true,(75517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[412, 112, 14, 2, 443, 427, 3],⟨areaIndex (7,8,9),true,(132759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[368, 5, 18, 442, 10, 2],⟨areaIndex (1,2,7),true,(21329/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[34, 2, 434, 443, 3, 452, 31],⟨areaIndex (1,5,7),true,(187929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[407, 6, 22, 21, 406, 426],⟨areaIndex (5,7,9),false,(553051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[407, 424, 9, 32, 371, 443],⟨areaIndex (2,3,8),false,(258419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[11, 4, 24, 437, 17, 440],⟨areaIndex (2,4,7),true,(2519/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(2519/15625)⟩, ⟨areaIndex (2,3,8),false,(258419/500000)⟩, ⟨areaIndex (5,7,9),false,(553051/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(187929/500000)⟩, ⟨areaIndex (1,2,7),true,(21329/200000)⟩, ⟨areaIndex (7,8,9),true,(132759/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(75517/500000)⟩, ⟨areaIndex (1,2,5),true,(353151/1000000)⟩, ⟨areaIndex (1,3,8),true,(70749/500000)⟩,
   ⟨areaIndex (4,7,9),true,(342457/1000000)⟩, ⟨areaIndex (3,5,7),true,(395219/1000000)⟩, ⟨areaIndex (2,8,9),true,(31923/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[12, 5, 25, 438, 34, 33],⟨areaIndex (2,5,7),true,(180913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[15, 429, 7, 119, 457, 455, 4],⟨areaIndex (1,5,8),true,(11033/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[15, 7, 18, 430, 446, 1, 35],⟨areaIndex (2,5,8),true,(243481/1000000)⟩⟩, .regular ⟨.polynomial 56,[441, 20],⟨areaIndex (2,3,5),true,(718569/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[442, 21],⟨areaIndex (2,5,9),true,(718569/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 26, 452],⟨areaIndex (1,2,3),true,(176591/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 455, 31],⟨areaIndex (1,2,9),true,(146559/500000)⟩⟩, .regular ⟨.polynomial 0,[420, 454, 7],⟨areaIndex (3,4,7),false,(298323/500000)⟩⟩,
   .regular ⟨.polynomial 39,[455, 446, 14],⟨areaIndex (2,3,8),true,(168517/500000)⟩⟩, .regular ⟨.polynomial 39,[10, 456, 447],⟨areaIndex (3,7,8),false,(165419/500000)⟩⟩,
   .regular ⟨.polynomial 1,[420, 10, 35],⟨areaIndex (4,7,9),false,(130187/250000)⟩⟩, .regular ⟨.polynomial 40,[449, 36, 16],⟨areaIndex (2,8,9),true,(4988/15625)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(4988/15625)⟩, ⟨areaIndex (4,7,9),false,(130187/250000)⟩, ⟨areaIndex (3,7,8),false,(165419/500000)⟩,
   ⟨areaIndex (2,3,8),true,(168517/500000)⟩, ⟨areaIndex (3,4,7),false,(298323/500000)⟩, ⟨areaIndex (1,2,9),true,(146559/500000)⟩,
   ⟨areaIndex (1,2,3),true,(176591/500000)⟩, ⟨areaIndex (2,5,9),true,(718569/1000000)⟩, ⟨areaIndex (2,3,5),true,(718569/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(243481/1000000)⟩, ⟨areaIndex (1,5,8),true,(11033/40000)⟩, ⟨areaIndex (2,5,7),true,(180913/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 41,[130, 18, 440],⟨areaIndex (3,4,7),true,(50591/125000)⟩⟩, .regular ⟨.polynomial 50,[7, 12, 20, 460, 386],⟨areaIndex (1,2,7),true,(106657/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 455, 7, 458, 423],⟨areaIndex (1,2,4),true,(335281/1000000)⟩⟩, .regular ⟨.polynomial 51,[462, 456, 460, 15, 428],⟨areaIndex (2,7,9),true,(3739/40000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 0, 457, 454, 28],⟨areaIndex (2,4,7),true,(161217/1000000)⟩⟩, .regular ⟨.polynomial 8,[474, 450, 38, 392, 9],⟨areaIndex (1,3,9),true,(72423/500000)⟩⟩,
   .regular ⟨.polynomial 57,[437, 7, 467, 459, 470],⟨areaIndex (2,7,9),false,(259667/1000000)⟩⟩, .regular ⟨.polynomial 17,[452, 4, 468, 467, 1, 2, 429],⟨areaIndex (1,3,7),true,(76779/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 450, 476, 38, 27, 138, 393],⟨areaIndex (1,4,8),true,(226157/1000000)⟩⟩, .regular ⟨.polynomial 45,[478, 447, 396, 19, 3, 451, 437],⟨areaIndex (3,5,8),true,(62737/500000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 448, 450, 17, 460, 451, 24],⟨areaIndex (2,4,8),true,(163581/1000000)⟩⟩, .regular ⟨.polynomial 24,[467, 28, 452, 461, 18, 451, 433],⟨areaIndex (5,7,8),true,(371/3125)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(371/3125)⟩, ⟨areaIndex (2,4,8),true,(163581/1000000)⟩, ⟨areaIndex (3,5,8),true,(62737/500000)⟩,
   ⟨areaIndex (1,4,8),true,(226157/1000000)⟩, ⟨areaIndex (1,3,7),true,(76779/500000)⟩, ⟨areaIndex (2,7,9),false,(259667/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(72423/500000)⟩, ⟨areaIndex (2,4,7),true,(161217/1000000)⟩, ⟨areaIndex (2,7,9),true,(3739/40000)⟩,
   ⟨areaIndex (1,2,4),true,(335281/1000000)⟩, ⟨areaIndex (1,2,7),true,(106657/1000000)⟩, ⟨areaIndex (3,4,7),true,(50591/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 25,[472, 450, 459, 12, 468, 456, 397],⟨areaIndex (4,8,9),true,(116701/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 5, 472],⟨areaIndex (1,2,3),true,(70643/200000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 475, 10],⟨areaIndex (1,2,9),true,(73283/250000)⟩⟩, .regular ⟨.polynomial 28,[440, 474, 10],⟨areaIndex (3,4,7),false,(119329/200000)⟩⟩,
   .regular ⟨.polynomial 59,[441, 19, 5],⟨areaIndex (3,4,8),false,(350247/1000000)⟩⟩, .regular ⟨.polynomial 60,[402, 20, 26],⟨areaIndex (3,5,8),false,(65297/200000)⟩⟩,
   .regular ⟨.polynomial 61,[403, 441, 25],⟨areaIndex (3,5,9),false,(3059/8000)⟩⟩, .regular ⟨.polynomial 53,[8, 441, 6],⟨areaIndex (2,8,9),false,(99031/200000)⟩⟩,
   .regular ⟨.polynomial 54,[470, 16, 37],⟨areaIndex (2,8,9),true,(159617/500000)⟩⟩, .regular ⟨.polynomial 31,[461, 8, 38],⟨areaIndex (4,7,9),true,(17123/50000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 460, 39],⟨areaIndex (5,7,9),true,(344479/1000000)⟩⟩, .support 47 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [26, 457] ⟨areaIndex (1,3,8),true,(283/2000)⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(283/2000)⟩, ⟨areaIndex (5,7,9),true,(344479/1000000)⟩, ⟨areaIndex (4,7,9),true,(17123/50000)⟩,
   ⟨areaIndex (2,8,9),true,(159617/500000)⟩, ⟨areaIndex (2,8,9),false,(99031/200000)⟩, ⟨areaIndex (3,5,9),false,(3059/8000)⟩,
   ⟨areaIndex (3,5,8),false,(65297/200000)⟩, ⟨areaIndex (3,4,8),false,(350247/1000000)⟩, ⟨areaIndex (3,4,7),false,(119329/200000)⟩,
   ⟨areaIndex (1,2,9),true,(73283/250000)⟩, ⟨areaIndex (1,2,3),true,(70643/200000)⟩, ⟨areaIndex (4,8,9),true,(116701/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 33,[10],⟨areaIndex (1,2,5),true,(70643/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[459, 484, 17, 23, 491, 481, 472],⟨areaIndex (4,5,7),true,(10427/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[457, 22, 487, 24, 2, 29, 470],⟨areaIndex (3,7,8),true,(30207/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[457, 157, 18, 3, 488, 472, 5],⟨areaIndex (7,8,9),true,(3319/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, false⟩,[453, 27, 23, 487, 462, 497],⟨areaIndex (1,3,7),false,(165791/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, false⟩,[454, 28, 24, 488, 486, 482],⟨areaIndex (2,7,9),true,(23369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[455, 29, 25, 489, 415, 477],⟨areaIndex (3,5,7),false,(312923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[44, 4, 481, 490, 28, 500, 22],⟨areaIndex (1,4,7),true,(22289/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[45, 5, 482, 491, 7, 500, 42],⟨areaIndex (1,5,7),true,(375907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[455, 11, 3, 28, 455],⟨areaIndex (4,7,9),false,(65093/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[456, 12, 4, 29, 455, 475],⟨areaIndex (5,7,9),false,(8641/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[457, 22, 14, 24, 457],⟨areaIndex (2,4,8),false,(169751/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(169751/500000)⟩, ⟨areaIndex (5,7,9),false,(8641/15625)⟩, ⟨areaIndex (4,7,9),false,(65093/125000)⟩,
   ⟨areaIndex (1,5,7),true,(375907/1000000)⟩, ⟨areaIndex (1,4,7),true,(22289/62500)⟩, ⟨areaIndex (3,5,7),false,(312923/500000)⟩,
   ⟨areaIndex (2,7,9),true,(23369/250000)⟩, ⟨areaIndex (1,3,7),false,(165791/500000)⟩, ⟨areaIndex (7,8,9),true,(3319/25000)⟩,
   ⟨areaIndex (3,7,8),true,(30207/200000)⟩, ⟨areaIndex (4,5,7),true,(10427/100000)⟩, ⟨areaIndex (1,2,5),true,(70643/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,4,9, false⟩,[458, 23, 15, 25, 458],⟨areaIndex (4,8,9),false,(146311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,4, false⟩,[458, 475, 16, 46, 470, 503, 465],⟨areaIndex (1,4,8),false,(481993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, false⟩,[459, 476, 17, 47, 470, 464],⟨areaIndex (1,5,8),false,(17151/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[460, 477, 18, 48, 424, 496],⟨areaIndex (2,3,8),false,(32301/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[20, 12, 10, 490, 29, 493],⟨areaIndex (2,4,7),true,(40307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[21, 13, 11, 491, 50, 48],⟨areaIndex (2,5,7),true,(90463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,9, true⟩,[8, 14, 29, 482, 470, 503],⟨areaIndex (1,8,9),false,(254717/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[9, 15, 30, 483, 499, 1, 50],⟨areaIndex (2,5,8),true,(24349/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(24349/100000)⟩, ⟨areaIndex (1,8,9),false,(254717/500000)⟩, ⟨areaIndex (2,5,7),true,(90463/500000)⟩,
   ⟨areaIndex (2,4,7),true,(40307/250000)⟩, ⟨areaIndex (2,3,8),false,(32301/62500)⟩, ⟨areaIndex (1,5,8),false,(17151/31250)⟩,
   ⟨areaIndex (1,4,8),false,(481993/1000000)⟩, ⟨areaIndex (4,8,9),false,(146311/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(70643/200000)⟩,
   ⟨areaIndex (1,2,3),false,(14837613/25000000)⟩, ⟨areaIndex (1,2,4),true,(335281/1000000)⟩, ⟨areaIndex (1,2,4),false,(16359/25000)⟩,
   ⟨areaIndex (1,2,9),true,(73283/250000)⟩, ⟨areaIndex (1,2,9),false,(5864685141/12500000000)⟩, ⟨areaIndex (1,3,4),true,(386997/500000)⟩,
   ⟨areaIndex (1,3,5),true,(176584380309/250000000000)⟩, ⟨areaIndex (1,3,7),false,(165791/500000)⟩, ⟨areaIndex (1,3,9),true,(72423/500000)⟩,
   ⟨areaIndex (1,4,5),true,(5611/50000)⟩, ⟨areaIndex (1,4,5),false,(113003/500000)⟩, ⟨areaIndex (1,4,7),true,(22289/62500)⟩,
   ⟨areaIndex (1,4,8),false,(481993/1000000)⟩, ⟨areaIndex (1,4,9),true,(13847/20000)⟩, ⟨areaIndex (1,5,7),true,(375907/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(341864433543/500000000000)⟩, ⟨areaIndex (1,5,8),false,(17151/31250)⟩, ⟨areaIndex (1,5,9),true,(151405199389/250000000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),false,(254717/500000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),false,(850861883/1000000000)⟩, ⟨areaIndex (2,3,5),true,(718569/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(168517/500000)⟩, ⟨areaIndex (2,3,8),false,(32301/62500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,4,7),true,(40307/250000)⟩,
   ⟨areaIndex (2,4,8),true,(163581/1000000)⟩, ⟨areaIndex (2,4,8),false,(169751/500000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(90463/500000)⟩, ⟨areaIndex (2,5,8),true,(24349/100000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(23369/250000)⟩, ⟨areaIndex (2,7,9),false,(259667/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(50591/125000)⟩, ⟨areaIndex (3,4,7),false,(119329/200000)⟩, ⟨areaIndex (3,4,8),true,(80347/500000)⟩,
   ⟨areaIndex (3,4,8),false,(350247/1000000)⟩, ⟨areaIndex (3,4,9),true,(23513/250000)⟩, ⟨areaIndex (3,5,7),false,(312923/500000)⟩,
   ⟨areaIndex (3,5,8),true,(62737/500000)⟩, ⟨areaIndex (3,5,8),false,(65297/200000)⟩, ⟨areaIndex (3,5,9),false,(3059/8000)⟩,
   ⟨areaIndex (3,7,8),false,(165419/500000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(10427/100000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(17123/50000)⟩, ⟨areaIndex (4,8,9),true,(116701/1000000)⟩, ⟨areaIndex (4,8,9),false,(146311/500000)⟩,
   ⟨areaIndex (5,7,9),true,(344479/1000000)⟩, ⟨areaIndex (5,7,9),false,(8641/15625)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(3319/25000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppppStage2
