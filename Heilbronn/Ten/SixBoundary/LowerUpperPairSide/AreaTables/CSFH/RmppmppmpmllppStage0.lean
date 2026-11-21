module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((24157/200000),(41503/200000)), ((105769/1000000),(401833/1000000)), ((39467/50000),(875281/1000000)), ((306167/500000),(906107/1000000)), ((39467/50000),(875281/1000000)), ((91327/100000),(1)), ((105769/1000000),(17989/40000)), ((83293/250000),(678499/1000000)), ((23287/50000),(782539/1000000)), ((59903/250000),(579479/1000000)), ((107527/500000),(679461/2000000)), ((14763/20000),(110851/125000)), ((929279/1000000),(1)), ((2508/15625),(438287/1000000))]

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
   Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (0,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (2,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(372802387499/500000000000)⟩, ⟨areaIndex (3,5,9),false,(752235206853/1000000000000)⟩, ⟨areaIndex (2,5,8),false,(57875631731/200000000000)⟩,
   ⟨areaIndex (2,4,9),false,(10533/50000)⟩, ⟨areaIndex (2,4,8),false,(660227/1000000)⟩, ⟨areaIndex (2,4,5),false,(875281/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(1570670427/10000000000)⟩, ⟨areaIndex (2,3,5),false,(46294324969/50000000000)⟩, ⟨areaIndex (1,5,8),false,(40969786919/125000000000)⟩,
   ⟨areaIndex (1,4,5),false,(875281/1000000)⟩, ⟨areaIndex (0,8,9),false,(378739774871/500000000000)⟩, ⟨areaIndex (0,5,9),false,(175843/200000)⟩,
   ⟨areaIndex (0,5,8),false,(119478460623/400000000000)⟩, ⟨areaIndex (0,4,9),false,(42392844491/50000000000)⟩, ⟨areaIndex (0,4,5),false,(153912036883/200000000000)⟩,
   ⟨areaIndex (0,3,9),false,(149119/200000)⟩, ⟨areaIndex (0,2,5),false,(153912036883/200000000000)⟩, ⟨areaIndex (0,2,4),false,(875281/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(25593103261/31250000000)⟩, ⟨areaIndex (0,1,7),false,(311855990597/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(70659520219/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(12502014043/25000000000)⟩, ⟨areaIndex (0,1,2),false,(3992132067/25000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(536782952723/2000000000000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(899219/2000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(39467/50000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(419997109717/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(124719/1000000)⟩, ⟨areaIndex (1,5,9),true,(136549906729/250000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(5412328673/20000000000)⟩, ⟨areaIndex (1,4,5),true,(73005388717/100000000000)⟩, ⟨areaIndex (1,3,8),true,(896164919539/2000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(99042998039/125000000000)⟩, ⟨areaIndex (1,3,4),true,(21146556633/125000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(5720765841/20000000000)⟩, ⟨areaIndex (1,2,5),true,(35389851789/100000000000)⟩,
   ⟨areaIndex (1,2,4),true,(387507/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(534449321383/1000000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(18331374409/62500000000)⟩, ⟨areaIndex (0,3,5),true,(141151/200000)⟩,
   ⟨areaIndex (0,2,8),true,(46347836171/100000000000)⟩, ⟨areaIndex (0,2,4),true,(39467/50000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (372802387499/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (752235206853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (57875631731/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (10533/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (660227/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (875281/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (1570670427/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (46294324969/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (40969786919/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (875281/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (378739774871/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (175843/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (119478460623/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (42392844491/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (153912036883/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (149119/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (153912036883/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (875281/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (25593103261/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (311855990597/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (70659520219/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (12502014043/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (3992132067/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (536782952723/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (899219/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (39467/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (419997109717/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (124719/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (136549906729/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) true true
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (5412328673/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (73005388717/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (896164919539/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (99042998039/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (21146556633/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (5720765841/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (35389851789/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (387507/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (534449321383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,8) true true
      [((-1),[11]), ((1),[0]), ((1),[3, 10]), ((-1),[0, 10])] (18331374409/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (141151/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (46347836171/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (39467/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,5) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,5,6⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 7 0 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 7 0 1 2 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 6 0 1 2 4

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 2 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 1 2 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 2 3 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,2,4)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,2,5)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,5,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (2,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,5,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 3 7 0 1 2 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,1,2,5)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,3,5,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 7 9 0 1 2 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (4,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 60, 47],⟨areaIndex (0,1,6),false,(83649/500000)⟩⟩, .regular ⟨.polynomial 0,[21, 69, 48],⟨areaIndex (0,5,6),false,(83649/500000)⟩⟩,
   .regular ⟨.polynomial 1,[31, 29, 26],⟨areaIndex (4,5,9),true,(454391/1000000)⟩⟩, .regular ⟨.polynomial 2,[73, 66, 72, 70, 19],⟨areaIndex (0,1,4),true,(370039/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[74, 67, 73, 71, 25],⟨areaIndex (0,2,5),true,(569443/1000000)⟩⟩, .regular ⟨.polynomial 3,[72, 65, 0, 67, 19],⟨areaIndex (0,2,6),true,(82103/500000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 43, 72, 47, 10],⟨areaIndex (0,2,7),true,(22059/125000)⟩⟩, .regular ⟨.polynomial 5,[64, 44, 62, 48, 11],⟨areaIndex (1,2,7),true,(23719/250000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 46, 51, 50, 15],⟨areaIndex (2,4,9),true,(58433/500000)⟩⟩, .regular ⟨.polynomial 7,[54, 45, 52, 50, 12],⟨areaIndex (2,3,7),true,(24029/250000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 47, 51, 49, 14],⟨areaIndex (2,5,7),true,(62143/500000)⟩⟩, .regular ⟨.polynomial 9,[28, 20, 7, 53, 74],⟨areaIndex (1,2,4),false,(683041/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(683041/1000000)⟩, ⟨areaIndex (2,5,7),true,(62143/500000)⟩, ⟨areaIndex (2,3,7),true,(24029/250000)⟩,
   ⟨areaIndex (2,4,9),true,(58433/500000)⟩, ⟨areaIndex (1,2,7),true,(23719/250000)⟩, ⟨areaIndex (0,2,7),true,(22059/125000)⟩,
   ⟨areaIndex (0,2,6),true,(82103/500000)⟩, ⟨areaIndex (0,2,5),true,(569443/1000000)⟩, ⟨areaIndex (0,1,4),true,(370039/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(454391/1000000)⟩, ⟨areaIndex (0,5,6),false,(83649/500000)⟩, ⟨areaIndex (0,1,6),false,(83649/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[79, 46, 75, 57, 17],⟨areaIndex (0,3,4),true,(45689/250000)⟩⟩, .regular ⟨.polynomial 11,[76, 60, 73, 62, 33],⟨areaIndex (4,5,6),true,(374859/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[79, 38, 73, 44, 26],⟨areaIndex (3,5,9),true,(217909/500000)⟩⟩, .regular ⟨.polynomial 13,[78, 39, 74, 44, 15],⟨areaIndex (0,5,8),true,(86563/500000)⟩⟩,
   .regular ⟨.polynomial 13,[28, 16, 79, 40, 75],⟨areaIndex (4,5,8),false,(227907/1000000)⟩⟩, .regular ⟨.polynomial 14,[69, 41, 63, 47, 18],⟨areaIndex (1,5,8),true,(82743/500000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 42, 56, 47, 18],⟨areaIndex (2,5,8),true,(26651/200000)⟩⟩, .regular ⟨.polynomial 16,[59, 45, 56, 48, 21],⟨areaIndex (4,7,8),true,(174383/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[81, 45, 78, 17, 31],⟨areaIndex (4,7,9),true,(20919/200000)⟩⟩, .regular ⟨.polynomial 18,[74, 10, 54, 77, 72, 63, 28],⟨areaIndex (1,4,7),true,(6877/50000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 58, 46, 15, 81, 59, 32],⟨areaIndex (2,5,7),true,(2002/15625)⟩⟩, .regular ⟨.polynomial 20,[93, 56, 90, 74, 19, 13, 11],⟨areaIndex (0,3,7),true,(86103/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(86103/500000)⟩, ⟨areaIndex (2,5,7),true,(2002/15625)⟩, ⟨areaIndex (1,4,7),true,(6877/50000)⟩,
   ⟨areaIndex (4,7,9),true,(20919/200000)⟩, ⟨areaIndex (4,7,8),true,(174383/1000000)⟩, ⟨areaIndex (2,5,8),true,(26651/200000)⟩,
   ⟨areaIndex (1,5,8),true,(82743/500000)⟩, ⟨areaIndex (4,5,8),false,(227907/1000000)⟩, ⟨areaIndex (0,5,8),true,(86563/500000)⟩,
   ⟨areaIndex (3,5,9),true,(217909/500000)⟩, ⟨areaIndex (4,5,6),true,(374859/1000000)⟩, ⟨areaIndex (0,3,4),true,(45689/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[94, 10, 81, 84, 91, 71, 45],⟨areaIndex (2,5,6),true,(28857/100000)⟩⟩, .regular ⟨.polynomial 22,[92, 51, 88, 62, 20, 5, 30],⟨areaIndex (0,7,8),true,(271057/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[83, 52, 75, 63, 82, 6, 31],⟨areaIndex (1,7,8),true,(757/4000)⟩⟩, .regular ⟨.polynomial 24,[72, 50, 58, 64, 70, 7, 30],⟨areaIndex (3,7,8),true,(173101/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[50, 24, 45],⟨areaIndex (1,2,4),false,(20779/31250)⟩⟩, .regular ⟨.polynomial 26,[51, 98, 45],⟨areaIndex (1,2,5),false,(325123/500000)⟩⟩,
   .regular ⟨.polynomial 27,[93, 42, 13],⟨areaIndex (0,4,8),true,(41849/250000)⟩⟩, .regular ⟨.polynomial 28,[8, 67, 56],⟨areaIndex (2,5,9),true,(19633/62500)⟩⟩,
   .regular ⟨.polynomial 29,[62, 4, 58],⟨areaIndex (3,5,7),true,(359101/1000000)⟩⟩, .support 30 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [29, 52] ⟨areaIndex (0,4,7),true,(128617/500000)⟩,
   .regular ⟨.polynomial 31,[97],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 32,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(128617/500000)⟩,
   ⟨areaIndex (3,5,7),true,(359101/1000000)⟩, ⟨areaIndex (2,5,9),true,(19633/62500)⟩, ⟨areaIndex (0,4,8),true,(41849/250000)⟩,
   ⟨areaIndex (1,2,5),false,(325123/500000)⟩, ⟨areaIndex (1,2,4),false,(20779/31250)⟩, ⟨areaIndex (3,7,8),true,(173101/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(757/4000)⟩, ⟨areaIndex (0,7,8),true,(271057/1000000)⟩, ⟨areaIndex (2,5,6),true,(28857/100000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,2,7, false⟩,[56, 83, 96, 104, 29, 28, 13],⟨areaIndex (2,6,7),true,(125107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,7, true⟩,[57, 84, 97, 105, 13, 88, 4],⟨areaIndex (3,6,7),true,(22987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,2,3, true⟩,[54, 13, 98, 32, 56, 2],⟨areaIndex (2,3,6),false,(152877/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[52, 18, 97, 5, 109, 96, 93],⟨areaIndex (1,2,7),true,(125303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[50, 63, 98, 14, 27, 72, 71],⟨areaIndex (3,4,7),true,(104019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[12, 82, 19, 1, 110, 6, 104],⟨areaIndex (0,5,7),true,(443047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[51, 71, 24, 90, 93, 1, 9],⟨areaIndex (3,7,8),true,(35471/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 73, 24, 87, 88, 48],⟨areaIndex (2,4,8),false,(127723/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[8, 74, 25, 88, 86, 78],⟨areaIndex (4,5,8),true,(94599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[6, 7, 8, 35, 85, 77, 73],⟨areaIndex (4,7,8),true,(178793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[51, 1, 27, 86, 89, 77, 31],⟨areaIndex (3,8,9),true,(33637/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 1, 84, 88, 89, 28],⟨areaIndex (2,5,7),true,(26871/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(26871/200000)⟩, ⟨areaIndex (3,8,9),true,(33637/125000)⟩, ⟨areaIndex (4,7,8),true,(178793/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(94599/1000000)⟩, ⟨areaIndex (2,4,8),false,(127723/200000)⟩, ⟨areaIndex (3,7,8),true,(35471/200000)⟩,
   ⟨areaIndex (0,5,7),true,(443047/1000000)⟩, ⟨areaIndex (3,4,7),true,(104019/1000000)⟩, ⟨areaIndex (1,2,7),true,(125303/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(152877/200000)⟩, ⟨areaIndex (3,6,7),true,(22987/125000)⟩, ⟨areaIndex (2,6,7),true,(125107/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[49, 72, 1, 78, 93, 53, 39],⟨areaIndex (2,4,8),false,(628989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[49, 73, 76, 4, 91, 17],⟨areaIndex (2,5,8),true,(13831/100000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 86, 75],⟨areaIndex (2,5,9),true,(64071/200000)⟩⟩, .regular ⟨.polynomial 34,[81, 8, 77],⟨areaIndex (3,5,7),true,(72671/200000)⟩⟩,
   .regular ⟨.polynomial 35,[82, 5, 76],⟨areaIndex (3,5,9),true,(56887/125000)⟩⟩, .regular ⟨.polynomial 36,[120, 5, 18, 94, 58],⟨areaIndex (0,2,7),true,(194901/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[99, 3, 97, 96, 18],⟨areaIndex (2,4,9),true,(62493/500000)⟩⟩, .regular ⟨.polynomial 37,[20, 10, 118, 5, 60],⟨areaIndex (0,5,8),true,(18467/100000)⟩⟩,
   .regular ⟨.polynomial 37,[68, 61, 21, 11, 119],⟨areaIndex (2,5,8),false,(282121/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 81, 1, 6, 68],⟨areaIndex (2,5,8),true,(28139/200000)⟩⟩,
   .regular ⟨.polynomial 39,[100, 88, 0, 92, 22],⟨areaIndex (4,5,8),true,(95361/1000000)⟩⟩, .regular ⟨.polynomial 40,[109, 85, 32, 89, 67],⟨areaIndex (3,7,8),true,(4521/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(4521/25000)⟩, ⟨areaIndex (4,5,8),true,(95361/1000000)⟩, ⟨areaIndex (2,5,8),true,(28139/200000)⟩,
   ⟨areaIndex (2,5,8),false,(282121/1000000)⟩, ⟨areaIndex (0,5,8),true,(18467/100000)⟩, ⟨areaIndex (2,4,9),true,(62493/500000)⟩,
   ⟨areaIndex (0,2,7),true,(194901/1000000)⟩, ⟨areaIndex (3,5,9),true,(56887/125000)⟩, ⟨areaIndex (3,5,7),true,(72671/200000)⟩,
   ⟨areaIndex (2,5,9),true,(64071/200000)⟩, ⟨areaIndex (2,5,8),true,(13831/100000)⟩, ⟨areaIndex (2,4,8),false,(628989/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[100, 86, 97, 1, 3],⟨areaIndex (4,7,8),true,(179647/1000000)⟩⟩, .regular ⟨.polynomial 41,[131, 9, 26, 112, 130, 51, 31],⟨areaIndex (0,3,7),true,(96233/500000)⟩⟩,
   .regular ⟨.polynomial 22,[129, 88, 125, 99, 27, 1, 67],⟨areaIndex (0,7,8),true,(300047/1000000)⟩⟩, .regular ⟨.polynomial 42,[133, 83, 28],⟨areaIndex (1,2,5),true,(216851/500000)⟩⟩,
   .regular ⟨.polynomial 43,[28, 70, 13],⟨areaIndex (3,5,9),false,(743713/1000000)⟩⟩, .regular ⟨.polynomial 29,[95, 5, 91],⟨areaIndex (3,5,7),true,(9171/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,2,5, false⟩,[86, 113, 126, 134, 31, 2],⟨areaIndex (2,5,6),true,(296849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[85, 57, 5, 13, 36, 107, 99],⟨areaIndex (4,7,8),true,(2899/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[79, 93, 126, 26, 138, 4, 122],⟨areaIndex (1,2,7),true,(64519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[74, 10, 11, 109, 34, 132],⟨areaIndex (0,5,8),true,(93583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[75, 11, 12, 110, 113, 101, 17],⟨areaIndex (3,8,9),true,(278999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[22, 3, 108, 112, 113, 13],⟨areaIndex (2,5,7),true,(137511/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(137511/1000000)⟩, ⟨areaIndex (3,8,9),true,(278999/1000000)⟩, ⟨areaIndex (0,5,8),true,(93583/500000)⟩,
   ⟨areaIndex (1,2,7),true,(64519/500000)⟩, ⟨areaIndex (4,7,8),true,(2899/15625)⟩, ⟨areaIndex (2,5,6),true,(296849/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(9171/25000)⟩, ⟨areaIndex (3,5,9),false,(743713/1000000)⟩, ⟨areaIndex (1,2,5),true,(216851/500000)⟩,
   ⟨areaIndex (0,7,8),true,(300047/1000000)⟩, ⟨areaIndex (0,3,7),true,(96233/500000)⟩, ⟨areaIndex (4,7,8),true,(179647/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[7, 96, 1, 102, 117, 77, 17],⟨areaIndex (2,4,8),false,(9768/15625)⟩⟩, .regular ⟨.polynomial 33,[1, 109, 98],⟨areaIndex (2,5,9),true,(323511/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[104, 3, 98],⟨areaIndex (3,5,9),true,(464999/1000000)⟩⟩, .regular ⟨.polynomial 36,[142, 3, 40, 116, 80],⟨areaIndex (0,2,7),true,(197747/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[121, 2, 119, 118, 40],⟨areaIndex (2,4,9),true,(6271/50000)⟩⟩, .regular ⟨.polynomial 38,[42, 101, 7, 3, 88],⟨areaIndex (2,5,8),true,(142277/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[120, 108, 0, 112, 42],⟨areaIndex (4,5,8),true,(23881/250000)⟩⟩, .regular ⟨.polynomial 44,[143, 105, 16, 109, 91],⟨areaIndex (3,7,8),true,(184741/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[150, 14, 45, 131, 149, 70, 50],⟨areaIndex (0,3,7),true,(48241/250000)⟩⟩, .regular ⟨.polynomial 23,[138, 107, 130, 118, 17, 13, 86],⟨areaIndex (1,7,8),true,(8427/40000)⟩⟩,
   .regular ⟨.polynomial 45,[152, 107, 18, 140, 151, 118, 98],⟨areaIndex (1,7,9),true,(97367/1000000)⟩⟩, .regular ⟨.polynomial 43,[47, 89, 9],⟨areaIndex (3,5,9),false,(740557/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(740557/1000000)⟩, ⟨areaIndex (1,7,9),true,(97367/1000000)⟩, ⟨areaIndex (1,7,8),true,(8427/40000)⟩,
   ⟨areaIndex (0,3,7),true,(48241/250000)⟩, ⟨areaIndex (3,7,8),true,(184741/1000000)⟩, ⟨areaIndex (4,5,8),true,(23881/250000)⟩,
   ⟨areaIndex (2,5,8),true,(142277/1000000)⟩, ⟨areaIndex (2,4,9),true,(6271/50000)⟩, ⟨areaIndex (0,2,7),true,(197747/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(464999/1000000)⟩, ⟨areaIndex (2,5,9),true,(323511/1000000)⟩, ⟨areaIndex (2,4,8),false,(9768/15625)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[114, 4, 110],⟨areaIndex (3,5,7),true,(370741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[103, 75, 4, 9, 54, 125, 117],⟨areaIndex (4,7,8),true,(185753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[91, 7, 8, 126, 51, 149],⟨areaIndex (0,5,8),true,(188549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[92, 8, 9, 127, 130, 118, 12],⟨areaIndex (3,8,9),true,(142043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[15, 2, 125, 129, 130, 10],⟨areaIndex (2,5,7),true,(13859/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[5, 113, 1, 119, 134, 94, 12],⟨areaIndex (2,4,8),false,(624031/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 126, 115],⟨areaIndex (2,5,9),true,(32459/100000)⟩⟩, .regular ⟨.polynomial 35,[121, 3, 115],⟨areaIndex (3,5,9),true,(235043/500000)⟩⟩,
   .regular ⟨.polynomial 36,[159, 3, 57, 133, 97],⟨areaIndex (0,2,7),true,(621/3125)⟩⟩, .regular ⟨.polynomial 6,[138, 2, 136, 135, 57],⟨areaIndex (2,4,9),true,(125569/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[59, 118, 7, 3, 105],⟨areaIndex (2,5,8),true,(143017/1000000)⟩⟩, .regular ⟨.polynomial 39,[137, 125, 0, 129, 59],⟨areaIndex (4,5,8),true,(239/2500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(239/2500)⟩, ⟨areaIndex (2,5,8),true,(143017/1000000)⟩, ⟨areaIndex (2,4,9),true,(125569/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(621/3125)⟩, ⟨areaIndex (3,5,9),true,(235043/500000)⟩, ⟨areaIndex (2,5,9),true,(32459/100000)⟩,
   ⟨areaIndex (2,4,8),false,(624031/1000000)⟩, ⟨areaIndex (2,5,7),true,(13859/100000)⟩, ⟨areaIndex (3,8,9),true,(142043/500000)⟩,
   ⟨areaIndex (0,5,8),true,(188549/1000000)⟩, ⟨areaIndex (4,7,8),true,(185753/1000000)⟩, ⟨areaIndex (3,5,7),true,(370741/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 40,[146, 122, 14, 126, 104],⟨areaIndex (3,7,8),true,(186919/1000000)⟩⟩, .regular ⟨.polynomial 41,[167, 12, 62, 148, 166, 87, 67],⟨areaIndex (0,3,7),true,(96761/500000)⟩⟩,
   .regular ⟨.polynomial 23,[155, 124, 147, 135, 34, 12, 103],⟨areaIndex (1,7,8),true,(210783/1000000)⟩⟩, .regular ⟨.polynomial 43,[63, 105, 8],⟨areaIndex (3,5,9),false,(369739/500000)⟩⟩,
   .regular ⟨.polynomial 29,[130, 3, 126],⟨areaIndex (3,5,7),true,(372919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[119, 91, 3, 8, 70, 141, 133],⟨areaIndex (4,7,8),true,(46499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[107, 6, 7, 142, 67, 165],⟨areaIndex (0,5,8),true,(47299/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[108, 7, 8, 143, 146, 134, 11],⟨areaIndex (3,8,9),true,(286699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[14, 2, 141, 145, 146, 9],⟨areaIndex (2,5,7),true,(2779/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[5, 129, 1, 135, 150, 110, 11],⟨areaIndex (2,4,8),false,(311823/500000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 142, 131],⟨areaIndex (2,5,9),true,(6499/20000)⟩⟩, .regular ⟨.polynomial 35,[137, 3, 131],⟨areaIndex (3,5,9),true,(472699/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(472699/1000000)⟩, ⟨areaIndex (2,5,9),true,(6499/20000)⟩, ⟨areaIndex (2,4,8),false,(311823/500000)⟩,
   ⟨areaIndex (2,5,7),true,(2779/20000)⟩, ⟨areaIndex (3,8,9),true,(286699/1000000)⟩, ⟨areaIndex (0,5,8),true,(47299/250000)⟩,
   ⟨areaIndex (4,7,8),true,(46499/250000)⟩, ⟨areaIndex (3,5,7),true,(372919/1000000)⟩, ⟨areaIndex (3,5,9),false,(369739/500000)⟩,
   ⟨areaIndex (1,7,8),true,(210783/1000000)⟩, ⟨areaIndex (0,3,7),true,(96761/500000)⟩, ⟨areaIndex (3,7,8),true,(186919/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[175, 3, 73, 149, 113],⟨areaIndex (0,2,7),true,(39809/200000)⟩⟩, .regular ⟨.polynomial 6,[154, 2, 152, 151, 73],⟨areaIndex (2,4,9),true,(62809/500000)⟩⟩,
   .regular ⟨.polynomial 38,[75, 134, 7, 3, 121],⟨areaIndex (2,5,8),true,(143333/1000000)⟩⟩, .regular ⟨.polynomial 39,[153, 141, 0, 145, 75],⟨areaIndex (4,5,8),true,(5977/62500)⟩⟩,
   .regular ⟨.polynomial 40,[162, 138, 13, 142, 120],⟨areaIndex (3,7,8),true,(3739/20000)⟩⟩, .regular ⟨.polynomial 41,[183, 12, 78, 164, 182, 103, 83],⟨areaIndex (0,3,7),true,(96917/500000)⟩⟩,
   .regular ⟨.polynomial 23,[171, 140, 163, 151, 50, 12, 119],⟨areaIndex (1,7,8),true,(210903/1000000)⟩⟩, .regular ⟨.polynomial 43,[79, 121, 8],⟨areaIndex (3,5,9),false,(369559/500000)⟩⟩,
   .regular ⟨.polynomial 29,[146, 3, 142],⟨areaIndex (3,5,7),true,(7459/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[135, 107, 3, 8, 86, 157, 149],⟨areaIndex (4,7,8),true,(46533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[123, 6, 7, 158, 83, 181],⟨areaIndex (0,5,8),true,(5921/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[124, 7, 8, 159, 162, 150, 11],⟨areaIndex (3,8,9),true,(288041/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(288041/1000000)⟩, ⟨areaIndex (0,5,8),true,(5921/31250)⟩, ⟨areaIndex (4,7,8),true,(46533/250000)⟩,
   ⟨areaIndex (3,5,7),true,(7459/20000)⟩, ⟨areaIndex (3,5,9),false,(369559/500000)⟩, ⟨areaIndex (1,7,8),true,(210903/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(96917/500000)⟩, ⟨areaIndex (3,7,8),true,(3739/20000)⟩, ⟨areaIndex (4,5,8),true,(5977/62500)⟩,
   ⟨areaIndex (2,5,8),true,(143333/1000000)⟩, ⟨areaIndex (2,4,9),true,(62809/500000)⟩, ⟨areaIndex (0,2,7),true,(39809/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[14, 2, 157, 161, 162, 9],⟨areaIndex (2,5,7),true,(139083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[5, 145, 1, 151, 136, 132],⟨areaIndex (0,8,9),false,(30071/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[6, 146, 2, 152, 167, 127, 12],⟨areaIndex (2,4,8),false,(623517/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 159, 148],⟨areaIndex (2,5,9),true,(325083/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[154, 4, 148],⟨areaIndex (3,5,9),true,(474041/1000000)⟩⟩, .regular ⟨.polynomial 36,[192, 4, 90, 166, 130],⟨areaIndex (0,2,7),true,(39833/200000)⟩⟩,
   .regular ⟨.polynomial 6,[171, 2, 169, 168, 90],⟨areaIndex (2,4,9),true,(31409/250000)⟩⟩, .regular ⟨.polynomial 38,[92, 151, 8, 3, 138],⟨areaIndex (2,5,8),true,(17933/125000)⟩⟩,
   .regular ⟨.polynomial 39,[170, 158, 0, 162, 92],⟨areaIndex (4,5,8),true,(19129/200000)⟩⟩, .regular ⟨.polynomial 40,[179, 155, 14, 159, 137],⟨areaIndex (3,7,8),true,(23373/125000)⟩⟩,
   .regular ⟨.polynomial 41,[200, 13, 95, 181, 199, 120, 100],⟨areaIndex (0,3,7),true,(96919/500000)⟩⟩, .regular ⟨.polynomial 22,[198, 157, 194, 168, 96, 13, 136],⟨areaIndex (0,7,8),true,(305189/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(305189/1000000)⟩, ⟨areaIndex (0,3,7),true,(96919/500000)⟩, ⟨areaIndex (3,7,8),true,(23373/125000)⟩,
   ⟨areaIndex (4,5,8),true,(19129/200000)⟩, ⟨areaIndex (2,5,8),true,(17933/125000)⟩, ⟨areaIndex (2,4,9),true,(31409/250000)⟩,
   ⟨areaIndex (0,2,7),true,(39833/200000)⟩, ⟨areaIndex (3,5,9),true,(474041/1000000)⟩, ⟨areaIndex (2,5,9),true,(325083/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(623517/1000000)⟩, ⟨areaIndex (0,8,9),false,(30071/40000)⟩, ⟨areaIndex (2,5,7),true,(139083/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[189, 158, 181, 169, 68, 14, 137],⟨areaIndex (1,7,8),true,(210971/1000000)⟩⟩, .regular ⟨.polynomial 43,[97, 139, 9],⟨areaIndex (3,5,9),false,(147797/200000)⟩⟩,
   .regular ⟨.polynomial 29,[164, 4, 160],⟨areaIndex (3,5,7),true,(46623/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[153, 125, 4, 9, 104, 175, 167],⟨areaIndex (4,7,8),true,(93067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[14, 159, 194, 4, 123, 168, 167],⟨areaIndex (3,4,7),true,(104103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[142, 8, 9, 177, 102, 200],⟨areaIndex (0,5,8),true,(94793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[143, 9, 10, 178, 181, 169, 13],⟨areaIndex (3,8,9),true,(288731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[16, 3, 176, 180, 181, 11],⟨areaIndex (2,5,7),true,(139131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[6, 164, 1, 170, 185, 145, 13],⟨areaIndex (2,4,8),false,(62347/100000)⟩⟩, .regular ⟨.polynomial 33,[1, 177, 166],⟨areaIndex (2,5,9),true,(325131/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[172, 3, 166],⟨areaIndex (3,5,9),true,(474731/1000000)⟩⟩, .regular ⟨.polynomial 36,[210, 3, 108, 184, 148],⟨areaIndex (0,2,7),true,(24901/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(24901/125000)⟩, ⟨areaIndex (3,5,9),true,(474731/1000000)⟩, ⟨areaIndex (2,5,9),true,(325131/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(62347/100000)⟩, ⟨areaIndex (2,5,7),true,(139131/1000000)⟩, ⟨areaIndex (3,8,9),true,(288731/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(94793/500000)⟩, ⟨areaIndex (3,4,7),true,(104103/1000000)⟩, ⟨areaIndex (4,7,8),true,(93067/500000)⟩,
   ⟨areaIndex (3,5,7),true,(46623/125000)⟩, ⟨areaIndex (3,5,9),false,(147797/200000)⟩, ⟨areaIndex (1,7,8),true,(210971/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[189, 2, 187, 186, 108],⟨areaIndex (2,4,9),true,(125643/1000000)⟩⟩, .regular ⟨.polynomial 38,[110, 169, 7, 3, 156],⟨areaIndex (2,5,8),true,(35879/250000)⟩⟩,
   .regular ⟨.polynomial 39,[188, 176, 0, 180, 110],⟨areaIndex (4,5,8),true,(95651/1000000)⟩⟩, .regular ⟨.polynomial 40,[197, 173, 14, 177, 155],⟨areaIndex (3,7,8),true,(187003/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[218, 13, 113, 199, 217, 138, 118],⟨areaIndex (0,3,7),true,(193843/1000000)⟩⟩, .regular ⟨.polynomial 43,[113, 155, 7],⟨areaIndex (3,5,9),false,(738937/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[180, 2, 176],⟨areaIndex (3,5,7),true,(373003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[169, 141, 2, 7, 120, 191, 183],⟨areaIndex (4,7,8),true,(23267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[157, 5, 6, 192, 117, 215],⟨areaIndex (0,5,8),true,(2963/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[158, 6, 7, 193, 196, 184, 10],⟨areaIndex (3,8,9),true,(57817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[13, 2, 191, 195, 196, 8],⟨areaIndex (2,5,7),true,(139149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[5, 179, 1, 185, 200, 160, 10],⟨areaIndex (2,4,8),false,(155863/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(155863/250000)⟩, ⟨areaIndex (2,5,7),true,(139149/1000000)⟩, ⟨areaIndex (3,8,9),true,(57817/200000)⟩,
   ⟨areaIndex (0,5,8),true,(2963/15625)⟩, ⟨areaIndex (4,7,8),true,(23267/125000)⟩, ⟨areaIndex (3,5,7),true,(373003/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(738937/1000000)⟩, ⟨areaIndex (0,3,7),true,(193843/1000000)⟩, ⟨areaIndex (3,7,8),true,(187003/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(95651/1000000)⟩, ⟨areaIndex (2,5,8),true,(35879/250000)⟩, ⟨areaIndex (2,4,9),true,(125643/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[1, 192, 181],⟨areaIndex (2,5,9),true,(325149/1000000)⟩⟩, .regular ⟨.polynomial 35,[187, 3, 181],⟨areaIndex (3,5,9),true,(95017/200000)⟩⟩,
   .regular ⟨.polynomial 36,[225, 3, 123, 199, 163],⟨areaIndex (0,2,7),true,(7969/40000)⟩⟩, .regular ⟨.polynomial 6,[204, 2, 202, 201, 123],⟨areaIndex (2,4,9),true,(25129/200000)⟩⟩,
   .regular ⟨.polynomial 38,[125, 184, 7, 3, 171],⟨areaIndex (2,5,8),true,(143537/1000000)⟩⟩, .regular ⟨.polynomial 39,[203, 191, 0, 195, 125],⟨areaIndex (4,5,8),true,(95653/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[232, 11, 127, 213, 231, 152, 132],⟨areaIndex (0,3,7),true,(96923/500000)⟩⟩, .regular ⟨.polynomial 43,[127, 169, 6],⟨areaIndex (3,5,9),false,(738919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[182, 154, 1, 5, 133, 204, 196],⟨areaIndex (4,7,8),true,(186137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[170, 3, 4, 205, 130, 228],⟨areaIndex (0,5,8),true,(3793/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[171, 4, 5, 206, 209, 197, 8],⟨areaIndex (3,8,9),true,(289267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[11, 2, 204, 208, 209, 6],⟨areaIndex (2,5,7),true,(34789/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(34789/250000)⟩, ⟨areaIndex (3,8,9),true,(289267/1000000)⟩, ⟨areaIndex (0,5,8),true,(3793/20000)⟩,
   ⟨areaIndex (4,7,8),true,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(738919/1000000)⟩, ⟨areaIndex (0,3,7),true,(96923/500000)⟩,
   ⟨areaIndex (4,5,8),true,(95653/1000000)⟩, ⟨areaIndex (2,5,8),true,(143537/1000000)⟩, ⟨areaIndex (2,4,9),true,(25129/200000)⟩,
   ⟨areaIndex (0,2,7),true,(7969/40000)⟩, ⟨areaIndex (3,5,9),true,(95017/200000)⟩, ⟨areaIndex (2,5,9),true,(325149/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[4, 192, 1, 198, 213, 173, 8],⟨areaIndex (2,4,8),false,(311723/500000)⟩⟩, .regular ⟨.polynomial 33,[1, 205, 194],⟨areaIndex (2,5,9),true,(81289/250000)⟩⟩,
   .regular ⟨.polynomial 35,[200, 3, 194],⟨areaIndex (3,5,9),true,(475267/1000000)⟩⟩, .regular ⟨.polynomial 6,[216, 1, 214, 213, 135],⟨areaIndex (2,4,9),true,(62823/500000)⟩⟩,
   .regular ⟨.polynomial 8,[214, 209, 213, 11, 3],⟨areaIndex (2,5,7),true,(69579/500000)⟩⟩, .regular ⟨.polynomial 38,[138, 197, 7, 3, 184],⟨areaIndex (2,5,8),true,(71773/500000)⟩⟩,
   .regular ⟨.polynomial 39,[216, 204, 0, 208, 138],⟨areaIndex (4,5,8),true,(47827/500000)⟩⟩, .regular ⟨.polynomial 18,[228, 2, 38, 111, 226, 217, 139],⟨areaIndex (1,4,7),true,(15667/100000)⟩⟩,
   .regular ⟨.polynomial 43,[140, 182, 6],⟨areaIndex (3,5,9),false,(23091/31250)⟩⟩, .regular ⟨.polynomial 46,[2, 12, 203],⟨areaIndex (4,5,7),true,(374791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[149, 219, 2, 109, 247, 143, 241],⟨areaIndex (0,5,7),true,(228659/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[184, 1, 6, 220, 222, 210, 8],⟨areaIndex (3,7,9),true,(8351/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(8351/62500)⟩, ⟨areaIndex (0,5,7),true,(228659/500000)⟩, ⟨areaIndex (4,5,7),true,(374791/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(23091/31250)⟩, ⟨areaIndex (1,4,7),true,(15667/100000)⟩, ⟨areaIndex (4,5,8),true,(47827/500000)⟩,
   ⟨areaIndex (2,5,8),true,(71773/500000)⟩, ⟨areaIndex (2,5,7),true,(69579/500000)⟩, ⟨areaIndex (2,4,9),true,(62823/500000)⟩,
   ⟨areaIndex (3,5,9),true,(475267/1000000)⟩, ⟨areaIndex (2,5,9),true,(81289/250000)⟩, ⟨areaIndex (2,4,8),false,(311723/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[185, 5, 6, 220, 145, 243],⟨areaIndex (0,5,8),true,(94829/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[186, 6, 7, 221, 224, 212, 10],⟨areaIndex (3,8,9),true,(3617/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[13, 17, 219, 223, 224, 8],⟨areaIndex (2,5,7),true,(139159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[6, 207, 1, 213, 228, 188, 11],⟨areaIndex (2,4,8),false,(623443/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[235, 101, 4],⟨areaIndex (1,3,9),true,(323983/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 221, 210],⟨areaIndex (2,5,9),true,(325159/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[253, 3, 151, 227, 191],⟨areaIndex (0,2,7),true,(99617/500000)⟩⟩, .regular ⟨.polynomial 8,[229, 224, 228, 13, 3],⟨areaIndex (2,5,7),true,(3479/25000)⟩⟩,
   .regular ⟨.polynomial 38,[153, 212, 7, 2, 199],⟨areaIndex (2,5,8),true,(143549/1000000)⟩⟩, .regular ⟨.polynomial 28,[1, 225, 214],⟨areaIndex (2,5,9),true,(8129/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[195, 15, 1, 230, 155, 253],⟨areaIndex (0,5,8),true,(189661/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(189661/1000000)⟩, ⟨areaIndex (2,5,9),true,(8129/25000)⟩, ⟨areaIndex (2,5,8),true,(143549/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(3479/25000)⟩, ⟨areaIndex (0,2,7),true,(99617/500000)⟩, ⟨areaIndex (2,5,9),true,(325159/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(323983/1000000)⟩, ⟨areaIndex (2,4,8),false,(623443/1000000)⟩, ⟨areaIndex (2,5,7),true,(139159/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3617/12500)⟩, ⟨areaIndex (0,5,8),true,(94829/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(370039/1000000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),false,(83649/500000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(99617/500000)⟩,
   ⟨areaIndex (0,3,7),true,(96923/500000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),false,(83649/500000)⟩, ⟨areaIndex (0,5,7),true,(228659/500000)⟩,
   ⟨areaIndex (0,5,8),true,(189661/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(323983/1000000)⟩, ⟨areaIndex (1,4,7),true,(15667/100000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(296849/1000000)⟩, ⟨areaIndex (2,5,8),true,(143549/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(8129/25000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(374859/1000000)⟩, ⟨areaIndex (4,5,7),true,(374791/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllppStage0
