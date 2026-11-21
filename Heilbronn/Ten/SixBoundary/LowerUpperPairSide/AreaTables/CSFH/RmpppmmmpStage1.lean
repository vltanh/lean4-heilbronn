module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30819/250000),(451573/1000000)), ((26519/250000),(261101/500000)), ((37931/100000),(429681/500000)), ((208071/500000),(778571/1000000)), ((37931/100000),(383353/500000)), ((671703/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((47231/100000),(898323/1000000)), ((44677/250000),(652323/1000000)), ((168281/1000000),(5793/10000)), ((616553/1000000),(907/1000)), ((147957/200000),(1)), ((61669/500000),(505607/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(262118576033/500000000000)⟩, ⟨areaIndex (2,4,9),false,(62069/100000)⟩, ⟨areaIndex (2,3,5),false,(91600976601/100000000000)⟩,
   ⟨areaIndex (2,3,4),false,(62069/100000)⟩, ⟨areaIndex (1,3,5),false,(244127924349/250000000000)⟩, ⟨areaIndex (1,3,4),false,(195054964193/250000000000)⟩,
   ⟨areaIndex (0,5,9),false,(219181/250000)⟩, ⟨areaIndex (0,4,9),false,(43835024139/50000000000)⟩, ⟨areaIndex (0,4,5),false,(84023693893/125000000000)⟩,
   ⟨areaIndex (0,3,9),false,(655233/1000000)⟩, ⟨areaIndex (0,3,5),false,(219181/250000)⟩, ⟨areaIndex (0,3,4),false,(38281849877/50000000000)⟩,
   ⟨areaIndex (0,2,9),false,(124501941577/250000000000)⟩, ⟨areaIndex (0,2,3),false,(183145663819/250000000000)⟩, ⟨areaIndex (0,1,3),false,(155583002399/250000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(37931/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(226041793959/500000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(144804048751/500000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(269124267339/500000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(1039696003/10000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(22013/100000)⟩, ⟨areaIndex (0,3,4),true,(74428917853/250000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(37931/100000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(17469899323/125000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (262118576033/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (62069/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (91600976601/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (62069/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (244127924349/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (195054964193/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (219181/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (43835024139/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (84023693893/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (655233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (219181/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (38281849877/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (124501941577/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (183145663819/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (155583002399/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (37931/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (226041793959/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (144804048751/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (269124267339/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (1039696003/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (22013/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (74428917853/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (37931/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (17469899323/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 1 3 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 7 0 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms24 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((1),[(0,3,9),(0,5,9)]), ((1156/625),[(0,3,9)]), ((1156/625),[(3,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation26 : Relation := .fan (0,1,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 7 2 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 3 0 2 4 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 7 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 8 0 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 8 0 3 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 8 0 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,4,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (4,5,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1156/625),[(0,5,9)]), ((1156/625),[(0,3,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .fan (3,4,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 3 5 1 2 4 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 5 8 0 2 3 4

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (3,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 7 0 4 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 7 0 3 4 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 3 7 0 4 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,4,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .six 1 3 0 2 5 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[40, 38, 16],⟨areaIndex (0,5,9),true,(289969/1000000)⟩⟩, .regular ⟨.polynomial 1,[54, 27, 49, 37, 13],⟨areaIndex (1,2,4),true,(24587/200000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 29, 50, 32, 5],⟨areaIndex (0,2,7),true,(24659/250000)⟩⟩, .regular ⟨.polynomial 3,[48, 37, 47, 38, 17],⟨areaIndex (3,5,7),true,(11333/100000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 26, 47, 28, 15],⟨areaIndex (3,5,9),true,(64203/500000)⟩⟩, .regular ⟨.polynomial 5,[53, 23, 46, 33, 13],⟨areaIndex (2,4,8),true,(104957/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 24, 39, 27, 6],⟨areaIndex (1,5,8),true,(73431/500000)⟩⟩, .regular ⟨.polynomial 7,[38, 25, 35, 28, 7],⟨areaIndex (2,5,8),true,(147489/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 42, 27, 45, 35, 43, 13],⟨areaIndex (2,5,7),true,(71313/500000)⟩⟩, .regular ⟨.polynomial 9,[61, 36, 43, 57, 53, 7, 12],⟨areaIndex (0,1,7),true,(1829/15625)⟩⟩,
   .regular ⟨.polynomial 10,[26, 58, 48, 38, 9, 37, 11],⟨areaIndex (0,5,7),true,(157113/1000000)⟩⟩, .regular ⟨.polynomial 11,[46, 38, 7, 9, 45, 39, 14],⟨areaIndex (1,5,7),true,(159927/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(159927/1000000)⟩, ⟨areaIndex (0,5,7),true,(157113/1000000)⟩, ⟨areaIndex (0,1,7),true,(1829/15625)⟩,
   ⟨areaIndex (2,5,7),true,(71313/500000)⟩, ⟨areaIndex (2,5,8),true,(147489/1000000)⟩, ⟨areaIndex (1,5,8),true,(73431/500000)⟩,
   ⟨areaIndex (2,4,8),true,(104957/1000000)⟩, ⟨areaIndex (3,5,9),true,(64203/500000)⟩, ⟨areaIndex (3,5,7),true,(11333/100000)⟩,
   ⟨areaIndex (0,2,7),true,(24659/250000)⟩, ⟨areaIndex (1,2,4),true,(24587/200000)⟩, ⟨areaIndex (0,5,9),true,(289969/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 28, 34, 1, 55, 31, 19],⟨areaIndex (3,5,7),true,(34259/250000)⟩⟩, .regular ⟨.polynomial 13,[45, 29, 37, 38, 41, 33, 15],⟨areaIndex (4,7,9),true,(47581/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 58, 48],⟨areaIndex (0,1,3),true,(18941/62500)⟩⟩, .regular ⟨.polynomial 15,[12, 59, 45],⟨areaIndex (0,2,3),true,(71159/250000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 54, 32],⟨areaIndex (0,5,9),true,(343113/1000000)⟩⟩, .regular ⟨.polynomial 17,[44, 42, 3],⟨areaIndex (2,4,9),true,(140581/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 43, 34],⟨areaIndex (2,5,9),true,(164313/500000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (0,3,4),false,(43559/62500)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(359419/500000)⟩⟩, .regular ⟨.polynomial 21,[38],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(335687/500000)⟩⟩, .regular ⟨.polynomial 22,[65],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(335687/500000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(359419/500000)⟩, ⟨areaIndex (0,3,4),false,(43559/62500)⟩, ⟨areaIndex (2,5,9),true,(164313/500000)⟩,
   ⟨areaIndex (2,4,9),true,(140581/500000)⟩, ⟨areaIndex (0,5,9),true,(343113/1000000)⟩, ⟨areaIndex (0,2,3),true,(71159/250000)⟩,
   ⟨areaIndex (0,1,3),true,(18941/62500)⟩, ⟨areaIndex (4,7,9),true,(47581/500000)⟩, ⟨areaIndex (3,5,7),true,(34259/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[48],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[39, 59, 69, 15, 64, 18, 46],⟨areaIndex (5,7,8),true,(101049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[39, 56, 70, 23, 68, 54, 50],⟨areaIndex (4,5,7),true,(145867/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[40, 57, 71, 24, 68, 21, 50],⟨areaIndex (4,7,8),true,(94517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[36, 46, 67, 69, 12, 60, 59],⟨areaIndex (2,3,8),true,(151863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[37, 47, 68, 70, 72, 51, 24],⟨areaIndex (3,8,9),true,(7727/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[36, 46, 68, 19, 76, 54, 52],⟨areaIndex (3,4,7),true,(26889/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[35, 18, 19, 65, 67, 60, 12],⟨areaIndex (2,7,9),true,(1443/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[35, 1, 59, 62, 16, 80],⟨areaIndex (0,2,7),true,(99481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 20, 24, 63, 86, 18, 83],⟨areaIndex (0,1,7),true,(16819/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[35, 20, 2, 61, 10, 76, 17],⟨areaIndex (0,5,7),true,(144303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[36, 21, 3, 62, 14, 12],⟨areaIndex (4,5,7),false,(578033/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(578033/1000000)⟩, ⟨areaIndex (0,5,7),true,(144303/500000)⟩, ⟨areaIndex (0,1,7),true,(16819/125000)⟩,
   ⟨areaIndex (0,2,7),true,(99481/1000000)⟩, ⟨areaIndex (2,7,9),true,(1443/12500)⟩, ⟨areaIndex (3,4,7),true,(26889/200000)⟩,
   ⟨areaIndex (3,8,9),true,(7727/62500)⟩, ⟨areaIndex (2,3,8),true,(151863/500000)⟩, ⟨areaIndex (4,7,8),true,(94517/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(145867/500000)⟩, ⟨areaIndex (5,7,8),true,(101049/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[14, 52, 4, 27, 68, 60, 58],⟨areaIndex (3,4,7),true,(36693/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[15, 53, 5, 28, 8, 58, 7],⟨areaIndex (3,7,8),true,(789/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[38, 56, 59, 61, 23, 89, 88],⟨areaIndex (0,1,8),true,(138559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[39, 57, 60, 62, 42, 14],⟨areaIndex (2,3,8),false,(5753/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 14, 12, 58, 82, 5],⟨areaIndex (0,5,8),true,(95207/1000000)⟩⟩, .support 24 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [26, 46] ⟨areaIndex (0,1,4),true,(175217/1000000)⟩,
   .support 25 ⟨areaIndex (0,3,9), areaIndex (0,5,9), areaIndex (3,5,9), (1156/625)⟩ [85, 48] ⟨areaIndex (3,5,9),true,(146751/1000000)⟩, .regular ⟨.polynomial 26,[9, 87, 77],⟨areaIndex (0,1,3),true,(40069/125000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 88, 74],⟨areaIndex (0,2,3),true,(285481/1000000)⟩⟩, .regular ⟨.polynomial 28,[86, 4, 63],⟨areaIndex (0,4,5),true,(281207/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 84, 62],⟨areaIndex (0,5,9),true,(237303/500000)⟩⟩, .regular ⟨.polynomial 29,[77, 74, 10],⟨areaIndex (2,3,4),true,(83193/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(83193/250000)⟩, ⟨areaIndex (0,5,9),true,(237303/500000)⟩, ⟨areaIndex (0,4,5),true,(281207/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(285481/1000000)⟩, ⟨areaIndex (0,1,3),true,(40069/125000)⟩, ⟨areaIndex (3,5,9),true,(146751/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(175217/1000000)⟩, ⟨areaIndex (0,5,8),true,(95207/1000000)⟩, ⟨areaIndex (2,3,8),false,(5753/10000)⟩,
   ⟨areaIndex (0,1,8),true,(138559/1000000)⟩, ⟨areaIndex (3,7,8),true,(789/6250)⟩, ⟨areaIndex (3,4,7),true,(36693/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[75, 16, 34],⟨areaIndex (2,4,9),true,(151801/500000)⟩⟩, .regular ⟨.polynomial 31,[40, 17, 65],⟨areaIndex (2,5,9),true,(175533/500000)⟩⟩,
   .regular ⟨.polynomial 1,[103, 1, 98, 86, 62],⟨areaIndex (1,2,4),true,(127529/1000000)⟩⟩, .regular ⟨.polynomial 32,[104, 1, 27, 87, 63],⟨areaIndex (1,2,5),true,(117661/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 79, 100, 82, 55],⟨areaIndex (0,2,7),true,(99607/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 68, 6, 71, 30],⟨areaIndex (0,5,8),true,(13087/125000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 19, 78, 1, 82, 98, 29],⟨areaIndex (0,4,7),true,(110337/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 8, 79, 102, 83, 98, 30],⟨areaIndex (0,4,9),true,(401817/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[104, 90, 83, 12, 1, 93, 61],⟨areaIndex (0,2,7),true,(4389/40000)⟩⟩, .regular ⟨.polynomial 8,[85, 91, 30, 94, 84, 92, 62],⟨areaIndex (2,5,7),true,(9009/62500)⟩⟩,
   .regular ⟨.polynomial 37,[95, 31, 93, 85, 6, 21, 33],⟨areaIndex (1,4,7),true,(131009/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 77, 90, 100, 35, 82, 69],⟨areaIndex (2,4,8),true,(107833/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(107833/1000000)⟩, ⟨areaIndex (1,4,7),true,(131009/1000000)⟩, ⟨areaIndex (2,5,7),true,(9009/62500)⟩,
   ⟨areaIndex (0,2,7),true,(4389/40000)⟩, ⟨areaIndex (0,4,9),true,(401817/1000000)⟩, ⟨areaIndex (0,4,7),true,(110337/500000)⟩,
   ⟨areaIndex (0,5,8),true,(13087/125000)⟩, ⟨areaIndex (0,2,7),true,(99607/1000000)⟩, ⟨areaIndex (1,2,5),true,(117661/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(127529/1000000)⟩, ⟨areaIndex (2,5,9),true,(175533/500000)⟩, ⟨areaIndex (2,4,9),true,(151801/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[17, 101, 13, 83, 103, 78, 70],⟨areaIndex (4,8,9),true,(47753/500000)⟩⟩, .regular ⟨.polynomial 12,[107, 77, 83, 26, 104, 34, 68],⟨areaIndex (3,5,7),true,(155037/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[84, 8, 6, 83, 105, 80, 42],⟨areaIndex (5,8,9),true,(52409/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 79, 87, 31, 91, 83, 38],⟨areaIndex (4,7,9),true,(3413/25000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 108, 94],⟨areaIndex (0,2,3),true,(11829/40000)⟩⟩, .regular ⟨.polynomial 41,[106, 11, 83],⟨areaIndex (0,4,5),true,(36337/125000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 104, 2],⟨areaIndex (0,4,9),true,(225097/500000)⟩⟩, .regular ⟨.polynomial 17,[94, 35, 3],⟨areaIndex (2,4,9),true,(1078/3125)⟩⟩,
   .regular ⟨.polynomial 18,[10, 36, 84],⟨areaIndex (2,5,9),true,(44073/125000)⟩⟩, .regular ⟨.polynomial 43,[87, 8, 6],⟨areaIndex (4,5,9),true,(73331/250000)⟩⟩,
   .regular ⟨.polynomial 19,[26],⟨areaIndex (0,3,4),false,(84931/125000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(2047/3125)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(2047/3125)⟩, ⟨areaIndex (0,3,4),false,(84931/125000)⟩, ⟨areaIndex (4,5,9),true,(73331/250000)⟩,
   ⟨areaIndex (2,5,9),true,(44073/125000)⟩, ⟨areaIndex (2,4,9),true,(1078/3125)⟩, ⟨areaIndex (0,4,9),true,(225097/500000)⟩,
   ⟨areaIndex (0,4,5),true,(36337/125000)⟩, ⟨areaIndex (0,2,3),true,(11829/40000)⟩, ⟨areaIndex (4,7,9),true,(3413/25000)⟩,
   ⟨areaIndex (5,8,9),true,(52409/500000)⟩, ⟨areaIndex (3,5,7),true,(155037/1000000)⟩, ⟨areaIndex (4,8,9),true,(47753/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(176669/250000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(80927/125000)⟩⟩,
   .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(36337/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[88, 105, 119, 18, 9, 103, 99],⟨areaIndex (4,5,7),true,(146609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[84, 94, 22, 117, 11, 28, 107],⟨areaIndex (2,3,8),true,(40391/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[85, 95, 23, 118, 20, 104, 19],⟨areaIndex (2,7,8),true,(102389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[86, 96, 24, 119, 121, 100, 35],⟨areaIndex (3,8,9),true,(12617/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[87, 97, 25, 120, 12, 9],⟨areaIndex (4,8,9),true,(25717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[87, 16, 118, 25, 133, 29, 116],⟨areaIndex (1,2,7),true,(48331/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[86, 44, 22, 115, 117, 110, 13],⟨areaIndex (2,7,9),true,(15379/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[42, 44, 4, 112, 135, 38, 43],⟨areaIndex (0,1,7),true,(140863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[11, 101, 75, 23, 35, 107],⟨areaIndex (3,4,8),true,(46587/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(46587/500000)⟩, ⟨areaIndex (0,1,7),true,(140863/1000000)⟩, ⟨areaIndex (2,7,9),true,(15379/125000)⟩,
   ⟨areaIndex (1,2,7),true,(48331/500000)⟩, ⟨areaIndex (4,8,9),true,(25717/250000)⟩, ⟨areaIndex (3,8,9),true,(12617/100000)⟩,
   ⟨areaIndex (2,7,8),true,(102389/1000000)⟩, ⟨areaIndex (2,3,8),true,(40391/125000)⟩, ⟨areaIndex (4,5,7),true,(146609/500000)⟩,
   ⟨areaIndex (0,2,5),true,(36337/125000)⟩, ⟨areaIndex (4,5,9),false,(80927/125000)⟩, ⟨areaIndex (2,5,9),false,(176669/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[85, 20, 2, 111, 9, 18, 37],⟨areaIndex (0,5,7),true,(318251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[12, 101, 3, 27, 37, 109, 107],⟨areaIndex (3,4,7),true,(156937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[13, 102, 4, 28, 9, 107, 7],⟨areaIndex (3,7,8),true,(130051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[87, 105, 108, 3, 43, 45, 137],⟨areaIndex (0,1,8),true,(147953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[14, 25, 8, 106, 22, 41],⟨areaIndex (0,5,8),true,(2881/25000)⟩⟩, .support 24 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [45, 94] ⟨areaIndex (0,1,4),true,(185333/1000000)⟩,
   .support 44 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [43, 99] ⟨areaIndex (0,3,5),true,(306473/1000000)⟩, .regular ⟨.polynomial 26,[8, 135, 125],⟨areaIndex (0,1,3),true,(326863/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[133, 3, 110],⟨areaIndex (0,4,5),true,(7531/25000)⟩⟩, .regular ⟨.polynomial 0,[8, 131, 109],⟨areaIndex (0,5,9),true,(504251/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[124, 121, 8],⟨areaIndex (2,3,4),true,(342937/1000000)⟩⟩, .regular ⟨.polynomial 30,[122, 13, 31],⟨areaIndex (2,4,9),true,(44069/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(44069/125000)⟩, ⟨areaIndex (2,3,4),true,(342937/1000000)⟩, ⟨areaIndex (0,5,9),true,(504251/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(7531/25000)⟩, ⟨areaIndex (0,1,3),true,(326863/1000000)⟩, ⟨areaIndex (0,3,5),true,(306473/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(185333/1000000)⟩, ⟨areaIndex (0,5,8),true,(2881/25000)⟩, ⟨areaIndex (0,1,8),true,(147953/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(130051/1000000)⟩, ⟨areaIndex (3,4,7),true,(156937/1000000)⟩, ⟨areaIndex (0,5,7),true,(318251/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 45,[12, 117, 114],⟨areaIndex (3,4,5),true,(139587/500000)⟩⟩, .regular ⟨.polynomial 46,[115, 17, 34],⟨areaIndex (4,5,9),true,(150343/500000)⟩⟩,
   .regular ⟨.polynomial 1,[151, 2, 146, 134, 110],⟨areaIndex (1,2,4),true,(13667/100000)⟩⟩, .regular ⟨.polynomial 4,[8, 121, 142, 2, 28],⟨areaIndex (3,5,9),true,(31317/200000)⟩⟩,
   .regular ⟨.polynomial 47,[148, 3, 7, 5, 28],⟨areaIndex (0,3,4),true,(319369/1000000)⟩⟩, .regular ⟨.polynomial 48,[142, 3, 34, 119, 109],⟨areaIndex (4,8,9),true,(103887/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 120, 42, 5, 30],⟨areaIndex (3,4,8),true,(47323/500000)⟩⟩, .regular ⟨.polynomial 50,[28, 6, 10, 134, 31],⟨areaIndex (0,3,5),true,(331797/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 41, 10, 122, 30],⟨areaIndex (0,5,8),true,(60603/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 20, 8, 48, 133, 149, 80],⟨areaIndex (0,4,7),true,(48557/200000)⟩⟩,
   .regular ⟨.polynomial 36,[154, 140, 133, 14, 0, 143, 111],⟨areaIndex (0,2,7),true,(113113/1000000)⟩⟩, .regular ⟨.polynomial 8,[135, 141, 31, 144, 134, 142, 112],⟨areaIndex (2,5,7),true,(144321/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(144321/1000000)⟩, ⟨areaIndex (0,2,7),true,(113113/1000000)⟩, ⟨areaIndex (0,4,7),true,(48557/200000)⟩,
   ⟨areaIndex (0,5,8),true,(60603/500000)⟩, ⟨areaIndex (0,3,5),true,(331797/1000000)⟩, ⟨areaIndex (3,4,8),true,(47323/500000)⟩,
   ⟨areaIndex (4,8,9),true,(103887/1000000)⟩, ⟨areaIndex (0,3,4),true,(319369/1000000)⟩, ⟨areaIndex (3,5,9),true,(31317/200000)⟩,
   ⟨areaIndex (1,2,4),true,(13667/100000)⟩, ⟨areaIndex (4,5,9),true,(150343/500000)⟩, ⟨areaIndex (3,4,5),true,(139587/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 51,[9, 46, 135, 143, 27, 11, 83],⟨areaIndex (1,4,7),true,(136243/1000000)⟩⟩, .regular ⟨.polynomial 38,[44, 127, 140, 150, 34, 6, 119],⟨areaIndex (2,4,8),true,(55353/500000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 126, 132, 25, 153, 34, 117],⟨areaIndex (3,5,7),true,(160951/1000000)⟩⟩, .regular ⟨.polynomial 52,[46, 129, 16, 6, 159, 132, 40],⟨areaIndex (2,5,8),true,(38393/250000)⟩⟩,
   .regular ⟨.polynomial 40,[134, 7, 45, 133, 155, 130, 41],⟨areaIndex (5,8,9),true,(116399/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 129, 16, 31, 141, 133, 88],⟨areaIndex (4,7,9),true,(140799/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 158, 144],⟨areaIndex (0,2,3),true,(299113/1000000)⟩⟩, .regular ⟨.polynomial 41,[156, 10, 133],⟨areaIndex (0,4,5),true,(153603/500000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 154, 2],⟨areaIndex (0,4,9),true,(59573/125000)⟩⟩, .regular ⟨.polynomial 17,[144, 35, 3],⟨areaIndex (2,4,9),true,(356831/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 36, 134],⟨areaIndex (2,5,9),true,(360353/1000000)⟩⟩, .regular ⟨.polynomial 53,[16, 140, 137],⟨areaIndex (3,4,5),true,(140323/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(140323/500000)⟩, ⟨areaIndex (2,5,9),true,(360353/1000000)⟩, ⟨areaIndex (2,4,9),true,(356831/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(59573/125000)⟩, ⟨areaIndex (0,4,5),true,(153603/500000)⟩, ⟨areaIndex (0,2,3),true,(299113/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(140799/1000000)⟩, ⟨areaIndex (5,8,9),true,(116399/1000000)⟩, ⟨areaIndex (2,5,8),true,(38393/250000)⟩,
   ⟨areaIndex (3,5,7),true,(160951/1000000)⟩, ⟨areaIndex (2,4,8),true,(55353/500000)⟩, ⟨areaIndex (1,4,7),true,(136243/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[138, 18, 7],⟨areaIndex (4,5,9),true,(156643/500000)⟩⟩, .regular ⟨.polynomial 19,[29],⟨areaIndex (0,3,4),false,(673137/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(643169/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(343357/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (4,5,9),false,(639647/1000000)⟩⟩, .regular ⟨.polynomial 22,[9],⟨areaIndex (0,2,5),true,(153603/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,5),false,(359677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[140, 157, 171, 20, 11, 155, 7],⟨areaIndex (4,5,7),true,(148271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[136, 146, 23, 169, 13, 33, 159],⟨areaIndex (2,3,8),true,(328179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[137, 147, 24, 170, 22, 156, 21],⟨areaIndex (2,7,8),true,(102883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[138, 148, 25, 171, 173, 152, 30],⟨areaIndex (3,8,9),true,(127531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[139, 149, 26, 172, 14, 10],⟨areaIndex (4,8,9),true,(109281/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(109281/1000000)⟩, ⟨areaIndex (3,8,9),true,(127531/1000000)⟩, ⟨areaIndex (2,7,8),true,(102883/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(328179/1000000)⟩, ⟨areaIndex (4,5,7),true,(148271/500000)⟩, ⟨areaIndex (2,3,5),false,(359677/500000)⟩,
   ⟨areaIndex (0,2,5),true,(153603/500000)⟩, ⟨areaIndex (4,5,9),false,(639647/1000000)⟩, ⟨areaIndex (2,5,9),false,(343357/500000)⟩,
   ⟨areaIndex (2,4,5),false,(643169/1000000)⟩, ⟨areaIndex (0,3,4),false,(673137/1000000)⟩, ⟨areaIndex (4,5,9),true,(156643/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[139, 18, 170, 26, 185, 33, 168],⟨areaIndex (1,2,7),true,(3051/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[138, 47, 24, 167, 169, 162, 15],⟨areaIndex (2,7,9),true,(124447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[94, 47, 4, 164, 187, 42, 46],⟨areaIndex (0,1,7),true,(28741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 153, 23, 25, 40, 15],⟨areaIndex (3,4,8),true,(97893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[137, 22, 2, 163, 10, 20, 42],⟨areaIndex (0,5,7),true,(336729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 153, 3, 29, 42, 17, 159],⟨areaIndex (3,4,7),true,(160853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 154, 4, 30, 9, 159, 7],⟨areaIndex (3,7,8),true,(66053/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[139, 157, 160, 3, 47, 49, 189],⟨areaIndex (0,1,8),true,(150867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[140, 158, 161, 4, 143, 13],⟨areaIndex (2,3,8),false,(287119/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 28, 9, 159, 25, 47],⟨areaIndex (0,5,8),true,(129217/1000000)⟩⟩,
   .support 24 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [50, 147] ⟨areaIndex (0,1,4),true,(188981/1000000)⟩, .regular ⟨.polynomial 26,[8, 187, 177],⟨areaIndex (0,1,3),true,(65941/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(65941/200000)⟩, ⟨areaIndex (0,1,4),true,(188981/1000000)⟩, ⟨areaIndex (0,5,8),true,(129217/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(287119/500000)⟩, ⟨areaIndex (0,1,8),true,(150867/1000000)⟩, ⟨areaIndex (3,7,8),true,(66053/500000)⟩,
   ⟨areaIndex (3,4,7),true,(160853/1000000)⟩, ⟨areaIndex (0,5,7),true,(336729/1000000)⟩, ⟨areaIndex (3,4,8),true,(97893/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(28741/200000)⟩, ⟨areaIndex (2,7,9),true,(124447/1000000)⟩, ⟨areaIndex (1,2,7),true,(3051/31250)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[185, 2, 162],⟨areaIndex (0,4,5),true,(315217/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 183, 161],⟨areaIndex (0,5,9),true,(522729/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[176, 173, 8],⟨areaIndex (2,3,4),true,(346853/1000000)⟩⟩, .regular ⟨.polynomial 30,[174, 13, 33],⟨areaIndex (2,4,9),true,(179123/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 169, 166],⟨areaIndex (3,4,5),true,(283893/1000000)⟩⟩, .regular ⟨.polynomial 46,[167, 17, 36],⟨areaIndex (4,5,9),true,(7967/25000)⟩⟩,
   .regular ⟨.polynomial 1,[203, 2, 198, 186, 162],⟨areaIndex (1,2,4),true,(68867/500000)⟩⟩, .regular ⟨.polynomial 4,[47, 173, 194, 2, 29],⟨areaIndex (3,5,9),true,(163507/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[200, 3, 7, 5, 29],⟨areaIndex (0,3,4),true,(168709/500000)⟩⟩, .regular ⟨.polynomial 48,[194, 3, 36, 171, 161],⟨areaIndex (4,8,9),true,(110027/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 172, 44, 5, 31],⟨areaIndex (3,4,8),true,(99019/1000000)⟩⟩, .regular ⟨.polynomial 50,[29, 6, 10, 186, 32],⟨areaIndex (0,3,5),true,(71433/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(71433/200000)⟩, ⟨areaIndex (3,4,8),true,(99019/1000000)⟩, ⟨areaIndex (4,8,9),true,(110027/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(168709/500000)⟩, ⟨areaIndex (3,5,9),true,(163507/1000000)⟩, ⟨areaIndex (1,2,4),true,(68867/500000)⟩,
   ⟨areaIndex (4,5,9),true,(7967/25000)⟩, ⟨areaIndex (3,4,5),true,(283893/1000000)⟩, ⟨areaIndex (2,4,9),true,(179123/500000)⟩,
   ⟨areaIndex (2,3,4),true,(346853/1000000)⟩, ⟨areaIndex (0,5,9),true,(522729/1000000)⟩, ⟨areaIndex (0,4,5),true,(315217/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[11, 43, 10, 174, 31],⟨areaIndex (0,5,8),true,(66681/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 20, 8, 50, 185, 201, 30],⟨areaIndex (0,4,7),true,(256039/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[206, 192, 185, 14, 0, 195, 163],⟨areaIndex (0,2,7),true,(115031/1000000)⟩⟩, .regular ⟨.polynomial 8,[187, 193, 31, 196, 186, 194, 164],⟨areaIndex (2,5,7),true,(144717/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 49, 187, 195, 27, 11, 33],⟨areaIndex (1,4,7),true,(138933/1000000)⟩⟩, .regular ⟨.polynomial 38,[46, 179, 192, 202, 35, 6, 171],⟨areaIndex (2,4,8),true,(5719/50000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 178, 184, 25, 205, 34, 169],⟨areaIndex (3,5,7),true,(41471/250000)⟩⟩, .regular ⟨.polynomial 52,[48, 181, 16, 6, 211, 184, 41],⟨areaIndex (2,5,8),true,(10153/62500)⟩⟩,
   .regular ⟨.polynomial 40,[186, 7, 47, 185, 207, 182, 42],⟨areaIndex (5,8,9),true,(24563/200000)⟩⟩, .regular ⟨.polynomial 13,[18, 181, 16, 31, 193, 185, 38],⟨areaIndex (4,7,9),true,(142993/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 210, 196],⟨areaIndex (0,2,3),true,(301031/1000000)⟩⟩, .regular ⟨.polynomial 41,[208, 10, 185],⟨areaIndex (0,4,5),true,(159681/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(159681/500000)⟩, ⟨areaIndex (0,2,3),true,(301031/1000000)⟩, ⟨areaIndex (4,7,9),true,(142993/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(24563/200000)⟩, ⟨areaIndex (2,5,8),true,(10153/62500)⟩, ⟨areaIndex (3,5,7),true,(41471/250000)⟩,
   ⟨areaIndex (2,4,8),true,(5719/50000)⟩, ⟨areaIndex (1,4,7),true,(138933/1000000)⟩, ⟨areaIndex (2,5,7),true,(144717/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(115031/1000000)⟩, ⟨areaIndex (0,4,7),true,(256039/1000000)⟩, ⟨areaIndex (0,5,8),true,(66681/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[10, 206, 2],⟨areaIndex (0,4,9),true,(7688/15625)⟩⟩, .regular ⟨.polynomial 17,[196, 35, 3],⟨areaIndex (2,4,9),true,(9011/25000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 36, 186],⟨areaIndex (2,5,9),true,(90541/250000)⟩⟩, .regular ⟨.polynomial 53,[16, 192, 189],⟨areaIndex (3,4,5),true,(285019/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[190, 18, 7],⟨areaIndex (4,5,9),true,(162921/500000)⟩⟩, .regular ⟨.polynomial 19,[29],⟨areaIndex (0,3,4),false,(134059/200000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(15989/25000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(337079/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (4,5,9),false,(159459/250000)⟩⟩, .regular ⟨.polynomial 22,[9],⟨areaIndex (0,2,5),true,(159681/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,5),false,(714981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[192, 209, 223, 20, 11, 207, 7],⟨areaIndex (4,5,7),true,(75337/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(75337/250000)⟩, ⟨areaIndex (2,3,5),false,(714981/1000000)⟩, ⟨areaIndex (0,2,5),true,(159681/500000)⟩,
   ⟨areaIndex (4,5,9),false,(159459/250000)⟩, ⟨areaIndex (2,5,9),false,(337079/500000)⟩, ⟨areaIndex (2,4,5),false,(15989/25000)⟩,
   ⟨areaIndex (0,3,4),false,(134059/200000)⟩, ⟨areaIndex (4,5,9),true,(162921/500000)⟩, ⟨areaIndex (3,4,5),true,(285019/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(90541/250000)⟩, ⟨areaIndex (2,4,9),true,(9011/25000)⟩, ⟨areaIndex (0,4,9),true,(7688/15625)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[188, 198, 23, 221, 13, 33, 211],⟨areaIndex (2,3,8),true,(16551/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[189, 199, 24, 222, 22, 208, 21],⟨areaIndex (2,7,8),true,(103203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[190, 200, 25, 223, 225, 204, 30],⟨areaIndex (3,8,9),true,(16061/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[191, 201, 26, 224, 14, 10],⟨areaIndex (4,8,9),true,(28289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[191, 18, 222, 26, 237, 33, 220],⟨areaIndex (1,2,7),true,(19549/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[190, 47, 24, 219, 221, 214, 15],⟨areaIndex (2,7,9),true,(62439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[45, 47, 4, 216, 239, 42, 46],⟨areaIndex (0,1,7),true,(9057/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 205, 23, 25, 40, 15],⟨areaIndex (3,4,8),true,(10141/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[189, 22, 2, 215, 10, 20, 42],⟨areaIndex (0,5,7),true,(349833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 205, 3, 29, 42, 17, 211],⟨areaIndex (3,4,7),true,(163587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 206, 4, 30, 9, 211, 7],⟨areaIndex (3,7,8),true,(33363/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[191, 209, 212, 3, 47, 48, 241],⟨areaIndex (0,1,8),true,(76009/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(76009/500000)⟩, ⟨areaIndex (3,7,8),true,(33363/250000)⟩, ⟨areaIndex (3,4,7),true,(163587/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(349833/1000000)⟩, ⟨areaIndex (3,4,8),true,(10141/100000)⟩, ⟨areaIndex (0,1,7),true,(9057/62500)⟩,
   ⟨areaIndex (2,7,9),true,(62439/500000)⟩, ⟨areaIndex (1,2,7),true,(19549/200000)⟩, ⟨areaIndex (4,8,9),true,(28289/250000)⟩,
   ⟨areaIndex (3,8,9),true,(16061/125000)⟩, ⟨areaIndex (2,7,8),true,(103203/1000000)⟩, ⟨areaIndex (2,3,8),true,(16551/50000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[192, 210, 213, 4, 195, 13],⟨areaIndex (2,3,8),false,(71427/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 28, 9, 211, 25, 47],⟨areaIndex (0,5,8),true,(137709/1000000)⟩⟩,
   .support 24 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [50, 199] ⟨areaIndex (0,1,4),true,(5957/31250)⟩, .regular ⟨.polynomial 26,[8, 239, 229],⟨areaIndex (0,1,3),true,(10341/31250)⟩⟩,
   .regular ⟨.polynomial 28,[237, 2, 214],⟨areaIndex (0,4,5),true,(323709/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 235, 213],⟨areaIndex (0,5,9),true,(535833/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[228, 225, 8],⟨areaIndex (2,3,4),true,(349587/1000000)⟩⟩, .regular ⟨.polynomial 30,[226, 13, 33],⟨areaIndex (2,4,9),true,(360871/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 221, 218],⟨areaIndex (3,4,5),true,(28741/100000)⟩⟩, .regular ⟨.polynomial 46,[219, 17, 36],⟨areaIndex (4,5,9),true,(328971/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[255, 2, 250, 238, 214],⟨areaIndex (1,2,4),true,(8639/62500)⟩⟩, .regular ⟨.polynomial 4,[47, 225, 246, 2, 29],⟨areaIndex (3,5,9),true,(5287/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(5287/31250)⟩, ⟨areaIndex (1,2,4),true,(8639/62500)⟩, ⟨areaIndex (4,5,9),true,(328971/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(28741/100000)⟩, ⟨areaIndex (2,4,9),true,(360871/1000000)⟩, ⟨areaIndex (2,3,4),true,(349587/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(535833/1000000)⟩, ⟨areaIndex (0,4,5),true,(323709/1000000)⟩, ⟨areaIndex (0,1,3),true,(10341/31250)⟩,
   ⟨areaIndex (0,1,4),true,(5957/31250)⟩, ⟨areaIndex (0,5,8),true,(137709/1000000)⟩, ⟨areaIndex (2,3,8),false,(71427/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 47,[252, 3, 7, 5, 29],⟨areaIndex (0,3,4),true,(173699/500000)⟩⟩, .regular ⟨.polynomial 48,[246, 3, 36, 223, 213],⟨areaIndex (4,8,9),true,(28397/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 224, 44, 5, 31],⟨areaIndex (3,4,8),true,(20447/200000)⟩⟩, .regular ⟨.polynomial 50,[29, 6, 10, 238, 32],⟨areaIndex (0,3,5),true,(23271/62500)⟩⟩,
   .regular ⟨.polynomial 33,[11, 43, 10, 226, 31],⟨areaIndex (0,5,8),true,(140457/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 20, 8, 50, 237, 253, 30],⟨areaIndex (0,4,7),true,(66657/250000)⟩⟩,
   .regular ⟨.polynomial 36,[258, 244, 237, 14, 0, 247, 215],⟨areaIndex (0,2,7),true,(116437/1000000)⟩⟩, .regular ⟨.polynomial 54,[14, 25, 9, 0, 13, 238, 218],⟨areaIndex (2,5,7),true,(146641/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 49, 239, 247, 27, 11, 33],⟨areaIndex (1,4,7),true,(141373/1000000)⟩⟩, .regular ⟨.polynomial 38,[46, 231, 244, 254, 35, 6, 223],⟨areaIndex (2,4,8),true,(14641/125000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 230, 236, 25, 257, 34, 221],⟨areaIndex (3,5,7),true,(84931/500000)⟩⟩, .regular ⟨.polynomial 52,[48, 233, 16, 6, 263, 236, 41],⟨areaIndex (2,5,8),true,(5239/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(5239/31250)⟩, ⟨areaIndex (3,5,7),true,(84931/500000)⟩, ⟨areaIndex (2,4,8),true,(14641/125000)⟩,
   ⟨areaIndex (1,4,7),true,(141373/1000000)⟩, ⟨areaIndex (2,5,7),true,(146641/1000000)⟩, ⟨areaIndex (0,2,7),true,(116437/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(66657/250000)⟩, ⟨areaIndex (0,5,8),true,(140457/1000000)⟩, ⟨areaIndex (0,3,5),true,(23271/62500)⟩,
   ⟨areaIndex (3,4,8),true,(20447/200000)⟩, ⟨areaIndex (4,8,9),true,(28397/250000)⟩, ⟨areaIndex (0,3,4),true,(173699/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[238, 7, 47, 237, 259, 234, 42],⟨areaIndex (5,8,9),true,(1976/15625)⟩⟩, .regular ⟨.polynomial 13,[18, 233, 16, 31, 245, 237, 38],⟨areaIndex (4,7,9),true,(9063/62500)⟩⟩,
   .regular ⟨.polynomial 15,[7, 262, 248],⟨areaIndex (0,2,3),true,(302437/1000000)⟩⟩, .regular ⟨.polynomial 41,[260, 10, 237],⟨areaIndex (0,4,5),true,(326457/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 258, 2],⟨areaIndex (0,4,9),true,(126159/250000)⟩⟩, .regular ⟨.polynomial 17,[248, 35, 3],⟨areaIndex (2,4,9),true,(181443/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 36, 238],⟨areaIndex (2,5,9),true,(364519/1000000)⟩⟩, .regular ⟨.polynomial 53,[16, 244, 241],⟨areaIndex (3,4,5),true,(57647/200000)⟩⟩,
   .regular ⟨.polynomial 43,[242, 18, 7],⟨areaIndex (4,5,9),true,(83263/250000)⟩⟩, .regular ⟨.polynomial 19,[29],⟨areaIndex (0,3,4),false,(20909/31250)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(318557/500000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,5,9),false,(166737/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(166737/250000)⟩, ⟨areaIndex (2,4,5),false,(318557/500000)⟩, ⟨areaIndex (0,3,4),false,(20909/31250)⟩,
   ⟨areaIndex (4,5,9),true,(83263/250000)⟩, ⟨areaIndex (3,4,5),true,(57647/200000)⟩, ⟨areaIndex (2,5,9),true,(364519/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(181443/500000)⟩, ⟨areaIndex (0,4,9),true,(126159/250000)⟩, ⟨areaIndex (0,4,5),true,(326457/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(302437/1000000)⟩, ⟨areaIndex (4,7,9),true,(9063/62500)⟩, ⟨areaIndex (5,8,9),true,(1976/15625)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[5],⟨areaIndex (4,5,9),false,(635481/1000000)⟩⟩, .regular ⟨.polynomial 22,[9],⟨areaIndex (0,2,5),true,(326457/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,5),false,(142353/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[239, 249, 22, 272, 12, 32, 262],⟨areaIndex (2,3,8),true,(332993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[240, 250, 23, 273, 21, 259, 20],⟨areaIndex (2,7,8),true,(6479/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[241, 251, 24, 274, 276, 255, 29],⟨areaIndex (3,8,9),true,(64637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[242, 252, 25, 275, 13, 9],⟨areaIndex (4,8,9),true,(115897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[242, 17, 273, 25, 288, 32, 271],⟨areaIndex (1,2,7),true,(97797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[241, 46, 23, 270, 272, 265, 14],⟨areaIndex (2,7,9),true,(125169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[44, 46, 4, 267, 290, 41, 45],⟨areaIndex (0,1,7),true,(72883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[11, 256, 22, 24, 39, 14],⟨areaIndex (3,4,8),true,(104019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[240, 21, 2, 266, 9, 19, 41],⟨areaIndex (0,5,7),true,(89457/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(89457/250000)⟩, ⟨areaIndex (3,4,8),true,(104019/1000000)⟩, ⟨areaIndex (0,1,7),true,(72883/500000)⟩,
   ⟨areaIndex (2,7,9),true,(125169/1000000)⟩, ⟨areaIndex (1,2,7),true,(97797/1000000)⟩, ⟨areaIndex (4,8,9),true,(115897/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(64637/500000)⟩, ⟨areaIndex (2,7,8),true,(6479/62500)⟩, ⟨areaIndex (2,3,8),true,(332993/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(142353/200000)⟩, ⟨areaIndex (0,2,5),true,(326457/1000000)⟩, ⟨areaIndex (4,5,9),false,(635481/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[12, 256, 3, 28, 41, 16, 262],⟨areaIndex (3,4,7),true,(165419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[13, 257, 4, 29, 9, 262, 7],⟨areaIndex (3,7,8),true,(3361/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[242, 260, 263, 3, 46, 47, 292],⟨areaIndex (0,1,8),true,(38131/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[243, 261, 264, 4, 246, 12],⟨areaIndex (2,3,8),false,(569341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[15, 27, 9, 262, 24, 46],⟨areaIndex (0,5,8),true,(143383/1000000)⟩⟩, .support 24 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [49, 250] ⟨areaIndex (0,1,4),true,(95661/500000)⟩,
   .regular ⟨.polynomial 26,[8, 290, 280],⟨areaIndex (0,1,3),true,(165883/500000)⟩⟩, .regular ⟨.polynomial 28,[288, 2, 265],⟨areaIndex (0,4,5),true,(329383/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 286, 264],⟨areaIndex (0,5,9),true,(135957/250000)⟩⟩, .regular ⟨.polynomial 29,[279, 276, 8],⟨areaIndex (2,3,4),true,(351419/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[277, 13, 32],⟨areaIndex (2,4,9),true,(363177/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 272, 269],⟨areaIndex (3,4,5),true,(290019/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(290019/1000000)⟩, ⟨areaIndex (2,4,9),true,(363177/1000000)⟩, ⟨areaIndex (2,3,4),true,(351419/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(135957/250000)⟩, ⟨areaIndex (0,4,5),true,(329383/1000000)⟩, ⟨areaIndex (0,1,3),true,(165883/500000)⟩,
   ⟨areaIndex (0,1,4),true,(95661/500000)⟩, ⟨areaIndex (0,5,8),true,(143383/1000000)⟩, ⟨areaIndex (2,3,8),false,(569341/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(38131/250000)⟩, ⟨areaIndex (3,7,8),true,(3361/25000)⟩, ⟨areaIndex (3,4,7),true,(165419/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 46,[270, 17, 35],⟨areaIndex (4,5,9),true,(335361/1000000)⟩⟩, .regular ⟨.polynomial 1,[306, 2, 301, 289, 265],⟨areaIndex (1,2,4),true,(27731/200000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 276, 297, 2, 28],⟨areaIndex (3,5,9),true,(86343/500000)⟩⟩, .regular ⟨.polynomial 48,[296, 2, 34, 273, 263],⟨areaIndex (4,8,9),true,(14527/125000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 274, 42, 4, 29],⟨areaIndex (3,4,8),true,(52307/500000)⟩⟩, .regular ⟨.polynomial 50,[27, 5, 9, 288, 30],⟨areaIndex (0,3,5),true,(382329/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 41, 9, 276, 29],⟨areaIndex (0,5,8),true,(29027/200000)⟩⟩, .regular ⟨.polynomial 34,[9, 19, 7, 48, 287, 303, 28],⟨areaIndex (0,4,7),true,(10947/40000)⟩⟩,
   .regular ⟨.polynomial 36,[308, 294, 287, 13, 0, 297, 265],⟨areaIndex (0,2,7),true,(117379/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 0, 13, 291, 3, 288, 35],⟨areaIndex (2,5,7),true,(74901/500000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 47, 289, 297, 26, 10, 31],⟨areaIndex (1,4,7),true,(71633/500000)⟩⟩, .regular ⟨.polynomial 56,[15, 283, 10, 307, 14, 22, 270],⟨areaIndex (3,5,7),true,(173127/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(173127/1000000)⟩, ⟨areaIndex (1,4,7),true,(71633/500000)⟩, ⟨areaIndex (2,5,7),true,(74901/500000)⟩,
   ⟨areaIndex (0,2,7),true,(117379/1000000)⟩, ⟨areaIndex (0,4,7),true,(10947/40000)⟩, ⟨areaIndex (0,5,8),true,(29027/200000)⟩,
   ⟨areaIndex (0,3,5),true,(382329/1000000)⟩, ⟨areaIndex (3,4,8),true,(52307/500000)⟩, ⟨areaIndex (4,8,9),true,(14527/125000)⟩,
   ⟨areaIndex (3,5,9),true,(86343/500000)⟩, ⟨areaIndex (1,2,4),true,(27731/200000)⟩, ⟨areaIndex (4,5,9),true,(335361/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[45, 282, 295, 305, 34, 7, 274],⟨areaIndex (2,4,8),true,(118991/1000000)⟩⟩, .regular ⟨.polynomial 52,[46, 283, 15, 6, 313, 286, 39],⟨areaIndex (2,5,8),true,(170987/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[288, 7, 45, 287, 309, 284, 40],⟨areaIndex (5,8,9),true,(64547/500000)⟩⟩, .regular ⟨.polynomial 13,[17, 283, 15, 30, 295, 287, 36],⟨areaIndex (4,7,9),true,(146479/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 312, 298],⟨areaIndex (0,2,3),true,(303379/1000000)⟩⟩, .regular ⟨.polynomial 41,[310, 10, 287],⟨areaIndex (0,4,5),true,(66227/200000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 308, 2],⟨areaIndex (0,4,9),true,(256577/500000)⟩⟩, .regular ⟨.polynomial 57,[6, 5, 289],⟨areaIndex (2,4,5),true,(191489/500000)⟩⟩,
   .regular ⟨.polynomial 17,[299, 35, 4],⟨areaIndex (2,4,9),true,(45581/125000)⟩⟩, .regular ⟨.polynomial 18,[11, 36, 289],⟨areaIndex (2,5,9),true,(367971/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 295, 292],⟨areaIndex (3,4,5),true,(145307/500000)⟩⟩, .regular ⟨.polynomial 43,[293, 19, 8],⟨areaIndex (4,5,9),true,(33831/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(33831/100000)⟩, ⟨areaIndex (3,4,5),true,(145307/500000)⟩, ⟨areaIndex (2,5,9),true,(367971/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(45581/125000)⟩, ⟨areaIndex (2,4,5),true,(191489/500000)⟩, ⟨areaIndex (0,4,9),true,(256577/500000)⟩,
   ⟨areaIndex (0,4,5),true,(66227/200000)⟩, ⟨areaIndex (0,2,3),true,(303379/1000000)⟩, ⟨areaIndex (4,7,9),true,(146479/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(64547/500000)⟩, ⟨areaIndex (2,5,8),true,(170987/1000000)⟩, ⟨areaIndex (2,4,8),true,(118991/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 19,[29],⟨areaIndex (0,3,4),false,(334117/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,9),false,(308511/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(79419/125000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,5,9),false,(66169/100000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (4,5,9),false,(632029/1000000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (0,2,5),true,(66227/200000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (2,3,5),false,(354693/500000)⟩⟩, .regular ⟨.polynomial 58,[11],⟨areaIndex (2,3,4),false,(308511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[292, 302, 25, 325, 15, 34, 315],⟨areaIndex (2,3,8),true,(13373/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[293, 303, 26, 326, 24, 312, 23],⟨areaIndex (2,7,8),true,(104231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[294, 304, 27, 327, 329, 308, 31],⟨areaIndex (3,8,9),true,(64879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[295, 305, 28, 328, 16, 11],⟨areaIndex (4,8,9),true,(117803/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(117803/1000000)⟩, ⟨areaIndex (3,8,9),true,(64879/500000)⟩, ⟨areaIndex (2,7,8),true,(104231/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(13373/40000)⟩, ⟨areaIndex (2,3,4),false,(308511/500000)⟩, ⟨areaIndex (2,3,5),false,(354693/500000)⟩,
   ⟨areaIndex (0,2,5),true,(66227/200000)⟩, ⟨areaIndex (4,5,9),false,(632029/1000000)⟩, ⟨areaIndex (2,5,9),false,(66169/100000)⟩,
   ⟨areaIndex (2,4,5),false,(79419/125000)⟩, ⟨areaIndex (2,4,9),false,(308511/500000)⟩, ⟨areaIndex (0,3,4),false,(334117/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[295, 20, 326, 28, 341, 34, 324],⟨areaIndex (1,2,7),true,(97843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[294, 48, 26, 323, 325, 318, 16],⟨areaIndex (2,7,9),true,(125379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[46, 48, 4, 320, 343, 43, 47],⟨areaIndex (0,1,7),true,(73217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 309, 25, 26, 41, 16],⟨areaIndex (3,4,8),true,(52933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[14, 24, 2, 319, 10, 22, 43],⟨areaIndex (0,5,7),true,(45399/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 309, 3, 31, 43, 18, 315],⟨areaIndex (3,4,7),true,(33353/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 310, 4, 32, 9, 315, 7],⟨areaIndex (3,7,8),true,(135239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[295, 313, 316, 3, 48, 49, 345],⟨areaIndex (0,1,8),true,(152799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[296, 314, 317, 4, 12, 13],⟨areaIndex (2,3,8),false,(141789/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 30, 9, 315, 27, 48],⟨areaIndex (0,5,8),true,(147657/1000000)⟩⟩,
   .support 24 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [51, 303] ⟨areaIndex (0,1,4),true,(23977/125000)⟩, .regular ⟨.polynomial 26,[8, 343, 333],⟨areaIndex (0,1,3),true,(166217/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(166217/500000)⟩, ⟨areaIndex (0,1,4),true,(23977/125000)⟩, ⟨areaIndex (0,5,8),true,(147657/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(141789/250000)⟩, ⟨areaIndex (0,1,8),true,(152799/1000000)⟩, ⟨areaIndex (3,7,8),true,(135239/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(33353/200000)⟩, ⟨areaIndex (0,5,7),true,(45399/125000)⟩, ⟨areaIndex (3,4,8),true,(52933/500000)⟩,
   ⟨areaIndex (0,1,7),true,(73217/500000)⟩, ⟨areaIndex (2,7,9),true,(125379/1000000)⟩, ⟨areaIndex (1,2,7),true,(97843/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 28,[341, 2, 318],⟨areaIndex (0,4,5),true,(333657/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 339, 317],⟨areaIndex (0,5,9),true,(68649/125000)⟩⟩,
   .regular ⟨.polynomial 29,[332, 329, 8],⟨areaIndex (2,3,4),true,(70553/200000)⟩⟩, .regular ⟨.polynomial 30,[330, 13, 35],⟨areaIndex (2,4,9),true,(182429/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 325, 322],⟨areaIndex (3,4,5),true,(145933/500000)⟩⟩, .regular ⟨.polynomial 46,[323, 17, 38],⟨areaIndex (4,5,9),true,(339897/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[359, 2, 354, 342, 318],⟨areaIndex (1,2,4),true,(17371/125000)⟩⟩, .regular ⟨.polynomial 4,[49, 329, 350, 2, 30],⟨areaIndex (3,5,9),true,(175069/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[349, 2, 37, 326, 316],⟨areaIndex (4,8,9),true,(59011/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 327, 44, 4, 30],⟨areaIndex (3,4,8),true,(106297/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 5, 9, 341, 31],⟨areaIndex (0,3,5),true,(48691/125000)⟩⟩, .regular ⟨.polynomial 33,[10, 44, 9, 329, 30],⟨areaIndex (0,5,8),true,(148961/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(148961/1000000)⟩, ⟨areaIndex (0,3,5),true,(48691/125000)⟩, ⟨areaIndex (3,4,8),true,(106297/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(59011/500000)⟩, ⟨areaIndex (3,5,9),true,(175069/1000000)⟩, ⟨areaIndex (1,2,4),true,(17371/125000)⟩,
   ⟨areaIndex (4,5,9),true,(339897/1000000)⟩, ⟨areaIndex (3,4,5),true,(145933/500000)⟩, ⟨areaIndex (2,4,9),true,(182429/500000)⟩,
   ⟨areaIndex (2,3,4),true,(70553/200000)⟩, ⟨areaIndex (0,5,9),true,(68649/125000)⟩, ⟨areaIndex (0,4,5),true,(333657/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 34,[9, 19, 7, 51, 40, 356, 29],⟨areaIndex (0,4,7),true,(27911/100000)⟩⟩, .regular ⟨.polynomial 36,[361, 347, 340, 13, 0, 350, 318],⟨areaIndex (0,2,7),true,(59053/500000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 0, 13, 344, 3, 341, 37],⟨areaIndex (2,5,7),true,(152233/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 51, 342, 350, 26, 10, 32],⟨areaIndex (1,4,7),true,(28947/200000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 336, 10, 360, 14, 22, 323],⟨areaIndex (3,5,7),true,(175917/1000000)⟩⟩, .regular ⟨.polynomial 38,[48, 335, 348, 358, 35, 7, 327],⟨areaIndex (2,4,8),true,(30071/250000)⟩⟩,
   .regular ⟨.polynomial 52,[49, 336, 15, 6, 366, 339, 41],⟨areaIndex (2,5,8),true,(173649/1000000)⟩⟩, .regular ⟨.polynomial 40,[341, 7, 48, 340, 362, 337, 42],⟨areaIndex (5,8,9),true,(130977/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 336, 15, 30, 48, 340, 37],⟨areaIndex (4,7,9),true,(3701/25000)⟩⟩, .regular ⟨.polynomial 15,[7, 365, 351],⟨areaIndex (0,2,3),true,(152053/500000)⟩⟩,
   .regular ⟨.polynomial 41,[363, 10, 340],⟨areaIndex (0,4,5),true,(334961/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 361, 2],⟨areaIndex (0,4,9),true,(10403/20000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(10403/20000)⟩, ⟨areaIndex (0,4,5),true,(334961/1000000)⟩, ⟨areaIndex (0,2,3),true,(152053/500000)⟩,
   ⟨areaIndex (4,7,9),true,(3701/25000)⟩, ⟨areaIndex (5,8,9),true,(130977/1000000)⟩, ⟨areaIndex (2,5,8),true,(173649/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(30071/250000)⟩, ⟨areaIndex (3,5,7),true,(175917/1000000)⟩, ⟨areaIndex (1,4,7),true,(28947/200000)⟩,
   ⟨areaIndex (2,5,7),true,(152233/1000000)⟩, ⟨areaIndex (0,2,7),true,(59053/500000)⟩, ⟨areaIndex (0,4,7),true,(27911/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 57,[6, 5, 342],⟨areaIndex (2,4,5),true,(386933/1000000)⟩⟩, .regular ⟨.polynomial 17,[352, 35, 4],⟨areaIndex (2,4,9),true,(366419/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 36, 342],⟨areaIndex (2,5,9),true,(92653/250000)⟩⟩, .regular ⟨.polynomial 53,[17, 348, 345],⟨areaIndex (3,4,5),true,(292297/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[346, 19, 8],⟨areaIndex (4,5,9),true,(341999/1000000)⟩⟩, .regular ⟨.polynomial 19,[29],⟨areaIndex (0,3,4),false,(333783/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,9),false,(613067/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(633581/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,5,9),false,(658001/1000000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (4,5,9),false,(157347/250000)⟩⟩,
   .regular ⟨.polynomial 22,[11],⟨areaIndex (0,2,5),true,(334961/1000000)⟩⟩, .regular ⟨.polynomial 23,[7],⟨areaIndex (2,3,5),false,(707703/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(707703/1000000)⟩, ⟨areaIndex (0,2,5),true,(334961/1000000)⟩, ⟨areaIndex (4,5,9),false,(157347/250000)⟩,
   ⟨areaIndex (2,5,9),false,(658001/1000000)⟩, ⟨areaIndex (2,4,5),false,(633581/1000000)⟩, ⟨areaIndex (2,4,9),false,(613067/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(333783/500000)⟩, ⟨areaIndex (4,5,9),true,(341999/1000000)⟩, ⟨areaIndex (3,4,5),true,(292297/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(92653/250000)⟩, ⟨areaIndex (2,4,9),true,(366419/1000000)⟩, ⟨areaIndex (2,4,5),true,(386933/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 58,[11],⟨areaIndex (2,3,4),false,(613067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[345, 355, 25, 378, 15, 34, 368],⟨areaIndex (2,3,8),true,(167681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[346, 356, 26, 379, 24, 365, 23],⟨areaIndex (2,7,8),true,(26167/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[347, 357, 27, 380, 382, 361, 31],⟨areaIndex (3,8,9),true,(16261/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[348, 358, 28, 381, 16, 11],⟨areaIndex (4,8,9),true,(119281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[348, 20, 379, 28, 394, 34, 377],⟨areaIndex (1,2,7),true,(24469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[347, 48, 26, 376, 378, 371, 16],⟨areaIndex (2,7,9),true,(12559/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[46, 48, 4, 373, 396, 43, 47],⟨areaIndex (0,1,7),true,(9187/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 362, 25, 26, 41, 16],⟨areaIndex (3,4,8),true,(13409/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[14, 24, 2, 372, 10, 22, 43],⟨areaIndex (0,5,7),true,(367459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 362, 3, 31, 43, 18, 368],⟨areaIndex (3,4,7),true,(167753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 363, 4, 32, 9, 368, 7],⟨areaIndex (3,7,8),true,(27167/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(27167/200000)⟩, ⟨areaIndex (3,4,7),true,(167753/1000000)⟩, ⟨areaIndex (0,5,7),true,(367459/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(13409/125000)⟩, ⟨areaIndex (0,1,7),true,(9187/62500)⟩, ⟨areaIndex (2,7,9),true,(12559/100000)⟩,
   ⟨areaIndex (1,2,7),true,(24469/250000)⟩, ⟨areaIndex (4,8,9),true,(119281/1000000)⟩, ⟨areaIndex (3,8,9),true,(16261/125000)⟩,
   ⟨areaIndex (2,7,8),true,(26167/250000)⟩, ⟨areaIndex (2,3,8),true,(167681/500000)⟩, ⟨areaIndex (2,3,4),false,(613067/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[348, 366, 369, 3, 48, 49, 398],⟨areaIndex (0,1,8),true,(30601/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[349, 367, 370, 4, 12, 13],⟨areaIndex (2,3,8),false,(70671/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 30, 9, 368, 27, 48],⟨areaIndex (0,5,8),true,(18857/125000)⟩⟩, .support 24 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [51, 356] ⟨areaIndex (0,1,4),true,(96101/500000)⟩,
   .regular ⟨.polynomial 26,[8, 396, 386],⟨areaIndex (0,1,3),true,(5203/15625)⟩⟩, .regular ⟨.polynomial 28,[394, 2, 371],⟨areaIndex (0,4,5),true,(42107/125000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 392, 370],⟨areaIndex (0,5,9),true,(553459/1000000)⟩⟩, .regular ⟨.polynomial 29,[385, 382, 8],⟨areaIndex (2,3,4),true,(353753/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[383, 13, 35],⟨areaIndex (2,4,9),true,(36663/100000)⟩⟩, .regular ⟨.polynomial 45,[12, 378, 375],⟨areaIndex (3,4,5),true,(36659/125000)⟩⟩,
   .regular ⟨.polynomial 46,[376, 17, 38],⟨areaIndex (4,5,9),true,(171629/500000)⟩⟩, .regular ⟨.polynomial 1,[412, 2, 407, 395, 371],⟨areaIndex (1,2,4),true,(139299/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(139299/1000000)⟩, ⟨areaIndex (4,5,9),true,(171629/500000)⟩, ⟨areaIndex (3,4,5),true,(36659/125000)⟩,
   ⟨areaIndex (2,4,9),true,(36663/100000)⟩, ⟨areaIndex (2,3,4),true,(353753/1000000)⟩, ⟨areaIndex (0,5,9),true,(553459/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(42107/125000)⟩, ⟨areaIndex (0,1,3),true,(5203/15625)⟩, ⟨areaIndex (0,1,4),true,(96101/500000)⟩,
   ⟨areaIndex (0,5,8),true,(18857/125000)⟩, ⟨areaIndex (2,3,8),false,(70671/125000)⟩, ⟨areaIndex (0,1,8),true,(30601/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 4,[49, 382, 403, 2, 30],⟨areaIndex (3,5,9),true,(88417/500000)⟩⟩, .regular ⟨.polynomial 48,[402, 2, 37, 379, 369],⟨areaIndex (4,8,9),true,(23891/200000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 380, 44, 4, 30],⟨areaIndex (3,4,8),true,(53801/500000)⟩⟩, .regular ⟨.polynomial 50,[28, 5, 9, 394, 31],⟨areaIndex (0,3,5),true,(197703/500000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 44, 9, 382, 30],⟨areaIndex (0,5,8),true,(3797/25000)⟩⟩, .regular ⟨.polynomial 34,[9, 19, 7, 51, 40, 409, 29],⟨areaIndex (0,4,7),true,(70867/250000)⟩⟩,
   .regular ⟨.polynomial 59,[31, 400, 51, 13, 20, 403, 370],⟨areaIndex (0,2,7),true,(14851/125000)⟩⟩, .regular ⟨.polynomial 55,[9, 0, 13, 397, 3, 394, 37],⟨areaIndex (2,5,7),true,(154207/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 51, 395, 403, 26, 10, 32],⟨areaIndex (1,4,7),true,(145917/1000000)⟩⟩, .regular ⟨.polynomial 56,[15, 389, 10, 413, 14, 22, 376],⟨areaIndex (3,5,7),true,(2782/15625)⟩⟩,
   .regular ⟨.polynomial 38,[48, 388, 401, 411, 35, 7, 380],⟨areaIndex (2,4,8),true,(30331/250000)⟩⟩, .regular ⟨.polynomial 52,[49, 389, 15, 6, 419, 392, 41],⟨areaIndex (2,5,8),true,(175691/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(175691/1000000)⟩, ⟨areaIndex (2,4,8),true,(30331/250000)⟩, ⟨areaIndex (3,5,7),true,(2782/15625)⟩,
   ⟨areaIndex (1,4,7),true,(145917/1000000)⟩, ⟨areaIndex (2,5,7),true,(154207/1000000)⟩, ⟨areaIndex (0,2,7),true,(14851/125000)⟩,
   ⟨areaIndex (0,4,7),true,(70867/250000)⟩, ⟨areaIndex (0,5,8),true,(3797/25000)⟩, ⟨areaIndex (0,3,5),true,(197703/500000)⟩,
   ⟨areaIndex (3,4,8),true,(53801/500000)⟩, ⟨areaIndex (4,8,9),true,(23891/200000)⟩, ⟨areaIndex (3,5,9),true,(88417/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 40,[394, 7, 48, 393, 415, 390, 42],⟨areaIndex (5,8,9),true,(132489/1000000)⟩⟩, .regular ⟨.polynomial 13,[17, 389, 15, 30, 48, 393, 37],⟨areaIndex (4,7,9),true,(74689/500000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 418, 404],⟨areaIndex (0,2,3),true,(38101/125000)⟩⟩, .regular ⟨.polynomial 41,[416, 10, 393],⟨areaIndex (0,4,5),true,(8447/25000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 414, 2],⟨areaIndex (0,4,9),true,(262923/500000)⟩⟩, .regular ⟨.polynomial 57,[6, 5, 395],⟨areaIndex (2,4,5),true,(78003/200000)⟩⟩,
   .regular ⟨.polynomial 17,[405, 35, 4],⟨areaIndex (2,4,9),true,(11499/31250)⟩⟩, .regular ⟨.polynomial 18,[11, 36, 395],⟨areaIndex (2,5,9),true,(372797/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 401, 398],⟨areaIndex (3,4,5),true,(146801/500000)⟩⟩, .regular ⟨.polynomial 43,[399, 19, 8],⟨areaIndex (4,5,9),true,(21559/62500)⟩⟩,
   .regular ⟨.polynomial 19,[29],⟨areaIndex (0,3,4),false,(10422/15625)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,9),false,(121997/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(121997/200000)⟩, ⟨areaIndex (0,3,4),false,(10422/15625)⟩, ⟨areaIndex (4,5,9),true,(21559/62500)⟩,
   ⟨areaIndex (3,4,5),true,(146801/500000)⟩, ⟨areaIndex (2,5,9),true,(372797/1000000)⟩, ⟨areaIndex (2,4,9),true,(11499/31250)⟩,
   ⟨areaIndex (2,4,5),true,(78003/200000)⟩, ⟨areaIndex (0,4,9),true,(262923/500000)⟩, ⟨areaIndex (0,4,5),true,(8447/25000)⟩,
   ⟨areaIndex (0,2,3),true,(38101/125000)⟩, ⟨areaIndex (4,7,9),true,(74689/500000)⟩, ⟨areaIndex (5,8,9),true,(132489/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(19751/31250)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,5,9),false,(40941/62500)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (4,5,9),false,(627203/1000000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (0,2,5),true,(8447/25000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (2,3,5),false,(353199/500000)⟩⟩, .regular ⟨.polynomial 58,[11],⟨areaIndex (2,3,4),false,(121997/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[398, 408, 25, 431, 15, 34, 421],⟨areaIndex (2,3,8),true,(336243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[399, 409, 26, 432, 24, 418, 23],⟨areaIndex (2,7,8),true,(52519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[400, 410, 27, 433, 435, 414, 31],⟨areaIndex (3,8,9),true,(32583/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[401, 411, 28, 434, 16, 11],⟨areaIndex (4,8,9),true,(120477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[401, 20, 432, 28, 447, 34, 430],⟨areaIndex (1,2,7),true,(97911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[400, 48, 26, 429, 431, 424, 16],⟨areaIndex (2,7,9),true,(5031/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(5031/40000)⟩, ⟨areaIndex (1,2,7),true,(97911/1000000)⟩, ⟨areaIndex (4,8,9),true,(120477/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(32583/250000)⟩, ⟨areaIndex (2,7,8),true,(52519/500000)⟩, ⟨areaIndex (2,3,8),true,(336243/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(121997/200000)⟩, ⟨areaIndex (2,3,5),false,(353199/500000)⟩, ⟨areaIndex (0,2,5),true,(8447/25000)⟩,
   ⟨areaIndex (4,5,9),false,(627203/1000000)⟩, ⟨areaIndex (2,5,9),false,(40941/62500)⟩, ⟨areaIndex (2,4,5),false,(19751/31250)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[46, 48, 4, 426, 449, 43, 47],⟨areaIndex (0,1,7),true,(147457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[12, 415, 25, 26, 41, 16],⟨areaIndex (3,4,8),true,(27103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[14, 24, 2, 425, 10, 22, 43],⟨areaIndex (0,5,7),true,(370747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[13, 415, 3, 31, 43, 18, 421],⟨areaIndex (3,4,7),true,(21067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[14, 416, 4, 32, 9, 421, 7],⟨areaIndex (3,7,8),true,(68161/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[401, 419, 422, 3, 48, 49, 451],⟨areaIndex (0,1,8),true,(153173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[402, 420, 423, 4, 12, 13],⟨areaIndex (2,3,8),false,(563979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 30, 9, 421, 27, 48],⟨areaIndex (0,5,8),true,(76719/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 448, 438],⟨areaIndex (0,1,3),true,(333457/1000000)⟩⟩, .regular ⟨.polynomial 28,[446, 1, 423],⟨areaIndex (0,4,5),true,(169719/500000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 444, 422],⟨areaIndex (0,5,9),true,(556747/1000000)⟩⟩, .regular ⟨.polynomial 29,[437, 434, 7],⟨areaIndex (2,3,4),true,(44317/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(44317/125000)⟩, ⟨areaIndex (0,5,9),true,(556747/1000000)⟩, ⟨areaIndex (0,4,5),true,(169719/500000)⟩,
   ⟨areaIndex (0,1,3),true,(333457/1000000)⟩, ⟨areaIndex (0,5,8),true,(76719/500000)⟩, ⟨areaIndex (2,3,8),false,(563979/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(153173/1000000)⟩, ⟨areaIndex (3,7,8),true,(68161/500000)⟩, ⟨areaIndex (3,4,7),true,(21067/125000)⟩,
   ⟨areaIndex (0,5,7),true,(370747/1000000)⟩, ⟨areaIndex (3,4,8),true,(27103/250000)⟩, ⟨areaIndex (0,1,7),true,(147457/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 30,[435, 12, 34],⟨areaIndex (2,4,9),true,(368153/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 430, 427],⟨areaIndex (3,4,5),true,(73603/250000)⟩⟩,
   .regular ⟨.polynomial 46,[428, 16, 37],⟨areaIndex (4,5,9),true,(172983/500000)⟩⟩, .regular ⟨.polynomial 1,[464, 2, 459, 447, 423],⟨areaIndex (1,2,4),true,(2181/15625)⟩⟩,
   .regular ⟨.polynomial 48,[453, 1, 35, 430, 420],⟨areaIndex (4,8,9),true,(60309/500000)⟩⟩, .regular ⟨.polynomial 49,[5, 431, 42, 3, 28],⟨areaIndex (3,4,8),true,(54341/500000)⟩⟩,
   .regular ⟨.polynomial 50,[26, 4, 8, 445, 29],⟨areaIndex (0,3,5),true,(80037/200000)⟩⟩, .regular ⟨.polynomial 33,[9, 42, 8, 433, 28],⟨areaIndex (0,5,8),true,(30851/200000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 17, 6, 49, 38, 460, 27],⟨areaIndex (0,4,7),true,(143469/500000)⟩⟩, .regular ⟨.polynomial 59,[29, 451, 49, 12, 18, 454, 421],⟨areaIndex (0,2,7),true,(24029/200000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 0, 12, 448, 3, 445, 35],⟨areaIndex (2,5,7),true,(31231/200000)⟩⟩, .regular ⟨.polynomial 51,[7, 49, 446, 454, 24, 9, 30],⟨areaIndex (1,4,7),true,(146851/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(146851/1000000)⟩, ⟨areaIndex (2,5,7),true,(31231/200000)⟩, ⟨areaIndex (0,2,7),true,(24029/200000)⟩,
   ⟨areaIndex (0,4,7),true,(143469/500000)⟩, ⟨areaIndex (0,5,8),true,(30851/200000)⟩, ⟨areaIndex (0,3,5),true,(80037/200000)⟩,
   ⟨areaIndex (3,4,8),true,(54341/500000)⟩, ⟨areaIndex (4,8,9),true,(60309/500000)⟩, ⟨areaIndex (1,2,4),true,(2181/15625)⟩,
   ⟨areaIndex (4,5,9),true,(172983/500000)⟩, ⟨areaIndex (3,4,5),true,(73603/250000)⟩, ⟨areaIndex (2,4,9),true,(368153/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 38,[45, 438, 451, 461, 32, 6, 430],⟨areaIndex (2,4,8),true,(122173/1000000)⟩⟩, .regular ⟨.polynomial 52,[46, 439, 13, 5, 469, 442, 38],⟨areaIndex (2,5,8),true,(177377/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[444, 6, 45, 443, 465, 440, 39],⟨areaIndex (5,8,9),true,(66863/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 439, 13, 27, 45, 443, 34],⟨areaIndex (4,7,9),true,(150443/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 468, 454],⟨areaIndex (0,2,3),true,(61229/200000)⟩⟩, .regular ⟨.polynomial 41,[466, 9, 443],⟨areaIndex (0,4,5),true,(68051/200000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 464, 2],⟨areaIndex (0,4,9),true,(530381/1000000)⟩⟩, .regular ⟨.polynomial 57,[6, 5, 445],⟨areaIndex (2,4,5),true,(7851/20000)⟩⟩,
   .regular ⟨.polynomial 17,[455, 32, 4],⟨areaIndex (2,4,9),true,(184609/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 33, 445],⟨areaIndex (2,5,9),true,(37493/100000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 451, 448],⟨areaIndex (3,4,5),true,(147341/500000)⟩⟩, .regular ⟨.polynomial 43,[449, 18, 8],⟨areaIndex (4,5,9),true,(21709/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(21709/62500)⟩, ⟨areaIndex (3,4,5),true,(147341/500000)⟩, ⟨areaIndex (2,5,9),true,(37493/100000)⟩,
   ⟨areaIndex (2,4,9),true,(184609/500000)⟩, ⟨areaIndex (2,4,5),true,(7851/20000)⟩, ⟨areaIndex (0,4,9),true,(530381/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(68051/200000)⟩, ⟨areaIndex (0,2,3),true,(61229/200000)⟩, ⟨areaIndex (4,7,9),true,(150443/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(66863/500000)⟩, ⟨areaIndex (2,5,8),true,(177377/1000000)⟩, ⟨areaIndex (2,4,8),true,(122173/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 19,[27],⟨areaIndex (0,3,4),false,(666543/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,9),false,(12149/20000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(315391/500000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,5,9),false,(40791/62500)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (4,5,9),false,(62507/100000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (0,2,5),true,(68051/200000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (2,3,5),false,(352659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[447, 457, 23, 480, 21, 466, 20],⟨areaIndex (2,7,8),true,(105493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[445, 40, 20, 474, 476, 469, 11],⟨areaIndex (2,7,9),true,(31481/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[38, 40, 1, 471, 494, 36, 39],⟨areaIndex (0,1,7),true,(1479/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[7, 460, 20, 21, 34, 11],⟨areaIndex (3,4,8),true,(54673/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[8, 461, 21, 22, 14, 11],⟨areaIndex (4,8,9),true,(121711/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(121711/1000000)⟩, ⟨areaIndex (3,4,8),true,(54673/500000)⟩, ⟨areaIndex (0,1,7),true,(1479/10000)⟩,
   ⟨areaIndex (2,7,9),true,(31481/250000)⟩, ⟨areaIndex (2,7,8),true,(105493/1000000)⟩, ⟨areaIndex (2,3,5),false,(352659/500000)⟩,
   ⟨areaIndex (0,2,5),true,(68051/200000)⟩, ⟨areaIndex (4,5,9),false,(62507/100000)⟩, ⟨areaIndex (2,5,9),false,(40791/62500)⟩,
   ⟨areaIndex (2,4,5),false,(315391/500000)⟩, ⟨areaIndex (2,4,9),false,(12149/20000)⟩, ⟨areaIndex (0,3,4),false,(666543/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[10, 20, 3, 471, 6, 18, 37],⟨areaIndex (0,5,7),true,(373399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[9, 461, 4, 26, 37, 14, 467],⟨areaIndex (3,4,7),true,(8459/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[9, 23, 2, 464, 20, 39],⟨areaIndex (0,5,8),true,(38907/250000)⟩⟩, .regular ⟨.polynomial 26,[5, 491, 481],⟨areaIndex (0,1,3),true,(3339/10000)⟩⟩,
   .regular ⟨.polynomial 28,[489, 1, 466],⟨areaIndex (0,4,5),true,(85407/250000)⟩⟩, .regular ⟨.polynomial 0,[4, 487, 465],⟨areaIndex (0,5,9),true,(559399/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[480, 477, 4],⟨areaIndex (2,3,4),true,(17759/50000)⟩⟩, .regular ⟨.polynomial 30,[478, 10, 27],⟨areaIndex (2,4,9),true,(369367/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 473, 470],⟨areaIndex (3,4,5),true,(147673/500000)⟩⟩, .regular ⟨.polynomial 46,[471, 9, 30],⟨areaIndex (4,5,9),true,(348437/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 472, 33, 1, 19],⟨areaIndex (3,4,8),true,(10957/100000)⟩⟩, .regular ⟨.polynomial 60,[34, 1, 3, 473, 20],⟨areaIndex (4,8,9),true,(24389/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(24389/200000)⟩, ⟨areaIndex (3,4,8),true,(10957/100000)⟩, ⟨areaIndex (4,5,9),true,(348437/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(147673/500000)⟩, ⟨areaIndex (2,4,9),true,(369367/1000000)⟩, ⟨areaIndex (2,3,4),true,(17759/50000)⟩,
   ⟨areaIndex (0,5,9),true,(559399/1000000)⟩, ⟨areaIndex (0,4,5),true,(85407/250000)⟩, ⟨areaIndex (0,1,3),true,(3339/10000)⟩,
   ⟨areaIndex (0,5,8),true,(38907/250000)⟩, ⟨areaIndex (3,4,7),true,(8459/50000)⟩, ⟨areaIndex (0,5,7),true,(373399/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 50,[18, 3, 7, 487, 21],⟨areaIndex (0,3,5),true,(1263/3125)⟩⟩, .regular ⟨.polynomial 33,[8, 34, 7, 475, 20],⟨areaIndex (0,5,8),true,(39079/250000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 492, 39, 10, 13, 495, 462],⟨areaIndex (0,2,7),true,(1517/12500)⟩⟩, .regular ⟨.polynomial 55,[6, 0, 10, 489, 2, 486, 26],⟨areaIndex (2,5,7),true,(157831/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[35, 478, 491, 501, 22, 5, 470],⟨areaIndex (2,4,8),true,(61477/500000)⟩⟩, .regular ⟨.polynomial 52,[36, 479, 10, 3, 509, 482, 28],⟨areaIndex (2,5,8),true,(89467/500000)⟩⟩,
   .regular ⟨.polynomial 40,[484, 4, 35, 483, 505, 480, 29],⟨areaIndex (5,8,9),true,(134739/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 479, 10, 22, 35, 483, 24],⟨areaIndex (4,7,9),true,(151321/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[505, 6, 482],⟨areaIndex (0,4,5),true,(85579/250000)⟩⟩, .regular ⟨.polynomial 57,[4, 3, 483],⟨areaIndex (2,4,5),true,(49361/125000)⟩⟩,
   .regular ⟨.polynomial 17,[493, 25, 2],⟨areaIndex (2,4,9),true,(74049/200000)⟩⟩, .regular ⟨.polynomial 18,[7, 26, 483],⟨areaIndex (2,5,9),true,(75351/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(75351/200000)⟩, ⟨areaIndex (2,4,9),true,(74049/200000)⟩, ⟨areaIndex (2,4,5),true,(49361/125000)⟩,
   ⟨areaIndex (0,4,5),true,(85579/250000)⟩, ⟨areaIndex (4,7,9),true,(151321/1000000)⟩, ⟨areaIndex (5,8,9),true,(134739/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(89467/500000)⟩, ⟨areaIndex (2,4,8),true,(61477/500000)⟩, ⟨areaIndex (2,5,7),true,(157831/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1517/12500)⟩, ⟨areaIndex (0,5,8),true,(39079/250000)⟩, ⟨areaIndex (0,3,5),true,(1263/3125)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 53,[13, 489, 486],⟨areaIndex (3,4,5),true,(29557/100000)⟩⟩, .regular ⟨.polynomial 43,[487, 13, 6],⟨areaIndex (4,5,9),true,(87421/250000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(125951/200000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(124649/200000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(85579/250000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,5),false,(70443/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[487, 504, 518, 15, 9, 8, 5],⟨areaIndex (4,5,7),true,(4908/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[4, 493, 13, 14, 8, 5],⟨areaIndex (4,8,9),true,(122949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[4, 13, 0, 494, 11, 26],⟨areaIndex (0,5,8),true,(78739/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(78739/500000)⟩, ⟨areaIndex (4,8,9),true,(122949/1000000)⟩, ⟨areaIndex (4,5,7),true,(4908/15625)⟩,
   ⟨areaIndex (2,3,5),false,(70443/100000)⟩, ⟨areaIndex (0,2,5),true,(85579/250000)⟩, ⟨areaIndex (4,5,9),false,(124649/200000)⟩,
   ⟨areaIndex (2,4,5),false,(125951/200000)⟩, ⟨areaIndex (4,5,9),true,(87421/250000)⟩, ⟨areaIndex (3,4,5),true,(29557/100000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(85579/250000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(85579/250000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(78739/500000)⟩, ⟨areaIndex (0,5,9),true,(559399/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(70443/100000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(125951/200000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(74049/200000)⟩, ⟨areaIndex (3,4,5),true,(29557/100000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(4908/15625)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmmmpStage1
