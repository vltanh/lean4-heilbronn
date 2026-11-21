module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(318567/500000)), ((21139/200000),(290301/500000)), ((493/1000),(881577/1000000)), ((83193/200000),(907/1000)), ((493/1000),(881577/1000000)), ((482729/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8811/31250),(788577/1000000)), ((193601/1000000),(666129/1000000)), ((21133/200000),(290259/500000)), ((427547/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(278851/500000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(954151/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(80236392513/100000000000)⟩, ⟨areaIndex (1,4,9),false,(169576292157/200000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(437520829341/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(62479170659/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(493/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (80236392513/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (169576292157/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (437520829341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (62479170659/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (493/1000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 8 1 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 3 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 8 1 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 2 4 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 7 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,5,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,5,8,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def terms15 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,1,3) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,8,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (3,5,9) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (4,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 7 2 3 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 3 4 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 8 1 3 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 8 0 2 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 7 9 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,3,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,4,5,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def terms45 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation46 : Relation := .fan (0,8,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,3,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 3 2 5 7 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 4 8 2 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 29, 19],⟨areaIndex (2,3,8),false,(768151/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 30, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 30, 35, 34, 4],⟨areaIndex (2,4,9),true,(102271/1000000)⟩⟩, .regular ⟨.polynomial 3,[35, 30, 34, 32, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 16, 43, 23, 4],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 5,[41, 17, 33, 24, 5],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 54, 30, 63, 48, 55, 11],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 7,[26, 4, 19, 44, 25, 37, 8],⟨areaIndex (3,8,9),true,(111579/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 35, 28, 53, 49, 2, 7],⟨areaIndex (1,5,7),true,(65629/500000)⟩⟩, .regular ⟨.polynomial 9,[39, 27, 34, 33, 6, 28, 11],⟨areaIndex (4,8,9),true,(118743/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[70, 27, 62, 50, 69, 33, 16],⟨areaIndex (0,4,7),true,(113553/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 59, 30],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,4,7),true,(113553/1000000)⟩, ⟨areaIndex (4,8,9),true,(118743/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(65629/500000)⟩, ⟨areaIndex (3,8,9),true,(111579/1000000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (2,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(102271/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(768151/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[18, 7, 31],⟨areaIndex (1,3,8),false,(39301/50000)⟩⟩, .regular ⟨.polynomial 13,[9, 39, 26],⟨areaIndex (2,5,9),true,(291223/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 6, 26],⟨areaIndex (3,5,9),true,(297579/1000000)⟩⟩, .regular ⟨.polynomial 15,[47],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (4,5,9),false,(708777/1000000)⟩⟩, .regular ⟨.polynomial 17,[67],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[55],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[52],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[31, 56, 72, 76, 70, 51, 43],⟨areaIndex (4,7,8),true,(1762/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[30, 38, 70, 71, 80, 62, 13],⟨areaIndex (1,7,8),true,(19517/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[31, 39, 71, 72, 74, 46, 43],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (1,7,8),true,(19517/200000)⟩, ⟨areaIndex (4,7,8),true,(1762/15625)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(708777/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (3,5,9),true,(297579/1000000)⟩, ⟨areaIndex (2,5,9),true,(291223/1000000)⟩, ⟨areaIndex (1,3,8),false,(39301/50000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[31, 39, 71, 13, 85, 70, 68],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 1, 2, 66, 69, 58, 50],⟨areaIndex (2,7,9),true,(115007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[29, 37, 64, 3, 69, 48, 47],⟨areaIndex (3,4,7),true,(57279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 46, 21, 61, 88, 87, 86],⟨areaIndex (0,1,8),true,(115793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 47, 22, 62, 9],⟨areaIndex (2,3,8),false,(702849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 48, 23, 63, 66, 30],⟨areaIndex (2,4,8),false,(167159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 6, 57, 65, 91, 90, 2],⟨areaIndex (0,1,7),true,(120627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 7, 58, 66, 67, 25],⟨areaIndex (2,5,7),true,(13317/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[33, 49, 0, 63, 13, 56],⟨areaIndex (3,5,7),false,(690471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[34, 50, 1, 64, 66, 54, 18],⟨areaIndex (3,7,9),true,(114581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[35, 51, 2, 65, 35],⟨areaIndex (4,5,7),false,(682041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[36, 51, 29, 65, 14, 15],⟨areaIndex (3,4,8),false,(267419/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(267419/1000000)⟩, ⟨areaIndex (4,5,7),false,(682041/1000000)⟩, ⟨areaIndex (3,7,9),true,(114581/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(690471/1000000)⟩, ⟨areaIndex (2,5,7),true,(13317/125000)⟩, ⟨areaIndex (0,1,7),true,(120627/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(167159/250000)⟩, ⟨areaIndex (2,3,8),false,(702849/1000000)⟩, ⟨areaIndex (0,1,8),true,(115793/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(57279/500000)⟩, ⟨areaIndex (2,7,9),true,(115007/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[37, 52, 30, 66, 69, 57, 21],⟨areaIndex (3,8,9),true,(9859/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 15, 64, 68, 69, 31],⟨areaIndex (2,5,7),true,(111987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[8, 16, 65, 69, 17, 2],⟨areaIndex (3,4,7),false,(258073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 53, 15, 58, 99, 98, 8],⟨areaIndex (0,1,8),true,(121773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 54, 18, 56, 96, 22, 95],⟨areaIndex (0,2,8),true,(35659/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[6, 55, 19, 57, 21, 2],⟨areaIndex (3,4,8),false,(257741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[25, 54, 32, 58, 43, 39],⟨areaIndex (2,4,8),false,(636811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[26, 55, 33, 59, 75, 29],⟨areaIndex (2,5,8),true,(129273/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 58],⟨areaIndex (1,3,5),true,(139487/200000)⟩⟩, .regular ⟨.polynomial 21,[14, 96, 86],⟨areaIndex (0,1,3),true,(306627/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 86, 77],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 23,[88, 87, 20],⟨areaIndex (1,3,4),true,(150279/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(150279/500000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,1,3),true,(306627/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(139487/200000)⟩, ⟨areaIndex (2,5,8),true,(129273/1000000)⟩, ⟨areaIndex (2,4,8),false,(636811/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(257741/1000000)⟩, ⟨areaIndex (0,2,8),true,(35659/200000)⟩, ⟨areaIndex (0,1,8),true,(121773/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(258073/1000000)⟩, ⟨areaIndex (2,5,7),true,(111987/1000000)⟩, ⟨areaIndex (3,8,9),true,(9859/62500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[79, 75, 26],⟨areaIndex (2,4,8),true,(18673/62500)⟩⟩, .regular ⟨.polynomial 25,[11, 23, 62],⟨areaIndex (2,5,9),true,(159997/500000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 24, 61],⟨areaIndex (2,8,9),true,(301007/1000000)⟩⟩, .regular ⟨.polynomial 27,[70, 27, 65],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[71, 15, 64],⟨areaIndex (3,5,9),true,(5371/15625)⟩⟩, .regular ⟨.polynomial 29,[69, 31, 67],⟨areaIndex (4,5,7),true,(18673/62500)⟩⟩,
   .regular ⟨.polynomial 30,[115, 86, 36, 7, 63],⟨areaIndex (1,2,5),true,(167729/1000000)⟩⟩, .regular ⟨.polynomial 31,[111, 82, 14, 86, 12],⟨areaIndex (0,2,7),true,(24509/250000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 89, 100, 93, 40],⟨areaIndex (1,2,3),true,(63379/500000)⟩⟩, .regular ⟨.polynomial 2,[94, 7, 90, 89, 38],⟨areaIndex (2,4,9),true,(5647/50000)⟩⟩,
   .regular ⟨.polynomial 3,[90, 85, 89, 14, 15],⟨areaIndex (2,5,7),true,(12023/100000)⟩⟩, .regular ⟨.polynomial 33,[2, 7, 100, 95, 65],⟨areaIndex (2,3,7),true,(103753/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(103753/1000000)⟩, ⟨areaIndex (2,5,7),true,(12023/100000)⟩, ⟨areaIndex (2,4,9),true,(5647/50000)⟩,
   ⟨areaIndex (1,2,3),true,(63379/500000)⟩, ⟨areaIndex (0,2,7),true,(24509/250000)⟩, ⟨areaIndex (1,2,5),true,(167729/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(18673/62500)⟩, ⟨areaIndex (3,5,9),true,(5371/15625)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(301007/1000000)⟩, ⟨areaIndex (2,5,9),true,(159997/500000)⟩, ⟨areaIndex (2,4,8),true,(18673/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[92, 72, 10, 76, 43],⟨areaIndex (2,5,8),true,(16631/125000)⟩⟩, .regular ⟨.polynomial 35,[102, 7, 101, 9, 22],⟨areaIndex (1,5,7),true,(216239/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 37, 12, 103, 95, 0, 43],⟨areaIndex (1,7,9),true,(97677/1000000)⟩⟩, .regular ⟨.polynomial 37,[116, 2, 85, 45, 112, 99, 64],⟨areaIndex (0,3,8),true,(121503/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 11, 13, 88, 6, 83, 45],⟨areaIndex (4,8,9),true,(77837/500000)⟩⟩, .regular ⟨.polynomial 10,[19, 11, 53, 105, 124, 38, 71],⟨areaIndex (0,4,7),true,(131311/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 80, 106, 85, 107, 82, 27],⟨areaIndex (1,5,8),true,(175337/1000000)⟩⟩, .regular ⟨.polynomial 39,[123, 81, 117, 94, 49, 45, 68],⟨areaIndex (0,7,8),true,(117129/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[105, 81, 92, 42, 100, 34, 49],⟨areaIndex (4,7,9),true,(111607/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 117, 88],⟨areaIndex (0,3,5),true,(307503/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 117, 81],⟨areaIndex (0,8,9),true,(303129/1000000)⟩⟩, .regular ⟨.polynomial 12,[77, 4, 90],⟨areaIndex (1,3,8),false,(360917/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(360917/500000)⟩, ⟨areaIndex (0,8,9),true,(303129/1000000)⟩, ⟨areaIndex (0,3,5),true,(307503/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(111607/1000000)⟩, ⟨areaIndex (0,7,8),true,(117129/1000000)⟩, ⟨areaIndex (1,5,8),true,(175337/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(131311/1000000)⟩, ⟨areaIndex (4,8,9),true,(77837/500000)⟩, ⟨areaIndex (0,3,8),true,(121503/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(97677/1000000)⟩, ⟨areaIndex (1,5,7),true,(216239/1000000)⟩, ⟨areaIndex (2,5,8),true,(16631/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[53, 11, 91],⟨areaIndex (2,3,8),false,(85119/125000)⟩⟩, .regular ⟨.polynomial 43,[13, 100, 49],⟨areaIndex (2,3,8),true,(156023/500000)⟩⟩,
   .regular ⟨.polynomial 44,[75, 105, 15],⟨areaIndex (4,5,7),false,(668347/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 49, 88],⟨areaIndex (2,5,9),true,(328237/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (4,5,9),false,(671763/1000000)⟩⟩, .support 45 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [26, 34] ⟨areaIndex (2,4,9),true,(3551/31250)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[88, 18, 129, 22, 127, 29, 100],⟨areaIndex (4,7,8),true,(114869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[87, 95, 127, 128, 48, 119, 17],⟨areaIndex (1,7,8),true,(55541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[88, 96, 128, 129, 131, 53, 28],⟨areaIndex (3,7,8),true,(120549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[88, 12, 128, 15, 142, 34, 125],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 1, 2, 123, 126, 115, 31],⟨areaIndex (2,7,9),true,(119799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[87, 14, 20, 123, 43, 132, 12],⟨areaIndex (0,7,8),true,(23967/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(23967/200000)⟩, ⟨areaIndex (2,7,9),true,(119799/1000000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (3,7,8),true,(120549/1000000)⟩, ⟨areaIndex (1,7,8),true,(55541/500000)⟩, ⟨areaIndex (4,7,8),true,(114869/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(3551/31250)⟩, ⟨areaIndex (4,5,9),false,(671763/1000000)⟩, ⟨areaIndex (2,5,9),true,(328237/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(668347/1000000)⟩, ⟨areaIndex (2,3,8),true,(156023/500000)⟩, ⟨areaIndex (2,3,8),false,(85119/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[87, 95, 21, 4, 36, 106, 105],⟨areaIndex (3,4,7),true,(117057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[66, 104, 24, 11, 146, 39, 144],⟨areaIndex (0,1,8),true,(7771/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 5, 113, 26, 147, 40, 0],⟨areaIndex (0,1,7),true,(2539/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[14, 6, 114, 27, 32, 42, 20],⟨areaIndex (1,5,7),true,(241231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[89, 34, 29, 119, 69, 112],⟨areaIndex (3,5,7),false,(337469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[90, 35, 30, 120, 122, 110, 36],⟨areaIndex (3,7,9),true,(119451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[91, 106, 29, 41, 123, 111, 37],⟨areaIndex (3,8,9),true,(177977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[48, 12, 118, 122, 123, 30],⟨areaIndex (2,5,7),true,(60391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[49, 13, 119, 123, 71, 50],⟨areaIndex (3,4,7),false,(31783/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 107, 12, 112, 47, 152, 6],⟨areaIndex (0,1,8),true,(127113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[19, 108, 15, 110, 74, 1],⟨areaIndex (3,4,8),false,(128111/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[18, 107, 30, 111, 151, 77, 149],⟨areaIndex (0,2,8),true,(4787/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(4787/25000)⟩, ⟨areaIndex (3,4,8),false,(128111/500000)⟩, ⟨areaIndex (0,1,8),true,(127113/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(31783/125000)⟩, ⟨areaIndex (2,5,7),true,(60391/500000)⟩, ⟨areaIndex (3,8,9),true,(177977/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(119451/1000000)⟩, ⟨areaIndex (3,5,7),false,(337469/500000)⟩, ⟨areaIndex (1,5,7),true,(241231/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2539/20000)⟩, ⟨areaIndex (0,1,8),true,(7771/62500)⟩, ⟨areaIndex (3,4,7),true,(117057/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[19, 108, 31, 112, 97, 18],⟨areaIndex (2,4,8),false,(77719/125000)⟩⟩, .regular ⟨.polynomial 20,[17, 111],⟨areaIndex (1,3,5),true,(177733/250000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 149, 139],⟨areaIndex (0,1,3),true,(6259/20000)⟩⟩, .regular ⟨.polynomial 46,[15, 146, 110],⟨areaIndex (0,8,9),true,(61167/200000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 140, 131],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 23,[142, 141, 16],⟨areaIndex (1,3,4),true,(303057/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[108, 143, 14],⟨areaIndex (3,5,7),false,(32797/50000)⟩⟩, .regular ⟨.polynomial 24,[134, 130, 24],⟨areaIndex (2,4,8),true,(300869/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 21, 117],⟨areaIndex (2,5,9),true,(333581/1000000)⟩⟩, .regular ⟨.polynomial 26,[132, 22, 116],⟨areaIndex (2,8,9),true,(305799/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[125, 25, 120],⟨areaIndex (3,5,7),true,(306549/1000000)⟩⟩, .regular ⟨.polynomial 28,[126, 16, 119],⟨areaIndex (3,5,9),true,(363977/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(363977/1000000)⟩, ⟨areaIndex (3,5,7),true,(306549/1000000)⟩, ⟨areaIndex (2,8,9),true,(305799/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(333581/1000000)⟩, ⟨areaIndex (2,4,8),true,(300869/1000000)⟩, ⟨areaIndex (3,5,7),false,(32797/50000)⟩,
   ⟨areaIndex (1,3,4),true,(303057/1000000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,8,9),true,(61167/200000)⟩,
   ⟨areaIndex (0,1,3),true,(6259/20000)⟩, ⟨areaIndex (1,3,5),true,(177733/250000)⟩, ⟨areaIndex (2,4,8),false,(77719/125000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[124, 29, 122],⟨areaIndex (4,5,7),true,(300869/1000000)⟩⟩, .regular ⟨.polynomial 30,[170, 141, 91, 8, 118],⟨areaIndex (1,2,5),true,(84193/500000)⟩⟩,
   .regular ⟨.polynomial 31,[166, 137, 14, 141, 13],⟨areaIndex (0,2,7),true,(51191/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 144, 155, 148, 95],⟨areaIndex (1,2,3),true,(127389/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 5, 153, 148, 118],⟨areaIndex (2,3,7),true,(104621/1000000)⟩⟩, .regular ⟨.polynomial 34,[145, 125, 8, 129, 36],⟨areaIndex (2,5,8),true,(7113/50000)⟩⟩,
   .regular ⟨.polynomial 48,[128, 2, 141, 16, 0, 155, 42],⟨areaIndex (2,5,7),true,(1974/15625)⟩⟩, .regular ⟨.polynomial 36,[7, 33, 10, 156, 148, 27, 96],⟨areaIndex (1,7,9),true,(104979/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[169, 2, 138, 98, 165, 152, 117],⟨areaIndex (0,3,8),true,(15351/125000)⟩⟩, .regular ⟨.polynomial 10,[18, 8, 47, 157, 176, 32, 123],⟨areaIndex (0,4,7),true,(134967/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 14, 13, 140, 151, 134, 99],⟨areaIndex (4,8,9),true,(164477/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 133, 159, 138, 160, 135, 26],⟨areaIndex (1,5,8),true,(89439/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(89439/500000)⟩, ⟨areaIndex (4,8,9),true,(164477/1000000)⟩, ⟨areaIndex (0,4,7),true,(134967/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(15351/125000)⟩, ⟨areaIndex (1,7,9),true,(104979/1000000)⟩, ⟨areaIndex (2,5,7),true,(1974/15625)⟩,
   ⟨areaIndex (2,5,8),true,(7113/50000)⟩, ⟨areaIndex (2,3,7),true,(104621/1000000)⟩, ⟨areaIndex (1,2,3),true,(127389/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(51191/500000)⟩, ⟨areaIndex (1,2,5),true,(84193/500000)⟩, ⟨areaIndex (4,5,7),true,(300869/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[157, 133, 144, 37, 152, 30, 101],⟨areaIndex (4,7,9),true,(4633/40000)⟩⟩, .regular ⟨.polynomial 11,[4, 169, 140],⟨areaIndex (0,3,5),true,(38601/125000)⟩⟩,
   .regular ⟨.polynomial 12,[128, 2, 141],⟨areaIndex (1,3,8),false,(718293/1000000)⟩⟩, .regular ⟨.polynomial 42,[104, 9, 142],⟨areaIndex (2,3,8),false,(33587/50000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 151, 43],⟨areaIndex (2,3,8),true,(31817/100000)⟩⟩, .regular ⟨.polynomial 13,[10, 42, 138],⟨areaIndex (2,5,9),true,(67827/200000)⟩⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (4,5,9),false,(132173/200000)⟩⟩, .support 45 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [21, 30] ⟨areaIndex (2,4,9),true,(59971/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[138, 15, 179, 17, 177, 24, 150],⟨areaIndex (4,7,8),true,(28773/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[137, 145, 177, 178, 42, 169, 41],⟨areaIndex (1,7,8),true,(28709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[138, 146, 178, 179, 181, 45, 23],⟨areaIndex (3,7,8),true,(121479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[138, 10, 178, 13, 192, 30, 175],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,8),true,(121479/1000000)⟩, ⟨areaIndex (1,7,8),true,(28709/250000)⟩,
   ⟨areaIndex (4,7,8),true,(28773/250000)⟩, ⟨areaIndex (2,4,9),true,(59971/500000)⟩, ⟨areaIndex (4,5,9),false,(132173/200000)⟩,
   ⟨areaIndex (2,5,9),true,(67827/200000)⟩, ⟨areaIndex (2,3,8),true,(31817/100000)⟩, ⟨areaIndex (2,3,8),false,(33587/50000)⟩,
   ⟨areaIndex (1,3,8),false,(718293/1000000)⟩, ⟨areaIndex (0,3,5),true,(38601/125000)⟩, ⟨areaIndex (4,7,9),true,(4633/40000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[9, 1, 2, 173, 176, 165, 26],⟨areaIndex (2,7,9),true,(120551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[137, 12, 17, 173, 39, 182, 33],⟨areaIndex (0,7,8),true,(30251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[137, 145, 18, 4, 32, 156, 155],⟨areaIndex (3,4,7),true,(117347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[116, 154, 21, 10, 196, 36, 194],⟨areaIndex (0,1,8),true,(63749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 5, 163, 23, 197, 37, 0],⟨areaIndex (0,1,7),true,(16103/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[13, 6, 164, 24, 27, 39, 17],⟨areaIndex (1,5,7),true,(245133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[139, 29, 23, 169, 171, 159, 30],⟨areaIndex (3,7,9),true,(60793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[140, 155, 25, 35, 172, 160, 31],⟨areaIndex (3,8,9),true,(4637/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[43, 11, 167, 171, 119, 45],⟨areaIndex (3,4,7),false,(15799/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[38, 155, 10, 160, 42, 200, 4],⟨areaIndex (0,1,8),true,(129263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[39, 156, 11, 161, 122, 1],⟨areaIndex (3,4,8),false,(25507/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[16, 155, 24, 159, 199, 125, 197],⟨areaIndex (0,2,8),true,(195581/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(195581/1000000)⟩, ⟨areaIndex (3,4,8),false,(25507/100000)⟩, ⟨areaIndex (0,1,8),true,(129263/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(15799/62500)⟩, ⟨areaIndex (3,8,9),true,(4637/25000)⟩, ⟨areaIndex (3,7,9),true,(60793/500000)⟩,
   ⟨areaIndex (1,5,7),true,(245133/1000000)⟩, ⟨areaIndex (0,1,7),true,(16103/125000)⟩, ⟨areaIndex (0,1,8),true,(63749/500000)⟩,
   ⟨areaIndex (3,4,7),true,(117347/1000000)⟩, ⟨areaIndex (0,7,8),true,(30251/250000)⟩, ⟨areaIndex (2,7,9),true,(120551/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[17, 156, 25, 160, 145, 16],⟨areaIndex (2,4,8),false,(616579/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 159],⟨areaIndex (1,3,5),true,(357343/500000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 197, 187],⟨areaIndex (0,1,3),true,(39353/125000)⟩⟩, .regular ⟨.polynomial 46,[13, 194, 158],⟨areaIndex (0,8,9),true,(76751/250000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 188, 179],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 23,[190, 189, 14],⟨areaIndex (1,3,4),true,(303347/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[156, 191, 12],⟨areaIndex (3,5,7),false,(326019/500000)⟩⟩, .regular ⟨.polynomial 24,[182, 178, 22],⟨areaIndex (2,4,8),true,(75273/250000)⟩⟩,
   .regular ⟨.polynomial 25,[37, 19, 165],⟨areaIndex (2,5,9),true,(339887/1000000)⟩⟩, .regular ⟨.polynomial 26,[180, 20, 164],⟨areaIndex (2,8,9),true,(306551/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[173, 23, 168],⟨areaIndex (3,5,7),true,(307479/1000000)⟩⟩, .regular ⟨.polynomial 28,[174, 15, 167],⟨areaIndex (3,5,9),true,(9287/25000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(9287/25000)⟩, ⟨areaIndex (3,5,7),true,(307479/1000000)⟩, ⟨areaIndex (2,8,9),true,(306551/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(339887/1000000)⟩, ⟨areaIndex (2,4,8),true,(75273/250000)⟩, ⟨areaIndex (3,5,7),false,(326019/500000)⟩,
   ⟨areaIndex (1,3,4),true,(303347/1000000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,8,9),true,(76751/250000)⟩,
   ⟨areaIndex (0,1,3),true,(39353/125000)⟩, ⟨areaIndex (1,3,5),true,(357343/500000)⟩, ⟨areaIndex (2,4,8),false,(616579/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[172, 27, 170],⟨areaIndex (4,5,7),true,(75273/250000)⟩⟩, .regular ⟨.polynomial 30,[218, 189, 139, 8, 166],⟨areaIndex (1,2,5),true,(33691/200000)⟩⟩,
   .regular ⟨.polynomial 31,[214, 185, 14, 189, 13],⟨areaIndex (0,2,7),true,(5193/50000)⟩⟩, .regular ⟨.polynomial 32,[10, 192, 203, 196, 143],⟨areaIndex (1,2,3),true,(3983/31250)⟩⟩,
   .regular ⟨.polynomial 33,[0, 5, 201, 196, 166],⟨areaIndex (2,3,7),true,(104761/1000000)⟩⟩, .regular ⟨.polynomial 34,[193, 173, 8, 177, 34],⟨areaIndex (2,5,8),true,(145493/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[176, 2, 189, 16, 0, 203, 39],⟨areaIndex (2,5,7),true,(1998/15625)⟩⟩, .regular ⟨.polynomial 36,[7, 31, 10, 204, 196, 25, 144],⟨areaIndex (1,7,9),true,(21413/200000)⟩⟩,
   .regular ⟨.polynomial 37,[217, 2, 186, 146, 213, 200, 165],⟨areaIndex (0,3,8),true,(123267/1000000)⟩⟩, .regular ⟨.polynomial 10,[18, 8, 43, 205, 224, 30, 171],⟨areaIndex (0,4,7),true,(135757/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 14, 13, 188, 199, 182, 147],⟨areaIndex (4,8,9),true,(20963/125000)⟩⟩, .regular ⟨.polynomial 38,[17, 181, 207, 186, 208, 183, 26],⟨areaIndex (1,5,8),true,(2813/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(2813/15625)⟩, ⟨areaIndex (4,8,9),true,(20963/125000)⟩, ⟨areaIndex (0,4,7),true,(135757/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(123267/1000000)⟩, ⟨areaIndex (1,7,9),true,(21413/200000)⟩, ⟨areaIndex (2,5,7),true,(1998/15625)⟩,
   ⟨areaIndex (2,5,8),true,(145493/1000000)⟩, ⟨areaIndex (2,3,7),true,(104761/1000000)⟩, ⟨areaIndex (1,2,3),true,(3983/31250)⟩,
   ⟨areaIndex (0,2,7),true,(5193/50000)⟩, ⟨areaIndex (1,2,5),true,(33691/200000)⟩, ⟨areaIndex (4,5,7),true,(75273/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[205, 181, 192, 35, 200, 29, 149],⟨areaIndex (4,7,9),true,(3673/31250)⟩⟩, .regular ⟨.polynomial 11,[4, 217, 188],⟨areaIndex (0,3,5),true,(309267/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[176, 2, 189],⟨areaIndex (1,3,8),false,(717139/1000000)⟩⟩, .regular ⟨.polynomial 42,[152, 9, 190],⟨areaIndex (2,3,8),false,(668507/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 199, 41],⟨areaIndex (2,3,8),true,(7981/25000)⟩⟩, .regular ⟨.polynomial 13,[10, 40, 186],⟨areaIndex (2,5,9),true,(341423/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[46],⟨areaIndex (2,4,5),false,(440029/500000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (4,5,9),false,(658577/1000000)⟩⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [22, 31] ⟨areaIndex (2,4,9),true,(121787/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[187, 16, 228, 18, 226, 25, 199],⟨areaIndex (4,7,8),true,(28779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[186, 194, 226, 227, 41, 218, 40],⟨areaIndex (1,7,8),true,(14441/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[187, 195, 227, 228, 230, 44, 24],⟨areaIndex (3,7,8),true,(973/8000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(973/8000)⟩, ⟨areaIndex (1,7,8),true,(14441/125000)⟩, ⟨areaIndex (4,7,8),true,(28779/250000)⟩,
   ⟨areaIndex (2,4,9),true,(121787/1000000)⟩, ⟨areaIndex (4,5,9),false,(658577/1000000)⟩, ⟨areaIndex (2,4,5),false,(440029/500000)⟩,
   ⟨areaIndex (2,5,9),true,(341423/1000000)⟩, ⟨areaIndex (2,3,8),true,(7981/25000)⟩, ⟨areaIndex (2,3,8),false,(668507/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(717139/1000000)⟩, ⟨areaIndex (0,3,5),true,(309267/1000000)⟩, ⟨areaIndex (4,7,9),true,(3673/31250)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[187, 11, 227, 14, 241, 31, 224],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 1, 2, 222, 225, 214, 27],⟨areaIndex (2,7,9),true,(120693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[186, 13, 18, 222, 40, 231, 34],⟨areaIndex (0,7,8),true,(121499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[186, 194, 19, 4, 33, 205, 204],⟨areaIndex (3,4,7),true,(5869/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[165, 203, 22, 11, 24, 190],⟨areaIndex (1,3,8),false,(35837/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 5, 212, 24, 246, 38, 43],⟨areaIndex (0,1,7),true,(129541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[14, 6, 213, 25, 28, 40, 18],⟨areaIndex (1,5,7),true,(123129/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 30, 24, 218, 220, 208, 31],⟨areaIndex (3,7,9),true,(30607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 204, 26, 36, 221, 209, 32],⟨areaIndex (3,8,9),true,(7531/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[44, 11, 216, 220, 168, 46],⟨areaIndex (3,4,7),false,(63041/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[39, 204, 10, 209, 43, 249, 4],⟨areaIndex (0,1,8),true,(2597/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[40, 205, 11, 210, 171, 1],⟨areaIndex (3,4,8),false,(254677/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(254677/1000000)⟩, ⟨areaIndex (0,1,8),true,(2597/20000)⟩, ⟨areaIndex (3,4,7),false,(63041/250000)⟩,
   ⟨areaIndex (3,8,9),true,(7531/40000)⟩, ⟨areaIndex (3,7,9),true,(30607/250000)⟩, ⟨areaIndex (1,5,7),true,(123129/500000)⟩,
   ⟨areaIndex (0,1,7),true,(129541/1000000)⟩, ⟨areaIndex (1,3,8),false,(35837/50000)⟩, ⟨areaIndex (3,4,7),true,(5869/50000)⟩,
   ⟨areaIndex (0,7,8),true,(121499/1000000)⟩, ⟨areaIndex (2,7,9),true,(120693/1000000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[16, 204, 25, 208, 248, 174, 246],⟨areaIndex (0,2,8),true,(196849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[17, 205, 26, 209, 18, 16],⟨areaIndex (2,4,8),false,(153577/250000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 208],⟨areaIndex (1,3,5),true,(357689/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 246, 236],⟨areaIndex (0,1,3),true,(315541/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 243, 207],⟨areaIndex (0,8,9),true,(307499/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 237, 228],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[239, 238, 14],⟨areaIndex (1,3,4),true,(15169/50000)⟩⟩, .regular ⟨.polynomial 47,[205, 240, 12],⟨areaIndex (3,5,7),false,(650913/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[231, 227, 22],⟨areaIndex (2,4,8),true,(75279/250000)⟩⟩, .regular ⟨.polynomial 25,[38, 19, 214],⟨areaIndex (2,5,9),true,(68313/200000)⟩⟩,
   .regular ⟨.polynomial 26,[229, 20, 213],⟨areaIndex (2,8,9),true,(306693/1000000)⟩⟩, .regular ⟨.polynomial 27,[222, 23, 217],⟨areaIndex (3,5,7),true,(2461/8000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(2461/8000)⟩, ⟨areaIndex (2,8,9),true,(306693/1000000)⟩, ⟨areaIndex (2,5,9),true,(68313/200000)⟩,
   ⟨areaIndex (2,4,8),true,(75279/250000)⟩, ⟨areaIndex (3,5,7),false,(650913/1000000)⟩, ⟨areaIndex (1,3,4),true,(15169/50000)⟩,
   ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,8,9),true,(307499/1000000)⟩, ⟨areaIndex (0,1,3),true,(315541/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(357689/500000)⟩, ⟨areaIndex (2,4,8),false,(153577/250000)⟩, ⟨areaIndex (0,2,8),true,(196849/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[223, 15, 216],⟨areaIndex (3,5,9),true,(14971/40000)⟩⟩, .regular ⟨.polynomial 29,[221, 27, 219],⟨areaIndex (4,5,7),true,(75279/250000)⟩⟩,
   .regular ⟨.polynomial 30,[267, 238, 188, 8, 215],⟨areaIndex (1,2,5),true,(168463/1000000)⟩⟩, .regular ⟨.polynomial 31,[263, 234, 14, 238, 13],⟨areaIndex (0,2,7),true,(26109/250000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 241, 252, 245, 192],⟨areaIndex (1,2,3),true,(127463/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 5, 250, 245, 215],⟨areaIndex (2,3,7),true,(52391/500000)⟩⟩,
   .regular ⟨.polynomial 34,[242, 222, 8, 226, 34],⟨areaIndex (2,5,8),true,(29247/200000)⟩⟩, .regular ⟨.polynomial 48,[225, 2, 238, 16, 0, 252, 26],⟨areaIndex (2,5,7),true,(8021/62500)⟩⟩,
   .regular ⟨.polynomial 36,[7, 31, 10, 253, 245, 25, 193],⟨areaIndex (1,7,9),true,(26929/250000)⟩⟩, .regular ⟨.polynomial 10,[17, 7, 43, 253, 272, 29, 219],⟨areaIndex (0,4,7),true,(136029/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 13, 12, 236, 247, 230, 195],⟨areaIndex (4,8,9),true,(84407/500000)⟩⟩, .regular ⟨.polynomial 38,[16, 229, 255, 234, 256, 231, 25],⟨areaIndex (1,5,8),true,(180487/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(180487/1000000)⟩, ⟨areaIndex (4,8,9),true,(84407/500000)⟩, ⟨areaIndex (0,4,7),true,(136029/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(26929/250000)⟩, ⟨areaIndex (2,5,7),true,(8021/62500)⟩, ⟨areaIndex (2,5,8),true,(29247/200000)⟩,
   ⟨areaIndex (2,3,7),true,(52391/500000)⟩, ⟨areaIndex (1,2,3),true,(127463/1000000)⟩, ⟨areaIndex (0,2,7),true,(26109/250000)⟩,
   ⟨areaIndex (1,2,5),true,(168463/1000000)⟩, ⟨areaIndex (4,5,7),true,(75279/250000)⟩, ⟨areaIndex (3,5,9),true,(14971/40000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[253, 229, 240, 34, 248, 28, 197],⟨areaIndex (4,7,9),true,(59097/500000)⟩⟩, .regular ⟨.polynomial 12,[223, 1, 236],⟨areaIndex (1,3,8),false,(179171/250000)⟩⟩,
   .regular ⟨.polynomial 42,[199, 7, 237],⟨areaIndex (2,3,8),false,(133553/200000)⟩⟩, .regular ⟨.polynomial 43,[9, 246, 39],⟨areaIndex (2,3,8),true,(319407/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 38, 233],⟨areaIndex (2,5,9),true,(342029/1000000)⟩⟩, .regular ⟨.polynomial 15,[44],⟨areaIndex (2,4,5),false,(878213/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (4,5,9),false,(657971/1000000)⟩⟩, .support 45 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 29] ⟨areaIndex (2,4,9),true,(30631/250000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[234, 14, 275, 16, 273, 23, 246],⟨areaIndex (4,7,8),true,(57559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[233, 241, 273, 274, 39, 265, 38],⟨areaIndex (1,7,8),true,(115749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[234, 242, 274, 275, 277, 42, 22],⟨areaIndex (3,7,8),true,(121647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[234, 10, 274, 13, 288, 29, 271],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,8),true,(121647/1000000)⟩, ⟨areaIndex (1,7,8),true,(115749/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(57559/500000)⟩, ⟨areaIndex (2,4,9),true,(30631/250000)⟩, ⟨areaIndex (4,5,9),false,(657971/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(878213/1000000)⟩, ⟨areaIndex (2,5,9),true,(342029/1000000)⟩, ⟨areaIndex (2,3,8),true,(319407/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(133553/200000)⟩, ⟨areaIndex (1,3,8),false,(179171/250000)⟩, ⟨areaIndex (4,7,9),true,(59097/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 1, 2, 269, 272, 261, 25],⟨areaIndex (2,7,9),true,(120729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[233, 12, 16, 269, 38, 278, 32],⟨areaIndex (0,7,8),true,(1901/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[233, 241, 17, 4, 31, 252, 251],⟨areaIndex (3,4,7),true,(14673/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[212, 250, 20, 11, 22, 237],⟨areaIndex (1,3,8),false,(715929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 5, 259, 22, 293, 36, 41],⟨areaIndex (0,1,7),true,(5191/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[14, 6, 260, 23, 26, 38, 17],⟨areaIndex (1,5,7),true,(123259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 28, 22, 265, 267, 255, 29],⟨areaIndex (3,7,9),true,(61393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 251, 24, 34, 268, 256, 30],⟨areaIndex (3,8,9),true,(189441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[42, 11, 263, 267, 215, 44],⟨areaIndex (3,4,7),false,(50381/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[37, 251, 10, 256, 41, 296, 4],⟨areaIndex (0,1,8),true,(2601/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[38, 252, 11, 257, 218, 1],⟨areaIndex (3,4,8),false,(254551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[16, 251, 24, 255, 17, 15],⟨areaIndex (2,4,8),false,(153159/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(153159/250000)⟩, ⟨areaIndex (3,4,8),false,(254551/1000000)⟩, ⟨areaIndex (0,1,8),true,(2601/20000)⟩,
   ⟨areaIndex (3,4,7),false,(50381/200000)⟩, ⟨areaIndex (3,8,9),true,(189441/1000000)⟩, ⟨areaIndex (3,7,9),true,(61393/500000)⟩,
   ⟨areaIndex (1,5,7),true,(123259/500000)⟩, ⟨areaIndex (0,1,7),true,(5191/40000)⟩, ⟨areaIndex (1,3,8),false,(715929/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(14673/125000)⟩, ⟨areaIndex (0,7,8),true,(1901/15625)⟩, ⟨areaIndex (2,7,9),true,(120729/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 20,[14, 254],⟨areaIndex (1,3,5),true,(715599/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 292, 282],⟨areaIndex (0,1,3),true,(12631/40000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 289, 253],⟨areaIndex (0,8,9),true,(19229/62500)⟩⟩, .regular ⟨.polynomial 22,[15, 283, 274],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 23,[285, 284, 13],⟨areaIndex (1,3,4),true,(37923/125000)⟩⟩, .regular ⟨.polynomial 47,[251, 286, 11],⟨areaIndex (3,5,7),false,(650653/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[277, 273, 21],⟨areaIndex (2,4,8),true,(150559/500000)⟩⟩, .regular ⟨.polynomial 25,[35, 18, 260],⟨areaIndex (2,5,9),true,(68413/200000)⟩⟩,
   .regular ⟨.polynomial 26,[275, 19, 259],⟨areaIndex (2,8,9),true,(306729/1000000)⟩⟩, .regular ⟨.polynomial 27,[268, 22, 263],⟨areaIndex (3,5,7),true,(307647/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[269, 14, 262],⟨areaIndex (3,5,9),true,(375441/1000000)⟩⟩, .regular ⟨.polynomial 29,[267, 26, 265],⟨areaIndex (4,5,7),true,(150559/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(150559/500000)⟩, ⟨areaIndex (3,5,9),true,(375441/1000000)⟩, ⟨areaIndex (3,5,7),true,(307647/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(306729/1000000)⟩, ⟨areaIndex (2,5,9),true,(68413/200000)⟩, ⟨areaIndex (2,4,8),true,(150559/500000)⟩,
   ⟨areaIndex (3,5,7),false,(650653/1000000)⟩, ⟨areaIndex (1,3,4),true,(37923/125000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩,
   ⟨areaIndex (0,8,9),true,(19229/62500)⟩, ⟨areaIndex (0,1,3),true,(12631/40000)⟩, ⟨areaIndex (1,3,5),true,(715599/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[313, 284, 234, 8, 261],⟨areaIndex (1,2,5),true,(10529/62500)⟩⟩, .regular ⟨.polynomial 32,[9, 286, 297, 290, 237],⟨areaIndex (1,2,3),true,(15933/125000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 4, 295, 290, 260],⟨areaIndex (2,3,7),true,(20957/200000)⟩⟩, .regular ⟨.polynomial 34,[287, 267, 7, 271, 32],⟨areaIndex (2,5,8),true,(146441/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[270, 2, 283, 15, 0, 297, 24],⟨areaIndex (2,5,7),true,(128537/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 29, 9, 298, 290, 23, 238],⟨areaIndex (1,7,9),true,(107943/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 11, 10, 280, 291, 274, 239],⟨areaIndex (4,8,9),true,(169253/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 273, 299, 278, 300, 275, 22],⟨areaIndex (1,5,8),true,(90337/500000)⟩⟩,
   .regular ⟨.polynomial 40,[297, 273, 284, 31, 292, 25, 241],⟨areaIndex (4,7,9),true,(14809/125000)⟩⟩, .regular ⟨.polynomial 42,[242, 5, 280],⟨areaIndex (2,3,8),false,(667559/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 289, 35],⟨areaIndex (2,3,8),true,(39929/125000)⟩⟩, .regular ⟨.polynomial 13,[6, 34, 276],⟨areaIndex (2,5,9),true,(171133/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(171133/500000)⟩, ⟨areaIndex (2,3,8),true,(39929/125000)⟩, ⟨areaIndex (2,3,8),false,(667559/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(14809/125000)⟩, ⟨areaIndex (1,5,8),true,(90337/500000)⟩, ⟨areaIndex (4,8,9),true,(169253/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(107943/1000000)⟩, ⟨areaIndex (2,5,7),true,(128537/1000000)⟩, ⟨areaIndex (2,5,8),true,(146441/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(20957/200000)⟩, ⟨areaIndex (1,2,3),true,(15933/125000)⟩, ⟨areaIndex (1,2,5),true,(10529/62500)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[40],⟨areaIndex (2,4,5),false,(219369/250000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (4,5,9),false,(328867/500000)⟩⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [17, 26] ⟨areaIndex (2,4,9),true,(769/6250)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[275, 283, 315, 316, 34, 307, 33],⟨areaIndex (1,7,8),true,(3619/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[276, 284, 316, 317, 319, 37, 18],⟨areaIndex (3,7,8),true,(2433/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[37, 0, 1, 310, 313, 302, 20],⟨areaIndex (2,7,9),true,(120763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[274, 9, 12, 310, 32, 319, 27],⟨areaIndex (0,7,8),true,(60861/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[274, 282, 13, 3, 26, 293, 292],⟨areaIndex (3,4,7),true,(23477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[253, 291, 16, 9, 18, 278],⟨areaIndex (1,3,8),false,(89463/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 4, 300, 18, 334, 31, 35],⟨areaIndex (0,1,7),true,(129851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 5, 301, 19, 21, 33, 14],⟨areaIndex (1,5,7),true,(246603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 23, 18, 306, 308, 296, 24],⟨areaIndex (3,7,9),true,(61467/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(61467/500000)⟩, ⟨areaIndex (1,5,7),true,(246603/1000000)⟩, ⟨areaIndex (0,1,7),true,(129851/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(89463/125000)⟩, ⟨areaIndex (3,4,7),true,(23477/200000)⟩, ⟨areaIndex (0,7,8),true,(60861/500000)⟩,
   ⟨areaIndex (2,7,9),true,(120763/1000000)⟩, ⟨areaIndex (3,7,8),true,(2433/20000)⟩, ⟨areaIndex (1,7,8),true,(3619/31250)⟩,
   ⟨areaIndex (2,4,9),true,(769/6250)⟩, ⟨areaIndex (4,5,9),false,(328867/500000)⟩, ⟨areaIndex (2,4,5),false,(219369/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 292, 20, 29, 309, 297, 25],⟨areaIndex (3,8,9),true,(189923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[37, 52, 304, 308, 256, 38],⟨areaIndex (3,4,7),false,(251739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[32, 292, 9, 297, 36, 337, 4],⟨areaIndex (0,1,8),true,(130109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[33, 293, 10, 298, 259, 1],⟨areaIndex (3,4,8),false,(254507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 292, 21, 296, 15, 13],⟨areaIndex (2,4,8),false,(611939/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 295],⟨areaIndex (1,3,5),true,(357829/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 333, 323],⟨areaIndex (0,1,3),true,(315851/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 330, 294],⟨areaIndex (0,8,9),true,(153861/500000)⟩⟩,
   .regular ⟨.polynomial 23,[325, 324, 12],⟨areaIndex (1,3,4),true,(60677/200000)⟩⟩, .regular ⟨.polynomial 47,[291, 326, 10],⟨areaIndex (3,5,7),false,(81321/125000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 16, 299],⟨areaIndex (2,5,9),true,(3423/10000)⟩⟩, .regular ⟨.polynomial 26,[314, 17, 298],⟨areaIndex (2,8,9),true,(306763/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(306763/1000000)⟩, ⟨areaIndex (2,5,9),true,(3423/10000)⟩, ⟨areaIndex (3,5,7),false,(81321/125000)⟩,
   ⟨areaIndex (1,3,4),true,(60677/200000)⟩, ⟨areaIndex (0,8,9),true,(153861/500000)⟩, ⟨areaIndex (0,1,3),true,(315851/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(357829/500000)⟩, ⟨areaIndex (2,4,8),false,(611939/1000000)⟩, ⟨areaIndex (3,4,8),false,(254507/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(130109/1000000)⟩, ⟨areaIndex (3,4,7),false,(251739/1000000)⟩, ⟨areaIndex (3,8,9),true,(189923/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 27,[307, 19, 302],⟨areaIndex (3,5,7),true,(6153/20000)⟩⟩, .regular ⟨.polynomial 28,[308, 12, 301],⟨areaIndex (3,5,9),true,(375923/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[36, 1, 331, 326, 296],⟨areaIndex (2,3,7),true,(52393/500000)⟩⟩, .regular ⟨.polynomial 34,[323, 303, 4, 307, 25],⟨areaIndex (2,5,8),true,(146527/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[306, 38, 319, 10, 0, 333, 19],⟨areaIndex (2,5,7),true,(32149/250000)⟩⟩, .regular ⟨.polynomial 36,[3, 65, 6, 334, 326, 18, 274],⟨areaIndex (1,7,9),true,(108037/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 47, 7, 316, 327, 310, 275],⟨areaIndex (4,8,9),true,(169437/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 309, 335, 314, 336, 311, 17],⟨areaIndex (1,5,8),true,(180793/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[333, 309, 320, 26, 328, 20, 277],⟨areaIndex (4,7,9),true,(118589/1000000)⟩⟩, .regular ⟨.polynomial 42,[278, 5, 316],⟨areaIndex (2,3,8),false,(667473/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 325, 29],⟨areaIndex (2,3,8),true,(79859/250000)⟩⟩, .regular ⟨.polynomial 13,[6, 29, 312],⟨areaIndex (2,5,9),true,(342359/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(342359/1000000)⟩, ⟨areaIndex (2,3,8),true,(79859/250000)⟩, ⟨areaIndex (2,3,8),false,(667473/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(118589/1000000)⟩, ⟨areaIndex (1,5,8),true,(180793/1000000)⟩, ⟨areaIndex (4,8,9),true,(169437/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(108037/1000000)⟩, ⟨areaIndex (2,5,7),true,(32149/250000)⟩, ⟨areaIndex (2,5,8),true,(146527/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(52393/500000)⟩, ⟨areaIndex (3,5,9),true,(375923/1000000)⟩, ⟨areaIndex (3,5,7),true,(6153/20000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[33],⟨areaIndex (2,4,5),false,(5481/6250)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (4,5,9),false,(657641/1000000)⟩⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [14, 21] ⟨areaIndex (2,4,9),true,(123263/1000000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[311, 319, 351, 352, 29, 343, 28],⟨areaIndex (1,7,8),true,(115827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[31, 35, 0, 345, 348, 337, 16],⟨areaIndex (2,7,9),true,(15097/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[309, 8, 11, 345, 26, 354, 21],⟨areaIndex (0,7,8),true,(60871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[287, 325, 14, 7, 52, 312],⟨areaIndex (1,3,8),false,(71561/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[9, 38, 334, 16, 368, 24, 28],⟨areaIndex (0,1,7),true,(1039/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[10, 39, 335, 17, 55, 26, 12],⟨areaIndex (1,5,7),true,(3083/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 57, 16, 340, 342, 330, 19],⟨areaIndex (3,7,9),true,(123003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 326, 18, 63, 343, 331, 20],⟨areaIndex (3,8,9),true,(95073/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[30, 86, 338, 342, 290, 31],⟨areaIndex (3,4,7),false,(25167/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(25167/100000)⟩, ⟨areaIndex (3,8,9),true,(95073/500000)⟩, ⟨areaIndex (3,7,9),true,(123003/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(3083/12500)⟩, ⟨areaIndex (0,1,7),true,(1039/8000)⟩, ⟨areaIndex (1,3,8),false,(71561/100000)⟩,
   ⟨areaIndex (0,7,8),true,(60871/500000)⟩, ⟨areaIndex (2,7,9),true,(15097/125000)⟩, ⟨areaIndex (1,7,8),true,(115827/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(123263/1000000)⟩, ⟨areaIndex (4,5,9),false,(657641/1000000)⟩, ⟨areaIndex (2,4,5),false,(5481/6250)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[26, 326, 43, 331, 29, 371, 4],⟨areaIndex (0,1,8),true,(8133/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 325, 18, 329, 12, 10],⟨areaIndex (2,4,8),false,(1223/2000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 328],⟨areaIndex (1,3,5),true,(715677/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 366, 356],⟨areaIndex (0,1,3),true,(2527/8000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 363, 327],⟨areaIndex (0,8,9),true,(153871/500000)⟩⟩, .regular ⟨.polynomial 47,[323, 358, 8],⟨areaIndex (3,5,7),false,(650531/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 13, 331],⟨areaIndex (2,5,9),true,(85593/250000)⟩⟩, .regular ⟨.polynomial 26,[346, 14, 330],⟨areaIndex (2,8,9),true,(38347/125000)⟩⟩,
   .regular ⟨.polynomial 28,[339, 9, 332],⟨areaIndex (3,5,9),true,(188073/500000)⟩⟩, .regular ⟨.polynomial 34,[353, 333, 2, 337, 19],⟨areaIndex (2,5,8),true,(73279/500000)⟩⟩,
   .regular ⟨.polynomial 48,[336, 68, 349, 7, 0, 363, 15],⟨areaIndex (2,5,7),true,(6431/50000)⟩⟩, .regular ⟨.polynomial 36,[2, 95, 4, 364, 356, 14, 304],⟨areaIndex (1,7,9),true,(27019/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(27019/250000)⟩, ⟨areaIndex (2,5,7),true,(6431/50000)⟩, ⟨areaIndex (2,5,8),true,(73279/500000)⟩,
   ⟨areaIndex (3,5,9),true,(188073/500000)⟩, ⟨areaIndex (2,8,9),true,(38347/125000)⟩, ⟨areaIndex (2,5,9),true,(85593/250000)⟩,
   ⟨areaIndex (3,5,7),false,(650531/1000000)⟩, ⟨areaIndex (0,8,9),true,(153871/500000)⟩, ⟨areaIndex (0,1,3),true,(2527/8000)⟩,
   ⟨areaIndex (1,3,5),true,(715677/1000000)⟩, ⟨areaIndex (2,4,8),false,(1223/2000)⟩, ⟨areaIndex (0,1,8),true,(8133/62500)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 38,[39, 338, 364, 343, 365, 340, 12],⟨areaIndex (1,5,8),true,(180843/1000000)⟩⟩, .regular ⟨.polynomial 40,[362, 338, 349, 20, 357, 15, 306],⟨areaIndex (4,7,9),true,(118643/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[307, 4, 345],⟨areaIndex (2,3,8),false,(333721/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 22, 340],⟨areaIndex (2,5,9),true,(85599/250000)⟩⟩,
   .regular ⟨.polynomial 15,[25],⟨areaIndex (2,4,5),false,(876737/1000000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (4,5,9),false,(164401/250000)⟩⟩,
   .support 45 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [10, 16] ⟨areaIndex (2,4,9),true,(617/5000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[339, 347, 379, 380, 23, 371, 22],⟨areaIndex (1,7,8),true,(23167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[25, 63, 0, 373, 376, 365, 12],⟨areaIndex (2,7,9),true,(60391/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[337, 7, 9, 373, 20, 382, 16],⟨areaIndex (0,7,8),true,(121749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 65, 361, 43, 395, 18, 21],⟨areaIndex (0,1,7),true,(129883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 66, 362, 44, 82, 20, 10],⟨areaIndex (1,5,7),true,(123327/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(123327/500000)⟩, ⟨areaIndex (0,1,7),true,(129883/1000000)⟩, ⟨areaIndex (0,7,8),true,(121749/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60391/500000)⟩, ⟨areaIndex (1,7,8),true,(23167/200000)⟩, ⟨areaIndex (2,4,9),true,(617/5000)⟩,
   ⟨areaIndex (4,5,9),false,(164401/250000)⟩, ⟨areaIndex (2,4,5),false,(876737/1000000)⟩, ⟨areaIndex (2,5,9),true,(85599/250000)⟩,
   ⟨areaIndex (2,3,8),false,(333721/500000)⟩, ⟨areaIndex (4,7,9),true,(118643/1000000)⟩, ⟨areaIndex (1,5,8),true,(180843/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 84, 13, 367, 369, 357, 15],⟨areaIndex (3,7,9),true,(61517/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 353, 15, 90, 370, 358, 16],⟨areaIndex (3,8,9),true,(190247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[20, 352, 69, 357, 22, 397, 3],⟨areaIndex (0,1,8),true,(26027/200000)⟩⟩, .regular ⟨.polynomial 46,[5, 386, 350],⟨areaIndex (0,8,9),true,(307749/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 7, 353],⟨areaIndex (2,5,9),true,(171201/500000)⟩⟩, .regular ⟨.polynomial 28,[360, 3, 353],⟨areaIndex (3,5,9),true,(376247/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[374, 354, 1, 358, 12],⟨areaIndex (2,5,8),true,(14657/100000)⟩⟩, .regular ⟨.polynomial 36,[1, 115, 2, 384, 376, 7, 324],⟨areaIndex (1,7,9),true,(108093/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[381, 357, 368, 11, 376, 7, 325],⟨areaIndex (4,7,9),true,(118667/1000000)⟩⟩, .regular ⟨.polynomial 15,[14],⟨areaIndex (2,4,5),false,(4383/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[350, 1, 2, 386, 7, 395, 6],⟨areaIndex (0,7,8),true,(15219/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[1, 363, 4, 100, 380, 368, 5],⟨areaIndex (3,8,9),true,(190297/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(190297/1000000)⟩, ⟨areaIndex (0,7,8),true,(15219/125000)⟩, ⟨areaIndex (2,4,5),false,(4383/5000)⟩,
   ⟨areaIndex (4,7,9),true,(118667/1000000)⟩, ⟨areaIndex (1,7,9),true,(108093/1000000)⟩, ⟨areaIndex (2,5,8),true,(14657/100000)⟩,
   ⟨areaIndex (3,5,9),true,(376247/1000000)⟩, ⟨areaIndex (2,5,9),true,(171201/500000)⟩, ⟨areaIndex (0,8,9),true,(307749/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(26027/200000)⟩, ⟨areaIndex (3,8,9),true,(190247/1000000)⟩, ⟨areaIndex (3,7,9),true,(61517/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 46,[1, 395, 359],⟨areaIndex (0,8,9),true,(38469/125000)⟩⟩, .regular ⟨.polynomial 28,[368, 1, 361],⟨areaIndex (3,5,9),true,(376297/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(376297/1000000)⟩, ⟨areaIndex (0,8,9),true,(38469/125000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(38469/125000)⟩, ⟨areaIndex (2,4,8),true,(150559/500000)⟩, ⟨areaIndex (3,5,9),true,(376297/1000000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmStage1
