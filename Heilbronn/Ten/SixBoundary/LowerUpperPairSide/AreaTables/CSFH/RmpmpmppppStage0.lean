module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((143963/500000),(907/1000)), ((119863/1000000),(664909/1000000)), ((21133/200000),(788577/1000000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(911779913/1226562500)⟩,
   ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (911779913/1226562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (415356701/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 0 4 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 0 3 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 5 1 2 4 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 7 9 0 1 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,4,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,1,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,1,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,3,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,8,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 7 0 1 3 4

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 7 1 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 1 3 4

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,3,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,7,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,3,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-1),[(0,4,7),(0,3,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(0,3,7)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (0,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 2 4 0 3 7 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,3,4,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 30, 24],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[32, 27, 31, 28, 3],⟨areaIndex (2,5,7),true,(20813/200000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 20, 41, 0, 3],⟨areaIndex (1,5,7),true,(50843/500000)⟩⟩, .regular ⟨.polynomial 3,[42, 13, 0, 20, 2],⟨areaIndex (1,5,8),true,(47471/500000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 14, 2, 21, 3],⟨areaIndex (2,5,8),true,(47613/500000)⟩⟩, .regular ⟨.polynomial 5,[56, 41, 52, 45, 54, 43, 14],⟨areaIndex (4,7,9),true,(93703/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[33, 44, 20, 52, 32, 45, 11],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩, .regular ⟨.polynomial 7,[23, 65, 54, 38, 59, 0, 7],⟨areaIndex (0,3,7),true,(93703/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 26, 34, 47, 51, 29, 9],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩, .regular ⟨.polynomial 9,[48, 56, 63, 42, 72, 25, 18],⟨areaIndex (5,7,9),true,(5967/50000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 1, 30],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩, .regular ⟨.polynomial 11,[46, 7, 24],⟨areaIndex (1,4,5),true,(140471/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(140471/500000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (5,7,9),true,(5967/50000)⟩,
   ⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (0,3,7),true,(93703/1000000)⟩, ⟨areaIndex (2,5,7),true,(130197/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93703/1000000)⟩, ⟨areaIndex (2,5,8),true,(47613/500000)⟩, ⟨areaIndex (1,5,8),true,(47471/500000)⟩,
   ⟨areaIndex (1,5,7),true,(50843/500000)⟩, ⟨areaIndex (2,5,7),true,(20813/200000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[37, 7, 25],⟨areaIndex (2,4,5),true,(140613/500000)⟩⟩, .regular ⟨.polynomial 13,[39, 36, 7],⟨areaIndex (2,4,9),true,(279703/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[69],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩,
   .regular ⟨.polynomial 15,[80],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,4,9),false,(359387/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (2,4,5),false,(720297/1000000)⟩⟩, .regular ⟨.polynomial 17,[31],⟨areaIndex (2,5,9),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 18,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[52],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(359387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 61, 15, 85, 79, 64, 51],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(359387/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,9),false,(907/1000)⟩, ⟨areaIndex (2,4,5),false,(720297/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(359387/500000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,4),false,(71131/100000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,4,9),true,(279703/1000000)⟩, ⟨areaIndex (2,4,5),true,(140613/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 59, 74, 85, 9, 7],⟨areaIndex (1,3,8),false,(313367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[32, 1, 72, 82, 80, 57, 44],⟨areaIndex (3,4,7),true,(933/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[33, 2, 73, 83, 79, 55, 41],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[33, 44, 75, 80, 74, 43, 17],⟨areaIndex (7,8,9),true,(95783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 1, 62, 66, 69, 56, 50],⟨areaIndex (2,7,9),true,(603/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[32, 42, 25, 64, 72, 55, 22],⟨areaIndex (2,7,8),true,(24231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 4, 56, 60, 74, 69, 18],⟨areaIndex (1,5,7),true,(97539/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 5, 57, 61, 73, 68, 66],⟨areaIndex (1,7,8),true,(23413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 58, 62, 11, 53],⟨areaIndex (3,5,7),false,(33013/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 7, 59, 63, 14, 11],⟨areaIndex (4,5,7),false,(71687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[16, 28, 5, 60, 99, 98, 94],⟨areaIndex (0,1,7),true,(74137/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 45, 8, 52, 66, 28],⟨areaIndex (2,5,8),true,(116091/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(116091/1000000)⟩, ⟨areaIndex (0,1,7),true,(74137/500000)⟩, ⟨areaIndex (4,5,7),false,(71687/125000)⟩,
   ⟨areaIndex (3,5,7),false,(33013/50000)⟩, ⟨areaIndex (1,7,8),true,(23413/200000)⟩, ⟨areaIndex (1,5,7),true,(97539/500000)⟩,
   ⟨areaIndex (2,7,8),true,(24231/250000)⟩, ⟨areaIndex (2,7,9),true,(603/5000)⟩, ⟨areaIndex (7,8,9),true,(95783/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,4,7),true,(933/6250)⟩, ⟨areaIndex (1,3,8),false,(313367/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 46, 47, 49, 100, 99, 1],⟨areaIndex (0,1,8),true,(1057/8000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 47, 48, 50, 96, 95, 94],⟨areaIndex (0,2,8),true,(61581/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 48],⟨areaIndex (1,3,5),true,(143383/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 49],⟨areaIndex (2,3,5),true,(348387/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 32, 78],⟨areaIndex (0,1,3),true,(334977/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 91, 76],⟨areaIndex (0,1,4),true,(509/1600)⟩⟩,
   .regular ⟨.polynomial 24,[7, 89, 75],⟨areaIndex (0,1,9),true,(167137/500000)⟩⟩, .regular ⟨.polynomial 25,[5, 93, 68],⟨areaIndex (0,2,4),true,(154581/500000)⟩⟩,
   .regular ⟨.polynomial 26,[82, 35, 18],⟨areaIndex (1,3,4),true,(34497/100000)⟩⟩, .regular ⟨.polynomial 27,[83, 13, 18],⟨areaIndex (1,3,8),true,(32799/100000)⟩⟩,
   .regular ⟨.polynomial 28,[71, 10, 59],⟨areaIndex (2,4,5),true,(302091/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 18, 19],⟨areaIndex (2,8,9),true,(313307/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(313307/1000000)⟩, ⟨areaIndex (2,4,5),true,(302091/1000000)⟩, ⟨areaIndex (1,3,8),true,(32799/100000)⟩,
   ⟨areaIndex (1,3,4),true,(34497/100000)⟩, ⟨areaIndex (0,2,4),true,(154581/500000)⟩, ⟨areaIndex (0,1,9),true,(167137/500000)⟩,
   ⟨areaIndex (0,1,4),true,(509/1600)⟩, ⟨areaIndex (0,1,3),true,(334977/1000000)⟩, ⟨areaIndex (2,3,5),true,(348387/500000)⟩,
   ⟨areaIndex (1,3,5),true,(143383/200000)⟩, ⟨areaIndex (0,2,8),true,(61581/500000)⟩, ⟨areaIndex (0,1,8),true,(1057/8000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[65, 21, 58],⟨areaIndex (3,5,7),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 31,[114, 10, 112, 95, 34],⟨areaIndex (1,2,5),true,(26117/250000)⟩⟩,
   .regular ⟨.polynomial 32,[96, 1, 88, 10, 54],⟨areaIndex (2,3,7),true,(23497/250000)⟩⟩, .regular ⟨.polynomial 33,[12, 70, 87, 72, 34],⟨areaIndex (3,5,9),true,(26117/250000)⟩⟩,
   .regular ⟨.polynomial 34,[115, 12, 106, 2, 56],⟨areaIndex (0,2,5),true,(94879/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 63, 22, 70, 20],⟨areaIndex (1,5,8),true,(128457/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 64, 47, 71, 21],⟨areaIndex (2,5,8),true,(116481/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 93, 69, 101, 81, 16, 38],⟨areaIndex (2,5,7),true,(83713/500000)⟩⟩,
   .regular ⟨.polynomial 7,[72, 3, 103, 16, 108, 0, 36],⟨areaIndex (0,3,7),true,(98339/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 83, 112, 100, 15, 6, 40],⟨areaIndex (0,2,7),true,(24133/200000)⟩⟩,
   .regular ⟨.polynomial 36,[104, 72, 19, 84, 8, 32, 37],⟨areaIndex (1,4,7),true,(119311/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 106, 114, 92, 17, 75, 44],⟨areaIndex (4,7,9),true,(60759/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(60759/500000)⟩, ⟨areaIndex (1,4,7),true,(119311/1000000)⟩, ⟨areaIndex (0,2,7),true,(24133/200000)⟩,
   ⟨areaIndex (0,3,7),true,(98339/1000000)⟩, ⟨areaIndex (2,5,7),true,(83713/500000)⟩, ⟨areaIndex (2,5,8),true,(116481/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(128457/1000000)⟩, ⟨areaIndex (0,2,5),true,(94879/1000000)⟩, ⟨areaIndex (3,5,9),true,(26117/250000)⟩,
   ⟨areaIndex (2,3,7),true,(23497/250000)⟩, ⟨areaIndex (1,2,5),true,(26117/250000)⟩, ⟨areaIndex (3,5,7),true,(12157/40000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[21, 107, 114, 93, 123, 76, 45],⟨areaIndex (5,7,9),true,(17557/125000)⟩⟩, .regular ⟨.polynomial 38,[26, 4, 99],⟨areaIndex (0,1,3),true,(339613/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 109, 33],⟨areaIndex (0,2,9),true,(66853/200000)⟩⟩, .regular ⟨.polynomial 10,[101, 4, 37],⟨areaIndex (1,3,4),true,(361591/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[99, 10, 77],⟨areaIndex (1,4,5),true,(314457/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 91, 39],⟨areaIndex (2,3,4),true,(84067/250000)⟩⟩,
   .regular ⟨.polynomial 41,[45, 15, 10],⟨areaIndex (3,5,7),false,(322793/500000)⟩⟩, .regular ⟨.polynomial 12,[92, 12, 80],⟨areaIndex (2,4,5),true,(302481/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (0,3,4),false,(660387/1000000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (0,1,4),false,(638409/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[28],⟨areaIndex (1,3,4),false,(1091/1600)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (2,4,9),false,(697519/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(697519/1000000)⟩, ⟨areaIndex (1,3,4),false,(1091/1600)⟩, ⟨areaIndex (0,1,4),false,(638409/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(660387/1000000)⟩, ⟨areaIndex (2,4,5),true,(302481/1000000)⟩, ⟨areaIndex (3,5,7),false,(322793/500000)⟩,
   ⟨areaIndex (2,3,4),true,(84067/250000)⟩, ⟨areaIndex (1,4,5),true,(314457/1000000)⟩, ⟨areaIndex (1,3,4),true,(361591/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(66853/200000)⟩, ⟨areaIndex (0,1,3),true,(339613/1000000)⟩, ⟨areaIndex (5,7,9),true,(17557/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 42 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [123, 3] ⟨areaIndex (0,3,7),true,(49447/500000)⟩, .regular ⟨.polynomial 18,[33],⟨areaIndex (3,4,5),false,(151613/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8],⟨areaIndex (2,4,5),false,(165933/250000)⟩⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (2,3,4),false,(697519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[61, 114, 3, 41, 13, 117, 104],⟨areaIndex (2,7,9),true,(3103/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 112, 127, 40, 62, 6],⟨areaIndex (1,3,8),false,(9498/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 113, 128, 41, 133, 14],⟨areaIndex (3,4,8),true,(93317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[87, 112, 126, 44, 132, 33, 94],⟨areaIndex (3,7,8),true,(61199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[87, 3, 127, 22, 135, 14, 99],⟨areaIndex (3,4,7),true,(9929/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[87, 98, 129, 134, 146, 127, 31],⟨areaIndex (1,2,8),true,(94211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[88, 99, 130, 135, 129, 98, 21],⟨areaIndex (7,8,9),true,(49007/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 3, 51, 121, 124, 111, 35],⟨areaIndex (2,7,9),true,(25341/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(25341/200000)⟩, ⟨areaIndex (7,8,9),true,(49007/500000)⟩, ⟨areaIndex (1,2,8),true,(94211/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(9929/62500)⟩, ⟨areaIndex (3,7,8),true,(61199/500000)⟩, ⟨areaIndex (3,4,8),true,(93317/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(9498/15625)⟩, ⟨areaIndex (2,7,9),true,(3103/25000)⟩, ⟨areaIndex (2,3,4),false,(697519/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(165933/250000)⟩, ⟨areaIndex (3,4,5),false,(151613/500000)⟩, ⟨areaIndex (0,3,7),true,(49447/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[87, 97, 30, 119, 127, 110, 28],⟨areaIndex (2,7,8),true,(100851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 4, 111, 34, 35, 46, 20],⟨areaIndex (1,5,7),true,(10721/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 5, 112, 35, 4, 40, 121],⟨areaIndex (1,7,8),true,(62303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 6, 113, 36, 12, 13],⟨areaIndex (4,5,7),false,(526231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[16, 28, 4, 114, 153, 46, 45],⟨areaIndex (0,1,7),true,(166063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[22, 99, 9, 106, 135, 39, 132],⟨areaIndex (1,2,8),true,(47587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[23, 100, 10, 107, 50, 34],⟨areaIndex (2,5,8),true,(31123/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 101, 102, 104, 49, 154, 2],⟨areaIndex (0,1,8),true,(72849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 102, 103, 105, 48, 39, 34],⟨areaIndex (0,2,8),true,(68653/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 103, 104, 106, 112, 41, 109],⟨areaIndex (3,8,9),true,(47513/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 104],⟨areaIndex (1,3,5),true,(90557/125000)⟩⟩, .regular ⟨.polynomial 21,[10, 105],⟨areaIndex (2,3,5),true,(700701/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(700701/1000000)⟩, ⟨areaIndex (1,3,5),true,(90557/125000)⟩, ⟨areaIndex (3,8,9),true,(47513/500000)⟩,
   ⟨areaIndex (0,2,8),true,(68653/500000)⟩, ⟨areaIndex (0,1,8),true,(72849/500000)⟩, ⟨areaIndex (2,5,8),true,(31123/250000)⟩,
   ⟨areaIndex (1,2,8),true,(47587/500000)⟩, ⟨areaIndex (0,1,7),true,(166063/1000000)⟩, ⟨areaIndex (4,5,7),false,(526231/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(62303/500000)⟩, ⟨areaIndex (1,5,7),true,(10721/50000)⟩, ⟨areaIndex (2,7,8),true,(100851/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[7, 23, 134],⟨areaIndex (0,1,3),true,(357957/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 147, 132],⟨areaIndex (0,1,4),true,(165849/500000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 145, 131],⟨areaIndex (0,1,9),true,(352063/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 149, 124],⟨areaIndex (0,2,4),true,(161653/500000)⟩⟩,
   .regular ⟨.polynomial 43,[153, 150, 21],⟨areaIndex (0,3,4),true,(279317/1000000)⟩⟩, .regular ⟨.polynomial 26,[139, 42, 20],⟨areaIndex (1,3,4),true,(14847/40000)⟩⟩,
   .regular ⟨.polynomial 27,[140, 15, 22],⟨areaIndex (1,3,8),true,(85001/250000)⟩⟩, .regular ⟨.polynomial 44,[52, 129, 22],⟨areaIndex (2,3,4),true,(86463/250000)⟩⟩,
   .regular ⟨.polynomial 28,[129, 13, 117],⟨areaIndex (2,4,5),true,(77623/250000)⟩⟩, .regular ⟨.polynomial 29,[20, 21, 22],⟨areaIndex (2,8,9),true,(32557/100000)⟩⟩,
   .regular ⟨.polynomial 30,[123, 26, 116],⟨areaIndex (3,5,7),true,(154199/500000)⟩⟩, .regular ⟨.polynomial 31,[172, 12, 170, 153, 92],⟨areaIndex (1,2,5),true,(105441/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(105441/1000000)⟩, ⟨areaIndex (3,5,7),true,(154199/500000)⟩, ⟨areaIndex (2,8,9),true,(32557/100000)⟩,
   ⟨areaIndex (2,4,5),true,(77623/250000)⟩, ⟨areaIndex (2,3,4),true,(86463/250000)⟩, ⟨areaIndex (1,3,8),true,(85001/250000)⟩,
   ⟨areaIndex (1,3,4),true,(14847/40000)⟩, ⟨areaIndex (0,3,4),true,(279317/1000000)⟩, ⟨areaIndex (0,2,4),true,(161653/500000)⟩,
   ⟨areaIndex (0,1,9),true,(352063/1000000)⟩, ⟨areaIndex (0,1,4),true,(165849/500000)⟩, ⟨areaIndex (0,1,3),true,(357957/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[154, 1, 146, 12, 112],⟨areaIndex (2,3,7),true,(94777/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 128, 145, 130, 38],⟨areaIndex (3,5,9),true,(111491/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 145, 160, 8, 40],⟨areaIndex (3,4,8),true,(2369/25000)⟩⟩, .regular ⟨.polynomial 3,[16, 121, 25, 128, 44],⟨areaIndex (1,5,8),true,(135249/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 122, 56, 129, 45],⟨areaIndex (2,5,8),true,(62529/500000)⟩⟩, .regular ⟨.polynomial 6,[8, 151, 127, 159, 139, 18, 42],⟨areaIndex (2,5,7),true,(179207/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[130, 14, 161, 10, 166, 140, 42],⟨areaIndex (0,3,7),true,(50809/500000)⟩⟩, .regular ⟨.polynomial 35,[18, 141, 14, 158, 17, 6, 44],⟨areaIndex (0,2,7),true,(133021/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[162, 130, 21, 142, 8, 35, 95],⟨areaIndex (1,4,7),true,(60679/500000)⟩⟩, .regular ⟨.polynomial 37,[15, 164, 16, 150, 19, 133, 102],⟨areaIndex (4,7,9),true,(12669/100000)⟩⟩,
   .regular ⟨.polynomial 9,[23, 165, 172, 151, 181, 134, 103],⟨areaIndex (5,7,9),true,(141429/1000000)⟩⟩, .regular ⟨.polynomial 38,[30, 4, 157],⟨areaIndex (0,1,3),true,(360681/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(360681/1000000)⟩, ⟨areaIndex (5,7,9),true,(141429/1000000)⟩, ⟨areaIndex (4,7,9),true,(12669/100000)⟩,
   ⟨areaIndex (1,4,7),true,(60679/500000)⟩, ⟨areaIndex (0,2,7),true,(133021/1000000)⟩, ⟨areaIndex (0,3,7),true,(50809/500000)⟩,
   ⟨areaIndex (2,5,7),true,(179207/1000000)⟩, ⟨areaIndex (2,5,8),true,(62529/500000)⟩, ⟨areaIndex (1,5,8),true,(135249/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(2369/25000)⟩, ⟨areaIndex (3,5,9),true,(111491/1000000)⟩, ⟨areaIndex (2,3,7),true,(94777/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[173, 170, 9],⟨areaIndex (0,3,4),true,(7019/25000)⟩⟩, .regular ⟨.polynomial 10,[159, 4, 40],⟨areaIndex (1,3,4),true,(186611/500000)⟩⟩,
   .regular ⟨.polynomial 11,[157, 10, 135],⟨areaIndex (1,4,5),true,(321249/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 149, 42],⟨areaIndex (2,3,4),true,(346641/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[103, 15, 10],⟨areaIndex (3,5,7),false,(79127/125000)⟩⟩, .regular ⟨.polynomial 12,[150, 12, 138],⟨areaIndex (2,4,5),true,(155529/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,3),false,(17981/25000)⟩⟩, .regular ⟨.polynomial 14,[7],⟨areaIndex (0,3,4),false,(639319/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6],⟨areaIndex (0,1,4),false,(313389/500000)⟩⟩, .regular ⟨.polynomial 15,[31],⟨areaIndex (1,3,4),false,(334151/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (2,4,9),false,(344471/500000)⟩⟩, .support 42 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [182, 3] ⟨areaIndex (0,3,7),true,(327/3125)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(327/3125)⟩, ⟨areaIndex (2,4,9),false,(344471/500000)⟩, ⟨areaIndex (1,3,4),false,(334151/500000)⟩,
   ⟨areaIndex (0,1,4),false,(313389/500000)⟩, ⟨areaIndex (0,3,4),false,(639319/1000000)⟩, ⟨areaIndex (0,1,3),false,(17981/25000)⟩,
   ⟨areaIndex (2,4,5),true,(155529/500000)⟩, ⟨areaIndex (3,5,7),false,(79127/125000)⟩, ⟨areaIndex (2,3,4),true,(346641/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(321249/1000000)⟩, ⟨areaIndex (1,3,4),true,(186611/500000)⟩, ⟨areaIndex (0,3,4),true,(7019/25000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[36],⟨areaIndex (3,4,5),false,(299299/1000000)⟩⟩, .regular ⟨.polynomial 19,[9],⟨areaIndex (2,4,5),false,(653359/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8],⟨areaIndex (2,3,4),false,(344471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[6, 170, 185, 43, 8, 5],⟨areaIndex (1,3,8),false,(15017/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[7, 171, 186, 44, 15, 14],⟨areaIndex (3,4,8),true,(24259/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[145, 170, 184, 48, 190, 34, 43],⟨areaIndex (3,7,8),true,(62177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[145, 54, 185, 22, 17, 14, 157],⟨areaIndex (3,4,7),true,(161269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[145, 156, 187, 192, 186, 155, 20],⟨areaIndex (7,8,9),true,(98117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 2, 53, 178, 181, 168, 34],⟨areaIndex (2,7,9),true,(129007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[144, 154, 29, 176, 184, 167, 27],⟨areaIndex (2,7,8),true,(51047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 3, 168, 33, 34, 47, 19],⟨areaIndex (1,5,7),true,(21869/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 4, 169, 34, 53, 40, 178],⟨areaIndex (1,7,8),true,(126851/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(126851/1000000)⟩, ⟨areaIndex (1,5,7),true,(21869/100000)⟩, ⟨areaIndex (2,7,8),true,(51047/500000)⟩,
   ⟨areaIndex (2,7,9),true,(129007/1000000)⟩, ⟨areaIndex (7,8,9),true,(98117/1000000)⟩, ⟨areaIndex (3,4,7),true,(161269/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(62177/500000)⟩, ⟨areaIndex (3,4,8),true,(24259/250000)⟩, ⟨areaIndex (1,3,8),false,(15017/25000)⟩,
   ⟨areaIndex (2,3,4),false,(344471/500000)⟩, ⟨areaIndex (2,4,5),false,(653359/1000000)⟩, ⟨areaIndex (3,4,5),false,(299299/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[123, 37, 30, 35, 10, 11],⟨areaIndex (4,5,7),false,(515131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[14, 27, 4, 171, 210, 47, 46],⟨areaIndex (0,1,7),true,(172667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[21, 156, 8, 163, 192, 38, 189],⟨areaIndex (1,2,8),true,(95443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[22, 157, 9, 164, 51, 33],⟨areaIndex (2,5,8),true,(16159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 158, 159, 161, 50, 211, 2],⟨areaIndex (0,1,8),true,(37619/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 159, 160, 162, 168, 39, 165],⟨areaIndex (3,8,9),true,(48169/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 160],⟨areaIndex (1,3,5),true,(726701/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 161],⟨areaIndex (2,3,5),true,(87743/125000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 20, 190],⟨areaIndex (0,1,3),true,(370307/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 203, 188],⟨areaIndex (0,1,4),true,(84119/250000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 201, 187],⟨areaIndex (0,1,9),true,(358667/1000000)⟩⟩, .regular ⟨.polynomial 43,[208, 205, 18],⟨areaIndex (0,3,4),true,(70759/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(70759/250000)⟩, ⟨areaIndex (0,1,9),true,(358667/1000000)⟩, ⟨areaIndex (0,1,4),true,(84119/250000)⟩,
   ⟨areaIndex (0,1,3),true,(370307/1000000)⟩, ⟨areaIndex (2,3,5),true,(87743/125000)⟩, ⟨areaIndex (1,3,5),true,(726701/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(48169/500000)⟩, ⟨areaIndex (0,1,8),true,(37619/250000)⟩, ⟨areaIndex (2,5,8),true,(16159/125000)⟩,
   ⟨areaIndex (1,2,8),true,(95443/1000000)⟩, ⟨areaIndex (0,1,7),true,(172667/1000000)⟩, ⟨areaIndex (4,5,7),false,(515131/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[194, 39, 17],⟨areaIndex (1,3,4),true,(375627/1000000)⟩⟩, .regular ⟨.polynomial 27,[195, 13, 19],⟨areaIndex (1,3,8),true,(68841/200000)⟩⟩,
   .regular ⟨.polynomial 28,[183, 10, 171],⟨areaIndex (2,4,5),true,(39409/125000)⟩⟩, .regular ⟨.polynomial 29,[17, 18, 19],⟨areaIndex (2,8,9),true,(164609/500000)⟩⟩,
   .regular ⟨.polynomial 30,[177, 22, 170],⟨areaIndex (3,5,7),true,(155177/500000)⟩⟩, .regular ⟨.polynomial 31,[226, 10, 224, 207, 34],⟨areaIndex (1,2,5),true,(105989/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[208, 1, 200, 10, 166],⟨areaIndex (2,3,7),true,(47539/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 182, 199, 184, 33],⟨areaIndex (3,5,9),true,(28517/250000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 199, 214, 7, 35],⟨areaIndex (3,4,8),true,(97731/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 175, 22, 182, 40],⟨areaIndex (1,5,8),true,(34723/250000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 176, 52, 183, 41],⟨areaIndex (2,5,8),true,(64727/500000)⟩⟩, .regular ⟨.polynomial 6,[8, 205, 181, 213, 193, 16, 37],⟨areaIndex (2,5,7),true,(11489/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(11489/62500)⟩, ⟨areaIndex (2,5,8),true,(64727/500000)⟩, ⟨areaIndex (1,5,8),true,(34723/250000)⟩,
   ⟨areaIndex (3,4,8),true,(97731/1000000)⟩, ⟨areaIndex (3,5,9),true,(28517/250000)⟩, ⟨areaIndex (2,3,7),true,(47539/500000)⟩,
   ⟨areaIndex (1,2,5),true,(105989/1000000)⟩, ⟨areaIndex (3,5,7),true,(155177/500000)⟩, ⟨areaIndex (2,8,9),true,(164609/500000)⟩,
   ⟨areaIndex (2,4,5),true,(39409/125000)⟩, ⟨areaIndex (1,3,8),true,(68841/200000)⟩, ⟨areaIndex (1,3,4),true,(375627/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[15, 194, 12, 211, 14, 5, 38],⟨areaIndex (0,2,7),true,(34697/250000)⟩⟩, .regular ⟨.polynomial 36,[215, 183, 18, 195, 7, 30, 148],⟨areaIndex (1,4,7),true,(24393/200000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 217, 14, 203, 16, 186, 43],⟨areaIndex (4,7,9),true,(64337/500000)⟩⟩, .regular ⟨.polynomial 47,[224, 221, 6],⟨areaIndex (0,3,4),true,(283731/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[210, 2, 33],⟨areaIndex (1,3,4),true,(188117/500000)⟩⟩, .regular ⟨.polynomial 11,[208, 7, 186],⟨areaIndex (1,4,5),true,(81223/250000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 200, 35],⟨areaIndex (2,3,4),true,(349347/1000000)⟩⟩, .regular ⟨.polynomial 41,[154, 12, 7],⟨areaIndex (3,5,7),false,(314049/500000)⟩⟩,
   .regular ⟨.polynomial 12,[201, 9, 189],⟨areaIndex (2,4,5),true,(157727/500000)⟩⟩, .regular ⟨.polynomial 13,[203, 36, 6],⟨areaIndex (2,4,9),true,(350681/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (0,1,3),false,(716269/1000000)⟩⟩, .regular ⟨.polynomial 14,[26],⟨areaIndex (0,3,4),false,(629693/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(629693/1000000)⟩, ⟨areaIndex (0,1,3),false,(716269/1000000)⟩, ⟨areaIndex (2,4,9),true,(350681/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(157727/500000)⟩, ⟨areaIndex (3,5,7),false,(314049/500000)⟩, ⟨areaIndex (2,3,4),true,(349347/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(81223/250000)⟩, ⟨areaIndex (1,3,4),true,(188117/500000)⟩, ⟨areaIndex (0,3,4),true,(283731/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(64337/500000)⟩, ⟨areaIndex (1,4,7),true,(24393/200000)⟩, ⟨areaIndex (0,2,7),true,(34697/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 15,[7],⟨areaIndex (0,1,4),false,(311883/500000)⟩⟩, .regular ⟨.polynomial 15,[27],⟨areaIndex (1,3,4),false,(165881/250000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,9),false,(342273/500000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,5),false,(649319/1000000)⟩⟩,
   .support 42 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [235, 4] ⟨areaIndex (0,3,7),true,(21453/200000)⟩, .regular ⟨.polynomial 18,[33],⟨areaIndex (3,4,5),false,(37257/125000)⟩⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(342273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[6, 222, 237, 38, 8, 5],⟨areaIndex (1,3,8),false,(298377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[7, 223, 238, 39, 16, 15],⟨areaIndex (3,4,8),true,(98397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[197, 222, 236, 43, 242, 31, 39],⟨areaIndex (3,7,8),true,(62601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[197, 49, 237, 21, 18, 15, 209],⟨areaIndex (3,4,7),true,(81403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 2, 241, 244, 238, 207, 20],⟨areaIndex (7,8,9),true,(24567/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(24567/250000)⟩, ⟨areaIndex (3,4,7),true,(81403/500000)⟩, ⟨areaIndex (3,7,8),true,(62601/500000)⟩,
   ⟨areaIndex (3,4,8),true,(98397/1000000)⟩, ⟨areaIndex (1,3,8),false,(298377/500000)⟩, ⟨areaIndex (2,3,4),false,(342273/500000)⟩,
   ⟨areaIndex (3,4,5),false,(37257/125000)⟩, ⟨areaIndex (0,3,7),true,(21453/200000)⟩, ⟨areaIndex (2,4,5),false,(649319/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(342273/500000)⟩, ⟨areaIndex (1,3,4),false,(165881/250000)⟩, ⟨areaIndex (0,1,4),false,(311883/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 2, 48, 230, 233, 220, 32],⟨areaIndex (2,7,9),true,(32453/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[196, 206, 27, 228, 236, 219, 25],⟨areaIndex (2,7,8),true,(102581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 3, 220, 31, 32, 43, 20],⟨areaIndex (1,5,7),true,(2759/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 4, 221, 32, 48, 37, 230],⟨areaIndex (1,7,8),true,(31927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[175, 35, 28, 33, 12, 10],⟨areaIndex (4,5,7),false,(255031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[14, 26, 4, 223, 262, 43, 42],⟨areaIndex (0,1,7),true,(175263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[22, 208, 8, 215, 244, 36, 241],⟨areaIndex (1,2,8),true,(95589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[23, 209, 9, 216, 47, 31],⟨areaIndex (2,5,8),true,(8197/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 210, 211, 213, 46, 263, 2],⟨areaIndex (0,1,8),true,(19049/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 211, 212, 214, 220, 37, 217],⟨areaIndex (3,8,9),true,(96841/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 212],⟨areaIndex (1,3,5),true,(363779/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 213],⟨areaIndex (2,3,5),true,(702431/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(702431/1000000)⟩, ⟨areaIndex (1,3,5),true,(363779/500000)⟩, ⟨areaIndex (3,8,9),true,(96841/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(19049/125000)⟩, ⟨areaIndex (2,5,8),true,(8197/62500)⟩, ⟨areaIndex (1,2,8),true,(95589/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(175263/1000000)⟩, ⟨areaIndex (4,5,7),false,(255031/500000)⟩, ⟨areaIndex (1,7,8),true,(31927/250000)⟩,
   ⟨areaIndex (1,5,7),true,(2759/12500)⟩, ⟨areaIndex (2,7,8),true,(102581/1000000)⟩, ⟨areaIndex (2,7,9),true,(32453/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[6, 19, 242],⟨areaIndex (0,1,3),true,(46941/125000)⟩⟩, .regular ⟨.polynomial 23,[4, 255, 240],⟨areaIndex (0,1,4),true,(42299/125000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 253, 239],⟨areaIndex (0,1,9),true,(361263/1000000)⟩⟩, .regular ⟨.polynomial 43,[260, 257, 18],⟨areaIndex (0,3,4),true,(284397/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[246, 38, 17],⟨areaIndex (1,3,4),true,(377771/1000000)⟩⟩, .regular ⟨.polynomial 27,[247, 13, 19],⟨areaIndex (1,3,8),true,(34591/100000)⟩⟩,
   .regular ⟨.polynomial 28,[235, 10, 223],⟨areaIndex (2,4,5),true,(9911/31250)⟩⟩, .regular ⟨.polynomial 29,[17, 18, 19],⟨areaIndex (2,8,9),true,(330661/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[229, 22, 222],⟨areaIndex (3,5,7),true,(155601/500000)⟩⟩, .regular ⟨.polynomial 31,[278, 10, 276, 259, 34],⟨areaIndex (1,2,5),true,(5327/50000)⟩⟩,
   .regular ⟨.polynomial 32,[260, 1, 252, 10, 218],⟨areaIndex (2,3,7),true,(95203/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 234, 251, 236, 33],⟨areaIndex (3,5,9),true,(115009/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(115009/1000000)⟩, ⟨areaIndex (2,3,7),true,(95203/1000000)⟩, ⟨areaIndex (1,2,5),true,(5327/50000)⟩,
   ⟨areaIndex (3,5,7),true,(155601/500000)⟩, ⟨areaIndex (2,8,9),true,(330661/1000000)⟩, ⟨areaIndex (2,4,5),true,(9911/31250)⟩,
   ⟨areaIndex (1,3,8),true,(34591/100000)⟩, ⟨areaIndex (1,3,4),true,(377771/1000000)⟩, ⟨areaIndex (0,3,4),true,(284397/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(361263/1000000)⟩, ⟨areaIndex (0,1,4),true,(42299/125000)⟩, ⟨areaIndex (0,1,3),true,(46941/125000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[8, 251, 266, 7, 35],⟨areaIndex (3,4,8),true,(3949/40000)⟩⟩, .regular ⟨.polynomial 3,[14, 227, 22, 234, 41],⟨areaIndex (1,5,8),true,(140407/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 228, 50, 235, 42],⟨areaIndex (2,5,8),true,(16403/125000)⟩⟩, .regular ⟨.polynomial 6,[8, 257, 233, 265, 245, 16, 37],⟨areaIndex (2,5,7),true,(46383/250000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 246, 12, 263, 14, 5, 38],⟨areaIndex (0,2,7),true,(17631/125000)⟩⟩, .regular ⟨.polynomial 36,[267, 235, 18, 247, 7, 30, 200],⟨areaIndex (1,4,7),true,(30583/250000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 269, 14, 255, 16, 238, 43],⟨areaIndex (4,7,9),true,(16239/125000)⟩⟩, .regular ⟨.polynomial 47,[276, 273, 6],⟨areaIndex (0,3,4),true,(11389/40000)⟩⟩,
   .regular ⟨.polynomial 10,[262, 2, 33],⟨areaIndex (1,3,4),true,(189069/500000)⟩⟩, .regular ⟨.polynomial 11,[260, 7, 238],⟨areaIndex (1,4,5),true,(326407/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 252, 35],⟨areaIndex (2,3,4),true,(351009/1000000)⟩⟩, .regular ⟨.polynomial 41,[206, 12, 7],⟨areaIndex (3,5,7),false,(125253/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(125253/200000)⟩, ⟨areaIndex (2,3,4),true,(351009/1000000)⟩, ⟨areaIndex (1,4,5),true,(326407/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(189069/500000)⟩, ⟨areaIndex (0,3,4),true,(11389/40000)⟩, ⟨areaIndex (4,7,9),true,(16239/125000)⟩,
   ⟨areaIndex (1,4,7),true,(30583/250000)⟩, ⟨areaIndex (0,2,7),true,(17631/125000)⟩, ⟨areaIndex (2,5,7),true,(46383/250000)⟩,
   ⟨areaIndex (2,5,8),true,(16403/125000)⟩, ⟨areaIndex (1,5,8),true,(140407/1000000)⟩, ⟨areaIndex (3,4,8),true,(3949/40000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 12,[253, 9, 241],⟨areaIndex (2,4,5),true,(39653/125000)⟩⟩, .regular ⟨.polynomial 13,[255, 36, 6],⟨areaIndex (2,4,9),true,(88181/250000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (0,1,3),false,(28611/40000)⟩⟩, .regular ⟨.polynomial 14,[26],⟨areaIndex (0,3,4),false,(78059/125000)⟩⟩,
   .regular ⟨.polynomial 15,[7],⟨areaIndex (0,1,4),false,(310931/500000)⟩⟩, .regular ⟨.polynomial 15,[27],⟨areaIndex (1,3,4),false,(82701/125000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,9),false,(85347/125000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,5),false,(161819/250000)⟩⟩,
   .support 42 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [287, 4] ⟨areaIndex (0,3,7),true,(108689/1000000)⟩, .regular ⟨.polynomial 18,[33],⟨areaIndex (3,4,5),false,(297569/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(85347/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[6, 274, 289, 38, 8, 5],⟨areaIndex (1,3,8),false,(297577/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(297577/500000)⟩, ⟨areaIndex (2,3,4),false,(85347/125000)⟩, ⟨areaIndex (3,4,5),false,(297569/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(108689/1000000)⟩, ⟨areaIndex (2,4,5),false,(161819/250000)⟩, ⟨areaIndex (2,4,9),false,(85347/125000)⟩,
   ⟨areaIndex (1,3,4),false,(82701/125000)⟩, ⟨areaIndex (0,1,4),false,(310931/500000)⟩, ⟨areaIndex (0,3,4),false,(78059/125000)⟩,
   ⟨areaIndex (0,1,3),false,(28611/40000)⟩, ⟨areaIndex (2,4,9),true,(88181/250000)⟩, ⟨areaIndex (2,4,5),true,(39653/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[7, 275, 290, 39, 16, 15],⟨areaIndex (3,4,8),true,(99131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[249, 274, 288, 43, 294, 31, 39],⟨areaIndex (3,7,8),true,(62773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[249, 49, 289, 21, 18, 15, 261],⟨areaIndex (3,4,7),true,(40859/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 2, 293, 296, 290, 259, 20],⟨areaIndex (7,8,9),true,(98497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 2, 48, 282, 285, 272, 32],⟨areaIndex (2,7,9),true,(130137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[248, 258, 27, 280, 288, 271, 25],⟨areaIndex (2,7,8),true,(102761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 3, 272, 31, 32, 43, 20],⟨areaIndex (1,5,7),true,(44357/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 4, 273, 32, 48, 37, 282],⟨areaIndex (1,7,8),true,(32017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[227, 35, 28, 33, 12, 10],⟨areaIndex (4,5,7),false,(507801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[14, 26, 4, 275, 314, 43, 42],⟨areaIndex (0,1,7),true,(176311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[22, 260, 8, 267, 296, 36, 293],⟨areaIndex (1,2,8),true,(47857/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[23, 261, 9, 268, 47, 31],⟨areaIndex (2,5,8),true,(65931/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(65931/500000)⟩, ⟨areaIndex (1,2,8),true,(47857/500000)⟩, ⟨areaIndex (0,1,7),true,(176311/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(507801/1000000)⟩, ⟨areaIndex (1,7,8),true,(32017/250000)⟩, ⟨areaIndex (1,5,7),true,(44357/200000)⟩,
   ⟨areaIndex (2,7,8),true,(102761/1000000)⟩, ⟨areaIndex (2,7,9),true,(130137/1000000)⟩, ⟨areaIndex (7,8,9),true,(98497/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(40859/250000)⟩, ⟨areaIndex (3,7,8),true,(62773/500000)⟩, ⟨areaIndex (3,4,8),true,(99131/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 262, 263, 265, 46, 315, 2],⟨areaIndex (0,1,8),true,(153199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 263, 264, 266, 272, 37, 269],⟨areaIndex (3,8,9),true,(9703/100000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 264],⟨areaIndex (1,3,5),true,(363959/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 265],⟨areaIndex (2,3,5),true,(702611/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 19, 294],⟨areaIndex (0,1,3),true,(189/500)⟩⟩, .regular ⟨.polynomial 23,[4, 307, 292],⟨areaIndex (0,1,4),true,(339199/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 305, 291],⟨areaIndex (0,1,9),true,(362311/1000000)⟩⟩, .regular ⟨.polynomial 43,[312, 309, 18],⟨areaIndex (0,3,4),true,(285131/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[298, 38, 17],⟨areaIndex (1,3,4),true,(23673/62500)⟩⟩, .regular ⟨.polynomial 27,[299, 13, 19],⟨areaIndex (1,3,8),true,(173307/500000)⟩⟩,
   .regular ⟨.polynomial 28,[287, 10, 275],⟨areaIndex (2,4,5),true,(158931/500000)⟩⟩, .regular ⟨.polynomial 29,[17, 18, 19],⟨areaIndex (2,8,9),true,(66279/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(66279/200000)⟩, ⟨areaIndex (2,4,5),true,(158931/500000)⟩, ⟨areaIndex (1,3,8),true,(173307/500000)⟩,
   ⟨areaIndex (1,3,4),true,(23673/62500)⟩, ⟨areaIndex (0,3,4),true,(285131/1000000)⟩, ⟨areaIndex (0,1,9),true,(362311/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(339199/1000000)⟩, ⟨areaIndex (0,1,3),true,(189/500)⟩, ⟨areaIndex (2,3,5),true,(702611/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(363959/500000)⟩, ⟨areaIndex (3,8,9),true,(9703/100000)⟩, ⟨areaIndex (0,1,8),true,(153199/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[281, 22, 274],⟨areaIndex (3,5,7),true,(155773/500000)⟩⟩, .regular ⟨.polynomial 31,[330, 10, 328, 311, 34],⟨areaIndex (1,2,5),true,(21347/200000)⟩⟩,
   .regular ⟨.polynomial 32,[312, 1, 304, 10, 270],⟨areaIndex (2,3,7),true,(23813/250000)⟩⟩, .regular ⟨.polynomial 33,[12, 286, 303, 288, 33],⟨areaIndex (3,5,9),true,(115393/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 303, 318, 7, 35],⟨areaIndex (3,4,8),true,(49643/500000)⟩⟩, .regular ⟨.polynomial 3,[14, 279, 22, 286, 41],⟨areaIndex (1,5,8),true,(14103/100000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 280, 50, 287, 42],⟨areaIndex (2,5,8),true,(8243/62500)⟩⟩, .regular ⟨.polynomial 6,[8, 309, 285, 317, 297, 16, 37],⟨areaIndex (2,5,7),true,(186219/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 298, 12, 315, 14, 5, 38],⟨areaIndex (0,2,7),true,(4439/31250)⟩⟩, .regular ⟨.polynomial 36,[319, 287, 18, 299, 7, 30, 252],⟨areaIndex (1,4,7),true,(61239/500000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 321, 14, 307, 16, 290, 43],⟨areaIndex (4,7,9),true,(65211/500000)⟩⟩, .regular ⟨.polynomial 47,[328, 325, 6],⟨areaIndex (0,3,4),true,(142643/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(142643/500000)⟩, ⟨areaIndex (4,7,9),true,(65211/500000)⟩, ⟨areaIndex (1,4,7),true,(61239/500000)⟩,
   ⟨areaIndex (0,2,7),true,(4439/31250)⟩, ⟨areaIndex (2,5,7),true,(186219/1000000)⟩, ⟨areaIndex (2,5,8),true,(8243/62500)⟩,
   ⟨areaIndex (1,5,8),true,(14103/100000)⟩, ⟨areaIndex (3,4,8),true,(49643/500000)⟩, ⟨areaIndex (3,5,9),true,(115393/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(23813/250000)⟩, ⟨areaIndex (1,2,5),true,(21347/200000)⟩, ⟨areaIndex (3,5,7),true,(155773/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 10,[314, 2, 33],⟨areaIndex (1,3,4),true,(189457/500000)⟩⟩, .regular ⟨.polynomial 11,[312, 7, 290],⟨areaIndex (1,4,5),true,(32703/100000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 304, 35],⟨areaIndex (2,3,4),true,(43961/125000)⟩⟩, .regular ⟨.polynomial 41,[258, 12, 7],⟨areaIndex (3,5,7),false,(625529/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[305, 9, 293],⟨areaIndex (2,4,5),true,(4967/15625)⟩⟩, .regular ⟨.polynomial 13,[307, 36, 6],⟨areaIndex (2,4,9),true,(353559/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (0,1,3),false,(357357/500000)⟩⟩, .regular ⟨.polynomial 14,[26],⟨areaIndex (0,3,4),false,(311/500)⟩⟩,
   .regular ⟨.polynomial 15,[7],⟨areaIndex (0,1,4),false,(310543/500000)⟩⟩, .regular ⟨.polynomial 15,[27],⟨areaIndex (1,3,4),false,(660801/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,9),false,(10658/15625)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,5),false,(646441/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(646441/1000000)⟩, ⟨areaIndex (2,4,9),false,(10658/15625)⟩, ⟨areaIndex (1,3,4),false,(660801/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(310543/500000)⟩, ⟨areaIndex (0,3,4),false,(311/500)⟩, ⟨areaIndex (0,1,3),false,(357357/500000)⟩,
   ⟨areaIndex (2,4,9),true,(353559/1000000)⟩, ⟨areaIndex (2,4,5),true,(4967/15625)⟩, ⟨areaIndex (3,5,7),false,(625529/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(43961/125000)⟩, ⟨areaIndex (1,4,5),true,(32703/100000)⟩, ⟨areaIndex (1,3,4),true,(189457/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 42 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [339, 4] ⟨areaIndex (0,3,7),true,(109363/1000000)⟩, .regular ⟨.polynomial 18,[33],⟨areaIndex (3,4,5),false,(297389/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(10658/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[6, 326, 341, 38, 8, 5],⟨areaIndex (1,3,8),false,(594397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[7, 327, 342, 39, 16, 15],⟨areaIndex (3,4,8),true,(19891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[301, 326, 340, 43, 346, 31, 39],⟨areaIndex (3,7,8),true,(31421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[301, 49, 341, 21, 18, 15, 313],⟨areaIndex (3,4,7),true,(81861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 2, 345, 348, 342, 311, 20],⟨areaIndex (7,8,9),true,(19719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 2, 48, 334, 337, 324, 32],⟨areaIndex (2,7,9),true,(130299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[300, 310, 27, 332, 340, 323, 25],⟨areaIndex (2,7,8),true,(102833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 3, 324, 31, 32, 43, 20],⟨areaIndex (1,5,7),true,(22219/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 4, 325, 32, 48, 37, 334],⟨areaIndex (1,7,8),true,(128229/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(128229/1000000)⟩, ⟨areaIndex (1,5,7),true,(22219/100000)⟩, ⟨areaIndex (2,7,8),true,(102833/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(130299/1000000)⟩, ⟨areaIndex (7,8,9),true,(19719/200000)⟩, ⟨areaIndex (3,4,7),true,(81861/500000)⟩,
   ⟨areaIndex (3,7,8),true,(31421/250000)⟩, ⟨areaIndex (3,4,8),true,(19891/200000)⟩, ⟨areaIndex (1,3,8),false,(594397/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(10658/15625)⟩, ⟨areaIndex (3,4,5),false,(297389/1000000)⟩, ⟨areaIndex (0,3,7),true,(109363/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[279, 35, 28, 33, 12, 10],⟨areaIndex (4,5,7),false,(63361/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[14, 26, 4, 327, 366, 43, 42],⟨areaIndex (0,1,7),true,(176747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[22, 312, 8, 319, 348, 36, 345],⟨areaIndex (1,2,8),true,(95759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[23, 313, 9, 320, 47, 31],⟨areaIndex (2,5,8),true,(66073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 314, 315, 317, 46, 367, 2],⟨areaIndex (0,1,8),true,(2399/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 315, 316, 318, 324, 37, 321],⟨areaIndex (3,8,9),true,(24277/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 316],⟨areaIndex (1,3,5),true,(728079/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 317],⟨areaIndex (2,3,5),true,(702683/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 19, 346],⟨areaIndex (0,1,3),true,(37911/100000)⟩⟩, .regular ⟨.polynomial 23,[4, 359, 344],⟨areaIndex (0,1,4),true,(21221/62500)⟩⟩,
   .regular ⟨.polynomial 24,[8, 357, 343],⟨areaIndex (0,1,9),true,(362747/1000000)⟩⟩, .regular ⟨.polynomial 43,[364, 361, 18],⟨areaIndex (0,3,4),true,(57091/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(57091/200000)⟩, ⟨areaIndex (0,1,9),true,(362747/1000000)⟩, ⟨areaIndex (0,1,4),true,(21221/62500)⟩,
   ⟨areaIndex (0,1,3),true,(37911/100000)⟩, ⟨areaIndex (2,3,5),true,(702683/1000000)⟩, ⟨areaIndex (1,3,5),true,(728079/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(24277/250000)⟩, ⟨areaIndex (0,1,8),true,(2399/15625)⟩, ⟨areaIndex (2,5,8),true,(66073/500000)⟩,
   ⟨areaIndex (1,2,8),true,(95759/1000000)⟩, ⟨areaIndex (0,1,7),true,(176747/1000000)⟩, ⟨areaIndex (4,5,7),false,(63361/125000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[350, 38, 17],⟨areaIndex (1,3,4),true,(237/625)⟩⟩, .regular ⟨.polynomial 27,[351, 13, 19],⟨areaIndex (1,3,8),true,(346913/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[339, 10, 327],⟨areaIndex (2,4,5),true,(159073/500000)⟩⟩, .regular ⟨.polynomial 29,[17, 18, 19],⟨areaIndex (2,8,9),true,(331727/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[333, 22, 326],⟨areaIndex (3,5,7),true,(77921/250000)⟩⟩, .regular ⟨.polynomial 31,[382, 10, 380, 363, 34],⟨areaIndex (1,2,5),true,(2671/25000)⟩⟩,
   .regular ⟨.polynomial 32,[364, 1, 356, 10, 322],⟨areaIndex (2,3,7),true,(11909/125000)⟩⟩, .regular ⟨.polynomial 33,[12, 338, 355, 340, 33],⟨areaIndex (3,5,9),true,(115557/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 355, 370, 7, 35],⟨areaIndex (3,4,8),true,(99523/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 331, 22, 338, 41],⟨areaIndex (1,5,8),true,(883/6250)⟩⟩,
   .regular ⟨.polynomial 4,[14, 332, 50, 339, 42],⟨areaIndex (2,5,8),true,(33039/250000)⟩⟩, .regular ⟨.polynomial 6,[8, 361, 337, 369, 349, 16, 37],⟨areaIndex (2,5,7),true,(186509/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(186509/1000000)⟩, ⟨areaIndex (2,5,8),true,(33039/250000)⟩, ⟨areaIndex (1,5,8),true,(883/6250)⟩,
   ⟨areaIndex (3,4,8),true,(99523/1000000)⟩, ⟨areaIndex (3,5,9),true,(115557/1000000)⟩, ⟨areaIndex (2,3,7),true,(11909/125000)⟩,
   ⟨areaIndex (1,2,5),true,(2671/25000)⟩, ⟨areaIndex (3,5,7),true,(77921/250000)⟩, ⟨areaIndex (2,8,9),true,(331727/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(159073/500000)⟩, ⟨areaIndex (1,3,8),true,(346913/1000000)⟩, ⟨areaIndex (1,3,4),true,(237/625)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 35,[15, 350, 12, 367, 14, 5, 38],⟨areaIndex (0,2,7),true,(71241/500000)⟩⟩, .regular ⟨.polynomial 36,[371, 339, 18, 351, 7, 30, 304],⟨areaIndex (1,4,7),true,(122547/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 373, 14, 359, 16, 342, 43],⟨areaIndex (4,7,9),true,(130667/1000000)⟩⟩, .regular ⟨.polynomial 47,[380, 377, 6],⟨areaIndex (0,3,4),true,(285523/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[366, 2, 33],⟨areaIndex (1,3,4),true,(379269/1000000)⟩⟩, .regular ⟨.polynomial 11,[364, 7, 342],⟨areaIndex (1,4,5),true,(4091/12500)⟩⟩,
   .regular ⟨.polynomial 40,[11, 356, 35],⟨areaIndex (2,3,4),true,(175997/500000)⟩⟩, .regular ⟨.polynomial 41,[310, 12, 7],⟨areaIndex (3,5,7),false,(625219/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[357, 9, 345],⟨areaIndex (2,4,5),true,(79539/250000)⟩⟩, .regular ⟨.polynomial 13,[359, 36, 6],⟨areaIndex (2,4,9),true,(176983/500000)⟩⟩,
   .regular ⟨.polynomial 14,[6],⟨areaIndex (0,1,3),false,(714477/1000000)⟩⟩, .regular ⟨.polynomial 14,[26],⟨areaIndex (0,3,4),false,(62089/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(62089/100000)⟩, ⟨areaIndex (0,1,3),false,(714477/1000000)⟩, ⟨areaIndex (2,4,9),true,(176983/500000)⟩,
   ⟨areaIndex (2,4,5),true,(79539/250000)⟩, ⟨areaIndex (3,5,7),false,(625219/1000000)⟩, ⟨areaIndex (2,3,4),true,(175997/500000)⟩,
   ⟨areaIndex (1,4,5),true,(4091/12500)⟩, ⟨areaIndex (1,3,4),true,(379269/1000000)⟩, ⟨areaIndex (0,3,4),true,(285523/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(130667/1000000)⟩, ⟨areaIndex (1,4,7),true,(122547/1000000)⟩, ⟨areaIndex (0,2,7),true,(71241/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 15,[7],⟨areaIndex (0,1,4),false,(620731/1000000)⟩⟩, .regular ⟨.polynomial 15,[27],⟨areaIndex (1,3,4),false,(41279/62500)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,9),false,(170461/250000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,5),false,(323017/500000)⟩⟩,
   .support 42 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [391, 4] ⟨areaIndex (0,3,7),true,(54833/500000)⟩, .regular ⟨.polynomial 18,[33],⟨areaIndex (3,4,5),false,(297317/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(170461/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[6, 378, 393, 38, 8, 5],⟨areaIndex (1,3,8),false,(74259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[7, 379, 394, 39, 16, 15],⟨areaIndex (3,4,8),true,(99601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[353, 378, 392, 43, 398, 31, 39],⟨areaIndex (3,7,8),true,(125743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[353, 49, 393, 21, 18, 15, 365],⟨areaIndex (3,4,7),true,(163853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[11, 2, 397, 400, 394, 363, 20],⟨areaIndex (7,8,9),true,(98641/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(98641/1000000)⟩, ⟨areaIndex (3,4,7),true,(163853/1000000)⟩, ⟨areaIndex (3,7,8),true,(125743/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(99601/1000000)⟩, ⟨areaIndex (1,3,8),false,(74259/125000)⟩, ⟨areaIndex (2,3,4),false,(170461/250000)⟩,
   ⟨areaIndex (3,4,5),false,(297317/1000000)⟩, ⟨areaIndex (0,3,7),true,(54833/500000)⟩, ⟨areaIndex (2,4,5),false,(323017/500000)⟩,
   ⟨areaIndex (2,4,9),false,(170461/250000)⟩, ⟨areaIndex (1,3,4),false,(41279/62500)⟩, ⟨areaIndex (0,1,4),false,(620731/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 2, 48, 386, 389, 376, 32],⟨areaIndex (2,7,9),true,(130371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[352, 362, 27, 384, 392, 375, 25],⟨areaIndex (2,7,8),true,(6429/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 3, 376, 31, 32, 43, 20],⟨areaIndex (1,5,7),true,(1779/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 4, 377, 32, 48, 37, 386],⟨areaIndex (1,7,8),true,(25659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[331, 35, 28, 33, 12, 10],⟨areaIndex (4,5,7),false,(506467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[14, 26, 4, 379, 418, 43, 42],⟨areaIndex (0,1,7),true,(17693/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[22, 364, 8, 371, 400, 36, 397],⟨areaIndex (1,2,8),true,(95783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[23, 365, 9, 372, 47, 31],⟨areaIndex (2,5,8),true,(26453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[3, 366, 367, 369, 46, 419, 2],⟨areaIndex (0,1,8),true,(153681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 367, 368, 370, 376, 37, 373],⟨areaIndex (3,8,9),true,(48571/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 368],⟨areaIndex (1,3,5),true,(145629/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 369],⟨areaIndex (2,3,5),true,(351357/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(351357/500000)⟩, ⟨areaIndex (1,3,5),true,(145629/200000)⟩, ⟨areaIndex (3,8,9),true,(48571/500000)⟩,
   ⟨areaIndex (0,1,8),true,(153681/1000000)⟩, ⟨areaIndex (2,5,8),true,(26453/200000)⟩, ⟨areaIndex (1,2,8),true,(95783/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(17693/100000)⟩, ⟨areaIndex (4,5,7),false,(506467/1000000)⟩, ⟨areaIndex (1,7,8),true,(25659/200000)⟩,
   ⟨areaIndex (1,5,7),true,(1779/8000)⟩, ⟨areaIndex (2,7,8),true,(6429/62500)⟩, ⟨areaIndex (2,7,9),true,(130371/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[6, 19, 398],⟨areaIndex (0,1,3),true,(94899/250000)⟩⟩, .regular ⟨.polynomial 23,[4, 411, 396],⟨areaIndex (0,1,4),true,(339681/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 409, 395],⟨areaIndex (0,1,9),true,(36293/100000)⟩⟩, .regular ⟨.polynomial 43,[416, 413, 18],⟨areaIndex (0,3,4),true,(285601/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[402, 38, 17],⟨areaIndex (1,3,4),true,(1897/5000)⟩⟩, .regular ⟨.polynomial 27,[403, 13, 19],⟨areaIndex (1,3,8),true,(173519/500000)⟩⟩,
   .regular ⟨.polynomial 28,[391, 10, 379],⟨areaIndex (2,4,5),true,(63653/200000)⟩⟩, .regular ⟨.polynomial 29,[17, 18, 19],⟨areaIndex (2,8,9),true,(82969/250000)⟩⟩,
   .regular ⟨.polynomial 30,[385, 22, 378],⟨areaIndex (3,5,7),true,(311743/1000000)⟩⟩, .regular ⟨.polynomial 31,[434, 10, 432, 415, 34],⟨areaIndex (1,2,5),true,(26721/250000)⟩⟩,
   .regular ⟨.polynomial 32,[416, 1, 408, 10, 374],⟨areaIndex (2,3,7),true,(95281/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 390, 407, 392, 33],⟨areaIndex (3,5,9),true,(37/320)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(37/320)⟩, ⟨areaIndex (2,3,7),true,(95281/1000000)⟩, ⟨areaIndex (1,2,5),true,(26721/250000)⟩,
   ⟨areaIndex (3,5,7),true,(311743/1000000)⟩, ⟨areaIndex (2,8,9),true,(82969/250000)⟩, ⟨areaIndex (2,4,5),true,(63653/200000)⟩,
   ⟨areaIndex (1,3,8),true,(173519/500000)⟩, ⟨areaIndex (1,3,4),true,(1897/5000)⟩, ⟨areaIndex (0,3,4),true,(285601/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(36293/100000)⟩, ⟨areaIndex (0,1,4),true,(339681/1000000)⟩, ⟨areaIndex (0,1,3),true,(94899/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 45,[8, 407, 422, 7, 35],⟨areaIndex (3,4,8),true,(6227/62500)⟩⟩, .regular ⟨.polynomial 3,[14, 383, 22, 390, 41],⟨areaIndex (1,5,8),true,(141387/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 384, 50, 391, 42],⟨areaIndex (2,5,8),true,(13227/100000)⟩⟩, .regular ⟨.polynomial 6,[8, 413, 389, 421, 401, 16, 37],⟨areaIndex (2,5,7),true,(186631/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 402, 12, 419, 14, 5, 38],⟨areaIndex (0,2,7),true,(14267/100000)⟩⟩, .regular ⟨.polynomial 36,[423, 391, 18, 403, 7, 30, 356],⟨areaIndex (1,4,7),true,(122577/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 425, 14, 411, 16, 394, 43],⟨areaIndex (4,7,9),true,(65387/500000)⟩⟩, .regular ⟨.polynomial 47,[432, 429, 6],⟨areaIndex (0,3,4),true,(4463/15625)⟩⟩,
   .regular ⟨.polynomial 10,[418, 2, 33],⟨areaIndex (1,3,4),true,(37943/100000)⟩⟩, .regular ⟨.polynomial 40,[10, 407, 34],⟨areaIndex (2,3,4),true,(176067/500000)⟩⟩,
   .regular ⟨.polynomial 41,[361, 11, 6],⟨areaIndex (3,5,7),false,(9767/15625)⟩⟩, .regular ⟨.polynomial 12,[408, 8, 396],⟨areaIndex (2,4,5),true,(31827/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(31827/100000)⟩, ⟨areaIndex (3,5,7),false,(9767/15625)⟩, ⟨areaIndex (2,3,4),true,(176067/500000)⟩,
   ⟨areaIndex (1,3,4),true,(37943/100000)⟩, ⟨areaIndex (0,3,4),true,(4463/15625)⟩, ⟨areaIndex (4,7,9),true,(65387/500000)⟩,
   ⟨areaIndex (1,4,7),true,(122577/1000000)⟩, ⟨areaIndex (0,2,7),true,(14267/100000)⟩, ⟨areaIndex (2,5,7),true,(186631/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(13227/100000)⟩, ⟨areaIndex (1,5,8),true,(141387/1000000)⟩, ⟨areaIndex (3,4,8),true,(6227/62500)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[410, 35, 5],⟨areaIndex (2,4,9),true,(70829/200000)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (0,1,3),false,(11162/15625)⟩⟩,
   .regular ⟨.polynomial 14,[25],⟨areaIndex (0,3,4),false,(155101/250000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (0,1,4),false,(62057/100000)⟩⟩,
   .regular ⟨.polynomial 15,[26],⟨areaIndex (1,3,4),false,(660319/1000000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,9),false,(68173/100000)⟩⟩,
   .regular ⟨.polynomial 16,[5],⟨areaIndex (2,4,5),false,(129171/200000)⟩⟩, .support 42 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [442, 4] ⟨areaIndex (0,3,7),true,(54899/500000)⟩,
   .regular ⟨.polynomial 18,[32],⟨areaIndex (3,4,5),false,(148643/500000)⟩⟩, .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(68173/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[6, 429, 444, 37, 8, 5],⟨areaIndex (1,3,8),false,(593927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[7, 430, 445, 38, 15, 14],⟨areaIndex (3,4,8),true,(99667/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(99667/1000000)⟩, ⟨areaIndex (1,3,8),false,(593927/1000000)⟩, ⟨areaIndex (2,3,4),false,(68173/100000)⟩,
   ⟨areaIndex (3,4,5),false,(148643/500000)⟩, ⟨areaIndex (0,3,7),true,(54899/500000)⟩, ⟨areaIndex (2,4,5),false,(129171/200000)⟩,
   ⟨areaIndex (2,4,9),false,(68173/100000)⟩, ⟨areaIndex (1,3,4),false,(660319/1000000)⟩, ⟨areaIndex (0,1,4),false,(62057/100000)⟩,
   ⟨areaIndex (0,3,4),false,(155101/250000)⟩, ⟨areaIndex (0,1,3),false,(11162/15625)⟩, ⟨areaIndex (2,4,9),true,(70829/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[404, 429, 443, 42, 449, 30, 38],⟨areaIndex (3,7,8),true,(125767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[404, 48, 444, 20, 17, 15, 416],⟨areaIndex (3,4,7),true,(20489/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 1, 46, 436, 439, 426, 30],⟨areaIndex (2,7,9),true,(32601/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[402, 412, 25, 434, 442, 425, 23],⟨areaIndex (2,7,8),true,(102877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 2, 426, 29, 45, 34, 435],⟨areaIndex (1,7,8),true,(32081/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[380, 32, 25, 30, 10, 8],⟨areaIndex (4,5,7),false,(126571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[12, 23, 3, 428, 467, 40, 39],⟨areaIndex (0,1,7),true,(177009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[20, 413, 6, 420, 449, 33, 446],⟨areaIndex (1,2,8),true,(95793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[2, 414, 415, 417, 42, 467, 1],⟨areaIndex (0,1,8),true,(9609/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 415, 416, 418, 424, 33, 421],⟨areaIndex (3,8,9),true,(24289/250000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 416],⟨areaIndex (2,3,5),true,(702727/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 15, 445],⟨areaIndex (0,1,3),true,(379807/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(379807/1000000)⟩, ⟨areaIndex (2,3,5),true,(702727/1000000)⟩, ⟨areaIndex (3,8,9),true,(24289/250000)⟩,
   ⟨areaIndex (0,1,8),true,(9609/62500)⟩, ⟨areaIndex (1,2,8),true,(95793/1000000)⟩, ⟨areaIndex (0,1,7),true,(177009/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(126571/250000)⟩, ⟨areaIndex (1,7,8),true,(32081/250000)⟩, ⟨areaIndex (2,7,8),true,(102877/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(32601/250000)⟩, ⟨areaIndex (3,4,7),true,(20489/125000)⟩, ⟨areaIndex (3,7,8),true,(125767/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 23,[3, 458, 443],⟨areaIndex (0,1,4),true,(10617/31250)⟩⟩, .regular ⟨.polynomial 43,[462, 459, 13],⟨areaIndex (0,3,4),true,(285667/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[448, 32, 12],⟨areaIndex (1,3,4),true,(379489/1000000)⟩⟩, .regular ⟨.polynomial 27,[449, 10, 14],⟨areaIndex (1,3,8),true,(347091/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[429, 15, 422],⟨areaIndex (3,5,7),true,(311767/1000000)⟩⟩, .regular ⟨.polynomial 32,[459, 0, 451, 6, 417],⟨areaIndex (2,3,7),true,(23821/250000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 449, 464, 3, 26],⟨areaIndex (3,4,8),true,(99681/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 425, 39, 432, 32],⟨areaIndex (2,5,8),true,(132317/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 442, 6, 459, 7, 2, 27],⟨areaIndex (0,2,7),true,(142751/1000000)⟩⟩, .regular ⟨.polynomial 47,[470, 467, 2],⟨areaIndex (0,3,4),true,(285681/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 444, 20],⟨areaIndex (2,3,4),true,(88049/250000)⟩⟩, .regular ⟨.polynomial 12,[444, 3, 432],⟨areaIndex (2,4,5),true,(318317/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(318317/1000000)⟩, ⟨areaIndex (2,3,4),true,(88049/250000)⟩, ⟨areaIndex (0,3,4),true,(285681/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(142751/1000000)⟩, ⟨areaIndex (2,5,8),true,(132317/1000000)⟩, ⟨areaIndex (3,4,8),true,(99681/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(23821/250000)⟩, ⟨areaIndex (3,5,7),true,(311767/1000000)⟩, ⟨areaIndex (1,3,8),true,(347091/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(379489/1000000)⟩, ⟨areaIndex (0,3,4),true,(285667/1000000)⟩, ⟨areaIndex (0,1,4),true,(10617/31250)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 19,[0],⟨areaIndex (2,3,4),false,(681683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[429, 454, 468, 18, 474, 9, 15],⟨areaIndex (3,7,8),true,(62889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[429, 23, 469, 5, 4, 3, 441],⟨areaIndex (3,4,7),true,(81969/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[2, 0, 449, 9, 19, 11, 458],⟨areaIndex (1,7,8),true,(8021/62500)⟩⟩,
   .regular ⟨.polynomial 20,[0, 434],⟨areaIndex (1,3,5),true,(364093/500000)⟩⟩, .regular ⟨.polynomial 30,[442, 3, 435],⟨areaIndex (3,5,7),true,(155889/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(155889/500000)⟩, ⟨areaIndex (1,3,5),true,(364093/500000)⟩, ⟨areaIndex (1,7,8),true,(8021/62500)⟩,
   ⟨areaIndex (3,4,7),true,(81969/500000)⟩, ⟨areaIndex (3,7,8),true,(62889/500000)⟩, ⟨areaIndex (2,3,4),false,(681683/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(364093/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(155889/500000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppppStage0
