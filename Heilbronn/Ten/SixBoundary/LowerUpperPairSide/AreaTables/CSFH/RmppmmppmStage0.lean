module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(631243/1000000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((66159/200000),(849749/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((454911/1000000),(862817/1000000)), ((119863/1000000),(38929/62500)), ((119471/1000000),(643569/1000000)), ((7061/20000),(89589/100000)), ((71/100),(1)), ((119863/1000000),(368199/500000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(323727994893/500000000000)⟩, ⟨areaIndex (2,4,5),false,(215571822623/250000000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(661531849/1000000000)⟩, ⟨areaIndex (1,5,9),false,(97213858661/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(747895535613/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(874344028789/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(371106841727/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(66159/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(134432765007/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(361220033799/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(80202401449/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(1326761613/10000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (323727994893/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (215571822623/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (661531849/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (97213858661/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (747895535613/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (874344028789/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (371106841727/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (66159/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (134432765007/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (361220033799/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (80202401449/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1326761613/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 8 1 2 3 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 8 2 3 4 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 1 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 3 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 7 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,7,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (3,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (4,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 7 1 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 9 0 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 9 0 2 5 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 5 0 3 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 8 0 1 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 4 8 0 2 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 7 9 0 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,3,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,4,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 9 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 38, 53, 41, 12],⟨areaIndex (1,2,5),true,(55449/500000)⟩⟩, .regular ⟨.polynomial 1,[54, 37, 52, 39, 5],⟨areaIndex (0,1,3),true,(200627/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[57, 35, 51, 43, 13],⟨areaIndex (1,2,4),true,(144939/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 31, 52, 34, 6],⟨areaIndex (0,2,7),true,(95881/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 32, 35, 33, 7],⟨areaIndex (2,5,7),true,(36017/250000)⟩⟩, .regular ⟨.polynomial 5,[3, 24, 52, 41, 10],⟨areaIndex (0,3,9),true,(97457/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 49, 38, 58, 5, 52, 11],⟨areaIndex (0,2,8),true,(101803/1000000)⟩⟩, .regular ⟨.polynomial 7,[40, 50, 32, 0, 39, 51, 8],⟨areaIndex (0,3,8),true,(1449/12500)⟩⟩,
   .regular ⟨.polynomial 8,[42, 57, 50, 5, 59, 36, 8],⟨areaIndex (0,1,7),true,(112779/1000000)⟩⟩, .regular ⟨.polynomial 9,[27, 58, 51, 42, 3, 37, 9],⟨areaIndex (0,3,7),true,(105959/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 30, 54, 42, 3, 35, 19],⟨areaIndex (2,4,8),true,(122257/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 28, 49, 39, 10, 35, 13],⟨areaIndex (1,4,7),true,(30059/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(30059/200000)⟩, ⟨areaIndex (2,4,8),true,(122257/1000000)⟩, ⟨areaIndex (0,3,7),true,(105959/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(112779/1000000)⟩, ⟨areaIndex (0,3,8),true,(1449/12500)⟩, ⟨areaIndex (0,2,8),true,(101803/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(97457/1000000)⟩, ⟨areaIndex (2,5,7),true,(36017/250000)⟩, ⟨areaIndex (0,2,7),true,(95881/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(144939/1000000)⟩, ⟨areaIndex (0,1,3),true,(200627/1000000)⟩, ⟨areaIndex (1,2,5),true,(55449/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[10, 28, 50, 56, 65, 35, 21],⟨areaIndex (1,4,8),true,(19013/200000)⟩⟩, .regular ⟨.polynomial 13,[51, 55, 60, 47, 66, 31, 25],⟨areaIndex (5,7,9),true,(122551/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 56, 48],⟨areaIndex (0,1,9),true,(298779/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 58, 35],⟨areaIndex (0,3,5),true,(1887/6250)⟩⟩,
   .regular ⟨.polynomial 16,[3, 51, 32],⟨areaIndex (1,4,5),true,(56213/200000)⟩⟩, .regular ⟨.polynomial 17,[5, 51, 32],⟨areaIndex (1,4,9),true,(67259/200000)⟩⟩,
   .regular ⟨.polynomial 18,[45],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[60],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 20,[65],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[32, 48, 64, 18, 70, 55, 44],⟨areaIndex (3,4,7),true,(123477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[31, 39, 66, 67, 19, 51, 18],⟨areaIndex (2,7,8),true,(24927/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(24927/250000)⟩, ⟨areaIndex (3,4,7),true,(123477/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (1,4,9),true,(67259/200000)⟩, ⟨areaIndex (1,4,5),true,(56213/200000)⟩, ⟨areaIndex (0,3,5),true,(1887/6250)⟩,
   ⟨areaIndex (0,1,9),true,(298779/1000000)⟩, ⟨areaIndex (5,7,9),true,(122551/1000000)⟩, ⟨areaIndex (1,4,8),true,(19013/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[32, 40, 67, 68, 14, 1, 45],⟨areaIndex (3,7,8),true,(64827/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[31, 56, 62, 65, 12, 14, 48],⟨areaIndex (4,7,8),true,(97197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[29, 3, 54, 57, 5, 10, 71],⟨areaIndex (0,5,7),true,(141111/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[30, 4, 55, 58, 7, 65, 10],⟨areaIndex (1,5,7),true,(325269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[31, 5, 56, 59, 6, 53],⟨areaIndex (3,5,7),false,(638909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[29, 44, 55, 57, 84, 83, 14],⟨areaIndex (0,1,7),true,(2004/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 43, 5, 50, 68, 2],⟨areaIndex (1,5,8),true,(33891/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 44, 6, 51, 63, 26],⟨areaIndex (2,5,8),true,(121989/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 45],⟨areaIndex (2,3,5),true,(349779/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 75, 67],⟨areaIndex (0,1,9),true,(19641/62500)⟩⟩,
   .regular ⟨.polynomial 24,[21, 3, 50],⟨areaIndex (1,4,5),true,(323629/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 69, 21],⟨areaIndex (1,5,9),true,(27041/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(27041/50000)⟩, ⟨areaIndex (1,4,5),true,(323629/1000000)⟩, ⟨areaIndex (0,1,9),true,(19641/62500)⟩,
   ⟨areaIndex (2,3,5),true,(349779/500000)⟩, ⟨areaIndex (2,5,8),true,(121989/1000000)⟩, ⟨areaIndex (1,5,8),true,(33891/250000)⟩,
   ⟨areaIndex (0,1,7),true,(2004/15625)⟩, ⟨areaIndex (3,5,7),false,(638909/1000000)⟩, ⟨areaIndex (1,5,7),true,(325269/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(141111/500000)⟩, ⟨areaIndex (4,7,8),true,(97197/1000000)⟩, ⟨areaIndex (3,7,8),true,(64827/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[67, 64, 13],⟨areaIndex (2,3,4),true,(309477/1000000)⟩⟩, .regular ⟨.polynomial 27,[26, 5, 53],⟨areaIndex (2,4,5),true,(168623/500000)⟩⟩,
   .regular ⟨.polynomial 28,[58, 13, 51],⟨areaIndex (3,5,7),true,(157827/500000)⟩⟩, .regular ⟨.polynomial 29,[55, 13, 52],⟨areaIndex (4,5,7),true,(283197/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[93, 22, 6, 5, 44],⟨areaIndex (0,1,4),true,(34197/250000)⟩⟩, .regular ⟨.polynomial 4,[8, 69, 72, 3, 44],⟨areaIndex (2,5,7),true,(36439/250000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 64, 72, 67, 45],⟨areaIndex (3,5,9),true,(5571/50000)⟩⟩, .regular ⟨.polynomial 32,[92, 68, 88, 6, 24],⟨areaIndex (0,3,4),true,(41587/250000)⟩⟩,
   .regular ⟨.polynomial 33,[23, 69, 89, 11, 25],⟨areaIndex (0,3,5),true,(30669/100000)⟩⟩, .regular ⟨.polynomial 34,[12, 58, 3, 65, 16],⟨areaIndex (2,5,8),true,(30761/250000)⟩⟩,
   .regular ⟨.polynomial 35,[84, 88, 3, 16, 82, 19, 50],⟨areaIndex (0,3,7),true,(6147/40000)⟩⟩, .regular ⟨.polynomial 36,[14, 13, 2, 86, 26, 83, 51],⟨areaIndex (0,2,3),true,(5243/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(5243/15625)⟩, ⟨areaIndex (0,3,7),true,(6147/40000)⟩, ⟨areaIndex (2,5,8),true,(30761/250000)⟩,
   ⟨areaIndex (0,3,5),true,(30669/100000)⟩, ⟨areaIndex (0,3,4),true,(41587/250000)⟩, ⟨areaIndex (3,5,9),true,(5571/50000)⟩,
   ⟨areaIndex (2,5,7),true,(36439/250000)⟩, ⟨areaIndex (0,1,4),true,(34197/250000)⟩, ⟨areaIndex (4,5,7),true,(283197/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(157827/500000)⟩, ⟨areaIndex (2,4,5),true,(168623/500000)⟩, ⟨areaIndex (2,3,4),true,(309477/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 37,[27, 82, 6, 14, 21, 87, 52],⟨areaIndex (0,2,7),true,(50403/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 3, 72, 28, 93, 16, 30],⟨areaIndex (0,3,8),true,(15461/100000)⟩⟩,
   .regular ⟨.polynomial 11,[91, 10, 88, 78, 30, 27, 28],⟨areaIndex (1,4,7),true,(93619/500000)⟩⟩, .regular ⟨.polynomial 39,[104, 65, 15, 95, 17, 67, 58],⟨areaIndex (1,4,8),true,(50089/500000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 68, 19, 96, 31, 75, 61],⟨areaIndex (2,4,8),true,(27771/200000)⟩⟩, .regular ⟨.polynomial 41,[20, 95, 8, 79, 32, 71, 64],⟨areaIndex (5,7,9),true,(27341/200000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 7, 85],⟨areaIndex (0,2,3),true,(347481/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 98, 75],⟨areaIndex (0,3,5),true,(34061/100000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 25, 72],⟨areaIndex (1,4,5),true,(164371/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 91, 72],⟨areaIndex (1,4,9),true,(186619/500000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 12, 74],⟨areaIndex (2,4,5),true,(354899/1000000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(645101/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(645101/1000000)⟩, ⟨areaIndex (2,4,5),true,(354899/1000000)⟩, ⟨areaIndex (1,4,9),true,(186619/500000)⟩,
   ⟨areaIndex (1,4,5),true,(164371/500000)⟩, ⟨areaIndex (0,3,5),true,(34061/100000)⟩, ⟨areaIndex (0,2,3),true,(347481/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(27341/200000)⟩, ⟨areaIndex (2,4,8),true,(27771/200000)⟩, ⟨areaIndex (1,4,8),true,(50089/500000)⟩,
   ⟨areaIndex (1,4,7),true,(93619/500000)⟩, ⟨areaIndex (0,3,8),true,(15461/100000)⟩, ⟨areaIndex (0,2,7),true,(50403/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[27],⟨areaIndex (3,4,5),false,(150221/500000)⟩⟩, .regular ⟨.polynomial 44,[24],⟨areaIndex (2,4,5),false,(690523/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[3],⟨areaIndex (2,3,4),false,(645101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[74, 94, 16, 14, 107, 10, 86],⟨areaIndex (4,7,8),true,(101059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[74, 90, 106, 15, 20, 27, 86],⟨areaIndex (3,4,7),true,(65919/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[73, 81, 108, 109, 16, 93, 23],⟨areaIndex (2,7,8),true,(10053/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[74, 82, 109, 110, 19, 1, 27],⟨areaIndex (3,7,8),true,(15741/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 2, 95, 98, 12, 116],⟨areaIndex (0,2,7),true,(12771/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 3, 96, 99, 47, 12, 113],⟨areaIndex (0,5,7),true,(287881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 4, 97, 100, 49, 107, 12],⟨areaIndex (1,5,7),true,(333321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 5, 98, 101, 37, 11],⟨areaIndex (2,5,7),true,(76007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 6, 99, 102, 49, 96],⟨areaIndex (3,5,7),false,(632081/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(632081/1000000)⟩, ⟨areaIndex (2,5,7),true,(76007/500000)⟩, ⟨areaIndex (1,5,7),true,(333321/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(287881/1000000)⟩, ⟨areaIndex (0,2,7),true,(12771/125000)⟩, ⟨areaIndex (3,7,8),true,(15741/100000)⟩,
   ⟨areaIndex (2,7,8),true,(10053/100000)⟩, ⟨areaIndex (3,4,7),true,(65919/500000)⟩, ⟨areaIndex (4,7,8),true,(101059/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(645101/1000000)⟩, ⟨areaIndex (2,4,5),false,(690523/1000000)⟩, ⟨areaIndex (3,4,5),false,(150221/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 7, 100, 103, 10, 11],⟨areaIndex (4,5,7),false,(26737/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[13, 88, 99, 101, 128, 32, 39],⟨areaIndex (0,1,7),true,(131209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 87, 7, 94, 19, 53, 6],⟨areaIndex (0,2,8),true,(91149/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 88, 8, 95, 113, 5],⟨areaIndex (1,5,8),true,(69107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 89, 9, 96, 43, 5],⟨areaIndex (2,5,8),true,(62647/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 90, 13, 93, 122, 8],⟨areaIndex (0,5,8),true,(98589/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 91],⟨areaIndex (2,3,5),true,(35019/50000)⟩⟩, .regular ⟨.polynomial 23,[5, 121, 113],⟨areaIndex (0,1,9),true,(317209/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 33, 111],⟨areaIndex (0,2,3),true,(348843/1000000)⟩⟩, .regular ⟨.polynomial 46,[31, 3, 101],⟨areaIndex (0,3,5),true,(346199/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[126, 4, 98],⟨areaIndex (0,4,5),true,(284589/1000000)⟩⟩, .regular ⟨.polynomial 24,[31, 7, 99],⟨areaIndex (1,4,5),true,(5178/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(5178/15625)⟩, ⟨areaIndex (0,4,5),true,(284589/1000000)⟩, ⟨areaIndex (0,3,5),true,(346199/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(348843/1000000)⟩, ⟨areaIndex (0,1,9),true,(317209/1000000)⟩, ⟨areaIndex (2,3,5),true,(35019/50000)⟩,
   ⟨areaIndex (0,5,8),true,(98589/1000000)⟩, ⟨areaIndex (2,5,8),true,(62647/500000)⟩, ⟨areaIndex (1,5,8),true,(69107/500000)⟩,
   ⟨areaIndex (0,2,8),true,(91149/500000)⟩, ⟨areaIndex (0,1,7),true,(131209/1000000)⟩, ⟨areaIndex (4,5,7),false,(26737/50000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[14, 118, 30],⟨areaIndex (1,5,9),true,(281513/500000)⟩⟩, .regular ⟨.polynomial 26,[116, 113, 20],⟨areaIndex (2,3,4),true,(158919/500000)⟩⟩,
   .regular ⟨.polynomial 27,[33, 9, 102],⟨areaIndex (2,4,5),true,(357149/1000000)⟩⟩, .regular ⟨.polynomial 28,[107, 20, 100],⟨areaIndex (3,5,7),true,(34341/100000)⟩⟩,
   .regular ⟨.polynomial 29,[104, 24, 101],⟨areaIndex (4,5,7),true,(287059/1000000)⟩⟩, .regular ⟨.polynomial 30,[142, 31, 9, 5, 93],⟨areaIndex (0,1,4),true,(143839/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 118, 121, 3, 27],⟨areaIndex (2,5,7),true,(152457/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 113, 121, 116, 28],⟨areaIndex (3,5,9),true,(14297/125000)⟩⟩,
   .regular ⟨.polynomial 32,[141, 117, 9, 6, 30],⟨areaIndex (0,3,4),true,(179641/1000000)⟩⟩, .regular ⟨.polynomial 48,[10, 106, 24, 109, 20],⟨areaIndex (0,5,8),true,(99561/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 107, 3, 114, 22],⟨areaIndex (2,5,8),true,(3137/25000)⟩⟩, .regular ⟨.polynomial 35,[133, 137, 3, 21, 131, 26, 99],⟨areaIndex (0,3,7),true,(156037/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(156037/1000000)⟩, ⟨areaIndex (2,5,8),true,(3137/25000)⟩, ⟨areaIndex (0,5,8),true,(99561/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(179641/1000000)⟩, ⟨areaIndex (3,5,9),true,(14297/125000)⟩, ⟨areaIndex (2,5,7),true,(152457/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(143839/1000000)⟩, ⟨areaIndex (4,5,7),true,(287059/1000000)⟩, ⟨areaIndex (3,5,7),true,(34341/100000)⟩,
   ⟨areaIndex (2,4,5),true,(357149/1000000)⟩, ⟨areaIndex (2,3,4),true,(158919/500000)⟩, ⟨areaIndex (1,5,9),true,(281513/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 7,[10, 2, 121, 21, 17, 140, 34],⟨areaIndex (0,3,8),true,(82353/500000)⟩⟩, .regular ⟨.polynomial 37,[76, 131, 6, 17, 28, 136, 101],⟨areaIndex (0,2,7),true,(103977/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[139, 9, 136, 126, 78, 33, 76],⟨areaIndex (1,4,7),true,(95499/500000)⟩⟩, .regular ⟨.polynomial 39,[152, 113, 14, 143, 19, 115, 106],⟨areaIndex (1,4,8),true,(102837/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 116, 21, 144, 79, 123, 109],⟨areaIndex (2,4,8),true,(140347/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 143, 19, 127, 80, 119, 112],⟨areaIndex (5,7,9),true,(28199/200000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 0, 127, 128, 15, 120, 80],⟨areaIndex (4,7,9),true,(23891/250000)⟩⟩, .regular ⟨.polynomial 42,[5, 7, 134],⟨areaIndex (0,2,3),true,(176507/500000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 10, 124],⟨areaIndex (0,3,5),true,(357267/1000000)⟩⟩, .regular ⟨.polynomial 50,[149, 11, 121],⟨areaIndex (0,4,5),true,(285561/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 30, 122],⟨areaIndex (1,4,5),true,(334051/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 141, 4],⟨areaIndex (1,4,9),true,(189781/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(189781/500000)⟩, ⟨areaIndex (1,4,5),true,(334051/1000000)⟩, ⟨areaIndex (0,4,5),true,(285561/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(357267/1000000)⟩, ⟨areaIndex (0,2,3),true,(176507/500000)⟩, ⟨areaIndex (4,7,9),true,(23891/250000)⟩,
   ⟨areaIndex (5,7,9),true,(28199/200000)⟩, ⟨areaIndex (2,4,8),true,(140347/1000000)⟩, ⟨areaIndex (1,4,8),true,(102837/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(95499/500000)⟩, ⟨areaIndex (0,2,7),true,(103977/1000000)⟩, ⟨areaIndex (0,3,8),true,(82353/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[7, 13, 124],⟨areaIndex (2,4,5),true,(358827/1000000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(641173/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(285561/1000000)⟩⟩, .regular ⟨.polynomial 21,[32],⟨areaIndex (3,4,5),false,(14981/50000)⟩⟩,
   .regular ⟨.polynomial 44,[26],⟨areaIndex (2,4,5),false,(341081/500000)⟩⟩, .regular ⟨.polynomial 44,[4],⟨areaIndex (2,3,4),false,(641173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[125, 145, 18, 16, 158, 13, 137],⟨areaIndex (4,7,8),true,(101449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[125, 141, 157, 17, 22, 29, 137],⟨areaIndex (3,4,7),true,(134739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[124, 132, 22, 160, 18, 144, 25],⟨areaIndex (2,7,8),true,(50879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[125, 133, 23, 161, 21, 1, 29],⟨areaIndex (3,7,8),true,(32667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 146, 149, 7, 13, 12],⟨areaIndex (0,5,7),true,(295961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 147, 150, 99, 157, 12],⟨areaIndex (1,5,7),true,(41803/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(41803/125000)⟩, ⟨areaIndex (0,5,7),true,(295961/1000000)⟩, ⟨areaIndex (3,7,8),true,(32667/200000)⟩,
   ⟨areaIndex (2,7,8),true,(50879/500000)⟩, ⟨areaIndex (3,4,7),true,(134739/1000000)⟩, ⟨areaIndex (4,7,8),true,(101449/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(641173/1000000)⟩, ⟨areaIndex (2,4,5),false,(341081/500000)⟩, ⟨areaIndex (3,4,5),false,(14981/50000)⟩,
   ⟨areaIndex (0,2,5),true,(285561/1000000)⟩, ⟨areaIndex (2,4,9),false,(641173/1000000)⟩, ⟨areaIndex (2,4,5),true,(358827/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 148, 151, 41, 11],⟨areaIndex (2,5,7),true,(76817/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 149, 152, 99, 146],⟨areaIndex (3,5,7),false,(630397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 150, 153, 9, 10],⟨areaIndex (4,5,7),false,(527731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[13, 20, 149, 151, 178, 33, 43],⟨areaIndex (0,1,7),true,(66447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 137, 6, 144, 20, 13, 26],⟨areaIndex (0,2,8),true,(46941/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 138, 7, 145, 163, 5],⟨areaIndex (1,5,8),true,(69373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 139, 8, 146, 47, 5],⟨areaIndex (2,5,8),true,(125989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 140, 12, 143, 21, 8],⟨areaIndex (0,5,8),true,(102479/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 141],⟨areaIndex (2,3,5),true,(87701/125000)⟩⟩, .regular ⟨.polynomial 23,[5, 171, 163],⟨areaIndex (0,1,9),true,(159447/500000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 2, 150],⟨areaIndex (0,3,5),true,(72037/200000)⟩⟩, .regular ⟨.polynomial 47,[175, 3, 147],⟨areaIndex (0,4,5),true,(288479/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(288479/1000000)⟩, ⟨areaIndex (0,3,5),true,(72037/200000)⟩, ⟨areaIndex (0,1,9),true,(159447/500000)⟩,
   ⟨areaIndex (2,3,5),true,(87701/125000)⟩, ⟨areaIndex (0,5,8),true,(102479/1000000)⟩, ⟨areaIndex (2,5,8),true,(125989/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(69373/500000)⟩, ⟨areaIndex (0,2,8),true,(46941/250000)⟩, ⟨areaIndex (0,1,7),true,(66447/500000)⟩,
   ⟨areaIndex (4,5,7),false,(527731/1000000)⟩, ⟨areaIndex (3,5,7),false,(630397/1000000)⟩, ⟨areaIndex (2,5,7),true,(76817/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[32, 6, 148],⟨areaIndex (1,4,5),true,(334583/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 167, 31],⟨areaIndex (1,5,9),true,(568419/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[165, 162, 18],⟨areaIndex (2,3,4),true,(320739/1000000)⟩⟩, .regular ⟨.polynomial 27,[34, 8, 151],⟨areaIndex (2,4,5),true,(44917/125000)⟩⟩,
   .regular ⟨.polynomial 28,[156, 18, 149],⟨areaIndex (3,5,7),true,(69867/200000)⟩⟩, .regular ⟨.polynomial 29,[153, 22, 150],⟨areaIndex (4,5,7),true,(287449/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[191, 30, 8, 5, 142],⟨areaIndex (0,1,4),true,(29213/200000)⟩⟩, .regular ⟨.polynomial 4,[10, 167, 170, 3, 25],⟨areaIndex (2,5,7),true,(76943/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 162, 170, 165, 26],⟨areaIndex (3,5,9),true,(23051/200000)⟩⟩, .regular ⟨.polynomial 32,[190, 166, 9, 6, 28],⟨areaIndex (0,3,4),true,(92441/500000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 155, 23, 158, 19],⟨areaIndex (0,5,8),true,(102993/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 156, 3, 163, 21],⟨areaIndex (2,5,8),true,(126207/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(126207/1000000)⟩, ⟨areaIndex (0,5,8),true,(102993/1000000)⟩, ⟨areaIndex (0,3,4),true,(92441/500000)⟩,
   ⟨areaIndex (3,5,9),true,(23051/200000)⟩, ⟨areaIndex (2,5,7),true,(76943/500000)⟩, ⟨areaIndex (0,1,4),true,(29213/200000)⟩,
   ⟨areaIndex (4,5,7),true,(287449/1000000)⟩, ⟨areaIndex (3,5,7),true,(69867/200000)⟩, ⟨areaIndex (2,4,5),true,(44917/125000)⟩,
   ⟨areaIndex (2,3,4),true,(320739/1000000)⟩, ⟨areaIndex (1,5,9),true,(568419/1000000)⟩, ⟨areaIndex (1,4,5),true,(334583/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[182, 186, 3, 20, 180, 25, 148],⟨areaIndex (0,3,7),true,(79337/500000)⟩⟩, .regular ⟨.polynomial 7,[10, 2, 170, 20, 16, 189, 32],⟨areaIndex (0,3,8),true,(84837/500000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 180, 6, 16, 27, 185, 150],⟨areaIndex (0,2,7),true,(106111/1000000)⟩⟩, .regular ⟨.polynomial 11,[188, 9, 185, 175, 127, 31, 125],⟨areaIndex (1,4,7),true,(192011/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[201, 162, 14, 192, 18, 164, 155],⟨areaIndex (1,4,8),true,(20717/200000)⟩⟩, .regular ⟨.polynomial 40,[45, 165, 20, 193, 38, 172, 158],⟨areaIndex (2,4,8),true,(14161/100000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 192, 19, 176, 39, 168, 161],⟨areaIndex (5,7,9),true,(143311/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 0, 176, 177, 15, 169, 129],⟨areaIndex (4,7,9),true,(97059/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 7, 183],⟨areaIndex (0,2,3),true,(71557/200000)⟩⟩, .regular ⟨.polynomial 15,[7, 10, 173],⟨areaIndex (0,3,5),true,(365667/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[198, 11, 170],⟨areaIndex (0,4,5),true,(288993/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 29, 171],⟨areaIndex (1,4,5),true,(335331/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(335331/1000000)⟩, ⟨areaIndex (0,4,5),true,(288993/1000000)⟩, ⟨areaIndex (0,3,5),true,(365667/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(71557/200000)⟩, ⟨areaIndex (4,7,9),true,(97059/1000000)⟩, ⟨areaIndex (5,7,9),true,(143311/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(14161/100000)⟩, ⟨areaIndex (1,4,8),true,(20717/200000)⟩, ⟨areaIndex (1,4,7),true,(192011/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(106111/1000000)⟩, ⟨areaIndex (0,3,8),true,(84837/500000)⟩, ⟨areaIndex (0,3,7),true,(79337/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[8, 190, 4],⟨areaIndex (1,4,9),true,(38207/100000)⟩⟩, .regular ⟨.polynomial 43,[7, 13, 173],⟨areaIndex (2,4,5),true,(360817/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(639183/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(288993/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[31],⟨areaIndex (3,4,5),false,(37299/125000)⟩⟩, .regular ⟨.polynomial 44,[26],⟨areaIndex (2,4,5),false,(679261/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4],⟨areaIndex (2,3,4),false,(639183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[174, 194, 18, 16, 207, 13, 186],⟨areaIndex (4,7,8),true,(101821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[174, 190, 206, 17, 22, 29, 186],⟨areaIndex (3,4,7),true,(135831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[173, 181, 22, 209, 18, 193, 25],⟨areaIndex (2,7,8),true,(102201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[174, 182, 23, 210, 21, 1, 29],⟨areaIndex (3,7,8),true,(8261/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 195, 198, 7, 13, 12],⟨areaIndex (0,5,7),true,(75037/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(75037/250000)⟩, ⟨areaIndex (3,7,8),true,(8261/50000)⟩, ⟨areaIndex (2,7,8),true,(102201/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(135831/1000000)⟩, ⟨areaIndex (4,7,8),true,(101821/1000000)⟩, ⟨areaIndex (2,3,4),false,(639183/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(679261/1000000)⟩, ⟨areaIndex (3,4,5),false,(37299/125000)⟩, ⟨areaIndex (0,2,5),true,(288993/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(639183/1000000)⟩, ⟨areaIndex (2,4,5),true,(360817/1000000)⟩, ⟨areaIndex (1,4,9),true,(38207/100000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 196, 199, 148, 206, 12],⟨areaIndex (1,5,7),true,(167391/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 197, 200, 40, 11],⟨areaIndex (2,5,7),true,(7729/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 198, 201, 148, 195],⟨areaIndex (3,5,7),false,(125907/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 199, 202, 9, 10],⟨areaIndex (4,5,7),false,(262507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[13, 20, 198, 200, 227, 33, 42],⟨areaIndex (0,1,7),true,(33397/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 186, 6, 193, 20, 13, 26],⟨areaIndex (0,2,8),true,(191287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 187, 7, 194, 212, 5],⟨areaIndex (1,5,8),true,(34747/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 188, 8, 195, 46, 5],⟨areaIndex (2,5,8),true,(126483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 189, 12, 192, 21, 8],⟨areaIndex (0,5,8),true,(104359/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 190],⟨areaIndex (2,3,5),true,(702051/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 220, 212],⟨areaIndex (0,1,9),true,(79897/250000)⟩⟩, .regular ⟨.polynomial 46,[33, 2, 199],⟨areaIndex (0,3,5),true,(367033/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(367033/1000000)⟩, ⟨areaIndex (0,1,9),true,(79897/250000)⟩, ⟨areaIndex (2,3,5),true,(702051/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(104359/1000000)⟩, ⟨areaIndex (2,5,8),true,(126483/1000000)⟩, ⟨areaIndex (1,5,8),true,(34747/250000)⟩,
   ⟨areaIndex (0,2,8),true,(191287/1000000)⟩, ⟨areaIndex (0,1,7),true,(33397/250000)⟩, ⟨areaIndex (4,5,7),false,(262507/500000)⟩,
   ⟨areaIndex (3,5,7),false,(125907/200000)⟩, ⟨areaIndex (2,5,7),true,(7729/50000)⟩, ⟨areaIndex (1,5,7),true,(167391/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 47,[224, 3, 196],⟨areaIndex (0,4,5),true,(290359/1000000)⟩⟩, .regular ⟨.polynomial 24,[32, 6, 197],⟨areaIndex (1,4,5),true,(335573/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 216, 31],⟨areaIndex (1,5,9),true,(571093/1000000)⟩⟩, .regular ⟨.polynomial 26,[214, 211, 18],⟨areaIndex (2,3,4),true,(321831/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[34, 8, 200],⟨areaIndex (2,4,5),true,(361093/1000000)⟩⟩, .regular ⟨.polynomial 28,[205, 18, 198],⟨areaIndex (3,5,7),true,(17561/50000)⟩⟩,
   .regular ⟨.polynomial 29,[202, 22, 199],⟨areaIndex (4,5,7),true,(287821/1000000)⟩⟩, .regular ⟨.polynomial 30,[240, 30, 8, 5, 191],⟨areaIndex (0,1,4),true,(146869/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 216, 219, 3, 25],⟨areaIndex (2,5,7),true,(30937/200000)⟩⟩, .regular ⟨.polynomial 31,[11, 211, 219, 214, 26],⟨areaIndex (3,5,9),true,(57839/500000)⟩⟩,
   .regular ⟨.polynomial 32,[239, 215, 9, 6, 28],⟨areaIndex (0,3,4),true,(93513/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 204, 23, 207, 19],⟨areaIndex (0,5,8),true,(104601/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(104601/1000000)⟩, ⟨areaIndex (0,3,4),true,(93513/500000)⟩, ⟨areaIndex (3,5,9),true,(57839/500000)⟩,
   ⟨areaIndex (2,5,7),true,(30937/200000)⟩, ⟨areaIndex (0,1,4),true,(146869/1000000)⟩, ⟨areaIndex (4,5,7),true,(287821/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(17561/50000)⟩, ⟨areaIndex (2,4,5),true,(361093/1000000)⟩, ⟨areaIndex (2,3,4),true,(321831/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(571093/1000000)⟩, ⟨areaIndex (1,4,5),true,(335573/1000000)⟩, ⟨areaIndex (0,4,5),true,(290359/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[14, 205, 3, 212, 21],⟨areaIndex (2,5,8),true,(126563/1000000)⟩⟩, .regular ⟨.polynomial 35,[231, 235, 3, 20, 229, 25, 197],⟨areaIndex (0,3,7),true,(10001/62500)⟩⟩,
   .regular ⟨.polynomial 7,[10, 2, 219, 20, 16, 238, 32],⟨areaIndex (0,3,8),true,(171869/1000000)⟩⟩, .regular ⟨.polynomial 37,[35, 229, 6, 16, 27, 234, 199],⟨areaIndex (0,2,7),true,(26803/250000)⟩⟩,
   .regular ⟨.polynomial 11,[237, 9, 234, 224, 176, 31, 174],⟨areaIndex (1,4,7),true,(192461/1000000)⟩⟩, .regular ⟨.polynomial 39,[250, 211, 14, 241, 18, 213, 204],⟨areaIndex (1,4,8),true,(103941/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[45, 214, 20, 242, 38, 221, 207],⟨areaIndex (2,4,8),true,(35631/250000)⟩⟩, .regular ⟨.polynomial 41,[21, 241, 19, 225, 39, 217, 210],⟨areaIndex (5,7,9),true,(36113/250000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 0, 225, 226, 15, 218, 178],⟨areaIndex (4,7,9),true,(12227/125000)⟩⟩, .regular ⟨.polynomial 42,[5, 7, 232],⟨areaIndex (0,2,3),true,(90057/250000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 10, 222],⟨areaIndex (0,3,5),true,(36947/100000)⟩⟩, .regular ⟨.polynomial 50,[247, 11, 219],⟨areaIndex (0,4,5),true,(290601/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(290601/1000000)⟩, ⟨areaIndex (0,3,5),true,(36947/100000)⟩, ⟨areaIndex (0,2,3),true,(90057/250000)⟩,
   ⟨areaIndex (4,7,9),true,(12227/125000)⟩, ⟨areaIndex (5,7,9),true,(36113/250000)⟩, ⟨areaIndex (2,4,8),true,(35631/250000)⟩,
   ⟨areaIndex (1,4,8),true,(103941/1000000)⟩, ⟨areaIndex (1,4,7),true,(192461/1000000)⟩, ⟨areaIndex (0,2,7),true,(26803/250000)⟩,
   ⟨areaIndex (0,3,8),true,(171869/1000000)⟩, ⟨areaIndex (0,3,7),true,(10001/62500)⟩, ⟨areaIndex (2,5,8),true,(126563/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 16,[6, 29, 220],⟨areaIndex (1,4,5),true,(335929/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 239, 4],⟨areaIndex (1,4,9),true,(383277/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 13, 222],⟨areaIndex (2,4,5),true,(362087/1000000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(637913/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(290601/1000000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (3,4,5),false,(297949/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[26],⟨areaIndex (2,4,5),false,(678169/1000000)⟩⟩, .regular ⟨.polynomial 44,[4],⟨areaIndex (2,3,4),false,(637913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[223, 243, 18, 16, 256, 13, 235],⟨areaIndex (4,7,8),true,(102063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[223, 239, 255, 17, 22, 29, 235],⟨areaIndex (3,4,7),true,(17033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[222, 230, 22, 258, 18, 242, 25],⟨areaIndex (2,7,8),true,(102437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[223, 231, 23, 259, 21, 1, 29],⟨areaIndex (3,7,8),true,(165947/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(165947/1000000)⟩, ⟨areaIndex (2,7,8),true,(102437/1000000)⟩, ⟨areaIndex (3,4,7),true,(17033/125000)⟩,
   ⟨areaIndex (4,7,8),true,(102063/1000000)⟩, ⟨areaIndex (2,3,4),false,(637913/1000000)⟩, ⟨areaIndex (2,4,5),false,(678169/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297949/1000000)⟩, ⟨areaIndex (0,2,5),true,(290601/1000000)⟩, ⟨areaIndex (2,4,9),false,(637913/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(362087/1000000)⟩, ⟨areaIndex (1,4,9),true,(383277/1000000)⟩, ⟨areaIndex (1,4,5),true,(335929/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 244, 247, 7, 13, 12],⟨areaIndex (0,5,7),true,(302099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 245, 248, 197, 255, 12],⟨areaIndex (1,5,7),true,(334981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 246, 249, 40, 11],⟨areaIndex (2,5,7),true,(77569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 247, 250, 197, 244],⟨areaIndex (3,5,7),false,(628983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 248, 251, 9, 10],⟨areaIndex (4,5,7),false,(523869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[13, 20, 247, 249, 276, 33, 42],⟨areaIndex (0,1,7),true,(133887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 235, 6, 242, 20, 13, 26],⟨areaIndex (0,2,8),true,(96503/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 236, 7, 243, 261, 5],⟨areaIndex (1,5,8),true,(6957/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 237, 8, 244, 46, 5],⟨areaIndex (2,5,8),true,(63371/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 238, 12, 241, 21, 8],⟨areaIndex (0,5,8),true,(105219/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 239],⟨areaIndex (2,3,5),true,(702287/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 269, 261],⟨areaIndex (0,1,9),true,(319887/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(319887/1000000)⟩, ⟨areaIndex (2,3,5),true,(702287/1000000)⟩, ⟨areaIndex (0,5,8),true,(105219/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(63371/500000)⟩, ⟨areaIndex (1,5,8),true,(6957/50000)⟩, ⟨areaIndex (0,2,8),true,(96503/500000)⟩,
   ⟨areaIndex (0,1,7),true,(133887/1000000)⟩, ⟨areaIndex (4,5,7),false,(523869/1000000)⟩, ⟨areaIndex (3,5,7),false,(628983/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(77569/500000)⟩, ⟨areaIndex (1,5,7),true,(334981/1000000)⟩, ⟨areaIndex (0,5,7),true,(302099/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 46,[33, 2, 248],⟨areaIndex (0,3,5),true,(46261/125000)⟩⟩, .regular ⟨.polynomial 47,[273, 3, 245],⟨areaIndex (0,4,5),true,(291219/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 6, 246],⟨areaIndex (1,4,5),true,(336081/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 265, 31],⟨areaIndex (1,5,9),true,(572433/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[263, 260, 18],⟨areaIndex (2,3,4),true,(40283/125000)⟩⟩, .regular ⟨.polynomial 27,[34, 8, 249],⟨areaIndex (2,4,5),true,(181133/500000)⟩⟩,
   .regular ⟨.polynomial 28,[254, 18, 247],⟨areaIndex (3,5,7),true,(351947/1000000)⟩⟩, .regular ⟨.polynomial 29,[251, 22, 248],⟨areaIndex (4,5,7),true,(288063/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[289, 30, 8, 5, 240],⟨areaIndex (0,1,4),true,(29451/200000)⟩⟩, .regular ⟨.polynomial 4,[10, 265, 268, 3, 25],⟨areaIndex (2,5,7),true,(77599/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 260, 268, 263, 26],⟨areaIndex (3,5,9),true,(115943/1000000)⟩⟩, .regular ⟨.polynomial 32,[288, 264, 9, 6, 28],⟨areaIndex (0,3,4),true,(187921/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(187921/1000000)⟩, ⟨areaIndex (3,5,9),true,(115943/1000000)⟩, ⟨areaIndex (2,5,7),true,(77599/500000)⟩,
   ⟨areaIndex (0,1,4),true,(29451/200000)⟩, ⟨areaIndex (4,5,7),true,(288063/1000000)⟩, ⟨areaIndex (3,5,7),true,(351947/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(181133/500000)⟩, ⟨areaIndex (2,3,4),true,(40283/125000)⟩, ⟨areaIndex (1,5,9),true,(572433/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(336081/1000000)⟩, ⟨areaIndex (0,4,5),true,(291219/1000000)⟩, ⟨areaIndex (0,3,5),true,(46261/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[10, 253, 23, 256, 19],⟨areaIndex (0,5,8),true,(6583/62500)⟩⟩, .regular ⟨.polynomial 34,[14, 254, 3, 261, 21],⟨areaIndex (2,5,8),true,(25357/200000)⟩⟩,
   .regular ⟨.polynomial 35,[280, 284, 3, 20, 278, 25, 246],⟨areaIndex (0,3,7),true,(20081/125000)⟩⟩, .regular ⟨.polynomial 7,[10, 2, 268, 20, 16, 287, 32],⟨areaIndex (0,3,8),true,(86413/500000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 278, 6, 16, 27, 283, 248],⟨areaIndex (0,2,7),true,(107769/1000000)⟩⟩, .regular ⟨.polynomial 11,[286, 9, 283, 273, 225, 31, 223],⟨areaIndex (1,4,7),true,(192669/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[299, 260, 14, 290, 18, 262, 253],⟨areaIndex (1,4,8),true,(52057/500000)⟩⟩, .regular ⟨.polynomial 40,[45, 263, 20, 291, 38, 270, 256],⟨areaIndex (2,4,8),true,(142977/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 290, 19, 274, 39, 266, 259],⟨areaIndex (5,7,9),true,(144973/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 0, 274, 275, 15, 267, 227],⟨areaIndex (4,7,9),true,(98191/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 7, 281],⟨areaIndex (0,2,3),true,(361417/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 10, 271],⟨areaIndex (0,3,5),true,(185577/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(185577/500000)⟩, ⟨areaIndex (0,2,3),true,(361417/1000000)⟩, ⟨areaIndex (4,7,9),true,(98191/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(144973/1000000)⟩, ⟨areaIndex (2,4,8),true,(142977/1000000)⟩, ⟨areaIndex (1,4,8),true,(52057/500000)⟩,
   ⟨areaIndex (1,4,7),true,(192669/1000000)⟩, ⟨areaIndex (0,2,7),true,(107769/1000000)⟩, ⟨areaIndex (0,3,8),true,(86413/500000)⟩,
   ⟨areaIndex (0,3,7),true,(20081/125000)⟩, ⟨areaIndex (2,5,8),true,(25357/200000)⟩, ⟨areaIndex (0,5,8),true,(6583/62500)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 50,[296, 11, 268],⟨areaIndex (0,4,5),true,(4552/15625)⟩⟩, .regular ⟨.polynomial 16,[6, 29, 269],⟨areaIndex (1,4,5),true,(168127/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 288, 4],⟨areaIndex (1,4,9),true,(19193/50000)⟩⟩, .regular ⟨.polynomial 43,[7, 13, 271],⟨areaIndex (2,4,5),true,(181381/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(318619/500000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(4552/15625)⟩⟩,
   .regular ⟨.polynomial 21,[31],⟨areaIndex (3,4,5),false,(297713/1000000)⟩⟩, .regular ⟨.polynomial 44,[26],⟨areaIndex (2,4,5),false,(84717/125000)⟩⟩,
   .regular ⟨.polynomial 44,[4],⟨areaIndex (2,3,4),false,(318619/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[272, 292, 18, 16, 305, 13, 284],⟨areaIndex (4,7,8),true,(51091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[272, 288, 304, 17, 22, 29, 284],⟨areaIndex (3,4,7),true,(68221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[271, 279, 22, 307, 18, 291, 25],⟨areaIndex (2,7,8),true,(10257/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(10257/100000)⟩, ⟨areaIndex (3,4,7),true,(68221/500000)⟩, ⟨areaIndex (4,7,8),true,(51091/500000)⟩,
   ⟨areaIndex (2,3,4),false,(318619/500000)⟩, ⟨areaIndex (2,4,5),false,(84717/125000)⟩, ⟨areaIndex (3,4,5),false,(297713/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(4552/15625)⟩, ⟨areaIndex (2,4,9),false,(318619/500000)⟩, ⟨areaIndex (2,4,5),true,(181381/500000)⟩,
   ⟨areaIndex (1,4,9),true,(19193/50000)⟩, ⟨areaIndex (1,4,5),true,(168127/500000)⟩, ⟨areaIndex (0,4,5),true,(4552/15625)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[272, 280, 23, 308, 21, 1, 29],⟨areaIndex (3,7,8),true,(166249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 293, 296, 7, 13, 12],⟨areaIndex (0,5,7),true,(302977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 294, 297, 246, 304, 12],⟨areaIndex (1,5,7),true,(335087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 295, 298, 40, 11],⟨areaIndex (2,5,7),true,(31087/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 296, 299, 246, 293],⟨areaIndex (3,5,7),false,(39293/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 297, 300, 9, 10],⟨areaIndex (4,5,7),false,(104673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[13, 20, 296, 298, 325, 33, 42],⟨areaIndex (0,1,7),true,(13403/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 284, 6, 291, 20, 13, 26],⟨areaIndex (0,2,8),true,(19383/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 285, 7, 292, 310, 5],⟨areaIndex (1,5,8),true,(139221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 286, 8, 293, 46, 5],⟨areaIndex (2,5,8),true,(793/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 287, 12, 290, 21, 8],⟨areaIndex (0,5,8),true,(21121/200000)⟩⟩, .regular ⟨.polynomial 22,[11, 288],⟨areaIndex (2,3,5),true,(35121/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(35121/50000)⟩, ⟨areaIndex (0,5,8),true,(21121/200000)⟩, ⟨areaIndex (2,5,8),true,(793/6250)⟩,
   ⟨areaIndex (1,5,8),true,(139221/1000000)⟩, ⟨areaIndex (0,2,8),true,(19383/100000)⟩, ⟨areaIndex (0,1,7),true,(13403/100000)⟩,
   ⟨areaIndex (4,5,7),false,(104673/200000)⟩, ⟨areaIndex (3,5,7),false,(39293/62500)⟩, ⟨areaIndex (2,5,7),true,(31087/200000)⟩,
   ⟨areaIndex (1,5,7),true,(335087/1000000)⟩, ⟨areaIndex (0,5,7),true,(302977/1000000)⟩, ⟨areaIndex (3,7,8),true,(166249/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 23,[5, 318, 310],⟨areaIndex (0,1,9),true,(32003/100000)⟩⟩, .regular ⟨.polynomial 46,[33, 2, 297],⟨areaIndex (0,3,5),true,(371431/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[322, 3, 294],⟨areaIndex (0,4,5),true,(58321/200000)⟩⟩, .regular ⟨.polynomial 24,[32, 6, 295],⟨areaIndex (1,4,5),true,(67267/200000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 314, 31],⟨areaIndex (1,5,9),true,(28653/50000)⟩⟩, .regular ⟨.polynomial 26,[312, 309, 18],⟨areaIndex (2,3,4),true,(161221/500000)⟩⟩,
   .regular ⟨.polynomial 27,[34, 8, 298],⟨areaIndex (2,4,5),true,(362857/1000000)⟩⟩, .regular ⟨.polynomial 28,[303, 18, 296],⟨areaIndex (3,5,7),true,(352249/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[300, 22, 297],⟨areaIndex (4,5,7),true,(144091/500000)⟩⟩, .regular ⟨.polynomial 30,[338, 30, 8, 5, 289],⟨areaIndex (0,1,4),true,(36861/250000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 314, 317, 3, 25],⟨areaIndex (2,5,7),true,(155469/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 309, 317, 312, 26],⟨areaIndex (3,5,9),true,(23217/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(23217/200000)⟩, ⟨areaIndex (2,5,7),true,(155469/1000000)⟩, ⟨areaIndex (0,1,4),true,(36861/250000)⟩,
   ⟨areaIndex (4,5,7),true,(144091/500000)⟩, ⟨areaIndex (3,5,7),true,(352249/1000000)⟩, ⟨areaIndex (2,4,5),true,(362857/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(161221/500000)⟩, ⟨areaIndex (1,5,9),true,(28653/50000)⟩, ⟨areaIndex (1,4,5),true,(67267/200000)⟩,
   ⟨areaIndex (0,4,5),true,(58321/200000)⟩, ⟨areaIndex (0,3,5),true,(371431/1000000)⟩, ⟨areaIndex (0,1,9),true,(32003/100000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[337, 313, 9, 6, 28],⟨areaIndex (0,3,4),true,(94151/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 302, 23, 305, 19],⟨areaIndex (0,5,8),true,(52827/500000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 303, 3, 310, 21],⟨areaIndex (2,5,8),true,(25381/200000)⟩⟩, .regular ⟨.polynomial 35,[329, 333, 3, 20, 327, 25, 295],⟨areaIndex (0,3,7),true,(160937/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 2, 317, 20, 16, 336, 32],⟨areaIndex (0,3,8),true,(173251/1000000)⟩⟩, .regular ⟨.polynomial 37,[35, 327, 6, 16, 27, 332, 297],⟨areaIndex (0,2,7),true,(21607/200000)⟩⟩,
   .regular ⟨.polynomial 11,[335, 9, 332, 322, 274, 31, 272],⟨areaIndex (1,4,7),true,(4819/25000)⟩⟩, .regular ⟨.polynomial 39,[348, 309, 14, 339, 18, 311, 302],⟨areaIndex (1,4,8),true,(20839/200000)⟩⟩,
   .regular ⟨.polynomial 40,[45, 312, 20, 340, 38, 319, 305],⟨areaIndex (2,4,8),true,(71597/500000)⟩⟩, .regular ⟨.polynomial 41,[21, 339, 19, 323, 39, 315, 308],⟨areaIndex (5,7,9),true,(145207/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 0, 323, 324, 15, 316, 276],⟨areaIndex (4,7,9),true,(98363/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 7, 330],⟨areaIndex (0,2,3),true,(90493/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(90493/250000)⟩, ⟨areaIndex (4,7,9),true,(98363/1000000)⟩, ⟨areaIndex (5,7,9),true,(145207/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(71597/500000)⟩, ⟨areaIndex (1,4,8),true,(20839/200000)⟩, ⟨areaIndex (1,4,7),true,(4819/25000)⟩,
   ⟨areaIndex (0,2,7),true,(21607/200000)⟩, ⟨areaIndex (0,3,8),true,(173251/1000000)⟩, ⟨areaIndex (0,3,7),true,(160937/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(25381/200000)⟩, ⟨areaIndex (0,5,8),true,(52827/500000)⟩, ⟨areaIndex (0,3,4),true,(94151/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[7, 10, 320],⟨areaIndex (0,3,5),true,(74381/200000)⟩⟩, .regular ⟨.polynomial 50,[345, 11, 317],⟨areaIndex (0,4,5),true,(145827/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 29, 318],⟨areaIndex (1,4,5),true,(10513/31250)⟩⟩, .regular ⟨.polynomial 17,[8, 337, 4],⟨areaIndex (1,4,9),true,(384123/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 13, 320],⟨areaIndex (2,4,5),true,(363099/1000000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(636901/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(145827/500000)⟩⟩, .regular ⟨.polynomial 21,[31],⟨areaIndex (3,4,5),false,(14879/50000)⟩⟩,
   .regular ⟨.polynomial 44,[26],⟨areaIndex (2,4,5),false,(338779/500000)⟩⟩, .regular ⟨.polynomial 44,[4],⟨areaIndex (2,3,4),false,(636901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[321, 341, 18, 16, 354, 13, 333],⟨areaIndex (4,7,8),true,(102239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[321, 337, 353, 17, 22, 29, 333],⟨areaIndex (3,4,7),true,(136517/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(136517/1000000)⟩, ⟨areaIndex (4,7,8),true,(102239/1000000)⟩, ⟨areaIndex (2,3,4),false,(636901/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(338779/500000)⟩, ⟨areaIndex (3,4,5),false,(14879/50000)⟩, ⟨areaIndex (0,2,5),true,(145827/500000)⟩,
   ⟨areaIndex (2,4,9),false,(636901/1000000)⟩, ⟨areaIndex (2,4,5),true,(363099/1000000)⟩, ⟨areaIndex (1,4,9),true,(384123/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(10513/31250)⟩, ⟨areaIndex (0,4,5),true,(145827/500000)⟩, ⟨areaIndex (0,3,5),true,(74381/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[320, 328, 22, 356, 18, 340, 25],⟨areaIndex (2,7,8),true,(102637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[321, 329, 23, 357, 21, 1, 29],⟨areaIndex (3,7,8),true,(166379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 342, 345, 7, 13, 12],⟨areaIndex (0,5,7),true,(75843/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 343, 346, 295, 353, 12],⟨areaIndex (1,5,7),true,(335141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 344, 347, 40, 11],⟨areaIndex (2,5,7),true,(77793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 345, 348, 295, 342],⟨areaIndex (3,5,7),false,(628541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 346, 349, 9, 10],⟨areaIndex (4,5,7),false,(261569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[13, 20, 345, 347, 374, 33, 42],⟨areaIndex (0,1,7),true,(1341/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 333, 6, 340, 20, 13, 26],⟨areaIndex (0,2,8),true,(194213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 334, 7, 341, 359, 5],⟨areaIndex (1,5,8),true,(139261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 335, 8, 342, 46, 5],⟨areaIndex (2,5,8),true,(15869/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 336, 12, 339, 21, 8],⟨areaIndex (0,5,8),true,(105779/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(105779/1000000)⟩, ⟨areaIndex (2,5,8),true,(15869/125000)⟩, ⟨areaIndex (1,5,8),true,(139261/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(194213/1000000)⟩, ⟨areaIndex (0,1,7),true,(1341/10000)⟩, ⟨areaIndex (4,5,7),false,(261569/500000)⟩,
   ⟨areaIndex (3,5,7),false,(628541/1000000)⟩, ⟨areaIndex (2,5,7),true,(77793/500000)⟩, ⟨areaIndex (1,5,7),true,(335141/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(75843/250000)⟩, ⟨areaIndex (3,7,8),true,(166379/1000000)⟩, ⟨areaIndex (2,7,8),true,(102637/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 22,[11, 337],⟨areaIndex (2,3,5),true,(702487/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 367, 359],⟨areaIndex (0,1,9),true,(3201/10000)⟩⟩,
   .regular ⟨.polynomial 46,[33, 2, 346],⟨areaIndex (0,3,5),true,(37203/100000)⟩⟩, .regular ⟨.polynomial 47,[371, 3, 343],⟨areaIndex (0,4,5),true,(291779/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 6, 344],⟨areaIndex (1,4,5),true,(42057/125000)⟩⟩, .regular ⟨.polynomial 25,[13, 363, 31],⟨areaIndex (1,5,9),true,(143337/250000)⟩⟩,
   .regular ⟨.polynomial 26,[361, 358, 18],⟨areaIndex (2,3,4),true,(322517/1000000)⟩⟩, .regular ⟨.polynomial 27,[34, 8, 347],⟨areaIndex (2,4,5),true,(181573/500000)⟩⟩,
   .regular ⟨.polynomial 28,[352, 18, 345],⟨areaIndex (3,5,7),true,(352379/1000000)⟩⟩, .regular ⟨.polynomial 29,[349, 22, 346],⟨areaIndex (4,5,7),true,(288239/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[387, 30, 8, 5, 338],⟨areaIndex (0,1,4),true,(147533/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 363, 366, 3, 25],⟨areaIndex (2,5,7),true,(155603/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(155603/1000000)⟩, ⟨areaIndex (0,1,4),true,(147533/1000000)⟩, ⟨areaIndex (4,5,7),true,(288239/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(352379/1000000)⟩, ⟨areaIndex (2,4,5),true,(181573/500000)⟩, ⟨areaIndex (2,3,4),true,(322517/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(143337/250000)⟩, ⟨areaIndex (1,4,5),true,(42057/125000)⟩, ⟨areaIndex (0,4,5),true,(291779/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37203/100000)⟩, ⟨areaIndex (0,1,9),true,(3201/10000)⟩, ⟨areaIndex (2,3,5),true,(702487/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 31,[11, 358, 366, 361, 26],⟨areaIndex (3,5,9),true,(29039/250000)⟩⟩, .regular ⟨.polynomial 32,[386, 362, 9, 6, 28],⟨areaIndex (0,3,4),true,(94233/500000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 351, 23, 354, 19],⟨areaIndex (0,5,8),true,(105801/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 352, 3, 359, 21],⟨areaIndex (2,5,8),true,(31741/250000)⟩⟩,
   .regular ⟨.polynomial 35,[378, 382, 3, 20, 376, 25, 344],⟨areaIndex (0,3,7),true,(40267/250000)⟩⟩, .regular ⟨.polynomial 7,[10, 2, 366, 20, 16, 385, 32],⟨areaIndex (0,3,8),true,(542/3125)⟩⟩,
   .regular ⟨.polynomial 37,[35, 376, 6, 16, 27, 381, 346],⟨areaIndex (0,2,7),true,(108159/1000000)⟩⟩, .regular ⟨.polynomial 11,[384, 9, 381, 371, 323, 31, 321],⟨areaIndex (1,4,7),true,(192801/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[397, 358, 14, 388, 18, 360, 351],⟨areaIndex (1,4,8),true,(104233/1000000)⟩⟩, .regular ⟨.polynomial 40,[45, 361, 20, 389, 38, 368, 354],⟨areaIndex (2,4,8),true,(71647/500000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 388, 19, 372, 39, 364, 357],⟨areaIndex (5,7,9),true,(145313/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 0, 372, 373, 15, 365, 325],⟨areaIndex (4,7,9),true,(49221/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(49221/500000)⟩, ⟨areaIndex (5,7,9),true,(145313/1000000)⟩, ⟨areaIndex (2,4,8),true,(71647/500000)⟩,
   ⟨areaIndex (1,4,8),true,(104233/1000000)⟩, ⟨areaIndex (1,4,7),true,(192801/1000000)⟩, ⟨areaIndex (0,2,7),true,(108159/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(542/3125)⟩, ⟨areaIndex (0,3,7),true,(40267/250000)⟩, ⟨areaIndex (2,5,8),true,(31741/250000)⟩,
   ⟨areaIndex (0,5,8),true,(105801/1000000)⟩, ⟨areaIndex (0,3,4),true,(94233/500000)⟩, ⟨areaIndex (3,5,9),true,(29039/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 42,[5, 7, 379],⟨areaIndex (0,2,3),true,(362227/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 10, 369],⟨areaIndex (0,3,5),true,(372241/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[394, 11, 366],⟨areaIndex (0,4,5),true,(291801/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 29, 367],⟨areaIndex (1,4,5),true,(168247/500000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 386, 4],⟨areaIndex (1,4,9),true,(384243/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 13, 369],⟨areaIndex (2,4,5),true,(181629/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(318371/500000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(291801/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[31],⟨areaIndex (3,4,5),false,(297513/1000000)⟩⟩, .regular ⟨.polynomial 44,[26],⟨areaIndex (2,4,5),false,(677483/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4],⟨areaIndex (2,3,4),false,(318371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[370, 390, 18, 16, 403, 13, 382],⟨areaIndex (4,7,8),true,(12783/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(12783/125000)⟩, ⟨areaIndex (2,3,4),false,(318371/500000)⟩, ⟨areaIndex (2,4,5),false,(677483/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(297513/1000000)⟩, ⟨areaIndex (0,2,5),true,(291801/1000000)⟩, ⟨areaIndex (2,4,9),false,(318371/500000)⟩,
   ⟨areaIndex (2,4,5),true,(181629/500000)⟩, ⟨areaIndex (1,4,9),true,(384243/1000000)⟩, ⟨areaIndex (1,4,5),true,(168247/500000)⟩,
   ⟨areaIndex (0,4,5),true,(291801/1000000)⟩, ⟨areaIndex (0,3,5),true,(372241/1000000)⟩, ⟨areaIndex (0,2,3),true,(362227/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[370, 386, 402, 17, 22, 29, 382],⟨areaIndex (3,4,7),true,(136549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[369, 377, 22, 405, 18, 389, 25],⟨areaIndex (2,7,8),true,(102669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[370, 378, 23, 406, 21, 1, 29],⟨areaIndex (3,7,8),true,(41609/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 391, 394, 7, 13, 12],⟨areaIndex (0,5,7),true,(303549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 392, 395, 344, 402, 12],⟨areaIndex (1,5,7),true,(167583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 393, 396, 40, 11],⟨areaIndex (2,5,7),true,(77829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 394, 397, 344, 391],⟨areaIndex (3,5,7),false,(78559/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 6, 395, 398, 9, 10],⟨areaIndex (4,5,7),false,(130759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[13, 20, 394, 396, 423, 33, 42],⟨areaIndex (0,1,7),true,(67067/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 382, 6, 389, 20, 13, 26],⟨areaIndex (0,2,8),true,(48597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 383, 7, 390, 408, 5],⟨areaIndex (1,5,8),true,(1741/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 384, 8, 391, 46, 5],⟨areaIndex (2,5,8),true,(63493/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63493/500000)⟩, ⟨areaIndex (1,5,8),true,(1741/12500)⟩, ⟨areaIndex (0,2,8),true,(48597/250000)⟩,
   ⟨areaIndex (0,1,7),true,(67067/500000)⟩, ⟨areaIndex (4,5,7),false,(130759/250000)⟩, ⟨areaIndex (3,5,7),false,(78559/125000)⟩,
   ⟨areaIndex (2,5,7),true,(77829/500000)⟩, ⟨areaIndex (1,5,7),true,(167583/500000)⟩, ⟨areaIndex (0,5,7),true,(303549/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(41609/250000)⟩, ⟨areaIndex (2,7,8),true,(102669/1000000)⟩, ⟨areaIndex (3,4,7),true,(136549/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 385, 12, 388, 21, 8],⟨areaIndex (0,5,8),true,(52929/500000)⟩⟩, .regular ⟨.polynomial 22,[11, 386],⟨areaIndex (2,3,5),true,(702519/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 416, 408],⟨areaIndex (0,1,9),true,(160067/500000)⟩⟩, .regular ⟨.polynomial 46,[33, 2, 395],⟨areaIndex (0,3,5),true,(186149/500000)⟩⟩,
   .regular ⟨.polynomial 47,[420, 3, 392],⟨areaIndex (0,4,5),true,(145929/500000)⟩⟩, .regular ⟨.polynomial 24,[32, 6, 393],⟨areaIndex (1,4,5),true,(336513/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[409, 406, 17],⟨areaIndex (2,3,4),true,(322549/1000000)⟩⟩, .regular ⟨.polynomial 27,[33, 7, 395],⟨areaIndex (2,4,5),true,(4541/12500)⟩⟩,
   .regular ⟨.polynomial 28,[400, 17, 393],⟨areaIndex (3,5,7),true,(88109/250000)⟩⟩, .regular ⟨.polynomial 30,[434, 28, 6, 3, 385],⟨areaIndex (0,1,4),true,(5903/40000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 410, 413, 2, 23],⟨areaIndex (2,5,7),true,(77833/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 405, 413, 408, 24],⟨areaIndex (3,5,9),true,(11619/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(11619/100000)⟩, ⟨areaIndex (2,5,7),true,(77833/500000)⟩, ⟨areaIndex (0,1,4),true,(5903/40000)⟩,
   ⟨areaIndex (3,5,7),true,(88109/250000)⟩, ⟨areaIndex (2,4,5),true,(4541/12500)⟩, ⟨areaIndex (2,3,4),true,(322549/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(336513/1000000)⟩, ⟨areaIndex (0,4,5),true,(145929/500000)⟩, ⟨areaIndex (0,3,5),true,(186149/500000)⟩,
   ⟨areaIndex (0,1,9),true,(160067/500000)⟩, ⟨areaIndex (2,3,5),true,(702519/1000000)⟩, ⟨areaIndex (0,5,8),true,(52929/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 32,[433, 409, 7, 5, 26],⟨areaIndex (0,3,4),true,(188539/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 398, 21, 401, 17],⟨areaIndex (0,5,8),true,(26467/250000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 399, 3, 406, 19],⟨areaIndex (2,5,8),true,(7937/62500)⟩⟩, .regular ⟨.polynomial 35,[425, 429, 3, 18, 423, 23, 391],⟨areaIndex (0,3,7),true,(20141/125000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 2, 413, 18, 14, 432, 30],⟨areaIndex (0,3,8),true,(43381/250000)⟩⟩, .regular ⟨.polynomial 37,[33, 423, 6, 14, 25, 428, 393],⟨areaIndex (0,2,7),true,(13527/125000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 406, 16, 434, 34, 413, 399],⟨areaIndex (2,4,8),true,(7167/50000)⟩⟩, .regular ⟨.polynomial 41,[17, 433, 15, 417, 35, 409, 402],⟨areaIndex (5,7,9),true,(1817/12500)⟩⟩,
   .regular ⟨.polynomial 49,[13, 0, 417, 418, 12, 410, 370],⟨areaIndex (4,7,9),true,(49239/500000)⟩⟩, .regular ⟨.polynomial 42,[3, 5, 424],⟨areaIndex (0,2,3),true,(45293/125000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 8, 414],⟨areaIndex (0,3,5),true,(46549/125000)⟩⟩, .regular ⟨.polynomial 50,[439, 9, 411],⟨areaIndex (0,4,5),true,(72967/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(72967/250000)⟩, ⟨areaIndex (0,3,5),true,(46549/125000)⟩, ⟨areaIndex (0,2,3),true,(45293/125000)⟩,
   ⟨areaIndex (4,7,9),true,(49239/500000)⟩, ⟨areaIndex (5,7,9),true,(1817/12500)⟩, ⟨areaIndex (2,4,8),true,(7167/50000)⟩,
   ⟨areaIndex (0,2,7),true,(13527/125000)⟩, ⟨areaIndex (0,3,8),true,(43381/250000)⟩, ⟨areaIndex (0,3,7),true,(20141/125000)⟩,
   ⟨areaIndex (2,5,8),true,(7937/62500)⟩, ⟨areaIndex (0,5,8),true,(26467/250000)⟩, ⟨areaIndex (0,3,4),true,(188539/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 43,[5, 9, 412],⟨areaIndex (2,4,5),true,(90833/250000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,9),false,(159167/250000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (0,2,5),true,(72967/250000)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (3,4,5),false,(297481/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[21],⟨areaIndex (2,4,5),false,(677451/1000000)⟩⟩, .regular ⟨.polynomial 44,[4],⟨areaIndex (2,3,4),false,(159167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[413, 433, 14, 12, 446, 11, 425],⟨areaIndex (4,7,8),true,(25569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[413, 429, 445, 13, 18, 24, 425],⟨areaIndex (3,4,7),true,(136563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[412, 420, 18, 448, 14, 432, 21],⟨areaIndex (2,7,8),true,(25671/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[413, 421, 19, 449, 17, 1, 24],⟨areaIndex (3,7,8),true,(166461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 2, 434, 437, 7, 11, 10],⟨areaIndex (0,5,7),true,(30363/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 435, 438, 33, 10],⟨areaIndex (2,5,7),true,(38923/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(38923/250000)⟩, ⟨areaIndex (0,5,7),true,(30363/100000)⟩, ⟨areaIndex (3,7,8),true,(166461/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(25671/250000)⟩, ⟨areaIndex (3,4,7),true,(136563/1000000)⟩, ⟨areaIndex (4,7,8),true,(25569/250000)⟩,
   ⟨areaIndex (2,3,4),false,(159167/250000)⟩, ⟨areaIndex (2,4,5),false,(677451/1000000)⟩, ⟨areaIndex (3,4,5),false,(297481/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(72967/250000)⟩, ⟨areaIndex (2,4,9),false,(159167/250000)⟩, ⟨areaIndex (2,4,5),true,(90833/250000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 436, 439, 386, 433],⟨areaIndex (3,5,7),false,(628439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 5, 437, 440, 8, 9],⟨areaIndex (4,5,7),false,(522991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[12, 17, 436, 438, 465, 28, 35],⟨areaIndex (0,1,7),true,(2683/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 424, 5, 431, 17, 12, 21],⟨areaIndex (0,2,8),true,(194469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 425, 6, 432, 38, 4],⟨areaIndex (2,5,8),true,(63501/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 426, 10, 429, 17, 6],⟨areaIndex (0,5,8),true,(105893/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 427],⟨areaIndex (2,3,5),true,(351267/500000)⟩⟩, .regular ⟨.polynomial 23,[4, 457, 449],⟨areaIndex (0,1,9),true,(6403/20000)⟩⟩,
   .regular ⟨.polynomial 47,[460, 2, 432],⟨areaIndex (0,4,5),true,(291893/1000000)⟩⟩, .regular ⟨.polynomial 26,[448, 445, 13],⟨areaIndex (2,3,4),true,(322563/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 5, 434],⟨areaIndex (2,4,5),true,(181671/500000)⟩⟩, .regular ⟨.polynomial 4,[4, 447, 450, 0, 17],⟨areaIndex (2,5,7),true,(31139/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(31139/200000)⟩, ⟨areaIndex (2,4,5),true,(181671/500000)⟩, ⟨areaIndex (2,3,4),true,(322563/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(291893/1000000)⟩, ⟨areaIndex (0,1,9),true,(6403/20000)⟩, ⟨areaIndex (2,3,5),true,(351267/500000)⟩,
   ⟨areaIndex (0,5,8),true,(105893/1000000)⟩, ⟨areaIndex (2,5,8),true,(63501/500000)⟩, ⟨areaIndex (0,2,8),true,(194469/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2683/20000)⟩, ⟨areaIndex (4,5,7),false,(522991/1000000)⟩, ⟨areaIndex (3,5,7),false,(628439/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 31,[5, 442, 450, 445, 18],⟨areaIndex (3,5,9),true,(58103/500000)⟩⟩, .regular ⟨.polynomial 32,[470, 446, 4, 3, 20],⟨areaIndex (0,3,4),true,(18857/100000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 435, 15, 438, 12],⟨areaIndex (0,5,8),true,(105897/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 436, 3, 443, 14],⟨areaIndex (2,5,8),true,(25401/200000)⟩⟩,
   .regular ⟨.polynomial 35,[462, 466, 3, 13, 460, 17, 428],⟨areaIndex (0,3,7),true,(32231/200000)⟩⟩, .regular ⟨.polynomial 7,[7, 2, 450, 13, 10, 469, 24],⟨areaIndex (0,3,8),true,(173561/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 460, 6, 10, 19, 465, 430],⟨areaIndex (0,2,7),true,(54121/500000)⟩⟩, .regular ⟨.polynomial 40,[33, 443, 12, 471, 28, 450, 436],⟨areaIndex (2,4,8),true,(143361/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 5, 448],⟨areaIndex (0,3,5),true,(186229/500000)⟩⟩, .regular ⟨.polynomial 50,[473, 6, 445],⟨areaIndex (0,4,5),true,(291897/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 6, 446],⟨areaIndex (2,4,5),true,(181683/500000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (0,2,5),true,(291897/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(291897/1000000)⟩, ⟨areaIndex (2,4,5),true,(181683/500000)⟩, ⟨areaIndex (0,4,5),true,(291897/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(186229/500000)⟩, ⟨areaIndex (2,4,8),true,(143361/1000000)⟩, ⟨areaIndex (0,2,7),true,(54121/500000)⟩,
   ⟨areaIndex (0,3,8),true,(173561/1000000)⟩, ⟨areaIndex (0,3,7),true,(32231/200000)⟩, ⟨areaIndex (2,5,8),true,(25401/200000)⟩,
   ⟨areaIndex (0,5,8),true,(105897/1000000)⟩, ⟨areaIndex (0,3,4),true,(18857/100000)⟩, ⟨areaIndex (3,5,9),true,(58103/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 21,[17],⟨areaIndex (3,4,5),false,(148733/500000)⟩⟩, .regular ⟨.polynomial 44,[15],⟨areaIndex (2,4,5),false,(677437/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[3],⟨areaIndex (2,3,4),false,(318317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[446, 466, 10, 8, 479, 7, 458],⟨areaIndex (4,7,8),true,(51141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[446, 462, 478, 9, 14, 18, 458],⟨areaIndex (3,4,7),true,(136569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[2, 0, 465, 468, 5, 8, 7],⟨areaIndex (0,5,7),true,(60733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[3, 1, 466, 469, 4, 5],⟨areaIndex (4,5,7),false,(522971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[0, 452, 3, 455, 9, 1],⟨areaIndex (0,5,8),true,(26477/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(26477/250000)⟩, ⟨areaIndex (4,5,7),false,(522971/1000000)⟩, ⟨areaIndex (0,5,7),true,(60733/200000)⟩,
   ⟨areaIndex (3,4,7),true,(136569/1000000)⟩, ⟨areaIndex (4,7,8),true,(51141/500000)⟩, ⟨areaIndex (2,3,4),false,(318317/500000)⟩,
   ⟨areaIndex (2,4,5),false,(677437/1000000)⟩, ⟨areaIndex (3,4,5),false,(148733/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(6403/20000)⟩, ⟨areaIndex (0,3,5),true,(186229/500000)⟩,
   ⟨areaIndex (0,3,8),true,(173561/1000000)⟩, ⟨areaIndex (0,4,5),true,(291897/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(26477/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(322563/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmppmStage0
