module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((177901/1000000),(7689/10000)), ((181/1600),(201211/500000)), ((236121/500000),(881577/1000000)), ((61113/100000),(907/1000)), ((181/1600),(203877/250000)), ((61113/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105207/250000),(34213/40000)), ((146849/1000000),(2921/5000)), ((1649/8000),(335049/500000)), ((16553/50000),(192111/250000)), ((6457/8000),(1)), ((15127/125000),(592413/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(563203638873/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(403760149973/500000000000)⟩, ⟨areaIndex (2,3,8),false,(175909101953/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(478040747/500000000)⟩, ⟨areaIndex (1,5,9),false,(1526226753/1600000000)⟩, ⟨areaIndex (1,4,9),false,(1419/1600)⟩,
   ⟨areaIndex (1,3,4),false,(1419/1600)⟩, ⟨areaIndex (1,2,9),false,(113810238669/250000000000)⟩, ⟨areaIndex (0,3,9),false,(12281/15625)⟩,
   ⟨areaIndex (0,2,9),false,(342777713073/500000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(61113/100000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(296195863/2500000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (563203638873/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (403760149973/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (175909101953/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478040747/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (1526226753/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (1419/1600) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (1419/1600) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (113810238669/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (12281/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (342777713073/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (61113/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (296195863/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 5 1 4 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 9 2 4 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 4 2 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 1 5 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 7 0 2 3 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 8 1 4 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 1 2 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,3,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,5,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,4,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,3,4) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,4,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (4,5,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (5,7,9) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 8 2 3 4 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 4 3 5 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 4 5 7 8 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 7 8 0 2 3 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,4,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (1,4,5,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (2,3,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (5,7,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def terms64 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .fan (0,2,4) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,8,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (3,5,7) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨4,1,5,7,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 4 0 5 7 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (1,2,3,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,5,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (1,2,3) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,4,5,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 4 1 5 7 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,4,5,8)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (1,8,9) 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (4,5,7,9)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 1 9 2 5 7 8

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 2 4 1 5 7 8

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 5 7 1 2 4 8

def clause90 : Clause := [(relation90.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 39, 35],⟨areaIndex (4,7,9),false,(4119/8000)⟩⟩, .regular ⟨.polynomial 1,[6, 39, 35],⟨areaIndex (4,8,9),false,(4119/8000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 37, 15],⟨areaIndex (1,5,7),false,(145473/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 34, 29],⟨areaIndex (3,5,7),false,(385041/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 30, 26],⟨areaIndex (5,7,9),false,(621521/1000000)⟩⟩, .regular ⟨.polynomial 5,[62, 52, 60, 57, 13],⟨areaIndex (0,2,8),true,(14391/125000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 30, 62, 50, 15],⟨areaIndex (1,2,5),true,(106761/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 30, 1, 38, 9],⟨areaIndex (0,2,7),true,(53471/500000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 30, 32, 31, 8],⟨areaIndex (2,5,7),true,(64977/500000)⟩⟩, .regular ⟨.polynomial 9,[62, 39, 61, 41, 19],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 29, 50, 30, 16],⟨areaIndex (3,5,9),true,(93341/1000000)⟩⟩, .regular ⟨.polynomial 11,[69, 35, 60, 4, 15],⟨areaIndex (0,2,5),true,(98887/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(98887/1000000)⟩, ⟨areaIndex (3,5,9),true,(93341/1000000)⟩, ⟨areaIndex (3,5,8),true,(101599/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(64977/500000)⟩, ⟨areaIndex (0,2,7),true,(53471/500000)⟩, ⟨areaIndex (1,2,5),true,(106761/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(14391/125000)⟩, ⟨areaIndex (5,7,9),false,(621521/1000000)⟩, ⟨areaIndex (3,5,7),false,(385041/500000)⟩,
   ⟨areaIndex (1,5,7),false,(145473/250000)⟩, ⟨areaIndex (4,8,9),false,(4119/8000)⟩, ⟨areaIndex (4,7,9),false,(4119/8000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 1, 36, 32, 15],⟨areaIndex (4,5,9),true,(18949/200000)⟩⟩, .regular ⟨.polynomial 13,[4, 25, 37, 27, 8],⟨areaIndex (2,5,8),true,(12329/100000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 35, 48, 41, 12],⟨areaIndex (1,2,8),true,(100789/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 28, 50, 39, 19],⟨areaIndex (2,7,9),true,(47431/500000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 29, 51, 3, 20],⟨areaIndex (4,7,9),true,(106111/500000)⟩⟩, .regular ⟨.polynomial 17,[56, 66, 0, 75, 52, 68, 22],⟨areaIndex (0,5,7),true,(3743/31250)⟩⟩,
   .regular ⟨.polynomial 18,[47, 53, 35, 62, 46, 54, 23],⟨areaIndex (2,5,7),true,(131287/1000000)⟩⟩, .regular ⟨.polynomial 19,[0, 38, 32, 52, 3, 39, 20],⟨areaIndex (3,4,7),true,(3061/25000)⟩⟩,
   .regular ⟨.polynomial 20,[33, 58, 55, 36, 56, 35, 17],⟨areaIndex (4,8,9),true,(170371/1000000)⟩⟩, .regular ⟨.polynomial 21,[78, 35, 51, 3, 73, 2, 17],⟨areaIndex (0,2,8),true,(143061/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 34, 57, 38, 59, 36, 21],⟨areaIndex (1,5,8),true,(192547/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 34, 59, 46, 67, 37, 24],⟨areaIndex (1,7,8),true,(25733/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(25733/250000)⟩, ⟨areaIndex (1,5,8),true,(192547/1000000)⟩, ⟨areaIndex (0,2,8),true,(143061/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(170371/1000000)⟩, ⟨areaIndex (3,4,7),true,(3061/25000)⟩, ⟨areaIndex (2,5,7),true,(131287/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(3743/31250)⟩, ⟨areaIndex (4,7,9),true,(106111/500000)⟩, ⟨areaIndex (2,7,9),true,(47431/500000)⟩,
   ⟨areaIndex (1,2,8),true,(100789/1000000)⟩, ⟨areaIndex (2,5,8),true,(12329/100000)⟩, ⟨areaIndex (4,5,9),true,(18949/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[34, 16, 55],⟨areaIndex (0,3,7),false,(43169/62500)⟩⟩, .regular ⟨.polynomial 25,[3, 75, 52],⟨areaIndex (0,2,4),true,(329061/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[76, 73, 5],⟨areaIndex (0,4,9),true,(356371/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 65, 54],⟨areaIndex (1,2,4),true,(286789/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[66, 4, 43],⟨areaIndex (1,4,7),true,(72233/250000)⟩⟩, .regular ⟨.polynomial 29,[34, 64, 12],⟨areaIndex (1,4,7),false,(581653/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 65, 41],⟨areaIndex (1,8,9),true,(72233/250000)⟩⟩, .regular ⟨.polynomial 31,[62, 59, 11],⟨areaIndex (2,3,4),true,(7711/25000)⟩⟩,
   .regular ⟨.polynomial 32,[59, 18, 48],⟨areaIndex (2,4,5),true,(30929/100000)⟩⟩, .regular ⟨.polynomial 33,[61, 17, 16],⟨areaIndex (2,4,9),true,(100021/250000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 35, 18],⟨areaIndex (5,7,9),false,(145343/250000)⟩⟩, .regular ⟨.polynomial 35,[25, 53, 49],⟨areaIndex (3,5,7),true,(287599/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(287599/1000000)⟩, ⟨areaIndex (5,7,9),false,(145343/250000)⟩, ⟨areaIndex (2,4,9),true,(100021/250000)⟩,
   ⟨areaIndex (2,4,5),true,(30929/100000)⟩, ⟨areaIndex (2,3,4),true,(7711/25000)⟩, ⟨areaIndex (1,8,9),true,(72233/250000)⟩,
   ⟨areaIndex (1,4,7),false,(581653/1000000)⟩, ⟨areaIndex (1,4,7),true,(72233/250000)⟩, ⟨areaIndex (1,2,4),true,(286789/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(356371/1000000)⟩, ⟨areaIndex (0,2,4),true,(329061/1000000)⟩, ⟨areaIndex (0,3,7),false,(43169/62500)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[3],⟨areaIndex (2,4,9),false,(69071/100000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,4,5),false,(149979/250000)⟩⟩,
   .regular ⟨.polynomial 37,[62],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 38 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [56, 9] ⟨areaIndex (1,4,5),true,(120367/1000000)⟩,
   .support 39 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [57, 5] ⟨areaIndex (4,5,9),true,(30111/250000)⟩, .regular ⟨.polynomial 40,[87],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 41,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 42,[10],⟨areaIndex (2,3,4),false,(69071/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[19, 62, 92, 96, 95, 64, 61],⟨areaIndex (4,5,8),true,(29511/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,5, true⟩,[50, 28, 80, 16, 5, 81],⟨areaIndex (1,5,7),true,(238717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[51, 29, 81, 17, 50, 5],⟨areaIndex (5,7,9),false,(530469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[52, 26, 16, 85, 105, 98, 96],⟨areaIndex (0,5,8),true,(14063/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(14063/125000)⟩, ⟨areaIndex (5,7,9),false,(530469/1000000)⟩, ⟨areaIndex (1,5,7),true,(238717/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(29511/250000)⟩, ⟨areaIndex (2,3,4),false,(69071/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(30111/250000)⟩, ⟨areaIndex (1,4,5),true,(120367/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(149979/250000)⟩, ⟨areaIndex (2,4,9),false,(69071/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[52, 61, 83, 2, 8, 53],⟨areaIndex (1,4,7),false,(132319/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[53, 62, 84, 3, 92, 69, 68],⟨areaIndex (3,4,7),true,(73701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[54, 63, 85, 4, 87, 9],⟨areaIndex (4,7,9),true,(26841/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 1, 79, 82, 108, 25],⟨areaIndex (0,2,7),true,(137749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 2, 80, 83, 62, 106],⟨areaIndex (0,3,7),false,(317427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 3, 81, 84, 10, 73],⟨areaIndex (3,5,7),false,(325117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[10, 4, 82, 85, 17, 73],⟨areaIndex (4,7,9),false,(492189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[18, 4, 39, 83, 22, 79],⟨areaIndex (2,5,7),true,(1699/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[19, 5, 40, 84, 18, 17],⟨areaIndex (4,5,7),false,(9559/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[58, 70, 41, 1, 25, 77, 76],⟨areaIndex (3,4,7),true,(83717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[58, 69, 42, 81, 16, 35, 94],⟨areaIndex (1,5,7),true,(144813/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 73, 77, 49, 116, 47, 7],⟨areaIndex (0,2,8),true,(7603/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(7603/40000)⟩, ⟨areaIndex (1,5,7),true,(144813/500000)⟩, ⟨areaIndex (3,4,7),true,(83717/500000)⟩,
   ⟨areaIndex (4,5,7),false,(9559/20000)⟩, ⟨areaIndex (2,5,7),true,(1699/12500)⟩, ⟨areaIndex (4,7,9),false,(492189/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(325117/500000)⟩, ⟨areaIndex (0,3,7),false,(317427/500000)⟩, ⟨areaIndex (0,2,7),true,(137749/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(26841/125000)⟩, ⟨areaIndex (3,4,7),true,(73701/500000)⟩, ⟨areaIndex (1,4,7),false,(132319/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 74, 75, 15, 32, 18, 105],⟨areaIndex (1,2,8),true,(166899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[4, 75, 76, 16, 32, 2],⟨areaIndex (1,7,8),true,(1759/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[5, 76, 77, 17, 11, 75],⟨areaIndex (7,8,9),true,(9607/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[16, 0, 75, 77, 7, 87],⟨areaIndex (2,5,8),true,(72749/500000)⟩⟩,
   .regular ⟨.polynomial 43,[79, 1],⟨areaIndex (1,4,9),true,(8699/12500)⟩⟩, .regular ⟨.polynomial 44,[3, 79],⟨areaIndex (1,5,9),true,(356213/500000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 113, 78],⟨areaIndex (0,5,9),true,(37313/125000)⟩⟩, .regular ⟨.polynomial 46,[6, 105, 94],⟨areaIndex (1,2,4),true,(352899/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[106, 6, 83],⟨areaIndex (1,4,7),true,(18661/62500)⟩⟩, .regular ⟨.polynomial 48,[100, 97, 11],⟨areaIndex (2,3,4),true,(176717/500000)⟩⟩,
   .regular ⟨.polynomial 49,[97, 6, 25],⟨areaIndex (2,4,5),true,(178271/500000)⟩⟩, .regular ⟨.polynomial 50,[99, 55, 20],⟨areaIndex (2,4,9),true,(40259/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(40259/100000)⟩, ⟨areaIndex (2,4,5),true,(178271/500000)⟩, ⟨areaIndex (2,3,4),true,(176717/500000)⟩,
   ⟨areaIndex (1,4,7),true,(18661/62500)⟩, ⟨areaIndex (1,2,4),true,(352899/1000000)⟩, ⟨areaIndex (0,5,9),true,(37313/125000)⟩,
   ⟨areaIndex (1,5,9),true,(356213/500000)⟩, ⟨areaIndex (1,4,9),true,(8699/12500)⟩, ⟨areaIndex (2,5,8),true,(72749/500000)⟩,
   ⟨areaIndex (7,8,9),true,(9607/100000)⟩, ⟨areaIndex (1,7,8),true,(1759/15625)⟩, ⟨areaIndex (1,2,8),true,(166899/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[27, 87, 86],⟨areaIndex (4,5,7),true,(76011/250000)⟩⟩, .regular ⟨.polynomial 52,[87, 85, 10],⟨areaIndex (5,7,9),true,(28207/100000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 58, 102, 98, 37],⟨areaIndex (2,5,7),true,(14241/100000)⟩⟩, .regular ⟨.polynomial 54,[126, 94, 48, 95, 36],⟨areaIndex (0,3,4),true,(136573/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[134, 100, 9, 34, 80],⟨areaIndex (0,2,5),true,(15497/100000)⟩⟩, .regular ⟨.polynomial 55,[0, 97, 128, 109, 39],⟨areaIndex (0,3,5),true,(16451/125000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 90, 102, 92, 31],⟨areaIndex (2,5,8),true,(36659/250000)⟩⟩, .regular ⟨.polynomial 15,[123, 5, 114, 103, 83],⟨areaIndex (2,7,9),true,(47581/500000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 6, 115, 39, 84],⟨areaIndex (4,7,9),true,(217529/1000000)⟩⟩, .regular ⟨.polynomial 56,[11, 33, 101, 21, 10, 133, 38],⟨areaIndex (0,4,8),true,(99887/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[46, 109, 96, 12, 72, 110, 44],⟨areaIndex (3,7,8),true,(28781/250000)⟩⟩, .regular ⟨.polynomial 58,[97, 11, 95, 111, 9, 110, 45],⟨areaIndex (7,8,9),true,(60277/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(60277/500000)⟩, ⟨areaIndex (3,7,8),true,(28781/250000)⟩, ⟨areaIndex (0,4,8),true,(99887/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(217529/1000000)⟩, ⟨areaIndex (2,7,9),true,(47581/500000)⟩, ⟨areaIndex (2,5,8),true,(36659/250000)⟩,
   ⟨areaIndex (0,3,5),true,(16451/125000)⟩, ⟨areaIndex (0,2,5),true,(15497/100000)⟩, ⟨areaIndex (0,3,4),true,(136573/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(14241/100000)⟩, ⟨areaIndex (5,7,9),true,(28207/100000)⟩, ⟨areaIndex (4,5,7),true,(76011/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[10, 122, 119, 39, 18, 99, 81],⟨areaIndex (4,8,9),true,(17781/100000)⟩⟩, .regular ⟨.polynomial 22,[16, 97, 120, 40, 20, 99, 30],⟨areaIndex (1,5,8),true,(26277/125000)⟩⟩,
   .regular ⟨.polynomial 59,[143, 100, 8, 109, 9, 3, 43],⟨areaIndex (0,7,8),true,(26081/250000)⟩⟩, .regular ⟨.polynomial 23,[45, 3, 21, 110, 131, 101, 88],⟨areaIndex (1,7,8),true,(13441/100000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 6, 115],⟨areaIndex (0,2,4),true,(191481/500000)⟩⟩, .regular ⟨.polynomial 60,[7, 2, 104],⟨areaIndex (0,4,7),true,(297211/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 137, 5],⟨areaIndex (0,4,9),true,(370697/1000000)⟩⟩, .regular ⟨.polynomial 61,[26, 95, 52],⟨areaIndex (1,4,5),false,(140993/250000)⟩⟩,
   .regular ⟨.polynomial 28,[130, 4, 107],⟨areaIndex (1,4,7),true,(32041/100000)⟩⟩, .regular ⟨.polynomial 30,[5, 128, 9],⟨areaIndex (1,8,9),true,(86991/250000)⟩⟩,
   .regular ⟨.polynomial 62,[125, 117, 11],⟨areaIndex (2,3,8),true,(75281/250000)⟩⟩, .regular ⟨.polynomial 32,[122, 16, 50],⟨areaIndex (2,4,5),true,(4471/12500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(4471/12500)⟩, ⟨areaIndex (2,3,8),true,(75281/250000)⟩, ⟨areaIndex (1,8,9),true,(86991/250000)⟩,
   ⟨areaIndex (1,4,7),true,(32041/100000)⟩, ⟨areaIndex (1,4,5),false,(140993/250000)⟩, ⟨areaIndex (0,4,9),true,(370697/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(297211/1000000)⟩, ⟨areaIndex (0,2,4),true,(191481/500000)⟩, ⟨areaIndex (1,7,8),true,(13441/100000)⟩,
   ⟨areaIndex (0,7,8),true,(26081/250000)⟩, ⟨areaIndex (1,5,8),true,(26277/125000)⟩, ⟨areaIndex (4,8,9),true,(17781/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[124, 16, 15],⟨areaIndex (2,4,9),true,(405691/1000000)⟩⟩, .regular ⟨.polynomial 63,[111, 109, 13],⟨areaIndex (5,7,9),true,(153277/500000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,9),false,(8029/12500)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(594309/1000000)⟩⟩,
   .support 38 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [27, 51] ⟨areaIndex (1,4,5),true,(73369/500000)⟩, .support 39 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [28, 54] ⟨areaIndex (4,5,9),true,(9149/62500)⟩,
   .regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(8029/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[113, 8, 155, 43, 25, 135],⟨areaIndex (3,5,8),true,(58481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[51, 21, 17, 156, 155, 124, 31],⟨areaIndex (4,5,8),true,(24783/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[110, 24, 140, 12, 163, 156, 38],⟨areaIndex (0,5,7),true,(41811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[111, 25, 141, 13, 14, 67],⟨areaIndex (4,5,7),false,(411633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[112, 26, 142, 14, 111, 5],⟨areaIndex (5,7,9),false,(493893/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(493893/1000000)⟩, ⟨areaIndex (4,5,7),false,(411633/1000000)⟩, ⟨areaIndex (0,5,7),true,(41811/250000)⟩,
   ⟨areaIndex (4,5,8),true,(24783/200000)⟩, ⟨areaIndex (3,5,8),true,(58481/500000)⟩, ⟨areaIndex (2,3,4),false,(8029/12500)⟩,
   ⟨areaIndex (4,5,9),true,(9149/62500)⟩, ⟨areaIndex (1,4,5),true,(73369/500000)⟩, ⟨areaIndex (2,4,5),false,(594309/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(8029/12500)⟩, ⟨areaIndex (5,7,9),true,(153277/500000)⟩, ⟨areaIndex (2,4,9),true,(405691/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[113, 23, 14, 146, 166, 159, 41],⟨areaIndex (0,5,8),true,(114549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,9, true⟩,[114, 24, 15, 147, 116, 10],⟨areaIndex (2,8,9),false,(268729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[114, 12, 145, 51, 9, 115],⟨areaIndex (1,4,7),false,(250543/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[115, 13, 146, 52, 115],⟨areaIndex (1,5,7),false,(277169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[116, 14, 147, 53, 156, 136],⟨areaIndex (2,7,9),true,(97549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[117, 15, 148, 54, 48, 11],⟨areaIndex (4,7,9),true,(1487/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 56, 142, 145, 171, 25],⟨areaIndex (0,2,7),true,(15593/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[12, 57, 143, 146, 125, 39],⟨areaIndex (0,3,7),false,(612963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 58, 144, 147, 73, 136],⟨areaIndex (3,5,7),false,(63089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[14, 59, 145, 148, 18, 136],⟨areaIndex (4,7,9),false,(88571/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[19, 4, 5, 146, 22, 142],⟨areaIndex (2,5,7),true,(154803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[120, 21, 6, 0, 49, 139, 138],⟨areaIndex (3,4,7),true,(95933/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(95933/500000)⟩, ⟨areaIndex (2,5,7),true,(154803/1000000)⟩, ⟨areaIndex (4,7,9),false,(88571/200000)⟩,
   ⟨areaIndex (3,5,7),false,(63089/100000)⟩, ⟨areaIndex (0,3,7),false,(612963/1000000)⟩, ⟨areaIndex (0,2,7),true,(15593/100000)⟩,
   ⟨areaIndex (4,7,9),true,(1487/6250)⟩, ⟨areaIndex (2,7,9),true,(97549/1000000)⟩, ⟨areaIndex (1,5,7),false,(277169/500000)⟩,
   ⟨areaIndex (1,4,7),false,(250543/500000)⟩, ⟨areaIndex (2,8,9),false,(268729/500000)⟩, ⟨areaIndex (0,5,8),true,(114549/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[10, 36, 7, 143, 78, 34, 54],⟨areaIndex (1,5,7),true,(62509/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 135, 38, 17, 178, 44, 6],⟨areaIndex (0,2,8),true,(117303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[15, 136, 137, 17, 32, 16],⟨areaIndex (0,7,8),true,(52467/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[16, 137, 138, 18, 55, 81, 168],⟨areaIndex (1,2,8),true,(193741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[17, 138, 139, 19, 32, 12],⟨areaIndex (1,5,8),false,(216827/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[18, 139, 140, 20, 32, 4],⟨areaIndex (1,7,8),true,(143003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[19, 140, 141, 21, 61, 60, 161],⟨areaIndex (1,8,9),true,(369163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[20, 141, 142, 22, 88, 9],⟨areaIndex (4,8,9),false,(155941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[21, 142, 143, 23, 14, 30],⟨areaIndex (7,8,9),true,(30753/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[21, 0, 141, 143, 10, 153],⟨areaIndex (2,5,8),true,(159829/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[7, 153],⟨areaIndex (0,2,3),true,(44049/62500)⟩⟩, .regular ⟨.polynomial 43,[146, 2],⟨areaIndex (1,4,9),true,(361431/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(361431/500000)⟩, ⟨areaIndex (0,2,3),true,(44049/62500)⟩, ⟨areaIndex (2,5,8),true,(159829/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(30753/250000)⟩, ⟨areaIndex (4,8,9),false,(155941/500000)⟩, ⟨areaIndex (1,8,9),true,(369163/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(143003/1000000)⟩, ⟨areaIndex (1,5,8),false,(216827/500000)⟩, ⟨areaIndex (1,2,8),true,(193741/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(52467/500000)⟩, ⟨areaIndex (0,2,8),true,(117303/500000)⟩, ⟨areaIndex (1,5,7),true,(62509/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 44,[6, 146],⟨areaIndex (1,5,9),true,(742853/1000000)⟩⟩, .regular ⟨.polynomial 65,[11, 51, 160],⟨areaIndex (0,2,4),true,(427493/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 181, 146],⟨areaIndex (0,5,9),true,(300549/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 173, 162],⟨areaIndex (1,2,4),true,(379741/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[174, 10, 151],⟨areaIndex (1,4,7),true,(329003/1000000)⟩⟩, .regular ⟨.polynomial 48,[168, 165, 17],⟨areaIndex (2,3,4),true,(188933/500000)⟩⟩,
   .regular ⟨.polynomial 49,[165, 8, 33],⟨areaIndex (2,4,5),true,(47093/125000)⟩⟩, .regular ⟨.polynomial 50,[167, 26, 25],⟨areaIndex (2,4,9),true,(428469/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[163, 27, 11],⟨areaIndex (2,8,9),true,(313561/1000000)⟩⟩, .regular ⟨.polynomial 67,[37, 58, 155],⟨areaIndex (3,5,7),true,(162543/500000)⟩⟩,
   .regular ⟨.polynomial 51,[37, 157, 156],⟨areaIndex (4,5,7),true,(61983/200000)⟩⟩, .regular ⟨.polynomial 52,[157, 155, 14],⟨areaIndex (5,7,9),true,(77253/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(77253/250000)⟩, ⟨areaIndex (4,5,7),true,(61983/200000)⟩, ⟨areaIndex (3,5,7),true,(162543/500000)⟩,
   ⟨areaIndex (2,8,9),true,(313561/1000000)⟩, ⟨areaIndex (2,4,9),true,(428469/1000000)⟩, ⟨areaIndex (2,4,5),true,(47093/125000)⟩,
   ⟨areaIndex (2,3,4),true,(188933/500000)⟩, ⟨areaIndex (1,4,7),true,(329003/1000000)⟩, ⟨areaIndex (1,2,4),true,(379741/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(300549/1000000)⟩, ⟨areaIndex (0,2,4),true,(427493/1000000)⟩, ⟨areaIndex (1,5,9),true,(742853/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 68,[190, 172, 8, 175, 41],⟨areaIndex (1,2,7),true,(95377/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 32, 173, 169, 46],⟨areaIndex (2,5,7),true,(78849/500000)⟩⟩,
   .regular ⟨.polynomial 54,[197, 165, 55, 166, 107],⟨areaIndex (0,3,4),true,(140927/1000000)⟩⟩, .regular ⟨.polynomial 69,[15, 4, 36, 108, 29],⟨areaIndex (1,4,5),true,(159631/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[206, 172, 13, 106, 152],⟨areaIndex (0,2,5),true,(9723/62500)⟩⟩, .regular ⟨.polynomial 55,[0, 169, 200, 181, 49],⟨areaIndex (0,3,5),true,(8309/62500)⟩⟩,
   .regular ⟨.polynomial 13,[4, 162, 174, 164, 42],⟨areaIndex (2,5,8),true,(80187/500000)⟩⟩, .regular ⟨.polynomial 70,[166, 7, 37, 165, 44],⟨areaIndex (7,8,9),true,(7723/62500)⟩⟩,
   .regular ⟨.polynomial 14,[190, 11, 25, 179, 24],⟨areaIndex (1,2,8),true,(203581/1000000)⟩⟩, .regular ⟨.polynomial 71,[191, 1, 26, 168, 25],⟨areaIndex (1,7,8),true,(146927/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[198, 10, 189, 178, 158],⟨areaIndex (2,7,9),true,(24447/250000)⟩⟩, .regular ⟨.polynomial 56,[17, 46, 175, 33, 16, 207, 112],⟨areaIndex (0,4,8),true,(110407/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(110407/1000000)⟩, ⟨areaIndex (2,7,9),true,(24447/250000)⟩, ⟨areaIndex (1,7,8),true,(146927/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(203581/1000000)⟩, ⟨areaIndex (7,8,9),true,(7723/62500)⟩, ⟨areaIndex (2,5,8),true,(80187/500000)⟩,
   ⟨areaIndex (0,3,5),true,(8309/62500)⟩, ⟨areaIndex (0,2,5),true,(9723/62500)⟩, ⟨areaIndex (1,4,5),true,(159631/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(140927/1000000)⟩, ⟨areaIndex (2,5,7),true,(78849/500000)⟩, ⟨areaIndex (1,2,7),true,(95377/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 72,[50, 183, 170, 22, 47, 184, 56],⟨areaIndex (0,7,8),true,(6937/62500)⟩⟩, .regular ⟨.polynomial 57,[15, 184, 171, 19, 53, 185, 57],⟨areaIndex (3,7,8),true,(128303/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[172, 18, 170, 186, 14, 185, 58],⟨areaIndex (7,8,9),true,(129957/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 197, 194, 54, 26, 174, 31],⟨areaIndex (1,5,7),true,(70121/200000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 198, 195, 55, 27, 175, 48],⟨areaIndex (4,8,9),true,(197257/1000000)⟩⟩, .regular ⟨.polynomial 22,[24, 173, 196, 56, 29, 175, 36],⟨areaIndex (4,7,9),true,(252153/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[40, 6, 189],⟨areaIndex (0,2,4),true,(438013/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 6, 178],⟨areaIndex (0,4,7),true,(314399/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 211, 3],⟨areaIndex (0,4,9),true,(50083/125000)⟩⟩, .regular ⟨.polynomial 73,[20, 206, 196],⟨areaIndex (1,2,3),true,(281377/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 204, 193],⟨areaIndex (1,2,4),true,(389581/1000000)⟩⟩, .regular ⟨.polynomial 61,[35, 171, 128],⟨areaIndex (1,4,5),false,(53703/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(53703/100000)⟩, ⟨areaIndex (1,2,4),true,(389581/1000000)⟩, ⟨areaIndex (1,2,3),true,(281377/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(50083/125000)⟩, ⟨areaIndex (0,4,7),true,(314399/1000000)⟩, ⟨areaIndex (0,2,4),true,(438013/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(252153/1000000)⟩, ⟨areaIndex (4,8,9),true,(197257/1000000)⟩, ⟨areaIndex (1,5,7),true,(70121/200000)⟩,
   ⟨areaIndex (7,8,9),true,(129957/1000000)⟩, ⟨areaIndex (3,7,8),true,(128303/1000000)⟩, ⟨areaIndex (0,7,8),true,(6937/62500)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[206, 14, 183],⟨areaIndex (1,4,7),true,(332927/1000000)⟩⟩, .regular ⟨.polynomial 74,[9, 204, 25],⟨areaIndex (1,5,9),true,(752617/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 205, 11],⟨areaIndex (1,8,9),true,(92471/250000)⟩⟩, .regular ⟨.polynomial 62,[202, 194, 13],⟨areaIndex (2,3,8),true,(314303/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[199, 21, 67],⟨areaIndex (2,4,5),true,(377289/1000000)⟩⟩, .regular ⟨.polynomial 33,[201, 18, 11],⟨areaIndex (2,4,9),true,(442941/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[188, 186, 15],⟨areaIndex (5,7,9),true,(315957/1000000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,9),false,(622711/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(557059/1000000)⟩⟩, .support 39 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [34, 69] ⟨areaIndex (4,5,9),true,(160291/1000000)⟩,
   .regular ⟨.polynomial 40,[12],⟨areaIndex (1,2,5),true,(281377/1000000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(622711/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(622711/1000000)⟩, ⟨areaIndex (1,2,5),true,(281377/1000000)⟩, ⟨areaIndex (4,5,9),true,(160291/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(557059/1000000)⟩, ⟨areaIndex (2,4,9),false,(622711/1000000)⟩, ⟨areaIndex (5,7,9),true,(315957/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(442941/1000000)⟩, ⟨areaIndex (2,4,5),true,(377289/1000000)⟩, ⟨areaIndex (2,3,8),true,(314303/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(92471/250000)⟩, ⟨areaIndex (1,5,9),true,(752617/1000000)⟩, ⟨areaIndex (1,4,7),true,(332927/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[190, 8, 232, 58, 30, 212],⟨areaIndex (3,5,8),true,(119381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[65, 23, 24, 233, 232, 201, 38],⟨areaIndex (4,5,8),true,(12591/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[187, 20, 217, 13, 240, 233, 47],⟨areaIndex (0,5,7),true,(5341/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[188, 21, 218, 14, 15, 144],⟨areaIndex (4,5,7),false,(393989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[189, 22, 219, 15, 188, 6],⟨areaIndex (5,7,9),false,(119743/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[190, 24, 14, 223, 243, 236, 50],⟨areaIndex (0,5,8),true,(28691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[190, 11, 221, 26, 38, 191],⟨areaIndex (1,4,7),false,(491087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[191, 12, 222, 27, 191],⟨areaIndex (1,5,7),false,(108987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[192, 13, 223, 28, 232, 212],⟨areaIndex (2,7,9),true,(49233/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[193, 14, 224, 29, 57, 11],⟨areaIndex (4,7,9),true,(12753/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 70, 218, 221, 59, 27],⟨areaIndex (0,2,7),true,(170673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[11, 71, 219, 222, 201, 44],⟨areaIndex (0,3,7),false,(603569/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(603569/1000000)⟩, ⟨areaIndex (0,2,7),true,(170673/1000000)⟩, ⟨areaIndex (4,7,9),true,(12753/50000)⟩,
   ⟨areaIndex (2,7,9),true,(49233/500000)⟩, ⟨areaIndex (1,5,7),false,(108987/200000)⟩, ⟨areaIndex (1,4,7),false,(491087/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(28691/250000)⟩, ⟨areaIndex (5,7,9),false,(119743/250000)⟩, ⟨areaIndex (4,5,7),false,(393989/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(5341/31250)⟩, ⟨areaIndex (4,5,8),true,(12591/100000)⟩, ⟨areaIndex (3,5,8),true,(119381/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[12, 72, 220, 223, 26, 25],⟨areaIndex (1,2,7),true,(20041/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 73, 221, 224, 150, 213],⟨areaIndex (3,5,7),false,(155549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[14, 74, 222, 225, 18, 213],⟨areaIndex (4,7,9),false,(211411/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[19, 5, 6, 223, 22, 219],⟨areaIndex (2,5,7),true,(32661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[197, 21, 7, 0, 58, 216, 215],⟨areaIndex (3,4,7),true,(204459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 211, 39, 16, 66, 48, 6],⟨areaIndex (0,2,8),true,(240557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[14, 212, 213, 16, 34, 15],⟨areaIndex (0,7,8),true,(28639/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[15, 213, 214, 17, 32, 20, 6],⟨areaIndex (1,2,8),true,(52819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[16, 214, 215, 18, 32, 12],⟨areaIndex (1,5,8),false,(414439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[17, 215, 216, 19, 32, 41],⟨areaIndex (1,7,8),true,(32269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[18, 216, 217, 20, 70, 32, 237],⟨areaIndex (1,8,9),true,(397377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[19, 217, 218, 21, 164, 8],⟨areaIndex (4,8,9),false,(295441/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(295441/1000000)⟩, ⟨areaIndex (1,8,9),true,(397377/1000000)⟩, ⟨areaIndex (1,7,8),true,(32269/200000)⟩,
   ⟨areaIndex (1,5,8),false,(414439/1000000)⟩, ⟨areaIndex (1,2,8),true,(52819/250000)⟩, ⟨areaIndex (0,7,8),true,(28639/250000)⟩,
   ⟨areaIndex (0,2,8),true,(240557/1000000)⟩, ⟨areaIndex (3,4,7),true,(204459/1000000)⟩, ⟨areaIndex (2,5,7),true,(32661/200000)⟩,
   ⟨areaIndex (4,7,9),false,(211411/500000)⟩, ⟨areaIndex (3,5,7),false,(155549/250000)⟩, ⟨areaIndex (1,2,7),true,(20041/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[20, 218, 219, 22, 14, 29],⟨areaIndex (7,8,9),true,(67393/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[20, 0, 217, 219, 9, 229],⟨areaIndex (2,5,8),true,(166459/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[7, 229],⟨areaIndex (0,2,3),true,(357203/500000)⟩⟩, .regular ⟨.polynomial 43,[222, 2],⟨areaIndex (1,4,9),true,(183659/250000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 222],⟨areaIndex (1,5,9),true,(152239/200000)⟩⟩, .regular ⟨.polynomial 65,[11, 53, 236],⟨areaIndex (0,2,4),true,(110991/250000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 257, 222],⟨areaIndex (0,5,9),true,(75191/250000)⟩⟩, .regular ⟨.polynomial 75,[18, 252, 242],⟨areaIndex (1,2,3),true,(57241/200000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 250, 239],⟨areaIndex (1,2,4),true,(99319/250000)⟩⟩, .regular ⟨.polynomial 47,[251, 11, 228],⟨areaIndex (1,4,7),true,(69469/200000)⟩⟩,
   .regular ⟨.polynomial 48,[245, 242, 17],⟨areaIndex (2,3,4),true,(390459/1000000)⟩⟩, .regular ⟨.polynomial 49,[242, 9, 33],⟨areaIndex (2,4,5),true,(385369/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(385369/1000000)⟩, ⟨areaIndex (2,3,4),true,(390459/1000000)⟩, ⟨areaIndex (1,4,7),true,(69469/200000)⟩,
   ⟨areaIndex (1,2,4),true,(99319/250000)⟩, ⟨areaIndex (1,2,3),true,(57241/200000)⟩, ⟨areaIndex (0,5,9),true,(75191/250000)⟩,
   ⟨areaIndex (0,2,4),true,(110991/250000)⟩, ⟨areaIndex (1,5,9),true,(152239/200000)⟩, ⟨areaIndex (1,4,9),true,(183659/250000)⟩,
   ⟨areaIndex (0,2,3),true,(357203/500000)⟩, ⟨areaIndex (2,5,8),true,(166459/1000000)⟩, ⟨areaIndex (7,8,9),true,(67393/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 50,[244, 27, 26],⟨areaIndex (2,4,9),true,(223263/500000)⟩⟩, .regular ⟨.polynomial 66,[240, 28, 12],⟨areaIndex (2,8,9),true,(81563/250000)⟩⟩,
   .regular ⟨.polynomial 67,[37, 60, 232],⟨areaIndex (3,5,7),true,(85171/250000)⟩⟩, .regular ⟨.polynomial 51,[37, 234, 233],⟨areaIndex (4,5,7),true,(31191/100000)⟩⟩,
   .regular ⟨.polynomial 52,[234, 232, 15],⟨areaIndex (5,7,9),true,(160393/500000)⟩⟩, .regular ⟨.polynomial 68,[9, 249, 8, 252, 41],⟨areaIndex (1,2,7),true,(4083/40000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 33, 250, 246, 46],⟨areaIndex (2,5,7),true,(164583/1000000)⟩⟩, .regular ⟨.polynomial 54,[274, 242, 58, 243, 184],⟨areaIndex (0,3,4),true,(30007/200000)⟩⟩,
   .regular ⟨.polynomial 11,[282, 248, 13, 45, 228],⟨areaIndex (0,2,5),true,(7819/50000)⟩⟩, .regular ⟨.polynomial 55,[0, 245, 276, 257, 48],⟨areaIndex (0,3,5),true,(141969/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 238, 250, 240, 41],⟨areaIndex (2,5,8),true,(166707/1000000)⟩⟩, .regular ⟨.polynomial 76,[13, 6, 262, 7, 39],⟨areaIndex (4,7,9),true,(128851/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(128851/500000)⟩, ⟨areaIndex (2,5,8),true,(166707/1000000)⟩, ⟨areaIndex (0,3,5),true,(141969/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(7819/50000)⟩, ⟨areaIndex (0,3,4),true,(30007/200000)⟩, ⟨areaIndex (2,5,7),true,(164583/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4083/40000)⟩, ⟨areaIndex (5,7,9),true,(160393/500000)⟩, ⟨areaIndex (4,5,7),true,(31191/100000)⟩,
   ⟨areaIndex (3,5,7),true,(85171/250000)⟩, ⟨areaIndex (2,8,9),true,(81563/250000)⟩, ⟨areaIndex (2,4,9),true,(223263/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 70,[243, 7, 0, 242, 44],⟨areaIndex (7,8,9),true,(2731/20000)⟩⟩, .regular ⟨.polynomial 14,[267, 11, 26, 256, 25],⟨areaIndex (1,2,8),true,(113893/500000)⟩⟩,
   .regular ⟨.polynomial 71,[268, 1, 27, 245, 26],⟨areaIndex (1,7,8),true,(168071/1000000)⟩⟩, .regular ⟨.polynomial 15,[275, 10, 266, 255, 235],⟨areaIndex (2,7,9),true,(12367/125000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 46, 252, 34, 16, 284, 189],⟨areaIndex (0,4,8),true,(22717/200000)⟩⟩, .regular ⟨.polynomial 72,[50, 260, 247, 23, 47, 261, 56],⟨areaIndex (0,7,8),true,(30453/250000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 261, 248, 19, 53, 262, 57],⟨areaIndex (3,7,8),true,(141993/1000000)⟩⟩, .regular ⟨.polynomial 58,[249, 18, 247, 263, 14, 262, 58],⟨areaIndex (7,8,9),true,(143627/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 274, 271, 54, 27, 251, 32],⟨areaIndex (1,5,7),true,(5941/15625)⟩⟩, .regular ⟨.polynomial 20,[16, 275, 272, 55, 28, 252, 49],⟨areaIndex (4,8,9),true,(206141/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 250, 273, 56, 30, 252, 37],⟨areaIndex (4,7,9),true,(5421/20000)⟩⟩, .regular ⟨.polynomial 25,[41, 6, 266],⟨areaIndex (0,2,4),true,(223571/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(223571/500000)⟩, ⟨areaIndex (4,7,9),true,(5421/20000)⟩, ⟨areaIndex (4,8,9),true,(206141/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(5941/15625)⟩, ⟨areaIndex (7,8,9),true,(143627/1000000)⟩, ⟨areaIndex (3,7,8),true,(141993/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(30453/250000)⟩, ⟨areaIndex (0,4,8),true,(22717/200000)⟩, ⟨areaIndex (2,7,9),true,(12367/125000)⟩,
   ⟨areaIndex (1,7,8),true,(168071/1000000)⟩, ⟨areaIndex (1,2,8),true,(113893/500000)⟩, ⟨areaIndex (7,8,9),true,(2731/20000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 60,[7, 6, 255],⟨areaIndex (0,4,7),true,(328397/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 288, 3],⟨areaIndex (0,4,9),true,(206363/500000)⟩⟩,
   .regular ⟨.polynomial 73,[20, 283, 273],⟨areaIndex (1,2,3),true,(11523/40000)⟩⟩, .regular ⟨.polynomial 27,[13, 281, 270],⟨areaIndex (1,2,4),true,(206893/500000)⟩⟩,
   .regular ⟨.polynomial 77,[57, 7, 24],⟨areaIndex (1,4,5),true,(201047/1000000)⟩⟩, .regular ⟨.polynomial 61,[37, 249, 206],⟨areaIndex (1,4,5),false,(65657/125000)⟩⟩,
   .regular ⟨.polynomial 28,[284, 15, 261],⟨areaIndex (1,4,7),true,(354071/1000000)⟩⟩, .regular ⟨.polynomial 74,[10, 282, 26],⟨areaIndex (1,5,9),true,(79401/100000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 283, 12],⟨areaIndex (1,8,9),true,(202349/500000)⟩⟩, .regular ⟨.polynomial 62,[280, 272, 14],⟨areaIndex (2,3,8),true,(327993/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[277, 23, 68],⟨areaIndex (2,4,5),true,(385617/1000000)⟩⟩, .regular ⟨.polynomial 33,[279, 19, 12],⟨areaIndex (2,4,9),true,(231493/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(231493/500000)⟩, ⟨areaIndex (2,4,5),true,(385617/1000000)⟩, ⟨areaIndex (2,3,8),true,(327993/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(202349/500000)⟩, ⟨areaIndex (1,5,9),true,(79401/100000)⟩, ⟨areaIndex (1,4,7),true,(354071/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(65657/125000)⟩, ⟨areaIndex (1,4,5),true,(201047/1000000)⟩, ⟨areaIndex (1,2,4),true,(206893/500000)⟩,
   ⟨areaIndex (1,2,3),true,(11523/40000)⟩, ⟨areaIndex (0,4,9),true,(206363/500000)⟩, ⟨areaIndex (0,4,7),true,(328397/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 63,[266, 264, 16],⟨areaIndex (5,7,9),true,(329627/1000000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,9),false,(614383/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(268507/500000)⟩⟩, .support 39 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [35, 70] ⟨areaIndex (4,5,9),true,(10367/62500)⟩,
   .regular ⟨.polynomial 40,[13],⟨areaIndex (1,2,5),true,(11523/40000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(614383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[268, 8, 310, 60, 32, 290],⟨areaIndex (3,5,8),true,(31187/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[67, 24, 25, 311, 310, 279, 39],⟨areaIndex (4,5,8),true,(12673/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[265, 21, 295, 13, 318, 311, 49],⟨areaIndex (0,5,7),true,(87973/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[266, 22, 296, 14, 15, 222],⟨areaIndex (4,5,7),false,(191321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[267, 23, 297, 15, 266, 6],⟨areaIndex (5,7,9),false,(91129/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[268, 25, 14, 301, 321, 314, 52],⟨areaIndex (0,5,8),true,(57393/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(57393/500000)⟩, ⟨areaIndex (5,7,9),false,(91129/200000)⟩, ⟨areaIndex (4,5,7),false,(191321/500000)⟩,
   ⟨areaIndex (0,5,7),true,(87973/500000)⟩, ⟨areaIndex (4,5,8),true,(12673/100000)⟩, ⟨areaIndex (3,5,8),true,(31187/250000)⟩,
   ⟨areaIndex (2,3,4),false,(614383/1000000)⟩, ⟨areaIndex (1,2,5),true,(11523/40000)⟩, ⟨areaIndex (4,5,9),true,(10367/62500)⟩,
   ⟨areaIndex (2,4,5),false,(268507/500000)⟩, ⟨areaIndex (2,4,9),false,(614383/1000000)⟩, ⟨areaIndex (5,7,9),true,(329627/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[268, 11, 299, 27, 19, 269],⟨areaIndex (1,4,7),false,(474339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[269, 12, 300, 28, 269],⟨areaIndex (1,5,7),false,(106253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[270, 13, 301, 29, 310, 290],⟨areaIndex (2,7,9),true,(49899/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 70, 295, 298, 60, 27],⟨areaIndex (0,2,7),true,(7033/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 71, 296, 299, 278, 44],⟨areaIndex (0,3,7),false,(598299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[11, 72, 297, 300, 26, 25],⟨areaIndex (1,2,7),true,(106241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 73, 298, 301, 227, 290],⟨areaIndex (3,5,7),false,(123667/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[13, 74, 299, 302, 17, 290],⟨areaIndex (4,7,9),false,(207153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[18, 33, 5, 300, 21, 296],⟨areaIndex (2,5,7),true,(167689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[274, 20, 6, 0, 58, 293, 292],⟨areaIndex (3,4,7),true,(214421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 288, 39, 15, 67, 49, 6],⟨areaIndex (0,2,8),true,(30529/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[13, 289, 290, 15, 34, 14],⟨areaIndex (0,7,8),true,(122579/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(122579/1000000)⟩, ⟨areaIndex (0,2,8),true,(30529/125000)⟩, ⟨areaIndex (3,4,7),true,(214421/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(167689/1000000)⟩, ⟨areaIndex (4,7,9),false,(207153/500000)⟩, ⟨areaIndex (3,5,7),false,(123667/200000)⟩,
   ⟨areaIndex (1,2,7),true,(106241/1000000)⟩, ⟨areaIndex (0,3,7),false,(598299/1000000)⟩, ⟨areaIndex (0,2,7),true,(7033/40000)⟩,
   ⟨areaIndex (2,7,9),true,(49899/500000)⟩, ⟨areaIndex (1,5,7),false,(106253/200000)⟩, ⟨areaIndex (1,4,7),false,(474339/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[14, 290, 291, 16, 30, 10],⟨areaIndex (1,5,8),false,(400683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[15, 291, 292, 17, 30, 40],⟨areaIndex (1,7,8),true,(44617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[16, 292, 293, 18, 70, 30, 313],⟨areaIndex (1,8,9),true,(209663/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[17, 293, 294, 19, 17],⟨areaIndex (4,5,8),false,(98321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[18, 294, 295, 20, 241, 8],⟨areaIndex (4,8,9),false,(287287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[19, 295, 296, 21, 42, 28],⟨areaIndex (7,8,9),true,(18249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[19, 0, 294, 296, 9, 306],⟨areaIndex (2,5,8),true,(43969/250000)⟩⟩, .regular ⟨.polynomial 64,[7, 306],⟨areaIndex (0,2,3),true,(722429/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[299, 2],⟨areaIndex (1,4,9),true,(372921/500000)⟩⟩, .regular ⟨.polynomial 65,[10, 52, 312],⟨areaIndex (0,2,4),true,(450817/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 333, 298],⟨areaIndex (0,5,9),true,(150393/500000)⟩⟩, .regular ⟨.polynomial 75,[17, 328, 318],⟨areaIndex (1,2,3),true,(292241/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(292241/1000000)⟩, ⟨areaIndex (0,5,9),true,(150393/500000)⟩, ⟨areaIndex (0,2,4),true,(450817/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(372921/500000)⟩, ⟨areaIndex (0,2,3),true,(722429/1000000)⟩, ⟨areaIndex (2,5,8),true,(43969/250000)⟩,
   ⟨areaIndex (7,8,9),true,(18249/125000)⟩, ⟨areaIndex (4,8,9),false,(287287/1000000)⟩, ⟨areaIndex (4,5,8),false,(98321/500000)⟩,
   ⟨areaIndex (1,8,9),true,(209663/500000)⟩, ⟨areaIndex (1,7,8),true,(44617/250000)⟩, ⟨areaIndex (1,5,8),false,(400683/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 47,[326, 10, 303],⟨areaIndex (1,4,7),true,(91117/250000)⟩⟩, .regular ⟨.polynomial 2,[52, 324, 36],⟨areaIndex (1,5,9),true,(802851/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[321, 318, 16],⟨areaIndex (2,3,4),true,(400421/1000000)⟩⟩, .regular ⟨.polynomial 49,[318, 8, 31],⟨areaIndex (2,4,5),true,(197803/500000)⟩⟩,
   .regular ⟨.polynomial 66,[315, 25, 10],⟨areaIndex (2,8,9),true,(33879/100000)⟩⟩, .regular ⟨.polynomial 67,[34, 58, 307],⟨areaIndex (3,5,7),true,(359741/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[34, 309, 308],⟨areaIndex (4,5,7),true,(31273/100000)⟩⟩, .regular ⟨.polynomial 52,[309, 307, 13],⟨areaIndex (5,7,9),true,(41499/125000)⟩⟩,
   .regular ⟨.polynomial 68,[8, 324, 52, 327, 38],⟨areaIndex (1,2,7),true,(13359/125000)⟩⟩, .regular ⟨.polynomial 53,[5, 30, 325, 321, 43],⟨areaIndex (2,5,7),true,(5291/31250)⟩⟩,
   .regular ⟨.polynomial 54,[349, 317, 56, 318, 259],⟨areaIndex (0,3,4),true,(153701/1000000)⟩⟩, .regular ⟨.polynomial 11,[357, 323, 12, 42, 303],⟨areaIndex (0,2,5),true,(158499/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(158499/1000000)⟩, ⟨areaIndex (0,3,4),true,(153701/1000000)⟩, ⟨areaIndex (2,5,7),true,(5291/31250)⟩,
   ⟨areaIndex (1,2,7),true,(13359/125000)⟩, ⟨areaIndex (5,7,9),true,(41499/125000)⟩, ⟨areaIndex (4,5,7),true,(31273/100000)⟩,
   ⟨areaIndex (3,5,7),true,(359741/1000000)⟩, ⟨areaIndex (2,8,9),true,(33879/100000)⟩, ⟨areaIndex (2,4,5),true,(197803/500000)⟩,
   ⟨areaIndex (2,3,4),true,(400421/1000000)⟩, ⟨areaIndex (1,5,9),true,(802851/1000000)⟩, ⟨areaIndex (1,4,7),true,(91117/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 55,[0, 320, 351, 332, 45],⟨areaIndex (0,3,5),true,(29527/200000)⟩⟩, .regular ⟨.polynomial 13,[3, 313, 325, 315, 38],⟨areaIndex (2,5,8),true,(176207/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[13, 6, 337, 7, 36],⟨areaIndex (4,7,9),true,(282503/1000000)⟩⟩, .regular ⟨.polynomial 70,[318, 7, 0, 317, 41],⟨areaIndex (7,8,9),true,(149351/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[342, 11, 25, 331, 23],⟨areaIndex (1,2,8),true,(49083/200000)⟩⟩, .regular ⟨.polynomial 71,[343, 1, 26, 320, 24],⟨areaIndex (1,7,8),true,(184091/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[350, 10, 341, 330, 310],⟨areaIndex (2,7,9),true,(100029/1000000)⟩⟩, .regular ⟨.polynomial 56,[16, 43, 327, 32, 15, 359, 264],⟨areaIndex (0,4,8),true,(116281/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[47, 335, 322, 22, 44, 336, 53],⟨areaIndex (0,7,8),true,(128421/1000000)⟩⟩, .regular ⟨.polynomial 78,[13, 65, 344, 17, 19, 337, 43],⟨areaIndex (2,4,9),true,(117093/250000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 337, 324, 19, 51, 338, 55],⟨areaIndex (3,7,8),true,(4789/31250)⟩⟩, .regular ⟨.polynomial 58,[325, 1, 323, 339, 15, 338, 56],⟨areaIndex (7,8,9),true,(19339/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(19339/125000)⟩, ⟨areaIndex (3,7,8),true,(4789/31250)⟩, ⟨areaIndex (2,4,9),true,(117093/250000)⟩,
   ⟨areaIndex (0,7,8),true,(128421/1000000)⟩, ⟨areaIndex (0,4,8),true,(116281/1000000)⟩, ⟨areaIndex (2,7,9),true,(100029/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(184091/1000000)⟩, ⟨areaIndex (1,2,8),true,(49083/200000)⟩, ⟨areaIndex (7,8,9),true,(149351/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(282503/1000000)⟩, ⟨areaIndex (2,5,8),true,(176207/1000000)⟩, ⟨areaIndex (0,3,5),true,(29527/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 20,[16, 350, 347, 52, 22, 327, 31],⟨areaIndex (1,5,7),true,(204197/500000)⟩⟩, .regular ⟨.polynomial 20,[17, 351, 348, 53, 23, 328, 47],⟨areaIndex (4,8,9),true,(220843/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 326, 349, 54, 29, 328, 37],⟨areaIndex (4,7,9),true,(287121/1000000)⟩⟩, .regular ⟨.polynomial 22,[26, 327, 350, 55, 30, 329, 43],⟨areaIndex (1,5,8),true,(3471/12500)⟩⟩,
   .regular ⟨.polynomial 25,[41, 8, 343],⟨areaIndex (0,2,4),true,(453513/1000000)⟩⟩, .regular ⟨.polynomial 73,[20, 358, 348],⟨areaIndex (1,2,3),true,(36609/125000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 356, 345],⟨areaIndex (1,2,4),true,(86283/200000)⟩⟩, .regular ⟨.polynomial 77,[54, 6, 24],⟨areaIndex (1,4,5),true,(49357/200000)⟩⟩,
   .regular ⟨.polynomial 79,[358, 43, 40],⟨areaIndex (1,4,5),false,(20173/40000)⟩⟩, .regular ⟨.polynomial 28,[359, 15, 336],⟨areaIndex (1,4,7),true,(370091/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[9, 326, 357],⟨areaIndex (5,7,9),false,(226249/500000)⟩⟩, .regular ⟨.polynomial 30,[17, 358, 11],⟨areaIndex (1,8,9),true,(431803/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(431803/1000000)⟩, ⟨areaIndex (5,7,9),false,(226249/500000)⟩, ⟨areaIndex (1,4,7),true,(370091/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(20173/40000)⟩, ⟨areaIndex (1,4,5),true,(49357/200000)⟩, ⟨areaIndex (1,2,4),true,(86283/200000)⟩,
   ⟨areaIndex (1,2,3),true,(36609/125000)⟩, ⟨areaIndex (0,2,4),true,(453513/1000000)⟩, ⟨areaIndex (1,5,8),true,(3471/12500)⟩,
   ⟨areaIndex (4,7,9),true,(287121/1000000)⟩, ⟨areaIndex (4,8,9),true,(220843/1000000)⟩, ⟨areaIndex (1,5,7),true,(204197/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 62,[355, 347, 13],⟨areaIndex (2,3,8),true,(21203/62500)⟩⟩, .regular ⟨.polynomial 32,[352, 23, 65],⟨areaIndex (2,4,5),true,(395937/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[354, 19, 11],⟨areaIndex (2,4,9),true,(9603/20000)⟩⟩, .regular ⟨.polynomial 63,[341, 339, 15],⟨areaIndex (5,7,9),true,(42589/125000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,9),false,(604063/1000000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,5),false,(10397/20000)⟩⟩,
   .support 39 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [35, 7] ⟨areaIndex (4,5,9),true,(174401/1000000)⟩, .regular ⟨.polynomial 42,[5],⟨areaIndex (2,3,4),false,(604063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[342, 7, 384, 57, 31, 364],⟨areaIndex (3,5,8),true,(1287/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[64, 22, 24, 385, 384, 353, 38],⟨areaIndex (4,5,8),true,(63577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[339, 19, 369, 12, 392, 385, 47],⟨areaIndex (0,5,7),true,(44927/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[340, 20, 370, 13, 14, 296],⟨areaIndex (4,5,7),false,(9217/25000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(9217/25000)⟩, ⟨areaIndex (0,5,7),true,(44927/250000)⟩, ⟨areaIndex (4,5,8),true,(63577/500000)⟩,
   ⟨areaIndex (3,5,8),true,(1287/10000)⟩, ⟨areaIndex (2,3,4),false,(604063/1000000)⟩, ⟨areaIndex (4,5,9),true,(174401/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(10397/20000)⟩, ⟨areaIndex (2,4,9),false,(604063/1000000)⟩, ⟨areaIndex (5,7,9),true,(42589/125000)⟩,
   ⟨areaIndex (2,4,9),true,(9603/20000)⟩, ⟨areaIndex (2,4,5),true,(395937/1000000)⟩, ⟨areaIndex (2,3,8),true,(21203/62500)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[341, 21, 371, 14, 340, 5],⟨areaIndex (5,7,9),false,(5469/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[342, 23, 13, 375, 395, 388, 50],⟨areaIndex (0,5,8),true,(28697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[342, 10, 373, 25, 18, 343],⟨areaIndex (1,4,7),false,(229787/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[343, 11, 374, 26, 343],⟨areaIndex (1,5,7),false,(26009/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[344, 12, 375, 27, 384, 364],⟨areaIndex (2,7,9),true,(100879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 67, 369, 372, 57, 24],⟨areaIndex (0,2,7),true,(36209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[10, 68, 370, 373, 352, 43],⟨areaIndex (0,3,7),false,(29637/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[11, 69, 371, 374, 25, 24],⟨areaIndex (1,2,7),true,(111509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 70, 372, 375, 301, 364],⟨areaIndex (3,5,7),false,(153351/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[13, 71, 373, 376, 16, 364],⟨areaIndex (4,7,9),false,(80749/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[17, 31, 5, 374, 20, 370],⟨areaIndex (2,5,7),true,(21621/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[348, 19, 6, 0, 56, 367, 366],⟨areaIndex (3,4,7),true,(55677/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(55677/250000)⟩, ⟨areaIndex (2,5,7),true,(21621/125000)⟩, ⟨areaIndex (4,7,9),false,(80749/200000)⟩,
   ⟨areaIndex (3,5,7),false,(153351/250000)⟩, ⟨areaIndex (1,2,7),true,(111509/1000000)⟩, ⟨areaIndex (0,3,7),false,(29637/50000)⟩,
   ⟨areaIndex (0,2,7),true,(36209/200000)⟩, ⟨areaIndex (2,7,9),true,(100879/1000000)⟩, ⟨areaIndex (1,5,7),false,(26009/50000)⟩,
   ⟨areaIndex (1,4,7),false,(229787/500000)⟩, ⟨areaIndex (0,5,8),true,(28697/250000)⟩, ⟨areaIndex (5,7,9),false,(5469/12500)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 362, 37, 15, 64, 48, 6],⟨areaIndex (0,2,8),true,(31091/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[13, 363, 364, 15, 28, 9],⟨areaIndex (1,5,8),false,(76993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[14, 364, 365, 16, 28, 37],⟨areaIndex (1,7,8),true,(196373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[15, 365, 366, 17, 15],⟨areaIndex (4,5,8),false,(4567/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[16, 366, 367, 18, 313, 6],⟨areaIndex (4,8,9),false,(69311/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[17, 367, 368, 19, 38, 25],⟨areaIndex (7,8,9),true,(158371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[17, 0, 366, 368, 7, 378],⟨areaIndex (2,5,8),true,(46071/250000)⟩⟩, .regular ⟨.polynomial 65,[6, 47, 382],⟨areaIndex (0,2,4),true,(458009/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[12, 397, 387],⟨areaIndex (1,2,3),true,(297509/1000000)⟩⟩, .regular ⟨.polynomial 47,[395, 6, 372],⟨areaIndex (1,4,7),true,(382373/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 396, 373],⟨areaIndex (1,7,8),false,(136787/500000)⟩⟩, .regular ⟨.polynomial 2,[46, 394, 31],⟨areaIndex (1,5,9),true,(421053/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(421053/500000)⟩, ⟨areaIndex (1,7,8),false,(136787/500000)⟩, ⟨areaIndex (1,4,7),true,(382373/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(297509/1000000)⟩, ⟨areaIndex (0,2,4),true,(458009/1000000)⟩, ⟨areaIndex (2,5,8),true,(46071/250000)⟩,
   ⟨areaIndex (7,8,9),true,(158371/1000000)⟩, ⟨areaIndex (4,8,9),false,(69311/250000)⟩, ⟨areaIndex (4,5,8),false,(4567/25000)⟩,
   ⟨areaIndex (1,7,8),true,(196373/1000000)⟩, ⟨areaIndex (1,5,8),false,(76993/200000)⟩, ⟨areaIndex (0,2,8),true,(31091/125000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 80,[9, 395, 6],⟨areaIndex (1,8,9),true,(6996/15625)⟩⟩, .regular ⟨.polynomial 48,[392, 389, 13],⟨areaIndex (2,3,4),true,(102177/250000)⟩⟩,
   .regular ⟨.polynomial 49,[389, 7, 28],⟨areaIndex (2,4,5),true,(202219/500000)⟩⟩, .regular ⟨.polynomial 66,[386, 22, 9],⟨areaIndex (2,8,9),true,(1409/4000)⟩⟩,
   .regular ⟨.polynomial 67,[31, 53, 378],⟨areaIndex (3,5,7),true,(93737/250000)⟩⟩, .regular ⟨.polynomial 51,[31, 380, 379],⟨areaIndex (4,5,7),true,(156577/500000)⟩⟩,
   .regular ⟨.polynomial 52,[380, 378, 12],⟨areaIndex (5,7,9),true,(344371/1000000)⟩⟩, .regular ⟨.polynomial 68,[10, 395, 48, 398, 35],⟨areaIndex (1,2,7),true,(112223/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[0, 382, 55, 391, 9],⟨areaIndex (2,5,7),true,(8849/50000)⟩⟩, .regular ⟨.polynomial 82,[1, 2, 404, 0, 29],⟨areaIndex (2,7,9),true,(21187/200000)⟩⟩,
   .regular ⟨.polynomial 76,[12, 3, 405, 4, 30],⟨areaIndex (4,7,9),true,(154563/500000)⟩⟩, .regular ⟨.polynomial 70,[386, 4, 0, 385, 35],⟨areaIndex (7,8,9),true,(32969/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(32969/200000)⟩, ⟨areaIndex (4,7,9),true,(154563/500000)⟩, ⟨areaIndex (2,7,9),true,(21187/200000)⟩,
   ⟨areaIndex (2,5,7),true,(8849/50000)⟩, ⟨areaIndex (1,2,7),true,(112223/1000000)⟩, ⟨areaIndex (5,7,9),true,(344371/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(156577/500000)⟩, ⟨areaIndex (3,5,7),true,(93737/250000)⟩, ⟨areaIndex (2,8,9),true,(1409/4000)⟩,
   ⟨areaIndex (2,4,5),true,(202219/500000)⟩, ⟨areaIndex (2,3,4),true,(102177/250000)⟩, ⟨areaIndex (1,8,9),true,(6996/15625)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 14,[410, 8, 11, 399, 19],⟨areaIndex (1,2,8),true,(268353/1000000)⟩⟩, .regular ⟨.polynomial 83,[0, 387, 57, 396, 14],⟨areaIndex (2,5,8),true,(9281/50000)⟩⟩,
   .regular ⟨.polynomial 71,[412, 2, 13, 389, 21],⟨areaIndex (1,7,8),true,(205489/1000000)⟩⟩, .regular ⟨.polynomial 72,[40, 402, 389, 19, 37, 403, 45],⟨areaIndex (0,7,8),true,(134621/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[9, 57, 411, 13, 16, 404, 36],⟨areaIndex (2,4,9),true,(508469/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 404, 391, 15, 44, 405, 47],⟨areaIndex (3,7,8),true,(81609/500000)⟩⟩,
   .regular ⟨.polynomial 58,[392, 1, 390, 406, 11, 405, 48],⟨areaIndex (7,8,9),true,(21151/125000)⟩⟩, .regular ⟨.polynomial 20,[12, 417, 414, 45, 19, 394, 26],⟨areaIndex (1,5,7),true,(8813/20000)⟩⟩,
   .regular ⟨.polynomial 77,[41, 0, 14],⟨areaIndex (1,4,5),true,(29423/100000)⟩⟩, .regular ⟨.polynomial 79,[419, 31, 29],⟨areaIndex (1,4,5),false,(94929/200000)⟩⟩,
   .regular ⟨.polynomial 28,[420, 7, 397],⟨areaIndex (1,4,7),true,(391489/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 418, 12],⟨areaIndex (1,4,9),true,(158723/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(158723/200000)⟩, ⟨areaIndex (1,4,7),true,(391489/1000000)⟩, ⟨areaIndex (1,4,5),false,(94929/200000)⟩,
   ⟨areaIndex (1,4,5),true,(29423/100000)⟩, ⟨areaIndex (1,5,7),true,(8813/20000)⟩, ⟨areaIndex (7,8,9),true,(21151/125000)⟩,
   ⟨areaIndex (3,7,8),true,(81609/500000)⟩, ⟨areaIndex (2,4,9),true,(508469/1000000)⟩, ⟨areaIndex (0,7,8),true,(134621/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(205489/1000000)⟩, ⟨areaIndex (2,5,8),true,(9281/50000)⟩, ⟨areaIndex (1,2,8),true,(268353/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 29,[1, 389, 419],⟨areaIndex (4,7,9),false,(201193/500000)⟩⟩, .regular ⟨.polynomial 74,[5, 389, 420],⟨areaIndex (5,7,9),false,(210121/500000)⟩⟩,
   .regular ⟨.polynomial 32,[413, 12, 52],⟨areaIndex (2,4,5),true,(202887/500000)⟩⟩, .regular ⟨.polynomial 84,[21, 16, 1],⟨areaIndex (4,5,9),true,(101019/500000)⟩⟩,
   .regular ⟨.polynomial 63,[402, 400, 9],⟨areaIndex (5,7,9),true,(44401/125000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (2,4,9),false,(297113/500000)⟩⟩,
   .regular ⟨.polynomial 42,[3],⟨areaIndex (2,3,4),false,(297113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[48, 13, 15, 443, 442, 411, 25],⟨areaIndex (4,5,8),true,(127541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,7,9, true⟩,[53, 407, 17, 430, 427, 7],⟨areaIndex (7,8,9),false,(27589/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, true⟩,[398, 22, 428, 10, 11, 354],⟨areaIndex (4,5,7),false,(350429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,5,9, false⟩,[399, 23, 429, 11, 398, 6],⟨areaIndex (5,7,9),false,(411607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[399, 6, 430, 15, 14, 400],⟨areaIndex (1,4,7),false,(441471/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(441471/1000000)⟩, ⟨areaIndex (5,7,9),false,(411607/1000000)⟩, ⟨areaIndex (4,5,7),false,(350429/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(27589/125000)⟩, ⟨areaIndex (4,5,8),true,(127541/1000000)⟩, ⟨areaIndex (2,3,4),false,(297113/500000)⟩,
   ⟨areaIndex (2,4,9),false,(297113/500000)⟩, ⟨areaIndex (5,7,9),true,(44401/125000)⟩, ⟨areaIndex (4,5,9),true,(101019/500000)⟩,
   ⟨areaIndex (2,4,5),true,(202887/500000)⟩, ⟨areaIndex (5,7,9),false,(210121/500000)⟩, ⟨areaIndex (4,7,9),false,(201193/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[400, 7, 431, 16, 400],⟨areaIndex (1,5,7),false,(126421/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[401, 8, 432, 17, 435, 5, 44],⟨areaIndex (4,7,8),false,(99909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[402, 9, 433, 18, 14, 10],⟨areaIndex (4,7,9),true,(157611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[8, 51, 427, 430, 9, 418],⟨areaIndex (4,7,9),false,(393671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[6, 414, 415, 8, 17, 20],⟨areaIndex (1,7,8),true,(5521/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[7, 415, 416, 9, 362, 1],⟨areaIndex (4,8,9),false,(265929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[8, 416, 417, 10, 3, 13],⟨areaIndex (7,8,9),true,(44481/250000)⟩⟩, .regular ⟨.polynomial 47,[441, 2, 418],⟨areaIndex (1,4,7),true,(10171/25000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 442, 419],⟨areaIndex (1,7,8),false,(255471/1000000)⟩⟩, .regular ⟨.polynomial 0,[410, 1, 440],⟨areaIndex (4,7,9),false,(77407/200000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 441, 17],⟨areaIndex (1,5,9),true,(444429/500000)⟩⟩, .regular ⟨.polynomial 80,[6, 442, 4],⟨areaIndex (1,8,9),true,(122941/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(122941/250000)⟩, ⟨areaIndex (1,5,9),true,(444429/500000)⟩, ⟨areaIndex (4,7,9),false,(77407/200000)⟩,
   ⟨areaIndex (1,7,8),false,(255471/1000000)⟩, ⟨areaIndex (1,4,7),true,(10171/25000)⟩, ⟨areaIndex (7,8,9),true,(44481/250000)⟩,
   ⟨areaIndex (4,8,9),false,(265929/1000000)⟩, ⟨areaIndex (1,7,8),true,(5521/25000)⟩, ⟨areaIndex (4,7,9),false,(393671/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(157611/500000)⟩, ⟨areaIndex (4,7,8),false,(99909/1000000)⟩, ⟨areaIndex (1,5,7),false,(126421/250000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 66,[431, 38, 5],⟨areaIndex (2,8,9),true,(376859/1000000)⟩⟩, .regular ⟨.polynomial 51,[17, 424, 423],⟨areaIndex (4,5,7),true,(313541/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[424, 422, 7],⟨areaIndex (5,7,9),true,(90981/250000)⟩⟩, .regular ⟨.polynomial 85,[7, 438, 449, 439, 13],⟨areaIndex (1,2,4),true,(232637/500000)⟩⟩,
   .regular ⟨.polynomial 86,[32, 424, 5, 426, 17],⟨areaIndex (1,5,8),true,(300393/1000000)⟩⟩, .regular ⟨.polynomial 76,[9, 2, 448, 3, 7],⟨areaIndex (1,5,7),true,(228943/500000)⟩⟩,
   .regular ⟨.polynomial 76,[10, 3, 449, 4, 17],⟨areaIndex (4,7,9),true,(87613/250000)⟩⟩, .regular ⟨.polynomial 70,[430, 4, 0, 429, 21],⟨areaIndex (7,8,9),true,(189587/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[454, 7, 8, 443, 14],⟨areaIndex (1,2,8),true,(75943/250000)⟩⟩, .regular ⟨.polynomial 83,[0, 431, 4, 440, 12],⟨areaIndex (2,5,8),true,(6873/31250)⟩⟩,
   .regular ⟨.polynomial 71,[456, 2, 10, 433, 16],⟨areaIndex (1,7,8),true,(5957/25000)⟩⟩, .regular ⟨.polynomial 71,[14, 17, 457, 3, 434],⟨areaIndex (1,8,9),false,(13523/25000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(13523/25000)⟩, ⟨areaIndex (1,7,8),true,(5957/25000)⟩, ⟨areaIndex (2,5,8),true,(6873/31250)⟩,
   ⟨areaIndex (1,2,8),true,(75943/250000)⟩, ⟨areaIndex (7,8,9),true,(189587/1000000)⟩, ⟨areaIndex (4,7,9),true,(87613/250000)⟩,
   ⟨areaIndex (1,5,7),true,(228943/500000)⟩, ⟨areaIndex (1,5,8),true,(300393/1000000)⟩, ⟨areaIndex (1,2,4),true,(232637/500000)⟩,
   ⟨areaIndex (5,7,9),true,(90981/250000)⟩, ⟨areaIndex (4,5,7),true,(313541/1000000)⟩, ⟨areaIndex (2,8,9),true,(376859/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 87,[1, 432, 12, 434, 27],⟨areaIndex (1,5,8),true,(307613/1000000)⟩⟩, .regular ⟨.polynomial 88,[435, 465, 444, 14, 3, 456, 1],⟨areaIndex (2,5,7),true,(206623/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[8, 449, 436, 10, 1, 450, 17],⟨areaIndex (2,4,5),true,(224021/500000)⟩⟩, .regular ⟨.polynomial 78,[12, 11, 458, 0, 16, 451, 33],⟨areaIndex (1,5,7),true,(247091/500000)⟩⟩,
   .regular ⟨.polynomial 78,[27, 34, 459, 1, 17, 452, 13],⟨areaIndex (1,2,4),false,(96811/200000)⟩⟩, .regular ⟨.polynomial 90,[13, 439, 452, 1, 463, 3, 31],⟨areaIndex (1,2,8),true,(38683/125000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 464, 453],⟨areaIndex (1,2,4),true,(61933/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(61933/125000)⟩, ⟨areaIndex (1,2,8),true,(38683/125000)⟩, ⟨areaIndex (1,2,4),false,(96811/200000)⟩,
   ⟨areaIndex (1,5,7),true,(247091/500000)⟩, ⟨areaIndex (2,4,5),true,(224021/500000)⟩, ⟨areaIndex (2,5,7),true,(206623/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(307613/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (1,2,4)) (low := (61933/125000))
    (high := (96811/200000)) hb36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmppmmpStage0
