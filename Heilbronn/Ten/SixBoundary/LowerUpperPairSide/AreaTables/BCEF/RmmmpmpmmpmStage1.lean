module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmmmpmpmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((28387/200000),(7689/10000)), ((108377/1000000),(201211/500000)), ((47461/100000),(881577/1000000)), ((305543/500000),(907/1000)), ((108377/1000000),(100927/125000)), ((305543/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((335781/1000000),(779157/1000000)), ((63511/500000),(557687/1000000)), ((137633/500000),(221469/250000)), ((183789/500000),(159649/200000)), ((802377/1000000),(1)), ((120279/1000000),(556159/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(729073779047/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(418129125577/500000000000)⟩, ⟨areaIndex (2,3,5),false,(95586127/100000000)⟩,
   ⟨areaIndex (1,4,9),false,(891623/1000000)⟩, ⟨areaIndex (1,3,9),false,(701458538183/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(989920939/1000000000)⟩,
   ⟨areaIndex (1,2,4),false,(1933/2500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(174210191693/200000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,2),false,(14862837/25000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(305543/500000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(149494813/1250000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (729073779047/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (418129125577/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95586127/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (891623/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (701458538183/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989920939/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (1933/2500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (174210191693/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (14862837/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (305543/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (149494813/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 1 2 3 5 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 1 3 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,1,3,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((879721/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (4,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 0 1 3 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 1 3 4 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (1,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,2,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (3,5,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,1,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 32, 13],⟨areaIndex (1,4,8),false,(519623/1000000)⟩⟩, .regular ⟨.polynomial 1,[41, 34, 39, 36, 5],⟨areaIndex (1,4,7),true,(129001/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 26, 32, 29, 3],⟨areaIndex (2,3,7),true,(108207/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 40, 52, 47, 13],⟨areaIndex (2,3,8),true,(109753/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 17, 39, 30, 4],⟨areaIndex (1,4,8),true,(24823/200000)⟩⟩, .regular ⟨.polynomial 5,[46, 18, 37, 31, 4],⟨areaIndex (2,8,9),true,(24967/250000)⟩⟩,
   .regular ⟨.polynomial 6,[23, 66, 29, 65, 2, 64, 8],⟨areaIndex (0,1,8),true,(50581/500000)⟩⟩, .regular ⟨.polynomial 7,[35, 45, 31, 47, 34, 46, 14],⟨areaIndex (4,5,7),true,(19583/125000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 45, 30, 47, 31, 46, 15],⟨areaIndex (5,7,8),true,(131739/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 34, 42, 40, 45, 36, 15],⟨areaIndex (3,7,9),true,(100673/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 34, 29, 66, 60, 38, 12],⟨areaIndex (0,4,7),true,(15027/125000)⟩⟩, .regular ⟨.polynomial 11,[4, 60, 48],⟨areaIndex (0,1,3),true,(143581/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(143581/500000)⟩, ⟨areaIndex (0,4,7),true,(15027/125000)⟩, ⟨areaIndex (3,7,9),true,(100673/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(131739/1000000)⟩, ⟨areaIndex (4,5,7),true,(19583/125000)⟩, ⟨areaIndex (0,1,8),true,(50581/500000)⟩,
   ⟨areaIndex (2,8,9),true,(24967/250000)⟩, ⟨areaIndex (1,4,8),true,(24823/200000)⟩, ⟨areaIndex (2,3,8),true,(109753/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(108207/1000000)⟩, ⟨areaIndex (1,4,7),true,(129001/1000000)⟩, ⟨areaIndex (1,4,8),false,(519623/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 50, 9],⟨areaIndex (1,2,3),true,(294207/1000000)⟩⟩, .regular ⟨.polynomial 13,[55, 11, 40],⟨areaIndex (1,2,4),true,(315001/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 9, 32],⟨areaIndex (1,3,4),true,(62023/200000)⟩⟩, .regular ⟨.polynomial 15,[53, 48, 5],⟨areaIndex (1,3,9),true,(286673/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 42, 34],⟨areaIndex (2,3,4),true,(295753/1000000)⟩⟩, .regular ⟨.polynomial 17,[44, 41, 9],⟨areaIndex (2,4,5),true,(42833/125000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 12, 31],⟨areaIndex (2,4,9),true,(71467/250000)⟩⟩, .regular ⟨.polynomial 19,[43, 41, 10],⟨areaIndex (2,5,8),true,(317739/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,9),false,(82167/125000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (3,5,9),false,(786721/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9],⟨areaIndex (1,2,5),true,(294207/1000000)⟩⟩, .regular ⟨.polynomial 23,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(294207/1000000)⟩, ⟨areaIndex (3,5,9),false,(786721/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(82167/125000)⟩, ⟨areaIndex (2,5,8),true,(317739/1000000)⟩, ⟨areaIndex (2,4,9),true,(71467/250000)⟩,
   ⟨areaIndex (2,4,5),true,(42833/125000)⟩, ⟨areaIndex (2,3,4),true,(295753/1000000)⟩, ⟨areaIndex (1,3,9),true,(286673/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(62023/200000)⟩, ⟨areaIndex (1,2,4),true,(315001/1000000)⟩, ⟨areaIndex (1,2,3),true,(294207/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[54],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,4,5),false,(704247/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,4),false,(82167/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[37, 64, 76, 20, 38, 34],⟨areaIndex (1,2,8),false,(37781/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[38, 65, 77, 21, 85, 15],⟨areaIndex (2,3,8),true,(27867/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[38, 26, 79, 84, 77, 11, 49],⟨areaIndex (4,5,7),true,(21401/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[39, 1, 79, 84, 78, 12, 50],⟨areaIndex (4,5,8),true,(119069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[39, 58, 20, 86, 40, 83],⟨areaIndex (0,3,7),false,(687693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[0, 48, 78, 81, 85, 61, 53],⟨areaIndex (2,8,9),true,(118153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[5, 55, 67, 75, 17, 62, 48],⟨areaIndex (3,7,9),true,(30699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,1,4, true⟩,[38, 0, 67, 72, 19, 69],⟨areaIndex (1,4,7),true,(66563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 52, 15, 6, 95, 23, 93],⟨areaIndex (0,1,8),true,(80509/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(80509/500000)⟩, ⟨areaIndex (1,4,7),true,(66563/500000)⟩, ⟨areaIndex (3,7,9),true,(30699/250000)⟩,
   ⟨areaIndex (2,8,9),true,(118153/1000000)⟩, ⟨areaIndex (0,3,7),false,(687693/1000000)⟩, ⟨areaIndex (4,5,8),true,(119069/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(21401/125000)⟩, ⟨areaIndex (2,3,8),true,(27867/250000)⟩, ⟨areaIndex (1,2,8),false,(37781/62500)⟩,
   ⟨areaIndex (2,3,4),false,(82167/125000)⟩, ⟨areaIndex (2,4,5),false,(704247/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[10, 6, 60, 63, 45, 88, 87],⟨areaIndex (0,3,7),false,(313671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 7, 61, 64, 20, 67],⟨areaIndex (2,3,7),true,(65351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 8, 62, 65, 11, 13],⟨areaIndex (3,4,7),false,(104827/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 9, 63, 66, 15, 59],⟨areaIndex (3,5,7),false,(65517/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[19, 53, 7, 66, 26, 75],⟨areaIndex (1,4,8),true,(142753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 55, 57, 59, 70, 22, 62],⟨areaIndex (2,8,9),true,(127221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 33, 58, 59, 72, 4],⟨areaIndex (2,3,8),true,(14633/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[21, 55, 58, 60, 93, 90, 88],⟨areaIndex (0,7,8),true,(114987/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 93, 81],⟨areaIndex (0,1,3),true,(173509/500000)⟩⟩, .regular ⟨.polynomial 26,[100, 1, 67],⟨areaIndex (0,2,8),true,(300987/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[95, 2, 62],⟨areaIndex (0,3,7),true,(300987/1000000)⟩⟩, .regular ⟨.polynomial 28,[89, 12, 74],⟨areaIndex (1,2,4),true,(159563/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(159563/500000)⟩, ⟨areaIndex (0,3,7),true,(300987/1000000)⟩, ⟨areaIndex (0,2,8),true,(300987/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(173509/500000)⟩, ⟨areaIndex (0,7,8),true,(114987/1000000)⟩, ⟨areaIndex (2,3,8),true,(14633/125000)⟩,
   ⟨areaIndex (2,8,9),true,(127221/1000000)⟩, ⟨areaIndex (1,4,8),true,(142753/1000000)⟩, ⟨areaIndex (3,5,7),false,(65517/100000)⟩,
   ⟨areaIndex (3,4,7),false,(104827/200000)⟩, ⟨areaIndex (2,3,7),true,(65351/500000)⟩, ⟨areaIndex (0,3,7),false,(313671/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[85, 7, 66],⟨areaIndex (1,3,4),true,(328753/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 75, 67],⟨areaIndex (2,3,4),true,(37883/125000)⟩⟩,
   .regular ⟨.polynomial 31,[77, 74, 20],⟨areaIndex (2,4,5),true,(44651/125000)⟩⟩, .regular ⟨.polynomial 32,[77, 9, 64],⟨areaIndex (2,4,9),true,(313221/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 65, 64],⟨areaIndex (4,5,9),true,(305069/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 77, 83, 80, 27],⟨areaIndex (2,3,7),true,(32917/250000)⟩⟩,
   .regular ⟨.polynomial 34,[111, 70, 103, 0, 17],⟨areaIndex (2,3,8),true,(153/1250)⟩⟩, .regular ⟨.polynomial 4,[7, 68, 90, 81, 34],⟨areaIndex (1,4,8),true,(143337/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[112, 76, 104, 86, 30],⟨areaIndex (0,3,5),true,(12991/125000)⟩⟩, .regular ⟨.polynomial 7,[6, 95, 81, 8, 84, 96, 64],⟨areaIndex (4,5,7),true,(173811/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[82, 95, 80, 97, 38, 96, 65],⟨areaIndex (5,7,8),true,(13693/100000)⟩⟩, .regular ⟨.polynomial 36,[14, 39, 96, 115, 108, 36, 35],⟨areaIndex (0,1,8),true,(161269/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(161269/1000000)⟩, ⟨areaIndex (5,7,8),true,(13693/100000)⟩, ⟨areaIndex (4,5,7),true,(173811/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(12991/125000)⟩, ⟨areaIndex (1,4,8),true,(143337/1000000)⟩, ⟨areaIndex (2,3,8),true,(153/1250)⟩,
   ⟨areaIndex (2,3,7),true,(32917/250000)⟩, ⟨areaIndex (4,5,9),true,(305069/1000000)⟩, ⟨areaIndex (2,4,9),true,(313221/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(44651/125000)⟩, ⟨areaIndex (2,3,4),true,(37883/125000)⟩, ⟨areaIndex (1,3,4),true,(328753/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[11, 84, 79, 37, 98, 9, 36],⟨areaIndex (1,4,7),true,(32167/200000)⟩⟩, .regular ⟨.polynomial 11,[1, 110, 98],⟨areaIndex (0,1,3),true,(347269/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[104, 100, 8],⟨areaIndex (1,2,3),true,(79417/250000)⟩⟩, .regular ⟨.polynomial 13,[105, 2, 90],⟨areaIndex (1,2,4),true,(69367/200000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 90, 82],⟨areaIndex (2,3,4),true,(771/2500)⟩⟩, .regular ⟨.polynomial 17,[92, 89, 7],⟨areaIndex (2,4,5),true,(359811/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[90, 88, 7],⟨areaIndex (2,5,8),true,(32293/100000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,4,9),false,(640189/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16],⟨areaIndex (2,4,5),false,(686779/1000000)⟩⟩, .regular ⟨.polynomial 38,[16],⟨areaIndex (2,5,9),false,(694931/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(79417/250000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,3,4),false,(640189/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(640189/1000000)⟩, ⟨areaIndex (1,2,5),true,(79417/250000)⟩, ⟨areaIndex (2,5,9),false,(694931/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(686779/1000000)⟩, ⟨areaIndex (2,4,9),false,(640189/1000000)⟩, ⟨areaIndex (2,5,8),true,(32293/100000)⟩,
   ⟨areaIndex (2,4,5),true,(359811/1000000)⟩, ⟨areaIndex (2,3,4),true,(771/2500)⟩, ⟨areaIndex (1,2,4),true,(69367/200000)⟩,
   ⟨areaIndex (1,2,3),true,(79417/250000)⟩, ⟨areaIndex (0,1,3),true,(347269/1000000)⟩, ⟨areaIndex (1,4,7),true,(32167/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[81, 18, 25, 127, 120, 6, 92],⟨areaIndex (4,5,7),true,(91583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[82, 18, 122, 27, 121, 7, 93],⟨areaIndex (4,5,8),true,(6043/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[81, 20, 112, 116, 132, 130, 17],⟨areaIndex (0,5,7),true,(1476/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[78, 88, 107, 19, 4, 6, 5],⟨areaIndex (2,5,8),false,(293381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[52, 93, 9, 21, 136, 14, 134],⟨areaIndex (0,1,8),true,(18353/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 101, 104, 86, 129, 20],⟨areaIndex (0,3,7),false,(123833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 102, 105, 13, 108],⟨areaIndex (2,3,7),true,(135739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 103, 106, 7, 54],⟨areaIndex (3,4,7),false,(127061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 93, 38, 106, 16, 115],⟨areaIndex (1,4,8),true,(151201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 22, 103, 105, 10, 122],⟨areaIndex (1,2,7),true,(9457/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 96, 98, 100, 111, 30, 103],⟨areaIndex (2,8,9),true,(8331/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[61, 95, 98, 100, 36, 8, 128],⟨areaIndex (0,7,8),true,(117759/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(117759/1000000)⟩, ⟨areaIndex (2,8,9),true,(8331/62500)⟩, ⟨areaIndex (1,2,7),true,(9457/100000)⟩,
   ⟨areaIndex (1,4,8),true,(151201/1000000)⟩, ⟨areaIndex (3,4,7),false,(127061/250000)⟩, ⟨areaIndex (2,3,7),true,(135739/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(123833/200000)⟩, ⟨areaIndex (0,1,8),true,(18353/100000)⟩, ⟨areaIndex (2,5,8),false,(293381/500000)⟩,
   ⟨areaIndex (0,5,7),true,(1476/15625)⟩, ⟨areaIndex (4,5,8),true,(6043/50000)⟩, ⟨areaIndex (4,5,7),true,(91583/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[7, 133, 121],⟨areaIndex (0,1,3),true,(36953/100000)⟩⟩, .regular ⟨.polynomial 26,[140, 1, 107],⟨areaIndex (0,2,8),true,(303759/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[135, 2, 102],⟨areaIndex (0,3,7),true,(303759/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 26, 114],⟨areaIndex (1,2,4),true,(69681/200000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 122, 110],⟨areaIndex (1,2,8),true,(28057/100000)⟩⟩, .regular ⟨.polynomial 29,[126, 8, 107],⟨areaIndex (1,3,4),true,(337201/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[117, 114, 17],⟨areaIndex (2,4,5),true,(184583/500000)⟩⟩, .regular ⟨.polynomial 32,[117, 8, 104],⟨areaIndex (2,4,9),true,(4989/15625)⟩⟩,
   .regular ⟨.polynomial 33,[18, 105, 104],⟨areaIndex (4,5,9),true,(15343/50000)⟩⟩, .regular ⟨.polynomial 40,[22, 115, 4, 117, 17],⟨areaIndex (1,2,7),true,(47409/500000)⟩⟩,
   .regular ⟨.polynomial 34,[151, 110, 143, 15, 16],⟨areaIndex (2,3,8),true,(31157/250000)⟩⟩, .regular ⟨.polynomial 4,[7, 108, 130, 121, 27],⟨areaIndex (1,4,8),true,(151429/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(151429/1000000)⟩, ⟨areaIndex (2,3,8),true,(31157/250000)⟩, ⟨areaIndex (1,2,7),true,(47409/500000)⟩,
   ⟨areaIndex (4,5,9),true,(15343/50000)⟩, ⟨areaIndex (2,4,9),true,(4989/15625)⟩, ⟨areaIndex (2,4,5),true,(184583/500000)⟩,
   ⟨areaIndex (1,3,4),true,(337201/1000000)⟩, ⟨areaIndex (1,2,8),true,(28057/100000)⟩, ⟨areaIndex (1,2,4),true,(69681/200000)⟩,
   ⟨areaIndex (0,3,7),true,(303759/1000000)⟩, ⟨areaIndex (0,2,8),true,(303759/1000000)⟩, ⟨areaIndex (0,1,3),true,(36953/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 41,[154, 126, 39, 25, 101],⟨areaIndex (0,2,5),true,(98549/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 117, 145, 127, 28],⟨areaIndex (0,3,5),true,(53661/500000)⟩⟩,
   .regular ⟨.polynomial 8,[122, 135, 120, 137, 31, 136, 105],⟨areaIndex (5,7,8),true,(68813/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 123, 118, 28, 137, 8, 75],⟨areaIndex (1,4,7),true,(5317/31250)⟩⟩,
   .regular ⟨.polynomial 12,[6, 138, 21],⟨areaIndex (1,2,3),true,(323557/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 1, 128],⟨areaIndex (1,2,4),true,(178981/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 136, 124],⟨areaIndex (1,2,8),true,(140409/500000)⟩⟩, .regular ⟨.polynomial 16,[8, 129, 121],⟨areaIndex (2,3,4),true,(77657/250000)⟩⟩,
   .regular ⟨.polynomial 19,[128, 126, 5],⟨areaIndex (2,5,8),true,(161813/500000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,9),false,(315417/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,5),false,(10636/15625)⟩⟩, .regular ⟨.polynomial 38,[14],⟨areaIndex (2,5,9),false,(34657/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(34657/50000)⟩, ⟨areaIndex (2,4,5),false,(10636/15625)⟩, ⟨areaIndex (2,4,9),false,(315417/500000)⟩,
   ⟨areaIndex (2,5,8),true,(161813/500000)⟩, ⟨areaIndex (2,3,4),true,(77657/250000)⟩, ⟨areaIndex (1,2,8),true,(140409/500000)⟩,
   ⟨areaIndex (1,2,4),true,(178981/500000)⟩, ⟨areaIndex (1,2,3),true,(323557/1000000)⟩, ⟨areaIndex (1,4,7),true,(5317/31250)⟩,
   ⟨areaIndex (5,7,8),true,(68813/500000)⟩, ⟨areaIndex (0,3,5),true,(53661/500000)⟩, ⟨areaIndex (0,2,5),true,(98549/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(323557/1000000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(315417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[119, 31, 23, 165, 158, 19, 130],⟨areaIndex (4,5,7),true,(187187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[120, 16, 160, 25, 159, 20, 131],⟨areaIndex (4,5,8),true,(30459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[119, 33, 150, 18, 170, 15, 14],⟨areaIndex (0,5,7),true,(957/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[116, 126, 145, 17, 4, 6, 5],⟨areaIndex (2,5,8),false,(583203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[90, 131, 9, 19, 174, 29, 172],⟨areaIndex (0,1,8),true,(47917/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 139, 142, 124, 167, 17],⟨areaIndex (0,3,7),false,(308139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 140, 143, 12, 146],⟨areaIndex (2,3,7),true,(27451/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 141, 144, 7, 92],⟨areaIndex (3,4,7),false,(125067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 131, 35, 144, 16, 153],⟨areaIndex (1,4,8),true,(38771/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 20, 141, 143, 10, 16],⟨areaIndex (1,2,7),true,(12047/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(12047/125000)⟩, ⟨areaIndex (1,4,8),true,(38771/250000)⟩, ⟨areaIndex (3,4,7),false,(125067/250000)⟩,
   ⟨areaIndex (2,3,7),true,(27451/200000)⟩, ⟨areaIndex (0,3,7),false,(308139/500000)⟩, ⟨areaIndex (0,1,8),true,(47917/250000)⟩,
   ⟨areaIndex (2,5,8),false,(583203/1000000)⟩, ⟨areaIndex (0,5,7),true,(957/10000)⟩, ⟨areaIndex (4,5,8),true,(30459/250000)⟩,
   ⟨areaIndex (4,5,7),true,(187187/1000000)⟩, ⟨areaIndex (2,3,4),false,(315417/500000)⟩, ⟨areaIndex (1,2,5),true,(323557/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 134, 136, 138, 149, 28, 141],⟨areaIndex (2,8,9),true,(33767/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[99, 133, 136, 138, 34, 8, 166],⟨areaIndex (0,7,8),true,(118233/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 171, 159],⟨areaIndex (0,1,3),true,(94417/250000)⟩⟩, .regular ⟨.polynomial 26,[178, 1, 145],⟨areaIndex (0,2,8),true,(304233/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[173, 2, 140],⟨areaIndex (0,3,7),true,(304233/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 25, 152],⟨areaIndex (1,2,4),true,(2247/6250)⟩⟩,
   .regular ⟨.polynomial 39,[6, 160, 148],⟨areaIndex (1,2,8),true,(35297/125000)⟩⟩, .regular ⟨.polynomial 29,[164, 8, 145],⟨areaIndex (1,3,4),true,(85271/250000)⟩⟩,
   .regular ⟨.polynomial 31,[155, 152, 17],⟨areaIndex (2,4,5),true,(373187/1000000)⟩⟩, .regular ⟨.polynomial 32,[155, 8, 142],⟨areaIndex (2,4,9),true,(80267/250000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 143, 142],⟨areaIndex (4,5,9),true,(76959/250000)⟩⟩, .regular ⟨.polynomial 40,[22, 153, 4, 155, 17],⟨areaIndex (1,2,7),true,(6039/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6039/62500)⟩, ⟨areaIndex (4,5,9),true,(76959/250000)⟩, ⟨areaIndex (2,4,9),true,(80267/250000)⟩,
   ⟨areaIndex (2,4,5),true,(373187/1000000)⟩, ⟨areaIndex (1,3,4),true,(85271/250000)⟩, ⟨areaIndex (1,2,8),true,(35297/125000)⟩,
   ⟨areaIndex (1,2,4),true,(2247/6250)⟩, ⟨areaIndex (0,3,7),true,(304233/1000000)⟩, ⟨areaIndex (0,2,8),true,(304233/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(94417/250000)⟩, ⟨areaIndex (0,7,8),true,(118233/1000000)⟩, ⟨areaIndex (2,8,9),true,(33767/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[189, 148, 181, 15, 16],⟨areaIndex (2,3,8),true,(125441/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 146, 168, 159, 27],⟨areaIndex (1,4,8),true,(77657/500000)⟩⟩,
   .regular ⟨.polynomial 41,[192, 164, 36, 25, 139],⟨areaIndex (0,2,5),true,(100277/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 155, 183, 165, 28],⟨areaIndex (0,3,5),true,(27129/250000)⟩⟩,
   .regular ⟨.polynomial 8,[160, 173, 158, 175, 31, 174, 143],⟨areaIndex (5,7,8),true,(137719/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 161, 156, 28, 175, 8, 113],⟨areaIndex (1,4,7),true,(86383/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 176, 21],⟨areaIndex (1,2,3),true,(326879/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 1, 166],⟨areaIndex (1,2,4),true,(36239/100000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 174, 162],⟨areaIndex (1,2,8),true,(4416/15625)⟩⟩, .regular ⟨.polynomial 16,[8, 167, 159],⟨areaIndex (2,3,4),true,(311441/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[166, 164, 5],⟨areaIndex (2,5,8),true,(323719/1000000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,9),false,(626813/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(626813/1000000)⟩, ⟨areaIndex (2,5,8),true,(323719/1000000)⟩, ⟨areaIndex (2,3,4),true,(311441/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(4416/15625)⟩, ⟨areaIndex (1,2,4),true,(36239/100000)⟩, ⟨areaIndex (1,2,3),true,(326879/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(86383/500000)⟩, ⟨areaIndex (5,7,8),true,(137719/1000000)⟩, ⟨areaIndex (0,3,5),true,(27129/250000)⟩,
   ⟨areaIndex (0,2,5),true,(100277/1000000)⟩, ⟨areaIndex (1,4,8),true,(77657/500000)⟩, ⟨areaIndex (2,3,8),true,(125441/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,5),false,(169733/250000)⟩⟩, .regular ⟨.polynomial 38,[14],⟨areaIndex (2,5,9),false,(173041/250000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(326879/1000000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(626813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[157, 31, 23, 203, 196, 19, 168],⟨areaIndex (4,5,7),true,(47177/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[158, 16, 198, 25, 197, 20, 169],⟨areaIndex (4,5,8),true,(7641/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[157, 33, 188, 18, 208, 15, 14],⟨areaIndex (0,5,7),true,(19227/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[154, 164, 183, 17, 4, 6, 5],⟨areaIndex (2,5,8),false,(290867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[128, 169, 9, 19, 212, 29, 210],⟨areaIndex (0,1,8),true,(194601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 177, 180, 162, 205, 17],⟨areaIndex (0,3,7),false,(615399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 178, 181, 12, 184],⟨areaIndex (2,3,7),true,(5509/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 179, 182, 7, 130],⟨areaIndex (3,4,7),false,(31063/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(31063/62500)⟩, ⟨areaIndex (2,3,7),true,(5509/40000)⟩, ⟨areaIndex (0,3,7),false,(615399/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(194601/1000000)⟩, ⟨areaIndex (2,5,8),false,(290867/500000)⟩, ⟨areaIndex (0,5,7),true,(19227/200000)⟩,
   ⟨areaIndex (4,5,8),true,(7641/62500)⟩, ⟨areaIndex (4,5,7),true,(47177/250000)⟩, ⟨areaIndex (2,3,4),false,(626813/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(326879/1000000)⟩, ⟨areaIndex (2,5,9),false,(173041/250000)⟩, ⟨areaIndex (2,4,5),false,(169733/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 169, 35, 182, 16, 191],⟨areaIndex (1,4,8),true,(2449/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 20, 179, 181, 10, 16],⟨areaIndex (1,2,7),true,(97439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 172, 174, 176, 187, 28, 179],⟨areaIndex (2,8,9),true,(33919/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[137, 171, 174, 176, 34, 8, 204],⟨areaIndex (0,7,8),true,(5917/50000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 209, 197],⟨areaIndex (0,1,3),true,(380601/1000000)⟩⟩, .regular ⟨.polynomial 26,[216, 1, 183],⟨areaIndex (0,2,8),true,(15217/50000)⟩⟩,
   .regular ⟨.polynomial 27,[211, 2, 178],⟨areaIndex (0,3,7),true,(15217/50000)⟩⟩, .regular ⟨.polynomial 28,[5, 25, 190],⟨areaIndex (1,2,4),true,(72641/200000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 198, 186],⟨areaIndex (1,2,8),true,(283439/1000000)⟩⟩, .regular ⟨.polynomial 29,[202, 8, 183],⟨areaIndex (1,3,4),true,(21421/62500)⟩⟩,
   .regular ⟨.polynomial 31,[193, 190, 17],⟨areaIndex (2,4,5),true,(93677/250000)⟩⟩, .regular ⟨.polynomial 32,[193, 8, 180],⟨areaIndex (2,4,9),true,(80419/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(80419/250000)⟩, ⟨areaIndex (2,4,5),true,(93677/250000)⟩, ⟨areaIndex (1,3,4),true,(21421/62500)⟩,
   ⟨areaIndex (1,2,8),true,(283439/1000000)⟩, ⟨areaIndex (1,2,4),true,(72641/200000)⟩, ⟨areaIndex (0,3,7),true,(15217/50000)⟩,
   ⟨areaIndex (0,2,8),true,(15217/50000)⟩, ⟨areaIndex (0,1,3),true,(380601/1000000)⟩, ⟨areaIndex (0,7,8),true,(5917/50000)⟩,
   ⟨areaIndex (2,8,9),true,(33919/250000)⟩, ⟨areaIndex (1,2,7),true,(97439/1000000)⟩, ⟨areaIndex (1,4,8),true,(2449/15625)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[18, 181, 180],⟨areaIndex (4,5,9),true,(9633/31250)⟩⟩, .regular ⟨.polynomial 40,[22, 191, 4, 193, 17],⟨areaIndex (1,2,7),true,(97569/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[227, 186, 219, 15, 16],⟨areaIndex (2,3,8),true,(125691/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 184, 206, 197, 27],⟨areaIndex (1,4,8),true,(156857/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[230, 202, 36, 25, 177],⟨areaIndex (0,2,5),true,(101031/1000000)⟩⟩, .regular ⟨.polynomial 35,[0, 193, 221, 203, 28],⟨areaIndex (0,3,5),true,(108903/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[198, 211, 196, 213, 31, 212, 181],⟨areaIndex (5,7,8),true,(137731/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 199, 194, 28, 213, 8, 151],⟨areaIndex (1,4,7),true,(87057/500000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 214, 21],⟨areaIndex (1,2,3),true,(164147/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 1, 204],⟨areaIndex (1,2,4),true,(364683/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 212, 200],⟨areaIndex (1,2,8),true,(283569/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 205, 197],⟨areaIndex (2,3,4),true,(311691/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(311691/1000000)⟩, ⟨areaIndex (1,2,8),true,(283569/1000000)⟩, ⟨areaIndex (1,2,4),true,(364683/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(164147/500000)⟩, ⟨areaIndex (1,4,7),true,(87057/500000)⟩, ⟨areaIndex (5,7,8),true,(137731/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(108903/1000000)⟩, ⟨areaIndex (0,2,5),true,(101031/1000000)⟩, ⟨areaIndex (1,4,8),true,(156857/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(125691/1000000)⟩, ⟨areaIndex (1,2,7),true,(97569/1000000)⟩, ⟨areaIndex (4,5,9),true,(9633/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[204, 202, 5],⟨areaIndex (2,5,8),true,(323731/1000000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,9),false,(156323/250000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (2,4,5),false,(169581/250000)⟩⟩, .regular ⟨.polynomial 38,[14],⟨areaIndex (2,5,9),false,(21617/31250)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(164147/500000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(156323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[195, 31, 23, 241, 234, 19, 206],⟨areaIndex (4,5,7),true,(189261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[196, 16, 236, 25, 235, 20, 207],⟨areaIndex (4,5,8),true,(24483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[195, 33, 226, 18, 246, 15, 14],⟨areaIndex (0,5,7),true,(96311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[192, 202, 221, 17, 4, 6, 5],⟨areaIndex (2,5,8),false,(581151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[166, 207, 9, 19, 250, 29, 248],⟨areaIndex (0,1,8),true,(195651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 215, 218, 200, 243, 17],⟨areaIndex (0,3,7),false,(615099/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(615099/1000000)⟩, ⟨areaIndex (0,1,8),true,(195651/1000000)⟩, ⟨areaIndex (2,5,8),false,(581151/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(96311/1000000)⟩, ⟨areaIndex (4,5,8),true,(24483/200000)⟩, ⟨areaIndex (4,5,7),true,(189261/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(156323/250000)⟩, ⟨areaIndex (1,2,5),true,(164147/500000)⟩, ⟨areaIndex (2,5,9),false,(21617/31250)⟩,
   ⟨areaIndex (2,4,5),false,(169581/250000)⟩, ⟨areaIndex (2,4,9),false,(156323/250000)⟩, ⟨areaIndex (2,5,8),true,(323731/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 216, 219, 12, 222],⟨areaIndex (2,3,7),true,(68941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 217, 220, 7, 168],⟨areaIndex (3,4,7),false,(123947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 207, 35, 220, 16, 229],⟨areaIndex (1,4,8),true,(78729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 20, 217, 219, 10, 16],⟨areaIndex (1,2,7),true,(48957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 210, 212, 214, 225, 28, 217],⟨areaIndex (2,8,9),true,(27179/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[175, 209, 212, 214, 34, 8, 242],⟨areaIndex (0,7,8),true,(59187/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 247, 235],⟨areaIndex (0,1,3),true,(381651/1000000)⟩⟩, .regular ⟨.polynomial 26,[254, 1, 221],⟨areaIndex (0,2,8),true,(152187/500000)⟩⟩,
   .regular ⟨.polynomial 27,[249, 2, 216],⟨areaIndex (0,3,7),true,(152187/500000)⟩⟩, .regular ⟨.polynomial 28,[5, 25, 228],⟨areaIndex (1,2,4),true,(91257/250000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 236, 224],⟨areaIndex (1,2,8),true,(141957/500000)⟩⟩, .regular ⟨.polynomial 29,[240, 8, 221],⟨areaIndex (1,3,4),true,(171729/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(171729/500000)⟩, ⟨areaIndex (1,2,8),true,(141957/500000)⟩, ⟨areaIndex (1,2,4),true,(91257/250000)⟩,
   ⟨areaIndex (0,3,7),true,(152187/500000)⟩, ⟨areaIndex (0,2,8),true,(152187/500000)⟩, ⟨areaIndex (0,1,3),true,(381651/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(59187/500000)⟩, ⟨areaIndex (2,8,9),true,(27179/200000)⟩, ⟨areaIndex (1,2,7),true,(48957/500000)⟩,
   ⟨areaIndex (1,4,8),true,(78729/500000)⟩, ⟨areaIndex (3,4,7),false,(123947/250000)⟩, ⟨areaIndex (2,3,7),true,(68941/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[231, 228, 17],⟨areaIndex (2,4,5),true,(375261/1000000)⟩⟩, .regular ⟨.polynomial 32,[231, 8, 218],⟨areaIndex (2,4,9),true,(64379/200000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 219, 218],⟨areaIndex (4,5,9),true,(61683/200000)⟩⟩, .regular ⟨.polynomial 40,[22, 229, 4, 231, 17],⟨areaIndex (1,2,7),true,(97969/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[265, 224, 257, 15, 16],⟨areaIndex (2,3,8),true,(7861/62500)⟩⟩, .regular ⟨.polynomial 4,[7, 222, 244, 235, 27],⟨areaIndex (1,4,8),true,(157509/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[268, 240, 36, 25, 215],⟨areaIndex (0,2,5),true,(20263/200000)⟩⟩, .regular ⟨.polynomial 35,[0, 231, 259, 241, 28],⟨areaIndex (0,3,5),true,(109039/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[236, 249, 234, 251, 31, 250, 219],⟨areaIndex (5,7,8),true,(137733/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 237, 232, 28, 251, 8, 189],⟨areaIndex (1,4,7),true,(4367/25000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 252, 21],⟨areaIndex (1,2,3),true,(328851/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 1, 242],⟨areaIndex (1,2,4),true,(365649/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(365649/1000000)⟩, ⟨areaIndex (1,2,3),true,(328851/1000000)⟩, ⟨areaIndex (1,4,7),true,(4367/25000)⟩,
   ⟨areaIndex (5,7,8),true,(137733/1000000)⟩, ⟨areaIndex (0,3,5),true,(109039/1000000)⟩, ⟨areaIndex (0,2,5),true,(20263/200000)⟩,
   ⟨areaIndex (1,4,8),true,(157509/1000000)⟩, ⟨areaIndex (2,3,8),true,(7861/62500)⟩, ⟨areaIndex (1,2,7),true,(97969/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(61683/200000)⟩, ⟨areaIndex (2,4,9),true,(64379/200000)⟩, ⟨areaIndex (2,4,5),true,(375261/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[8, 250, 238],⟨areaIndex (1,2,8),true,(283969/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 243, 235],⟨areaIndex (2,3,4),true,(9743/31250)⟩⟩,
   .regular ⟨.polynomial 19,[242, 240, 5],⟨areaIndex (2,5,8),true,(323733/1000000)⟩⟩, .regular ⟨.polynomial 43,[236, 235, 6],⟨areaIndex (3,5,7),true,(323733/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15],⟨areaIndex (2,4,9),false,(624739/1000000)⟩⟩, .regular ⟨.polynomial 20,[15],⟨areaIndex (2,4,5),false,(135621/200000)⟩⟩,
   .regular ⟨.polynomial 38,[15],⟨areaIndex (2,5,9),false,(138317/200000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (1,2,5),true,(328851/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (2,3,4),false,(624739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[234, 32, 24, 280, 273, 20, 245],⟨areaIndex (4,5,7),true,(189461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[235, 17, 275, 26, 274, 21, 246],⟨areaIndex (4,5,8),true,(122473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[234, 34, 265, 19, 285, 16, 15],⟨areaIndex (0,5,7),true,(48189/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(48189/500000)⟩, ⟨areaIndex (4,5,8),true,(122473/1000000)⟩, ⟨areaIndex (4,5,7),true,(189461/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(624739/1000000)⟩, ⟨areaIndex (1,2,5),true,(328851/1000000)⟩, ⟨areaIndex (2,5,9),false,(138317/200000)⟩,
   ⟨areaIndex (2,4,5),false,(135621/200000)⟩, ⟨areaIndex (2,4,9),false,(624739/1000000)⟩, ⟨areaIndex (3,5,7),true,(323733/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(323733/1000000)⟩, ⟨areaIndex (2,3,4),true,(9743/31250)⟩, ⟨areaIndex (1,2,8),true,(283969/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[231, 241, 260, 18, 4, 6, 5],⟨areaIndex (2,5,8),false,(145233/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[205, 246, 10, 20, 289, 30, 287],⟨areaIndex (0,1,8),true,(196027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 254, 257, 239, 282, 18],⟨areaIndex (0,3,7),false,(614991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 255, 258, 13, 261],⟨areaIndex (2,3,7),true,(137939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 256, 259, 7, 207],⟨areaIndex (3,4,7),false,(30959/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 246, 36, 259, 17, 268],⟨areaIndex (1,4,8),true,(157741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 21, 256, 258, 10, 17],⟨areaIndex (1,2,7),true,(12263/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 249, 251, 253, 264, 29, 256],⟨areaIndex (2,8,9),true,(67987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[214, 248, 251, 253, 35, 8, 281],⟨areaIndex (0,7,8),true,(59193/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 286, 274],⟨areaIndex (0,1,3),true,(382027/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[293, 1, 260],⟨areaIndex (0,2,8),true,(152193/500000)⟩⟩, .regular ⟨.polynomial 27,[288, 2, 255],⟨areaIndex (0,3,7),true,(152193/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(152193/500000)⟩, ⟨areaIndex (0,2,8),true,(152193/500000)⟩, ⟨areaIndex (0,1,3),true,(382027/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(59193/500000)⟩, ⟨areaIndex (2,8,9),true,(67987/500000)⟩, ⟨areaIndex (1,2,7),true,(12263/125000)⟩,
   ⟨areaIndex (1,4,8),true,(157741/1000000)⟩, ⟨areaIndex (3,4,7),false,(30959/62500)⟩, ⟨areaIndex (2,3,7),true,(137939/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(614991/1000000)⟩, ⟨areaIndex (0,1,8),true,(196027/1000000)⟩, ⟨areaIndex (2,5,8),false,(145233/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[5, 26, 267],⟨areaIndex (1,2,4),true,(45723/125000)⟩⟩, .regular ⟨.polynomial 39,[6, 275, 263],⟨areaIndex (1,2,8),true,(35513/125000)⟩⟩,
   .regular ⟨.polynomial 29,[279, 8, 260],⟨areaIndex (1,3,4),true,(343741/1000000)⟩⟩, .regular ⟨.polynomial 31,[270, 267, 17],⟨areaIndex (2,4,5),true,(375461/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[270, 8, 257],⟨areaIndex (2,4,9),true,(160987/500000)⟩⟩, .regular ⟨.polynomial 33,[18, 258, 257],⟨areaIndex (4,5,9),true,(308473/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 268, 4, 270, 17],⟨areaIndex (1,2,7),true,(49063/500000)⟩⟩, .regular ⟨.polynomial 34,[304, 263, 296, 15, 16],⟨areaIndex (2,3,8),true,(125807/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 261, 283, 274, 27],⟨areaIndex (1,4,8),true,(157761/1000000)⟩⟩, .regular ⟨.polynomial 41,[307, 279, 37, 25, 254],⟨areaIndex (0,2,5),true,(101421/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 270, 298, 280, 28],⟨areaIndex (0,3,5),true,(109089/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 275, 270, 27, 289, 7, 227],⟨areaIndex (1,4,7),true,(174901/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(174901/1000000)⟩, ⟨areaIndex (0,3,5),true,(109089/1000000)⟩, ⟨areaIndex (0,2,5),true,(101421/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(157761/1000000)⟩, ⟨areaIndex (2,3,8),true,(125807/1000000)⟩, ⟨areaIndex (1,2,7),true,(49063/500000)⟩,
   ⟨areaIndex (4,5,9),true,(308473/1000000)⟩, ⟨areaIndex (2,4,9),true,(160987/500000)⟩, ⟨areaIndex (2,4,5),true,(375461/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(343741/1000000)⟩, ⟨areaIndex (1,2,8),true,(35513/125000)⟩, ⟨areaIndex (1,2,4),true,(45723/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[5, 290, 20],⟨areaIndex (1,2,3),true,(65813/200000)⟩⟩, .regular ⟨.polynomial 13,[6, 1, 280],⟨areaIndex (1,2,4),true,(366027/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 288, 276],⟨areaIndex (1,2,8),true,(142063/500000)⟩⟩, .regular ⟨.polynomial 16,[7, 281, 273],⟨areaIndex (2,3,4),true,(311807/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,9),false,(624539/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(339013/500000)⟩⟩,
   .regular ⟨.polynomial 38,[12],⟨areaIndex (2,5,9),false,(691527/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(65813/200000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,3,4),false,(624539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[270, 29, 21, 316, 309, 17, 281],⟨areaIndex (4,5,7),true,(189533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[271, 14, 311, 23, 310, 18, 282],⟨areaIndex (4,5,8),true,(61247/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[270, 31, 301, 16, 321, 13, 12],⟨areaIndex (0,5,7),true,(96403/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(96403/1000000)⟩, ⟨areaIndex (4,5,8),true,(61247/500000)⟩, ⟨areaIndex (4,5,7),true,(189533/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(624539/1000000)⟩, ⟨areaIndex (1,2,5),true,(65813/200000)⟩, ⟨areaIndex (2,5,9),false,(691527/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(339013/500000)⟩, ⟨areaIndex (2,4,9),false,(624539/1000000)⟩, ⟨areaIndex (2,3,4),true,(311807/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(142063/500000)⟩, ⟨areaIndex (1,2,4),true,(366027/1000000)⟩, ⟨areaIndex (1,2,3),true,(65813/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[267, 277, 296, 15, 4, 6, 5],⟨areaIndex (2,5,8),false,(580851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[241, 282, 46, 17, 325, 27, 323],⟨areaIndex (0,1,8),true,(196161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[8, 4, 290, 293, 275, 318, 15],⟨areaIndex (0,3,7),false,(76869/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 5, 291, 294, 11, 297],⟨areaIndex (2,3,7),true,(137959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 6, 292, 295, 7, 243],⟨areaIndex (3,4,7),false,(30949/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[12, 282, 33, 295, 15, 304],⟨areaIndex (1,4,8),true,(19731/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 57, 292, 294, 10, 15],⟨areaIndex (1,2,7),true,(98177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 285, 287, 289, 300, 26, 292],⟨areaIndex (2,8,9),true,(136003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[250, 284, 287, 289, 32, 8, 317],⟨areaIndex (0,7,8),true,(11839/100000)⟩⟩, .regular ⟨.polynomial 25,[7, 322, 310],⟨areaIndex (0,1,3),true,(382161/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[329, 1, 296],⟨areaIndex (0,2,8),true,(30439/100000)⟩⟩, .regular ⟨.polynomial 27,[324, 2, 291],⟨areaIndex (0,3,7),true,(30439/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(30439/100000)⟩, ⟨areaIndex (0,2,8),true,(30439/100000)⟩, ⟨areaIndex (0,1,3),true,(382161/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(11839/100000)⟩, ⟨areaIndex (2,8,9),true,(136003/1000000)⟩, ⟨areaIndex (1,2,7),true,(98177/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(19731/125000)⟩, ⟨areaIndex (3,4,7),false,(30949/62500)⟩, ⟨areaIndex (2,3,7),true,(137959/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(76869/125000)⟩, ⟨areaIndex (0,1,8),true,(196161/1000000)⟩, ⟨areaIndex (2,5,8),false,(580851/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[5, 24, 303],⟨areaIndex (1,2,4),true,(183039/500000)⟩⟩, .regular ⟨.polynomial 39,[6, 311, 299],⟨areaIndex (1,2,8),true,(284177/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[315, 8, 296],⟨areaIndex (1,3,4),true,(42981/125000)⟩⟩, .regular ⟨.polynomial 31,[306, 303, 17],⟨areaIndex (2,4,5),true,(375533/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[306, 8, 293],⟨areaIndex (2,4,9),true,(322003/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 294, 293],⟨areaIndex (4,5,9),true,(154247/500000)⟩⟩,
   .regular ⟨.polynomial 40,[22, 304, 4, 306, 17],⟨areaIndex (1,2,7),true,(49093/500000)⟩⟩, .regular ⟨.polynomial 34,[340, 299, 332, 15, 16],⟨areaIndex (2,3,8),true,(62909/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 297, 319, 310, 27],⟨areaIndex (1,4,8),true,(4933/31250)⟩⟩, .regular ⟨.polynomial 41,[343, 315, 34, 25, 290],⟨areaIndex (0,2,5),true,(50731/500000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 306, 334, 316, 28],⟨areaIndex (0,3,5),true,(109107/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 311, 306, 27, 325, 7, 263],⟨areaIndex (1,4,7),true,(34997/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(34997/200000)⟩, ⟨areaIndex (0,3,5),true,(109107/1000000)⟩, ⟨areaIndex (0,2,5),true,(50731/500000)⟩,
   ⟨areaIndex (1,4,8),true,(4933/31250)⟩, ⟨areaIndex (2,3,8),true,(62909/500000)⟩, ⟨areaIndex (1,2,7),true,(49093/500000)⟩,
   ⟨areaIndex (4,5,9),true,(154247/500000)⟩, ⟨areaIndex (2,4,9),true,(322003/1000000)⟩, ⟨areaIndex (2,4,5),true,(375533/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(42981/125000)⟩, ⟨areaIndex (1,2,8),true,(284177/1000000)⟩, ⟨areaIndex (1,2,4),true,(183039/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[5, 326, 20],⟨areaIndex (1,2,3),true,(65829/200000)⟩⟩, .regular ⟨.polynomial 13,[6, 1, 316],⟨areaIndex (1,2,4),true,(366171/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 324, 312],⟨areaIndex (1,2,8),true,(142093/500000)⟩⟩, .regular ⟨.polynomial 16,[7, 317, 309],⟨areaIndex (2,3,4),true,(155909/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,9),false,(624467/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(677997/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12],⟨areaIndex (2,5,9),false,(345753/500000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(65829/200000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (2,3,4),false,(624467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[306, 29, 21, 352, 345, 17, 317],⟨areaIndex (4,5,7),true,(189559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[307, 14, 347, 23, 346, 18, 318],⟨areaIndex (4,5,8),true,(122501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[306, 31, 337, 16, 357, 13, 12],⟨areaIndex (0,5,7),true,(24103/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(24103/250000)⟩, ⟨areaIndex (4,5,8),true,(122501/1000000)⟩, ⟨areaIndex (4,5,7),true,(189559/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(624467/1000000)⟩, ⟨areaIndex (1,2,5),true,(65829/200000)⟩, ⟨areaIndex (2,5,9),false,(345753/500000)⟩,
   ⟨areaIndex (2,4,5),false,(677997/1000000)⟩, ⟨areaIndex (2,4,9),false,(624467/1000000)⟩, ⟨areaIndex (2,3,4),true,(155909/500000)⟩,
   ⟨areaIndex (1,2,8),true,(142093/500000)⟩, ⟨areaIndex (1,2,4),true,(366171/1000000)⟩, ⟨areaIndex (1,2,3),true,(65829/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[303, 313, 332, 15, 4, 6, 5],⟨areaIndex (2,5,8),false,(580821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[277, 318, 82, 17, 361, 27, 359],⟨areaIndex (0,1,8),true,(196209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 326, 329, 10, 332],⟨areaIndex (2,3,7),true,(68983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 5, 327, 330, 6, 278],⟨areaIndex (3,4,7),false,(247563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[11, 317, 32, 330, 14, 339],⟨areaIndex (1,4,8),true,(2467/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 92, 327, 329, 9, 14],⟨areaIndex (1,2,7),true,(19641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 320, 322, 324, 335, 25, 327],⟨areaIndex (2,8,9),true,(136013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[285, 319, 322, 324, 31, 7, 352],⟨areaIndex (0,7,8),true,(14799/125000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 357, 345],⟨areaIndex (0,1,3),true,(382209/1000000)⟩⟩, .regular ⟨.polynomial 27,[358, 1, 325],⟨areaIndex (0,3,7),true,(38049/125000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 22, 337],⟨areaIndex (1,2,4),true,(36619/100000)⟩⟩, .regular ⟨.polynomial 39,[5, 345, 333],⟨areaIndex (1,2,8),true,(56841/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(56841/200000)⟩, ⟨areaIndex (1,2,4),true,(36619/100000)⟩, ⟨areaIndex (0,3,7),true,(38049/125000)⟩,
   ⟨areaIndex (0,1,3),true,(382209/1000000)⟩, ⟨areaIndex (0,7,8),true,(14799/125000)⟩, ⟨areaIndex (2,8,9),true,(136013/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19641/200000)⟩, ⟨areaIndex (1,4,8),true,(2467/15625)⟩, ⟨areaIndex (3,4,7),false,(247563/500000)⟩,
   ⟨areaIndex (2,3,7),true,(68983/500000)⟩, ⟨areaIndex (0,1,8),true,(196209/1000000)⟩, ⟨areaIndex (2,5,8),false,(580821/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[349, 7, 330],⟨areaIndex (1,3,4),true,(21493/62500)⟩⟩, .regular ⟨.polynomial 31,[340, 337, 15],⟨areaIndex (2,4,5),true,(375559/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[340, 7, 327],⟨areaIndex (2,4,9),true,(322013/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 328, 327],⟨areaIndex (4,5,9),true,(308501/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 338, 4, 340, 15],⟨areaIndex (1,2,7),true,(3069/31250)⟩⟩, .regular ⟨.polynomial 4,[6, 330, 352, 343, 24],⟨areaIndex (1,4,8),true,(15789/100000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 342, 337, 22, 356, 4, 294],⟨areaIndex (1,4,7),true,(21877/125000)⟩⟩, .regular ⟨.polynomial 12,[2, 357, 16],⟨areaIndex (1,2,3),true,(164587/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 1, 347],⟨areaIndex (1,2,4),true,(22889/62500)⟩⟩, .regular ⟨.polynomial 42,[4, 355, 343],⟨areaIndex (1,2,8),true,(17763/62500)⟩⟩,
   .regular ⟨.polynomial 20,[8],⟨areaIndex (2,4,9),false,(624441/1000000)⟩⟩, .regular ⟨.polynomial 20,[8],⟨areaIndex (2,4,5),false,(677987/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(677987/1000000)⟩, ⟨areaIndex (2,4,9),false,(624441/1000000)⟩, ⟨areaIndex (1,2,8),true,(17763/62500)⟩,
   ⟨areaIndex (1,2,4),true,(22889/62500)⟩, ⟨areaIndex (1,2,3),true,(164587/500000)⟩, ⟨areaIndex (1,4,7),true,(21877/125000)⟩,
   ⟨areaIndex (1,4,8),true,(15789/100000)⟩, ⟨areaIndex (1,2,7),true,(3069/31250)⟩, ⟨areaIndex (4,5,9),true,(308501/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(322013/1000000)⟩, ⟨areaIndex (2,4,5),true,(375559/1000000)⟩, ⟨areaIndex (1,3,4),true,(21493/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 38,[8],⟨areaIndex (2,5,9),false,(691499/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(164587/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12],⟨areaIndex (2,3,4),false,(624441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[336, 24, 17, 382, 375, 13, 347],⟨areaIndex (4,5,7),true,(2962/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[331, 341, 360, 10, 2, 4, 3],⟨areaIndex (2,5,8),false,(580811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[305, 109, 353, 26, 389, 20, 387],⟨areaIndex (0,1,7),true,(61327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 2, 354, 357, 3, 305],⟨areaIndex (3,4,7),false,(247553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[8, 344, 24, 357, 10, 366],⟨areaIndex (1,4,8),true,(78951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 119, 354, 356, 6, 10],⟨areaIndex (1,2,7),true,(19643/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 347, 349, 351, 362, 18, 354],⟨areaIndex (2,8,9),true,(136017/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 379, 367],⟨areaIndex (0,1,9),true,(154327/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 369, 357],⟨areaIndex (1,2,8),true,(56843/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(56843/200000)⟩, ⟨areaIndex (0,1,9),true,(154327/500000)⟩, ⟨areaIndex (2,8,9),true,(136017/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19643/200000)⟩, ⟨areaIndex (1,4,8),true,(78951/500000)⟩, ⟨areaIndex (3,4,7),false,(247553/500000)⟩,
   ⟨areaIndex (0,1,7),true,(61327/500000)⟩, ⟨areaIndex (2,5,8),false,(580811/1000000)⟩, ⟨areaIndex (4,5,7),true,(2962/15625)⟩,
   ⟨areaIndex (2,3,4),false,(624441/1000000)⟩, ⟨areaIndex (1,2,5),true,(164587/500000)⟩, ⟨areaIndex (2,5,9),false,(691499/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 29,[373, 4, 354],⟨areaIndex (1,3,4),true,(171951/500000)⟩⟩, .regular ⟨.polynomial 31,[364, 361, 9],⟨areaIndex (2,4,5),true,(23473/62500)⟩⟩,
   .regular ⟨.polynomial 32,[364, 4, 351],⟨areaIndex (2,4,9),true,(322017/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 361, 3, 363, 10],⟨areaIndex (1,2,7),true,(12277/125000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 364, 359, 14, 378, 2, 316],⟨areaIndex (1,4,7),true,(175027/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 0, 368],⟨areaIndex (1,2,4),true,(366243/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 376, 364],⟨areaIndex (1,2,8),true,(35527/125000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(677983/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(677983/1000000)⟩, ⟨areaIndex (1,2,8),true,(35527/125000)⟩, ⟨areaIndex (1,2,4),true,(366243/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(175027/1000000)⟩, ⟨areaIndex (1,2,7),true,(12277/125000)⟩, ⟨areaIndex (2,4,9),true,(322017/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(23473/62500)⟩, ⟨areaIndex (1,3,4),true,(171951/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(154327/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(366243/1000000)⟩, ⟨areaIndex (1,2,8),true,(35527/125000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,5),false,(677983/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmpmmpmStage1
