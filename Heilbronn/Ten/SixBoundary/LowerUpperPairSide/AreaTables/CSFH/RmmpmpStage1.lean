module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((48571/125000),(168467/200000)), ((152101/1000000),(589857/1000000)), ((93/250),(880671/1000000)), ((88717/200000),(907/1000)), ((152101/1000000),(880671/1000000)), ((546233/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((33143/100000),(880671/1000000)), ((127643/1000000),(151853/250000)), ((152101/1000000),(787671/1000000)), ((45111/250000),(50017/62500)), ((71/100),(1)), ((127643/1000000),(119833/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(122359049/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(827448393/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(42409364283/62500000000)⟩, ⟨areaIndex (1,3,5),false,(985854607/1000000000)⟩, ⟨areaIndex (1,3,4),false,(847899/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(779357/1000000)⟩, ⟨areaIndex (0,3,4),false,(603063859283/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(880671/1000000)⟩, ⟨areaIndex (0,2,3),false,(179856718043/200000000000)⟩, ⟨areaIndex (0,1,4),false,(83481981069/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (122359049/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (827448393/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (42409364283/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (985854607/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (847899/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779357/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (603063859283/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880671/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179856718043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (83481981069/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,3) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 5 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 8 0 1 3 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 0 1 2 3

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 7 0 2 3 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,3,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,9) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (4,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 4 3 5 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 4 7 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 8 1 2 3 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 8 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 8 0 2 3 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 4 0 1 3 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 55, 37],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 50, 37],⟨areaIndex (0,1,8),false,(508479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 52, 33],⟨areaIndex (0,2,7),false,(131821/250000)⟩⟩, .regular ⟨.polynomial 3,[13, 55, 52],⟨areaIndex (2,3,8),false,(178321/250000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 35, 29],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 5,[63, 34, 59, 44, 13],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 33, 37, 34, 8],⟨areaIndex (2,5,7),true,(109359/1000000)⟩⟩, .regular ⟨.polynomial 7,[61, 44, 57, 1, 19],⟨areaIndex (2,3,7),true,(106721/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 44, 57, 46, 20],⟨areaIndex (3,5,8),true,(25693/250000)⟩⟩, .regular ⟨.polynomial 9,[59, 36, 56, 1, 6],⟨areaIndex (3,4,7),true,(105677/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 43, 52, 46, 8],⟨areaIndex (3,8,9),true,(102057/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 60, 25, 65, 35, 62, 10],⟨areaIndex (2,5,8),true,(60017/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(60017/500000)⟩, ⟨areaIndex (3,8,9),true,(102057/1000000)⟩, ⟨areaIndex (3,4,7),true,(105677/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(25693/250000)⟩, ⟨areaIndex (2,3,7),true,(106721/1000000)⟩, ⟨areaIndex (2,5,7),true,(109359/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩, ⟨areaIndex (2,3,8),false,(178321/250000)⟩,
   ⟨areaIndex (0,2,7),false,(131821/250000)⟩, ⟨areaIndex (0,1,8),false,(508479/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 48, 0, 69, 56, 6, 16],⟨areaIndex (0,2,8),true,(60383/500000)⟩⟩, .regular ⟨.polynomial 13,[41, 50, 30, 7, 40, 51, 18],⟨areaIndex (2,5,7),true,(141423/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 38, 51, 1, 64, 54, 10],⟨areaIndex (0,1,7),true,(8913/62500)⟩⟩, .regular ⟨.polynomial 15,[73, 5, 9, 62, 72, 42, 25],⟨areaIndex (1,4,7),true,(57709/500000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 30, 46, 61, 65, 2, 11],⟨areaIndex (0,2,8),true,(5319/40000)⟩⟩, .regular ⟨.polynomial 17,[29, 2, 54],⟨areaIndex (0,3,7),false,(644871/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[28, 1, 67],⟨areaIndex (2,3,8),false,(673309/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 65, 45],⟨areaIndex (0,2,4),true,(12759/40000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 62, 9],⟨areaIndex (0,3,9),true,(288057/1000000)⟩⟩, .regular ⟨.polynomial 21,[58, 5, 11],⟨areaIndex (1,3,4),true,(62819/200000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 49, 12],⟨areaIndex (2,3,4),true,(152699/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 47, 42],⟨areaIndex (2,3,8),true,(292721/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(292721/1000000)⟩, ⟨areaIndex (2,3,4),true,(152699/500000)⟩, ⟨areaIndex (1,3,4),true,(62819/200000)⟩,
   ⟨areaIndex (0,3,9),true,(288057/1000000)⟩, ⟨areaIndex (0,2,4),true,(12759/40000)⟩, ⟨areaIndex (2,3,8),false,(673309/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(644871/1000000)⟩, ⟨areaIndex (0,2,8),true,(5319/40000)⟩, ⟨areaIndex (1,4,7),true,(57709/500000)⟩,
   ⟨areaIndex (0,1,7),true,(8913/62500)⟩, ⟨areaIndex (2,5,7),true,(141423/1000000)⟩, ⟨areaIndex (0,2,8),true,(60383/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50, 12, 40],⟨areaIndex (2,4,5),true,(153017/500000)⟩⟩, .regular ⟨.polynomial 25,[16, 44, 39],⟨areaIndex (3,5,7),true,(72193/250000)⟩⟩,
   .regular ⟨.polynomial 26,[20],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 27,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,5),false,(347301/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(346983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[42, 67, 80, 15, 41, 37],⟨areaIndex (0,4,7),false,(354553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[41, 7, 80, 14, 43, 25],⟨areaIndex (1,3,8),false,(648323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[41, 58, 78, 15, 11, 61, 52],⟨areaIndex (3,8,9),true,(56799/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[15, 52, 76, 82, 81, 55, 50],⟨areaIndex (4,5,8),true,(119823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[40, 1, 76, 83, 42, 34],⟨areaIndex (2,8,9),false,(73347/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[4, 50, 78, 81, 14, 55, 53],⟨areaIndex (3,8,9),true,(118581/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(118581/1000000)⟩, ⟨areaIndex (2,8,9),false,(73347/125000)⟩, ⟨areaIndex (4,5,8),true,(119823/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(56799/500000)⟩, ⟨areaIndex (1,3,8),false,(648323/1000000)⟩, ⟨areaIndex (0,4,7),false,(354553/500000)⟩,
   ⟨areaIndex (2,3,4),false,(346983/500000)⟩, ⟨areaIndex (2,4,5),false,(347301/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (3,5,7),true,(72193/250000)⟩, ⟨areaIndex (2,4,5),true,(153017/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 55, 71, 73, 75, 65, 59],⟨areaIndex (2,7,9),true,(119681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[40, 50, 71, 72, 15, 58, 57],⟨areaIndex (3,4,7),true,(61651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 0, 65, 30, 92, 18],⟨areaIndex (0,2,7),true,(142057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 1, 66, 31, 11, 61],⟨areaIndex (3,5,7),false,(631667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 31, 28, 16, 98, 97, 96],⟨areaIndex (0,1,8),true,(172537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[22, 60, 65, 33, 99, 98, 0],⟨areaIndex (0,1,7),true,(188619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 55, 5, 66, 19, 63, 62],⟨areaIndex (3,4,7),true,(126663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 57, 62, 34, 100, 99, 1],⟨areaIndex (0,1,8),true,(98521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 58, 63, 35, 98, 97, 5],⟨areaIndex (0,2,8),true,(94733/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 59, 64, 36, 77, 31],⟨areaIndex (2,5,8),true,(62593/500000)⟩⟩,
   .regular ⟨.polynomial 0,[58, 4, 83],⟨areaIndex (0,3,7),false,(29943/50000)⟩⟩, .regular ⟨.polynomial 1,[59, 3, 96],⟨areaIndex (1,3,8),false,(590437/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(590437/1000000)⟩, ⟨areaIndex (0,3,7),false,(29943/50000)⟩, ⟨areaIndex (2,5,8),true,(62593/500000)⟩,
   ⟨areaIndex (0,2,8),true,(94733/500000)⟩, ⟨areaIndex (0,1,8),true,(98521/500000)⟩, ⟨areaIndex (3,4,7),true,(126663/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(188619/1000000)⟩, ⟨areaIndex (0,1,8),true,(172537/1000000)⟩, ⟨areaIndex (3,5,7),false,(631667/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(142057/1000000)⟩, ⟨areaIndex (3,4,7),true,(61651/500000)⟩, ⟨areaIndex (2,7,9),true,(119681/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[58, 3, 97],⟨areaIndex (2,3,8),false,(308409/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 95, 75],⟨areaIndex (0,2,4),true,(187733/500000)⟩⟩,
   .regular ⟨.polynomial 30,[99, 92, 14],⟨areaIndex (0,3,9),true,(304581/1000000)⟩⟩, .regular ⟨.polynomial 31,[43, 78, 8],⟨areaIndex (2,3,4),true,(20399/62500)⟩⟩,
   .regular ⟨.polynomial 32,[78, 6, 18],⟨areaIndex (2,4,5),true,(338009/1000000)⟩⟩, .regular ⟨.polynomial 33,[77, 16, 66],⟨areaIndex (2,8,9),true,(305681/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 69, 68],⟨areaIndex (4,5,7),true,(305823/1000000)⟩⟩, .regular ⟨.polynomial 6,[87, 82, 47, 2, 25],⟨areaIndex (2,5,7),true,(18123/125000)⟩⟩,
   .regular ⟨.polynomial 35,[109, 78, 104, 88, 27],⟨areaIndex (0,3,5),true,(105371/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 106, 71, 111, 81, 0, 10],⟨areaIndex (2,5,8),true,(146653/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 84, 72, 6, 49, 85, 29],⟨areaIndex (3,7,8),true,(96123/1000000)⟩⟩, .regular ⟨.polynomial 37,[53, 4, 97, 86, 32, 16, 31],⟨areaIndex (1,4,7),true,(121447/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(121447/1000000)⟩, ⟨areaIndex (3,7,8),true,(96123/1000000)⟩, ⟨areaIndex (2,5,8),true,(146653/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(105371/1000000)⟩, ⟨areaIndex (2,5,7),true,(18123/125000)⟩, ⟨areaIndex (4,5,7),true,(305823/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(305681/1000000)⟩, ⟨areaIndex (2,4,5),true,(338009/1000000)⟩, ⟨areaIndex (2,3,4),true,(20399/62500)⟩,
   ⟨areaIndex (0,3,9),true,(304581/1000000)⟩, ⟨areaIndex (0,2,4),true,(187733/500000)⟩, ⟨areaIndex (2,3,8),false,(308409/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[54, 74, 98, 84, 33, 1, 32],⟨areaIndex (1,7,8),true,(1863/20000)⟩⟩, .regular ⟨.polynomial 39,[110, 104, 2],⟨areaIndex (0,3,7),true,(282123/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[99, 2, 19],⟨areaIndex (1,3,4),true,(34111/100000)⟩⟩, .regular ⟨.polynomial 40,[100, 2, 4],⟨areaIndex (1,3,8),true,(282273/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[56, 88, 5],⟨areaIndex (2,3,8),true,(73961/250000)⟩⟩, .regular ⟨.polynomial 24,[91, 7, 31],⟨areaIndex (2,4,5),true,(89869/250000)⟩⟩,
   .regular ⟨.polynomial 28,[14],⟨areaIndex (2,4,5),false,(42101/62500)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(160131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[80, 105, 6, 26, 79, 75],⟨areaIndex (0,4,7),false,(139399/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[81, 106, 7, 27, 123, 63],⟨areaIndex (2,3,7),true,(21419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[82, 6, 119, 26, 13, 108],⟨areaIndex (3,5,8),true,(26771/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[81, 6, 120, 26, 79, 71],⟨areaIndex (2,8,9),false,(579131/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(579131/1000000)⟩, ⟨areaIndex (3,5,8),true,(26771/250000)⟩, ⟨areaIndex (2,3,7),true,(21419/200000)⟩,
   ⟨areaIndex (0,4,7),false,(139399/200000)⟩, ⟨areaIndex (2,3,4),false,(160131/250000)⟩, ⟨areaIndex (2,4,5),false,(42101/62500)⟩,
   ⟨areaIndex (2,4,5),true,(89869/250000)⟩, ⟨areaIndex (2,3,8),true,(73961/250000)⟩, ⟨areaIndex (1,3,8),true,(282273/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(34111/100000)⟩, ⟨areaIndex (0,3,7),true,(282123/1000000)⟩, ⟨areaIndex (1,7,8),true,(1863/20000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[25, 13, 115, 121, 120, 94, 17],⟨areaIndex (4,5,8),true,(2521/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[4, 88, 116, 119, 22, 93, 91],⟨areaIndex (3,8,9),true,(121231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[26, 15, 13, 111, 113, 103, 20],⟨areaIndex (2,7,9),true,(126499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[78, 88, 109, 14, 12, 96, 95],⟨areaIndex (3,4,7),true,(25401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 0, 103, 6, 130, 26],⟨areaIndex (0,2,7),true,(163541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[9, 1, 104, 7, 86, 84],⟨areaIndex (0,4,7),false,(693117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 2, 105, 8, 50, 100],⟨areaIndex (3,5,7),false,(608111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[30, 20, 103, 9, 137, 136, 35],⟨areaIndex (0,1,7),true,(201679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 93, 5, 104, 28, 101, 100],⟨areaIndex (3,4,7),true,(65239/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 95, 22, 10, 138, 137, 1],⟨areaIndex (0,1,8),true,(4081/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 96, 23, 11, 136, 135, 5],⟨areaIndex (0,2,8),true,(98667/500000)⟩⟩, .regular ⟨.polynomial 0,[95, 3, 120],⟨areaIndex (0,3,7),false,(2929/5000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(2929/5000)⟩, ⟨areaIndex (0,2,8),true,(98667/500000)⟩, ⟨areaIndex (0,1,8),true,(4081/20000)⟩,
   ⟨areaIndex (3,4,7),true,(65239/500000)⟩, ⟨areaIndex (0,1,7),true,(201679/1000000)⟩, ⟨areaIndex (3,5,7),false,(608111/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(693117/1000000)⟩, ⟨areaIndex (0,2,7),true,(163541/1000000)⟩, ⟨areaIndex (3,4,7),true,(25401/200000)⟩,
   ⟨areaIndex (2,7,9),true,(126499/1000000)⟩, ⟨areaIndex (3,8,9),true,(121231/1000000)⟩, ⟨areaIndex (4,5,8),true,(2521/20000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 1,[96, 2, 133],⟨areaIndex (1,3,8),false,(583429/1000000)⟩⟩, .regular ⟨.polynomial 3,[95, 2, 134],⟨areaIndex (2,3,8),false,(12179/20000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 132, 112],⟨areaIndex (0,2,4),true,(191667/500000)⟩⟩, .regular ⟨.polynomial 30,[136, 129, 13],⟨areaIndex (0,3,9),true,(307231/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 115, 7],⟨areaIndex (2,3,4),true,(330573/1000000)⟩⟩, .regular ⟨.polynomial 32,[115, 31, 16],⟨areaIndex (2,4,5),true,(365703/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[114, 15, 103],⟨areaIndex (2,8,9),true,(312499/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 32, 105],⟨areaIndex (3,5,7),true,(296207/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 107, 106],⟨areaIndex (4,5,7),true,(6241/20000)⟩⟩, .regular ⟨.polynomial 6,[125, 120, 23, 3, 25],⟨areaIndex (2,5,7),true,(161909/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[147, 116, 142, 126, 27],⟨areaIndex (0,3,5),true,(108653/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 144, 109, 149, 119, 0, 11],⟨areaIndex (2,5,8),true,(153131/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(153131/1000000)⟩, ⟨areaIndex (0,3,5),true,(108653/1000000)⟩, ⟨areaIndex (2,5,7),true,(161909/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(6241/20000)⟩, ⟨areaIndex (3,5,7),true,(296207/1000000)⟩, ⟨areaIndex (2,8,9),true,(312499/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(365703/1000000)⟩, ⟨areaIndex (2,3,4),true,(330573/1000000)⟩, ⟨areaIndex (0,3,9),true,(307231/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(191667/500000)⟩, ⟨areaIndex (2,3,8),false,(12179/20000)⟩, ⟨areaIndex (1,3,8),false,(583429/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[4, 122, 110, 7, 25, 123, 29],⟨areaIndex (3,7,8),true,(101317/1000000)⟩⟩, .regular ⟨.polynomial 38,[91, 111, 135, 121, 70, 0, 69],⟨areaIndex (1,7,8),true,(46877/500000)⟩⟩,
   .regular ⟨.polynomial 39,[147, 141, 1],⟨areaIndex (0,3,7),true,(287317/1000000)⟩⟩, .regular ⟨.polynomial 40,[136, 1, 2],⟨areaIndex (1,3,8),true,(288071/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[30, 124, 3],⟨areaIndex (2,3,8),true,(75353/250000)⟩⟩, .regular ⟨.polynomial 24,[127, 5, 28],⟨areaIndex (2,4,5),true,(372181/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13],⟨areaIndex (2,4,5),false,(669427/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(627819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[116, 141, 5, 24, 158, 98],⟨areaIndex (2,3,7),true,(107717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[117, 142, 6, 25, 158, 78, 77],⟨areaIndex (2,5,7),false,(47099/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[118, 6, 155, 24, 11, 144],⟨areaIndex (3,5,8),true,(108851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[117, 6, 156, 24, 115, 107],⟨areaIndex (2,8,9),false,(288671/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(288671/500000)⟩, ⟨areaIndex (3,5,8),true,(108851/1000000)⟩, ⟨areaIndex (2,5,7),false,(47099/100000)⟩,
   ⟨areaIndex (2,3,7),true,(107717/1000000)⟩, ⟨areaIndex (2,3,4),false,(627819/1000000)⟩, ⟨areaIndex (2,4,5),false,(669427/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(372181/1000000)⟩, ⟨areaIndex (2,3,8),true,(75353/250000)⟩, ⟨areaIndex (1,3,8),true,(288071/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(287317/1000000)⟩, ⟨areaIndex (1,7,8),true,(46877/500000)⟩, ⟨areaIndex (3,7,8),true,(101317/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[24, 11, 151, 157, 156, 130, 15],⟨areaIndex (4,5,8),true,(5111/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[31, 124, 152, 155, 21, 129, 127],⟨areaIndex (3,8,9),true,(7609/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[25, 13, 12, 147, 149, 139, 19],⟨areaIndex (2,7,9),true,(31997/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 30, 138, 6, 165, 24],⟨areaIndex (0,2,7),true,(168573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[8, 31, 139, 7, 121, 119],⟨areaIndex (0,4,7),false,(688449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 32, 140, 8, 85, 135],⟨areaIndex (3,5,7),false,(37567/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[28, 17, 138, 9, 172, 171, 32],⟨areaIndex (0,1,7),true,(204429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 128, 4, 139, 26, 136, 135],⟨areaIndex (3,4,7),true,(32817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 130, 19, 9, 173, 172, 1],⟨areaIndex (0,1,8),true,(25771/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 131, 20, 10, 171, 170, 5],⟨areaIndex (0,2,8),true,(99837/500000)⟩⟩,
   .regular ⟨.polynomial 0,[130, 3, 155],⟨areaIndex (0,3,7),false,(11661/20000)⟩⟩, .regular ⟨.polynomial 3,[129, 1, 168],⟨areaIndex (2,3,8),false,(60661/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(60661/100000)⟩, ⟨areaIndex (0,3,7),false,(11661/20000)⟩, ⟨areaIndex (0,2,8),true,(99837/500000)⟩,
   ⟨areaIndex (0,1,8),true,(25771/125000)⟩, ⟨areaIndex (3,4,7),true,(32817/250000)⟩, ⟨areaIndex (0,1,7),true,(204429/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(37567/62500)⟩, ⟨areaIndex (0,4,7),false,(688449/1000000)⟩, ⟨areaIndex (0,2,7),true,(168573/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(31997/250000)⟩, ⟨areaIndex (3,8,9),true,(7609/62500)⟩, ⟨areaIndex (4,5,8),true,(5111/40000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[2, 166, 146],⟨areaIndex (0,2,4),true,(192837/500000)⟩⟩, .regular ⟨.polynomial 30,[170, 163, 11],⟨areaIndex (0,3,9),true,(9617/31250)⟩⟩,
   .regular ⟨.polynomial 31,[17, 149, 6],⟨areaIndex (2,3,4),true,(66397/200000)⟩⟩, .regular ⟨.polynomial 32,[149, 27, 14],⟨areaIndex (2,4,5),true,(186953/500000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 27, 138],⟨areaIndex (3,5,7),true,(4737/15625)⟩⟩, .regular ⟨.polynomial 34,[16, 140, 139],⟨areaIndex (4,5,7),true,(12551/40000)⟩⟩,
   .regular ⟨.polynomial 6,[158, 153, 21, 2, 22],⟨areaIndex (2,5,7),true,(33391/200000)⟩⟩, .regular ⟨.polynomial 35,[180, 149, 175, 159, 24],⟨areaIndex (0,3,5),true,(109333/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 2, 155, 3, 22],⟨areaIndex (3,4,7),true,(131623/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 178, 143, 183, 153, 1, 10],⟨areaIndex (2,5,8),true,(77383/500000)⟩⟩,
   .regular ⟨.polynomial 36,[5, 156, 144, 7, 23, 157, 27],⟨areaIndex (3,7,8),true,(323/3125)⟩⟩, .regular ⟨.polynomial 38,[125, 145, 169, 155, 104, 0, 103],⟨areaIndex (1,7,8),true,(93991/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(93991/1000000)⟩, ⟨areaIndex (3,7,8),true,(323/3125)⟩, ⟨areaIndex (2,5,8),true,(77383/500000)⟩,
   ⟨areaIndex (3,4,7),true,(131623/1000000)⟩, ⟨areaIndex (0,3,5),true,(109333/1000000)⟩, ⟨areaIndex (2,5,7),true,(33391/200000)⟩,
   ⟨areaIndex (4,5,7),true,(12551/40000)⟩, ⟨areaIndex (3,5,7),true,(4737/15625)⟩, ⟨areaIndex (2,4,5),true,(186953/500000)⟩,
   ⟨areaIndex (2,3,4),true,(66397/200000)⟩, ⟨areaIndex (0,3,9),true,(9617/31250)⟩, ⟨areaIndex (0,2,4),true,(192837/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[181, 175, 1],⟨areaIndex (0,3,7),true,(3617/12500)⟩⟩, .regular ⟨.polynomial 40,[170, 1, 2],⟨areaIndex (1,3,8),true,(290351/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[29, 161, 5],⟨areaIndex (2,3,4),true,(16617/50000)⟩⟩, .regular ⟨.polynomial 24,[161, 5, 26],⟨areaIndex (2,4,5),true,(375541/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(33383/50000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(624459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[150, 175, 5, 23, 192, 132],⟨areaIndex (2,3,7),true,(53981/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[151, 176, 6, 24, 192, 112, 111],⟨areaIndex (2,5,7),false,(468641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[152, 6, 189, 23, 12, 178],⟨areaIndex (3,5,8),true,(109357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[22, 10, 184, 190, 189, 163, 15],⟨areaIndex (4,5,8),true,(64107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[29, 157, 185, 188, 20, 162, 160],⟨areaIndex (3,8,9),true,(15251/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 14, 170, 4, 197, 22],⟨areaIndex (0,2,7),true,(34007/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(34007/200000)⟩, ⟨areaIndex (3,8,9),true,(15251/125000)⟩, ⟨areaIndex (4,5,8),true,(64107/500000)⟩,
   ⟨areaIndex (3,5,8),true,(109357/1000000)⟩, ⟨areaIndex (2,5,7),false,(468641/1000000)⟩, ⟨areaIndex (2,3,7),true,(53981/500000)⟩,
   ⟨areaIndex (2,3,4),false,(624459/1000000)⟩, ⟨areaIndex (2,4,5),false,(33383/50000)⟩, ⟨areaIndex (2,4,5),true,(375541/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(16617/50000)⟩, ⟨areaIndex (1,3,8),true,(290351/1000000)⟩, ⟨areaIndex (0,3,7),true,(3617/12500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 15, 171, 5, 153, 151],⟨areaIndex (0,4,7),false,(68707/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 16, 172, 6, 117, 167],⟨areaIndex (3,5,7),false,(599033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[26, 15, 170, 7, 204, 203, 29],⟨areaIndex (0,1,7),true,(205281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 161, 16, 6, 204, 203, 0],⟨areaIndex (0,1,8),true,(103401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 162, 17, 7, 202, 201, 4],⟨areaIndex (0,2,8),true,(12523/62500)⟩⟩, .regular ⟨.polynomial 0,[161, 2, 186],⟨areaIndex (0,3,7),false,(291099/500000)⟩⟩,
   .regular ⟨.polynomial 3,[160, 1, 199],⟨areaIndex (2,3,8),false,(151479/250000)⟩⟩, .regular ⟨.polynomial 30,[200, 193, 8],⟨areaIndex (0,3,9),true,(38501/125000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 179, 23],⟨areaIndex (2,3,4),true,(66517/200000)⟩⟩, .regular ⟨.polynomial 32,[179, 23, 11],⟨areaIndex (2,4,5),true,(18799/50000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 23, 168],⟨areaIndex (3,5,7),true,(305717/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 170, 169],⟨areaIndex (4,5,7),true,(157107/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(157107/500000)⟩, ⟨areaIndex (3,5,7),true,(305717/1000000)⟩, ⟨areaIndex (2,4,5),true,(18799/50000)⟩,
   ⟨areaIndex (2,3,4),true,(66517/200000)⟩, ⟨areaIndex (0,3,9),true,(38501/125000)⟩, ⟨areaIndex (2,3,8),false,(151479/250000)⟩,
   ⟨areaIndex (0,3,7),false,(291099/500000)⟩, ⟨areaIndex (0,2,8),true,(12523/62500)⟩, ⟨areaIndex (0,1,8),true,(103401/500000)⟩,
   ⟨areaIndex (0,1,7),true,(205281/1000000)⟩, ⟨areaIndex (3,5,7),false,(599033/1000000)⟩, ⟨areaIndex (0,4,7),false,(68707/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 6,[188, 183, 17, 2, 18],⟨areaIndex (2,5,7),true,(168359/1000000)⟩⟩, .regular ⟨.polynomial 35,[210, 179, 205, 189, 20],⟨areaIndex (0,3,5),true,(109623/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 2, 185, 3, 18],⟨areaIndex (3,4,7),true,(66527/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 208, 173, 213, 183, 1, 9],⟨areaIndex (2,5,8),true,(155263/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 204, 182, 11, 6, 209, 132],⟨areaIndex (0,4,8),true,(46599/500000)⟩⟩, .regular ⟨.polynomial 36,[6, 187, 175, 8, 20, 188, 24],⟨areaIndex (3,7,8),true,(104143/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[216, 176, 4, 186, 215, 0, 134],⟨areaIndex (0,7,8),true,(46539/500000)⟩⟩, .regular ⟨.polynomial 38,[157, 177, 201, 187, 136, 1, 135],⟨areaIndex (1,7,8),true,(47041/500000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 3, 190],⟨areaIndex (0,2,4),true,(193283/500000)⟩⟩, .regular ⟨.polynomial 39,[214, 2, 3],⟨areaIndex (0,3,7),true,(290221/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[203, 2, 4],⟨areaIndex (1,3,8),true,(11649/40000)⟩⟩, .regular ⟨.polynomial 22,[28, 194, 8],⟨areaIndex (2,3,4),true,(5219/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(5219/15625)⟩, ⟨areaIndex (1,3,8),true,(11649/40000)⟩, ⟨areaIndex (0,3,7),true,(290221/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(193283/500000)⟩, ⟨areaIndex (1,7,8),true,(47041/500000)⟩, ⟨areaIndex (0,7,8),true,(46539/500000)⟩,
   ⟨areaIndex (3,7,8),true,(104143/1000000)⟩, ⟨areaIndex (0,4,8),true,(46599/500000)⟩, ⟨areaIndex (2,5,8),true,(155263/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(66527/500000)⟩, ⟨areaIndex (0,3,5),true,(109623/1000000)⟩, ⟨areaIndex (2,5,7),true,(168359/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[194, 8, 26],⟨areaIndex (2,4,5),true,(376477/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(10406/15625)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(623523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[183, 208, 5, 24, 225, 165],⟨areaIndex (2,3,7),true,(21613/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[184, 209, 6, 25, 225, 145, 144],⟨areaIndex (2,5,7),false,(467651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[185, 6, 222, 25, 15, 211],⟨areaIndex (3,5,8),true,(54781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[24, 12, 11, 223, 222, 196, 18],⟨areaIndex (4,5,8),true,(8021/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[30, 190, 12, 14, 23, 195, 193],⟨areaIndex (3,8,9),true,(61051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 17, 203, 4, 230, 11],⟨areaIndex (0,2,7),true,(42627/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 18, 204, 5, 186, 184],⟨areaIndex (0,4,7),false,(686633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 19, 205, 6, 150, 200],⟨areaIndex (3,5,7),false,(299203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[28, 17, 203, 7, 237, 236, 31],⟨areaIndex (0,1,7),true,(102771/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(102771/500000)⟩, ⟨areaIndex (3,5,7),false,(299203/500000)⟩, ⟨areaIndex (0,4,7),false,(686633/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(42627/250000)⟩, ⟨areaIndex (3,8,9),true,(61051/500000)⟩, ⟨areaIndex (4,5,8),true,(8021/62500)⟩,
   ⟨areaIndex (3,5,8),true,(54781/500000)⟩, ⟨areaIndex (2,5,7),false,(467651/1000000)⟩, ⟨areaIndex (2,3,7),true,(21613/200000)⟩,
   ⟨areaIndex (2,3,4),false,(623523/1000000)⟩, ⟨areaIndex (2,4,5),false,(10406/15625)⟩, ⟨areaIndex (2,4,5),true,(376477/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 194, 18, 6, 237, 236, 0],⟨areaIndex (0,1,8),true,(6469/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 195, 19, 7, 235, 234, 4],⟨areaIndex (0,2,8),true,(100297/500000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 18],⟨areaIndex (0,1,3),true,(69401/100000)⟩⟩, .regular ⟨.polynomial 0,[195, 3, 220],⟨areaIndex (0,3,7),false,(581937/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 23, 210],⟨areaIndex (0,2,4),true,(48349/125000)⟩⟩, .regular ⟨.polynomial 30,[234, 227, 9],⟨areaIndex (0,3,9),true,(154051/500000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 213, 27],⟨areaIndex (2,3,4),true,(334119/1000000)⟩⟩, .regular ⟨.polynomial 32,[213, 27, 12],⟨areaIndex (2,4,5),true,(376599/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 26, 202],⟨areaIndex (3,5,7),true,(61341/200000)⟩⟩, .regular ⟨.polynomial 34,[14, 204, 203],⟨areaIndex (4,5,7),true,(9823/31250)⟩⟩,
   .regular ⟨.polynomial 46,[163, 217, 231, 2, 17],⟨areaIndex (1,2,4),true,(19173/200000)⟩⟩, .regular ⟨.polynomial 6,[223, 218, 19, 3, 20],⟨areaIndex (2,5,7),true,(168781/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(168781/1000000)⟩, ⟨areaIndex (1,2,4),true,(19173/200000)⟩, ⟨areaIndex (4,5,7),true,(9823/31250)⟩,
   ⟨areaIndex (3,5,7),true,(61341/200000)⟩, ⟨areaIndex (2,4,5),true,(376599/1000000)⟩, ⟨areaIndex (2,3,4),true,(334119/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(154051/500000)⟩, ⟨areaIndex (0,2,4),true,(48349/125000)⟩, ⟨areaIndex (0,3,7),false,(581937/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(69401/100000)⟩, ⟨areaIndex (0,2,8),true,(100297/500000)⟩, ⟨areaIndex (0,1,8),true,(6469/31250)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[245, 214, 240, 224, 22],⟨areaIndex (0,3,5),true,(109899/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 3, 220, 4, 20],⟨areaIndex (3,4,7),true,(13363/100000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 243, 208, 248, 218, 1, 10],⟨areaIndex (2,5,8),true,(31089/200000)⟩⟩, .regular ⟨.polynomial 43,[8, 239, 217, 13, 7, 244, 167],⟨areaIndex (0,4,8),true,(46721/500000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 223, 233, 11, 30, 5, 25],⟨areaIndex (0,1,7),true,(8233/40000)⟩⟩, .regular ⟨.polynomial 36,[8, 223, 211, 10, 23, 224, 27],⟨areaIndex (3,7,8),true,(52393/500000)⟩⟩,
   .regular ⟨.polynomial 44,[252, 212, 5, 222, 251, 0, 170],⟨areaIndex (0,7,8),true,(23293/250000)⟩⟩, .regular ⟨.polynomial 38,[193, 213, 237, 223, 172, 1, 171],⟨areaIndex (1,7,8),true,(94157/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[212, 3, 237],⟨areaIndex (0,3,7),false,(290827/500000)⟩⟩, .regular ⟨.polynomial 19,[19, 5, 227],⟨areaIndex (0,2,4),true,(96759/250000)⟩⟩,
   .regular ⟨.polynomial 39,[251, 3, 4],⟨areaIndex (0,3,7),true,(145479/500000)⟩⟩, .regular ⟨.polynomial 40,[240, 3, 5],⟨areaIndex (1,3,8),true,(291943/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(291943/1000000)⟩, ⟨areaIndex (0,3,7),true,(145479/500000)⟩, ⟨areaIndex (0,2,4),true,(96759/250000)⟩,
   ⟨areaIndex (0,3,7),false,(290827/500000)⟩, ⟨areaIndex (1,7,8),true,(94157/1000000)⟩, ⟨areaIndex (0,7,8),true,(23293/250000)⟩,
   ⟨areaIndex (3,7,8),true,(52393/500000)⟩, ⟨areaIndex (0,1,7),true,(8233/40000)⟩, ⟨areaIndex (0,4,8),true,(46721/500000)⟩,
   ⟨areaIndex (2,5,8),true,(31089/200000)⟩, ⟨areaIndex (3,4,7),true,(13363/100000)⟩, ⟨areaIndex (0,3,5),true,(109899/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 22,[32, 231, 10],⟨areaIndex (2,3,4),true,(66939/200000)⟩⟩, .regular ⟨.polynomial 24,[231, 10, 30],⟨areaIndex (2,4,5),true,(376781/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(133061/200000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(623219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[220, 245, 5, 11, 262, 202],⟨areaIndex (2,3,7),true,(108153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[221, 246, 6, 12, 262, 182, 181],⟨areaIndex (2,5,7),false,(466803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[222, 6, 259, 29, 17, 248],⟨areaIndex (3,5,8),true,(54871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[10, 13, 12, 260, 259, 233, 21],⟨areaIndex (4,5,8),true,(128389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[34, 227, 13, 16, 26, 232, 230],⟨areaIndex (3,8,9),true,(61067/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 19, 240, 4, 267, 11],⟨areaIndex (0,2,7),true,(21341/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 20, 241, 5, 223, 221],⟨areaIndex (0,4,7),false,(343207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 21, 242, 6, 187, 237],⟨areaIndex (3,5,7),false,(299057/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(299057/500000)⟩, ⟨areaIndex (0,4,7),false,(343207/500000)⟩, ⟨areaIndex (0,2,7),true,(21341/125000)⟩,
   ⟨areaIndex (3,8,9),true,(61067/500000)⟩, ⟨areaIndex (4,5,8),true,(128389/1000000)⟩, ⟨areaIndex (3,5,8),true,(54871/500000)⟩,
   ⟨areaIndex (2,5,7),false,(466803/1000000)⟩, ⟨areaIndex (2,3,7),true,(108153/1000000)⟩, ⟨areaIndex (2,3,4),false,(623219/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(133061/200000)⟩, ⟨areaIndex (2,4,5),true,(376781/1000000)⟩, ⟨areaIndex (2,3,4),true,(66939/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 230, 18, 5, 33, 272, 19],⟨areaIndex (0,1,8),true,(207151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 231, 19, 6, 271, 270, 3],⟨areaIndex (0,2,8),true,(20071/100000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 18],⟨areaIndex (0,1,3),true,(694179/1000000)⟩⟩, .regular ⟨.polynomial 48,[19, 233],⟨areaIndex (1,3,5),true,(694007/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 24, 246],⟨areaIndex (0,2,4),true,(24197/62500)⟩⟩, .regular ⟨.polynomial 30,[270, 263, 8],⟨areaIndex (0,3,9),true,(154067/500000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 249, 28],⟨areaIndex (2,3,4),true,(334783/1000000)⟩⟩, .regular ⟨.polynomial 32,[249, 28, 11],⟨areaIndex (2,4,5),true,(188417/500000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 26, 238],⟨areaIndex (3,5,7),true,(38441/125000)⟩⟩, .regular ⟨.polynomial 34,[13, 240, 239],⟨areaIndex (4,5,7),true,(314389/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[199, 253, 267, 2, 16],⟨areaIndex (1,2,4),true,(48043/500000)⟩⟩, .regular ⟨.polynomial 6,[259, 254, 18, 3, 19],⟨areaIndex (2,5,7),true,(168957/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(168957/1000000)⟩, ⟨areaIndex (1,2,4),true,(48043/500000)⟩, ⟨areaIndex (4,5,7),true,(314389/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(38441/125000)⟩, ⟨areaIndex (2,4,5),true,(188417/500000)⟩, ⟨areaIndex (2,3,4),true,(334783/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(154067/500000)⟩, ⟨areaIndex (0,2,4),true,(24197/62500)⟩, ⟨areaIndex (1,3,5),true,(694007/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(694179/1000000)⟩, ⟨areaIndex (0,2,8),true,(20071/100000)⟩, ⟨areaIndex (0,1,8),true,(207151/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 8,[35, 24, 277, 8, 240],⟨areaIndex (3,5,8),true,(109743/1000000)⟩⟩, .regular ⟨.polynomial 35,[282, 251, 277, 261, 22],⟨areaIndex (0,3,5),true,(110011/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 4, 257, 5, 20],⟨areaIndex (3,4,7),true,(33527/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 280, 245, 285, 255, 1, 30],⟨areaIndex (2,5,8),true,(77783/500000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 276, 254, 14, 8, 281, 204],⟨areaIndex (0,4,8),true,(46773/500000)⟩⟩, .regular ⟨.polynomial 47,[14, 260, 270, 12, 30, 6, 25],⟨areaIndex (0,1,7),true,(10311/50000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 260, 248, 11, 5, 261, 27],⟨areaIndex (3,7,8),true,(52563/500000)⟩⟩, .regular ⟨.polynomial 44,[289, 249, 5, 259, 288, 0, 207],⟨areaIndex (0,7,8),true,(93219/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[230, 250, 16, 260, 209, 1, 208],⟨areaIndex (1,7,8),true,(94197/1000000)⟩⟩, .regular ⟨.polynomial 17,[249, 3, 274],⟨areaIndex (0,3,7),false,(581259/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 5, 264],⟨areaIndex (0,2,4),true,(48407/125000)⟩⟩, .regular ⟨.polynomial 39,[288, 3, 4],⟨areaIndex (0,3,7),true,(58269/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(58269/200000)⟩, ⟨areaIndex (0,2,4),true,(48407/125000)⟩, ⟨areaIndex (0,3,7),false,(581259/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(94197/1000000)⟩, ⟨areaIndex (0,7,8),true,(93219/1000000)⟩, ⟨areaIndex (3,7,8),true,(52563/500000)⟩,
   ⟨areaIndex (0,1,7),true,(10311/50000)⟩, ⟨areaIndex (0,4,8),true,(46773/500000)⟩, ⟨areaIndex (2,5,8),true,(77783/500000)⟩,
   ⟨areaIndex (3,4,7),true,(33527/250000)⟩, ⟨areaIndex (0,3,5),true,(110011/1000000)⟩, ⟨areaIndex (3,5,8),true,(109743/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[277, 3, 5],⟨areaIndex (1,3,8),true,(292323/1000000)⟩⟩, .regular ⟨.polynomial 22,[32, 268, 10],⟨areaIndex (2,3,4),true,(335261/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[268, 10, 30],⟨areaIndex (2,4,5),true,(75391/200000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(664739/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(124609/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[257, 282, 5, 11, 299, 239],⟨areaIndex (2,3,7),true,(541/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[258, 283, 6, 12, 299, 219, 218],⟨areaIndex (2,5,7),false,(233179/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[259, 6, 296, 30, 17, 27],⟨areaIndex (3,5,8),true,(27457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[10, 13, 12, 297, 296, 270, 22],⟨areaIndex (4,5,8),true,(128421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[34, 264, 13, 16, 27, 269, 267],⟨areaIndex (3,8,9),true,(122147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 19, 277, 4, 304, 11],⟨areaIndex (0,2,7),true,(170843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[6, 20, 278, 5, 260, 258],⟨areaIndex (0,4,7),false,(343147/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(343147/500000)⟩, ⟨areaIndex (0,2,7),true,(170843/1000000)⟩, ⟨areaIndex (3,8,9),true,(122147/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(128421/1000000)⟩, ⟨areaIndex (3,5,8),true,(27457/250000)⟩, ⟨areaIndex (2,5,7),false,(233179/500000)⟩,
   ⟨areaIndex (2,3,7),true,(541/5000)⟩, ⟨areaIndex (2,3,4),false,(124609/200000)⟩, ⟨areaIndex (2,4,5),false,(664739/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(75391/200000)⟩, ⟨areaIndex (2,3,4),true,(335261/1000000)⟩, ⟨areaIndex (1,3,8),true,(292323/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 21, 279, 6, 224, 274],⟨areaIndex (3,5,7),false,(9343/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 267, 18, 5, 34, 309, 19],⟨areaIndex (0,1,8),true,(207297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 268, 19, 6, 308, 307, 3],⟨areaIndex (0,2,8),true,(200771/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 18],⟨areaIndex (0,1,3),true,(347133/500000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 270],⟨areaIndex (1,3,5),true,(694047/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 24, 283],⟨areaIndex (0,2,4),true,(387317/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[307, 300, 8],⟨areaIndex (0,3,9),true,(308147/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 286, 28],⟨areaIndex (2,3,4),true,(83827/250000)⟩⟩,
   .regular ⟨.polynomial 32,[286, 28, 11],⟨areaIndex (2,4,5),true,(376987/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 26, 275],⟨areaIndex (3,5,7),true,(153977/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 277, 276],⟨areaIndex (4,5,7),true,(314421/1000000)⟩⟩, .regular ⟨.polynomial 46,[236, 290, 304, 2, 16],⟨areaIndex (1,2,4),true,(6013/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(6013/62500)⟩, ⟨areaIndex (4,5,7),true,(314421/1000000)⟩, ⟨areaIndex (3,5,7),true,(153977/500000)⟩,
   ⟨areaIndex (2,4,5),true,(376987/1000000)⟩, ⟨areaIndex (2,3,4),true,(83827/250000)⟩, ⟨areaIndex (0,3,9),true,(308147/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(387317/1000000)⟩, ⟨areaIndex (1,3,5),true,(694047/1000000)⟩, ⟨areaIndex (0,1,3),true,(347133/500000)⟩,
   ⟨areaIndex (0,2,8),true,(200771/1000000)⟩, ⟨areaIndex (0,1,8),true,(207297/1000000)⟩, ⟨areaIndex (3,5,7),false,(9343/15625)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 6,[296, 291, 18, 3, 19],⟨areaIndex (2,5,7),true,(8453/50000)⟩⟩, .regular ⟨.polynomial 8,[35, 24, 314, 8, 277],⟨areaIndex (3,5,8),true,(13729/125000)⟩⟩,
   .regular ⟨.polynomial 35,[319, 288, 314, 298, 22],⟨areaIndex (0,3,5),true,(13763/125000)⟩⟩, .regular ⟨.polynomial 42,[21, 4, 294, 5, 20],⟨areaIndex (3,4,7),true,(3359/25000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 317, 282, 322, 292, 1, 30],⟨areaIndex (2,5,8),true,(155703/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 313, 291, 14, 8, 318, 241],⟨areaIndex (0,4,8),true,(93621/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 297, 307, 12, 30, 6, 25],⟨areaIndex (0,1,7),true,(6451/31250)⟩⟩, .regular ⟨.polynomial 36,[9, 297, 285, 11, 5, 298, 27],⟨areaIndex (3,7,8),true,(105361/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[326, 286, 5, 296, 325, 0, 244],⟨areaIndex (0,7,8),true,(23313/250000)⟩⟩, .regular ⟨.polynomial 38,[267, 287, 16, 297, 246, 1, 245],⟨areaIndex (1,7,8),true,(94229/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[286, 3, 311],⟨areaIndex (0,3,7),false,(581047/1000000)⟩⟩, .regular ⟨.polynomial 19,[20, 5, 301],⟨areaIndex (0,2,4),true,(6053/15625)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(6053/15625)⟩, ⟨areaIndex (0,3,7),false,(581047/1000000)⟩, ⟨areaIndex (1,7,8),true,(94229/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(23313/250000)⟩, ⟨areaIndex (3,7,8),true,(105361/1000000)⟩, ⟨areaIndex (0,1,7),true,(6451/31250)⟩,
   ⟨areaIndex (0,4,8),true,(93621/1000000)⟩, ⟨areaIndex (2,5,8),true,(155703/1000000)⟩, ⟨areaIndex (3,4,7),true,(3359/25000)⟩,
   ⟨areaIndex (0,3,5),true,(13763/125000)⟩, ⟨areaIndex (3,5,8),true,(13729/125000)⟩, ⟨areaIndex (2,5,7),true,(8453/50000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 39,[325, 3, 4],⟨areaIndex (0,3,7),true,(291613/1000000)⟩⟩, .regular ⟨.polynomial 40,[314, 3, 5],⟨areaIndex (1,3,8),true,(29259/100000)⟩⟩,
   .regular ⟨.polynomial 22,[32, 305, 10],⟨areaIndex (2,3,4),true,(8389/25000)⟩⟩, .regular ⟨.polynomial 24,[305, 10, 30],⟨areaIndex (2,4,5),true,(94281/250000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(16611/25000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(155719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[294, 319, 5, 11, 336, 276],⟨areaIndex (2,3,7),true,(13529/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[295, 5, 332, 29, 16, 26],⟨areaIndex (3,5,8),true,(13737/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[9, 12, 11, 333, 332, 306, 21],⟨areaIndex (4,5,8),true,(128439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[33, 300, 12, 15, 26, 305, 303],⟨areaIndex (3,8,9),true,(61077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 18, 313, 3, 340, 10],⟨areaIndex (0,2,7),true,(170933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, false⟩,[5, 19, 314, 4, 296, 294],⟨areaIndex (0,4,7),false,(171549/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(171549/250000)⟩, ⟨areaIndex (0,2,7),true,(170933/1000000)⟩, ⟨areaIndex (3,8,9),true,(61077/500000)⟩,
   ⟨areaIndex (4,5,8),true,(128439/1000000)⟩, ⟨areaIndex (3,5,8),true,(13737/125000)⟩, ⟨areaIndex (2,3,7),true,(13529/125000)⟩,
   ⟨areaIndex (2,3,4),false,(155719/250000)⟩, ⟨areaIndex (2,4,5),false,(16611/25000)⟩, ⟨areaIndex (2,4,5),true,(94281/250000)⟩,
   ⟨areaIndex (2,3,4),true,(8389/25000)⟩, ⟨areaIndex (1,3,8),true,(29259/100000)⟩, ⟨areaIndex (0,3,7),true,(291613/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 20, 315, 5, 260, 310],⟨areaIndex (3,5,7),false,(597817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[0, 303, 17, 5, 343, 342, 2],⟨areaIndex (0,2,8),true,(200821/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 304],⟨areaIndex (1,3,5),true,(694079/1000000)⟩⟩, .regular ⟨.polynomial 30,[340, 333, 5],⟨areaIndex (0,3,9),true,(154077/500000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 319, 24],⟨areaIndex (2,3,4),true,(41949/125000)⟩⟩, .regular ⟨.polynomial 32,[319, 24, 8],⟨areaIndex (2,4,5),true,(188571/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 22, 308],⟨areaIndex (3,5,7),true,(308257/1000000)⟩⟩, .regular ⟨.polynomial 8,[28, 17, 344, 4, 307],⟨areaIndex (3,5,8),true,(1099/10000)⟩⟩,
   .regular ⟨.polynomial 35,[349, 318, 344, 328, 15],⟨areaIndex (0,3,5),true,(55077/500000)⟩⟩, .regular ⟨.polynomial 43,[4, 341, 319, 7, 3, 346, 269],⟨areaIndex (0,4,8),true,(11709/125000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 324, 312, 5, 2, 325, 17],⟨areaIndex (3,7,8),true,(211/2000)⟩⟩, .regular ⟨.polynomial 44,[353, 313, 2, 323, 352, 0, 271],⟨areaIndex (0,7,8),true,(11659/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(11659/125000)⟩, ⟨areaIndex (3,7,8),true,(211/2000)⟩, ⟨areaIndex (0,4,8),true,(11709/125000)⟩,
   ⟨areaIndex (0,3,5),true,(55077/500000)⟩, ⟨areaIndex (3,5,8),true,(1099/10000)⟩, ⟨areaIndex (3,5,7),true,(308257/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(188571/500000)⟩, ⟨areaIndex (2,3,4),true,(41949/125000)⟩, ⟨areaIndex (0,3,9),true,(154077/500000)⟩,
   ⟨areaIndex (1,3,5),true,(694079/1000000)⟩, ⟨areaIndex (0,2,8),true,(200821/1000000)⟩, ⟨areaIndex (3,5,7),false,(597817/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[12, 315, 0, 2, 8, 320, 318],⟨areaIndex (3,8,9),true,(122159/1000000)⟩⟩, .regular ⟨.polynomial 30,[350, 343, 0],⟨areaIndex (0,3,9),true,(308159/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(308159/1000000)⟩, ⟨areaIndex (3,8,9),true,(122159/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(308159/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmpStage1
