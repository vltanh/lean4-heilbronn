module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((48571/125000),(168467/200000)), ((152101/1000000),(589857/1000000)), ((93/250),(880671/1000000)), ((88717/200000),(907/1000)), ((152101/1000000),(880671/1000000)), ((546233/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((33143/100000),(880671/1000000)), ((127643/1000000),(151853/250000)), ((152101/1000000),(787671/1000000)), ((137539/500000),(50017/62500)), ((71/100),(1)), ((127643/1000000),(598841/1000000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(122359049/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(827448393/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(42409364283/62500000000)⟩, ⟨areaIndex (1,3,5),false,(985854607/1000000000)⟩, ⟨areaIndex (1,3,4),false,(847899/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(779357/1000000)⟩, ⟨areaIndex (0,3,4),false,(603063859283/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(179856718043/200000000000)⟩, ⟨areaIndex (0,1,4),false,(83481981069/100000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 1 2 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 1 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 2 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 0 2 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 0 2 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 2 4 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 8 0 1 3 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 7 0 1 2 3

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 8 0 1 2 3

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 7 0 1 2 3

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 7 0 1 3 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 7 0 2 3 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,2,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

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

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,1,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,8,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (4,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 3 1 2 4 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 3 0 2 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 4 3 5 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 7 1 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 8 0 2 3 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,3,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,3,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,2,9) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,3,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (3,5,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 0 8 2 3 4 5

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 1 7 0 2 3 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (1,8,9) 7

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 62, 38],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 56, 38],⟨areaIndex (0,1,8),false,(508479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 60, 57],⟨areaIndex (2,3,8),false,(178321/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 33, 28],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 32, 65, 44, 12],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[36, 31, 35, 32, 7],⟨areaIndex (2,5,7),true,(109359/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 44, 62, 1, 17],⟨areaIndex (2,3,7),true,(106721/1000000)⟩⟩, .regular ⟨.polynomial 7,[71, 35, 61, 2, 16],⟨areaIndex (1,3,9),true,(104489/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 45, 63, 47, 19],⟨areaIndex (3,5,8),true,(25693/250000)⟩⟩, .regular ⟨.polynomial 9,[64, 42, 54, 46, 7],⟨areaIndex (3,8,9),true,(102057/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 66, 4, 74, 52, 67, 19],⟨areaIndex (1,5,7),true,(24573/200000)⟩⟩, .regular ⟨.polynomial 11,[0, 66, 24, 75, 46, 68, 10],⟨areaIndex (1,5,8),true,(121843/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(121843/1000000)⟩, ⟨areaIndex (1,5,7),true,(24573/200000)⟩, ⟨areaIndex (3,8,9),true,(102057/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(25693/250000)⟩, ⟨areaIndex (1,3,9),true,(104489/1000000)⟩, ⟨areaIndex (2,3,7),true,(106721/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(109359/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩,
   ⟨areaIndex (2,3,8),false,(178321/250000)⟩, ⟨areaIndex (0,1,8),false,(508479/1000000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 67, 25, 73, 36, 69, 11],⟨areaIndex (2,5,8),true,(60017/500000)⟩⟩, .regular ⟨.polynomial 13,[45, 59, 39, 67, 6, 63, 21],⟨areaIndex (3,4,7),true,(58839/500000)⟩⟩,
   .regular ⟨.polynomial 14,[74, 52, 40, 78, 66, 9, 19],⟨areaIndex (0,2,7),true,(141423/1000000)⟩⟩, .regular ⟨.polynomial 15,[74, 52, 2, 79, 63, 10, 19],⟨areaIndex (0,2,8),true,(60383/500000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 54, 32, 11, 42, 55, 21],⟨areaIndex (2,5,7),true,(141423/1000000)⟩⟩, .regular ⟨.polynomial 17,[81, 41, 55, 1, 73, 58, 14],⟨areaIndex (0,1,7),true,(8913/62500)⟩⟩,
   .regular ⟨.polynomial 18,[83, 4, 13, 70, 82, 44, 27],⟨areaIndex (1,4,7),true,(116659/1000000)⟩⟩, .regular ⟨.polynomial 19,[84, 40, 14, 70, 80, 55, 30],⟨areaIndex (2,4,8),true,(18853/200000)⟩⟩,
   .regular ⟨.polynomial 20,[85, 39, 15, 69, 84, 3, 29],⟨areaIndex (1,5,7),true,(148899/1000000)⟩⟩, .regular ⟨.polynomial 21,[85, 34, 58, 70, 76, 0, 17],⟨areaIndex (0,1,8),true,(133867/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[83, 35, 51, 71, 77, 5, 18],⟨areaIndex (0,2,8),true,(5319/40000)⟩⟩, .regular ⟨.polynomial 23,[34, 5, 61],⟨areaIndex (0,3,7),false,(644871/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(644871/1000000)⟩, ⟨areaIndex (0,2,8),true,(5319/40000)⟩, ⟨areaIndex (0,1,8),true,(133867/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(148899/1000000)⟩, ⟨areaIndex (2,4,8),true,(18853/200000)⟩, ⟨areaIndex (1,4,7),true,(116659/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(8913/62500)⟩, ⟨areaIndex (2,5,7),true,(141423/1000000)⟩, ⟨areaIndex (0,2,8),true,(60383/500000)⟩,
   ⟨areaIndex (0,2,7),true,(141423/1000000)⟩, ⟨areaIndex (3,4,7),true,(58839/500000)⟩, ⟨areaIndex (2,5,8),true,(60017/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2, 75, 60],⟨areaIndex (0,1,4),true,(319867/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 76, 5],⟨areaIndex (0,2,4),true,(4003/12500)⟩⟩,
   .regular ⟨.polynomial 26,[81, 71, 16],⟨areaIndex (0,3,9),true,(288057/1000000)⟩⟩, .regular ⟨.polynomial 27,[65, 8, 13],⟨areaIndex (1,3,4),true,(327337/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[64, 16, 43],⟨areaIndex (1,4,5),true,(307843/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 55, 15],⟨areaIndex (2,3,4),true,(317399/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 54, 48],⟨areaIndex (2,3,8),true,(292721/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 18, 46],⟨areaIndex (2,4,5),true,(307299/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 50, 45],⟨areaIndex (3,5,7),true,(72193/250000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 34,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (2,4,5),false,(682601/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(682601/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (3,5,7),true,(72193/250000)⟩, ⟨areaIndex (2,4,5),true,(307299/1000000)⟩, ⟨areaIndex (2,3,8),true,(292721/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(317399/1000000)⟩, ⟨areaIndex (1,4,5),true,(307843/1000000)⟩, ⟨areaIndex (1,3,4),true,(327337/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(288057/1000000)⟩, ⟨areaIndex (0,2,4),true,(4003/12500)⟩, ⟨areaIndex (0,1,4),true,(319867/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[4],⟨areaIndex (2,3,4),false,(692701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[48, 75, 93, 19, 47, 44],⟨areaIndex (0,4,7),false,(354553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[48, 74, 89, 16, 23, 80, 64],⟨areaIndex (2,7,8),true,(49197/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[49, 75, 90, 17, 12, 31, 59],⟨areaIndex (3,8,9),true,(116009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[49, 9, 95, 17, 51, 35],⟨areaIndex (1,3,8),false,(648323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[17, 59, 88, 96, 106, 36, 83],⟨areaIndex (1,2,8),true,(94797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[18, 60, 89, 97, 95, 64, 58],⟨areaIndex (4,5,8),true,(119823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[49, 3, 88, 98, 51, 43],⟨areaIndex (2,8,9),false,(73347/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[6, 58, 91, 95, 17, 64, 61],⟨areaIndex (3,8,9),true,(118581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 63, 80, 83, 85, 73, 68],⟨areaIndex (2,7,9),true,(119681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[49, 58, 80, 81, 18, 67, 66],⟨areaIndex (3,4,7),true,(125117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 0, 73, 40, 112, 111, 22],⟨areaIndex (0,1,7),true,(652/3125)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(652/3125)⟩, ⟨areaIndex (3,4,7),true,(125117/1000000)⟩, ⟨areaIndex (2,7,9),true,(119681/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(118581/1000000)⟩, ⟨areaIndex (2,8,9),false,(73347/125000)⟩, ⟨areaIndex (4,5,8),true,(119823/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94797/1000000)⟩, ⟨areaIndex (1,3,8),false,(648323/1000000)⟩, ⟨areaIndex (3,8,9),true,(116009/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(49197/500000)⟩, ⟨areaIndex (0,4,7),false,(354553/500000)⟩, ⟨areaIndex (2,3,4),false,(692701/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 1, 74, 41, 109, 22],⟨areaIndex (0,2,7),true,(8907/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 2, 75, 42, 15, 88, 20],⟨areaIndex (1,5,7),true,(215657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[13, 3, 76, 43, 8, 87, 86],⟨areaIndex (1,7,8),true,(14787/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 4, 77, 44, 16, 73],⟨areaIndex (3,5,7),false,(157791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 64, 6, 13, 22, 73, 72],⟨areaIndex (3,4,7),true,(25713/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 66, 71, 44, 117, 116, 5],⟨areaIndex (0,1,8),true,(40077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 67, 72, 45, 115, 113, 5],⟨areaIndex (0,2,8),true,(189617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 68, 73, 46, 50, 21, 97],⟨areaIndex (1,2,8),true,(3021/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 69, 74, 47, 87, 39],⟨areaIndex (2,5,8),true,(62643/500000)⟩⟩, .regular ⟨.polynomial 36,[104, 6],⟨areaIndex (0,1,3),true,(359073/500000)⟩⟩,
   .regular ⟨.polynomial 37,[105, 19],⟨areaIndex (0,2,3),true,(174561/250000)⟩⟩, .regular ⟨.polynomial 38,[8, 72],⟨areaIndex (1,3,5),true,(359073/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(359073/500000)⟩, ⟨areaIndex (0,2,3),true,(174561/250000)⟩, ⟨areaIndex (0,1,3),true,(359073/500000)⟩,
   ⟨areaIndex (2,5,8),true,(62643/500000)⟩, ⟨areaIndex (1,2,8),true,(3021/31250)⟩, ⟨areaIndex (0,2,8),true,(189617/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(40077/200000)⟩, ⟨areaIndex (3,4,7),true,(25713/200000)⟩, ⟨areaIndex (3,5,7),false,(157791/250000)⟩,
   ⟨areaIndex (1,7,8),true,(14787/125000)⟩, ⟨areaIndex (1,5,7),true,(215657/1000000)⟩, ⟨areaIndex (0,2,7),true,(8907/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[21, 73],⟨areaIndex (2,3,5),true,(174561/250000)⟩⟩, .regular ⟨.polynomial 0,[72, 13, 99],⟨areaIndex (0,3,7),false,(578839/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[73, 8, 117],⟨areaIndex (1,3,8),false,(293547/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 114, 99],⟨areaIndex (0,1,4),true,(77277/200000)⟩⟩,
   .regular ⟨.polynomial 41,[119, 109, 19],⟨areaIndex (0,3,9),true,(304581/1000000)⟩⟩, .regular ⟨.polynomial 42,[103, 14, 83],⟨areaIndex (1,3,8),true,(38037/125000)⟩⟩,
   .regular ⟨.polynomial 43,[59, 92, 13],⟨areaIndex (2,3,4),true,(164143/500000)⟩⟩, .regular ⟨.polynomial 44,[47, 10, 24],⟨areaIndex (2,4,5),true,(169687/500000)⟩⟩,
   .regular ⟨.polynomial 45,[29, 22, 80],⟨areaIndex (2,8,9),true,(12443/40000)⟩⟩, .regular ⟨.polynomial 46,[26, 83, 82],⟨areaIndex (4,5,7),true,(305823/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[135, 98, 11, 110, 78],⟨areaIndex (1,2,3),true,(106031/1000000)⟩⟩, .regular ⟨.polynomial 5,[10, 97, 64, 3, 34],⟨areaIndex (2,5,7),true,(146029/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(146029/1000000)⟩, ⟨areaIndex (1,2,3),true,(106031/1000000)⟩, ⟨areaIndex (4,5,7),true,(305823/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(12443/40000)⟩, ⟨areaIndex (2,4,5),true,(169687/500000)⟩, ⟨areaIndex (2,3,4),true,(164143/500000)⟩,
   ⟨areaIndex (1,3,8),true,(38037/125000)⟩, ⟨areaIndex (0,3,9),true,(304581/1000000)⟩, ⟨areaIndex (0,1,4),true,(77277/200000)⟩,
   ⟨areaIndex (1,3,8),false,(293547/500000)⟩, ⟨areaIndex (0,3,7),false,(578839/1000000)⟩, ⟨areaIndex (2,3,5),true,(174561/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[13, 110, 128, 1, 83],⟨areaIndex (2,3,7),true,(2147/20000)⟩⟩, .regular ⟨.polynomial 8,[130, 7, 128, 13, 84],⟨areaIndex (3,5,8),true,(53997/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 96, 131, 7, 39],⟨areaIndex (0,3,4),true,(13157/125000)⟩⟩, .regular ⟨.polynomial 48,[134, 97, 128, 14, 39],⟨areaIndex (0,3,5),true,(107801/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[120, 131, 112, 17, 20, 1, 87],⟨areaIndex (2,4,8),true,(95131/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 132, 90, 19, 26, 1, 15],⟨areaIndex (1,5,8),true,(172061/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[6, 133, 91, 19, 39, 2, 16],⟨areaIndex (2,5,8),true,(15397/100000)⟩⟩, .regular ⟨.polynomial 50,[40, 21, 126, 8, 24, 117, 16],⟨areaIndex (0,2,7),true,(16719/100000)⟩⟩,
   .regular ⟨.polynomial 51,[47, 3, 93, 13, 6, 106, 44],⟨areaIndex (3,7,8),true,(19937/200000)⟩⟩, .regular ⟨.polynomial 52,[10, 11, 21, 107, 47, 28, 46],⟨areaIndex (1,4,7),true,(7771/62500)⟩⟩,
   .regular ⟨.polynomial 53,[23, 95, 6, 43, 141, 1, 47],⟨areaIndex (0,7,8),true,(9351/100000)⟩⟩, .regular ⟨.polynomial 25,[28, 134, 6],⟨areaIndex (0,2,4),true,(94437/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(94437/250000)⟩, ⟨areaIndex (0,7,8),true,(9351/100000)⟩, ⟨areaIndex (1,4,7),true,(7771/62500)⟩,
   ⟨areaIndex (3,7,8),true,(19937/200000)⟩, ⟨areaIndex (0,2,7),true,(16719/100000)⟩, ⟨areaIndex (2,5,8),true,(15397/100000)⟩,
   ⟨areaIndex (1,5,8),true,(172061/1000000)⟩, ⟨areaIndex (2,4,8),true,(95131/1000000)⟩, ⟨areaIndex (0,3,5),true,(107801/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(13157/125000)⟩, ⟨areaIndex (3,5,8),true,(53997/500000)⟩, ⟨areaIndex (2,3,7),true,(2147/20000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[139, 1, 3],⟨areaIndex (0,3,7),true,(57239/200000)⟩⟩, .regular ⟨.polynomial 55,[123, 34, 4],⟨areaIndex (1,3,8),true,(310981/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[122, 8, 43],⟨areaIndex (1,4,5),true,(96221/250000)⟩⟩, .regular ⟨.polynomial 29,[14, 113, 34],⟨areaIndex (2,3,4),true,(65783/200000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 49, 7],⟨areaIndex (2,3,8),true,(305429/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 10, 46],⟨areaIndex (2,4,5),true,(92231/250000)⟩⟩,
   .regular ⟨.polynomial 33,[19],⟨areaIndex (1,2,5),true,(106031/1000000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,5),false,(134217/200000)⟩⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,4),false,(157769/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[104, 131, 8, 45, 104],⟨areaIndex (0,1,7),false,(125321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[105, 132, 9, 46, 104, 101],⟨areaIndex (0,4,7),false,(345863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[106, 133, 10, 47, 36, 24],⟨areaIndex (2,3,7),true,(13527/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(13527/125000)⟩, ⟨areaIndex (0,4,7),false,(345863/500000)⟩, ⟨areaIndex (0,1,7),false,(125321/250000)⟩,
   ⟨areaIndex (2,3,4),false,(157769/250000)⟩, ⟨areaIndex (2,4,5),false,(134217/200000)⟩, ⟨areaIndex (1,2,5),true,(106031/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(92231/250000)⟩, ⟨areaIndex (2,3,8),true,(305429/1000000)⟩, ⟨areaIndex (2,3,4),true,(65783/200000)⟩,
   ⟨areaIndex (1,4,5),true,(96221/250000)⟩, ⟨areaIndex (1,3,8),true,(310981/1000000)⟩, ⟨areaIndex (0,3,7),true,(57239/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[107, 134, 11, 48, 155, 5, 61],⟨areaIndex (2,5,7),false,(94419/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[108, 11, 152, 43, 162, 106],⟨areaIndex (0,2,8),false,(119213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[109, 12, 153, 44, 22, 38],⟨areaIndex (3,5,8),true,(14241/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[109, 135, 150, 45, 19, 141, 125],⟨areaIndex (2,7,8),true,(6329/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[109, 11, 155, 45, 108, 100],⟨areaIndex (2,8,9),false,(579097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[39, 20, 18, 156, 154, 123, 31],⟨areaIndex (4,5,8),true,(127193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[7, 116, 19, 153, 37, 122, 119],⟨areaIndex (3,8,9),true,(60723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[40, 22, 52, 141, 143, 131, 34],⟨areaIndex (2,7,9),true,(15943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 51, 130, 8, 169, 46, 40],⟨areaIndex (0,1,7),true,(47087/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[12, 52, 131, 9, 46, 21],⟨areaIndex (0,2,7),true,(83837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[13, 53, 132, 10, 15, 46, 19],⟨areaIndex (1,5,7),true,(122027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 54, 133, 11, 51, 21, 143],⟨areaIndex (1,7,8),true,(125871/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(125871/1000000)⟩, ⟨areaIndex (1,5,7),true,(122027/500000)⟩, ⟨areaIndex (0,2,7),true,(83837/500000)⟩,
   ⟨areaIndex (0,1,7),true,(47087/200000)⟩, ⟨areaIndex (2,7,9),true,(15943/125000)⟩, ⟨areaIndex (3,8,9),true,(60723/500000)⟩,
   ⟨areaIndex (4,5,8),true,(127193/1000000)⟩, ⟨areaIndex (2,8,9),false,(579097/1000000)⟩, ⟨areaIndex (2,7,8),true,(6329/62500)⟩,
   ⟨areaIndex (3,5,8),true,(14241/125000)⟩, ⟨areaIndex (0,2,8),false,(119213/250000)⟩, ⟨areaIndex (2,5,7),false,(94419/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[15, 55, 134, 12, 73, 130],⟨areaIndex (3,5,7),false,(30093/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 121, 5, 9, 21, 130, 129],⟨areaIndex (3,4,7),true,(65443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 123, 29, 11, 52, 173, 5],⟨areaIndex (0,1,8),true,(2707/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 124, 30, 12, 52, 170, 5],⟨areaIndex (0,2,8),true,(100329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 125, 31, 13, 41, 21, 154],⟨areaIndex (1,2,8),true,(97171/1000000)⟩⟩, .regular ⟨.polynomial 36,[30, 5],⟨areaIndex (0,1,3),true,(726231/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 14],⟨areaIndex (0,2,3),true,(87703/125000)⟩⟩, .regular ⟨.polynomial 38,[7, 128],⟨areaIndex (1,3,5),true,(725721/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 129],⟨areaIndex (2,3,5),true,(350557/500000)⟩⟩, .regular ⟨.polynomial 0,[128, 12, 155],⟨areaIndex (0,3,7),false,(138011/250000)⟩⟩,
   .regular ⟨.polynomial 1,[129, 7, 173],⟨areaIndex (1,3,8),false,(570919/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 170, 155],⟨areaIndex (0,1,4),true,(1258/3125)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(1258/3125)⟩, ⟨areaIndex (1,3,8),false,(570919/1000000)⟩, ⟨areaIndex (0,3,7),false,(138011/250000)⟩,
   ⟨areaIndex (2,3,5),true,(350557/500000)⟩, ⟨areaIndex (1,3,5),true,(725721/1000000)⟩, ⟨areaIndex (0,2,3),true,(87703/125000)⟩,
   ⟨areaIndex (0,1,3),true,(726231/1000000)⟩, ⟨areaIndex (1,2,8),true,(97171/1000000)⟩, ⟨areaIndex (0,2,8),true,(100329/500000)⟩,
   ⟨areaIndex (0,1,8),true,(2707/12500)⟩, ⟨areaIndex (3,4,7),true,(65443/500000)⟩, ⟨areaIndex (3,5,7),false,(30093/50000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 56,[14, 166, 16],⟨areaIndex (0,2,9),true,(194109/500000)⟩⟩, .regular ⟨.polynomial 41,[176, 166, 18],⟨areaIndex (0,3,9),true,(153723/500000)⟩⟩,
   .regular ⟨.polynomial 42,[160, 14, 41],⟨areaIndex (1,3,8),true,(79639/250000)⟩⟩, .regular ⟨.polynomial 43,[27, 149, 13],⟨areaIndex (2,3,4),true,(166051/500000)⟩⟩,
   .regular ⟨.polynomial 57,[28, 24, 43],⟨areaIndex (2,3,8),true,(61833/200000)⟩⟩, .regular ⟨.polynomial 44,[48, 46, 23],⟨areaIndex (2,4,5),true,(188147/500000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 22, 138],⟨areaIndex (2,8,9),true,(20113/62500)⟩⟩, .regular ⟨.polynomial 58,[28, 46, 140],⟨areaIndex (3,5,7),true,(306613/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[26, 142, 141],⟨areaIndex (4,5,7),true,(313193/1000000)⟩⟩, .regular ⟨.polynomial 59,[194, 47, 9, 171, 35],⟨areaIndex (1,2,4),true,(97751/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[195, 158, 15, 170, 138],⟨areaIndex (1,2,3),true,(26621/250000)⟩⟩, .regular ⟨.polynomial 5,[14, 157, 35, 5, 38],⟨areaIndex (2,5,7),true,(167847/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(167847/1000000)⟩, ⟨areaIndex (1,2,3),true,(26621/250000)⟩, ⟨areaIndex (1,2,4),true,(97751/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(313193/1000000)⟩, ⟨areaIndex (3,5,7),true,(306613/1000000)⟩, ⟨areaIndex (2,8,9),true,(20113/62500)⟩,
   ⟨areaIndex (2,4,5),true,(188147/500000)⟩, ⟨areaIndex (2,3,8),true,(61833/200000)⟩, ⟨areaIndex (2,3,4),true,(166051/500000)⟩,
   ⟨areaIndex (1,3,8),true,(79639/250000)⟩, ⟨areaIndex (0,3,9),true,(153723/500000)⟩, ⟨areaIndex (0,2,9),true,(194109/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[17, 170, 47, 1, 143],⟨areaIndex (2,3,7),true,(1359/12500)⟩⟩, .regular ⟨.polynomial 7,[19, 161, 11, 2, 142],⟨areaIndex (1,3,9),true,(27877/250000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 11, 189, 18, 145],⟨areaIndex (3,5,8),true,(14457/125000)⟩⟩, .regular ⟨.polynomial 47,[20, 157, 59, 11, 100],⟨areaIndex (0,3,4),true,(111413/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[195, 158, 189, 19, 44],⟨areaIndex (0,3,5),true,(110049/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 8, 163, 9, 40],⟨areaIndex (3,4,7),true,(132527/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[193, 11, 183, 13, 40],⟨areaIndex (3,8,9),true,(61529/500000)⟩⟩, .regular ⟨.polynomial 49,[9, 194, 175, 24, 26, 3, 150],⟨areaIndex (2,4,8),true,(96729/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[33, 195, 153, 26, 32, 3, 22],⟨areaIndex (1,5,8),true,(188551/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 196, 154, 26, 41, 4, 23],⟨areaIndex (2,5,8),true,(83331/500000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 190, 164, 30, 16, 197, 107],⟨areaIndex (0,4,8),true,(9321/100000)⟩⟩, .regular ⟨.polynomial 50,[43, 29, 60, 12, 31, 181, 24],⟨areaIndex (0,2,7),true,(89469/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(89469/500000)⟩, ⟨areaIndex (0,4,8),true,(9321/100000)⟩, ⟨areaIndex (2,5,8),true,(83331/500000)⟩,
   ⟨areaIndex (1,5,8),true,(188551/1000000)⟩, ⟨areaIndex (2,4,8),true,(96729/1000000)⟩, ⟨areaIndex (3,8,9),true,(61529/500000)⟩,
   ⟨areaIndex (3,4,7),true,(132527/1000000)⟩, ⟨areaIndex (0,3,5),true,(110049/1000000)⟩, ⟨areaIndex (0,3,4),true,(111413/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(14457/125000)⟩, ⟨areaIndex (1,3,9),true,(27877/250000)⟩, ⟨areaIndex (2,3,7),true,(1359/12500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 63,[172, 39, 22, 186, 23, 182, 153],⟨areaIndex (1,7,9),true,(9629/100000)⟩⟩, .regular ⟨.polynomial 51,[17, 5, 158, 21, 10, 171, 53],⟨areaIndex (3,7,8),true,(21249/200000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 17, 30, 172, 55, 8, 111],⟨areaIndex (1,4,7),true,(63337/500000)⟩⟩, .regular ⟨.polynomial 53,[32, 160, 10, 47, 206, 1, 112],⟨areaIndex (0,7,8),true,(47561/500000)⟩⟩,
   .regular ⟨.polynomial 24,[37, 5, 184],⟨areaIndex (0,1,4),true,(40277/100000)⟩⟩, .regular ⟨.polynomial 54,[204, 1, 3],⟨areaIndex (0,3,7),true,(294367/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[205, 195, 11],⟨areaIndex (0,3,9),true,(154529/500000)⟩⟩, .regular ⟨.polynomial 55,[189, 43, 5],⟨areaIndex (1,3,8),true,(81279/250000)⟩⟩,
   .regular ⟨.polynomial 28,[188, 11, 50],⟨areaIndex (1,4,5),true,(51093/125000)⟩⟩, .regular ⟨.polynomial 29,[20, 179, 15],⟨areaIndex (2,3,4),true,(334247/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 12, 52],⟨areaIndex (2,4,5),true,(48823/125000)⟩⟩, .regular ⟨.polynomial 33,[24],⟨areaIndex (1,2,5),true,(26621/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(26621/250000)⟩, ⟨areaIndex (2,4,5),true,(48823/125000)⟩, ⟨areaIndex (2,3,4),true,(334247/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(51093/125000)⟩, ⟨areaIndex (1,3,8),true,(81279/250000)⟩, ⟨areaIndex (0,3,9),true,(154529/500000)⟩,
   ⟨areaIndex (0,3,7),true,(294367/1000000)⟩, ⟨areaIndex (0,1,4),true,(40277/100000)⟩, ⟨areaIndex (0,7,8),true,(47561/500000)⟩,
   ⟨areaIndex (1,4,7),true,(63337/500000)⟩, ⟨areaIndex (3,7,8),true,(21249/200000)⟩, ⟨areaIndex (1,7,9),true,(9629/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(665753/1000000)⟩⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,4),false,(76177/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[169, 196, 8, 53, 169],⟨areaIndex (0,1,7),false,(61639/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[170, 197, 9, 54, 44, 28],⟨areaIndex (2,3,7),true,(109709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[171, 198, 10, 55, 219, 4, 125],⟨areaIndex (2,5,7),false,(231271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[172, 9, 216, 50, 172],⟨areaIndex (0,1,8),false,(462363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[173, 10, 217, 51, 25, 46],⟨areaIndex (3,5,8),true,(117289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[174, 11, 218, 52, 12, 29],⟨areaIndex (3,8,9),true,(125897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[174, 200, 21, 53, 20, 206, 190],⟨areaIndex (2,7,8),true,(102573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[47, 19, 17, 220, 218, 187, 36],⟨areaIndex (4,5,8),true,(65047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[47, 20, 58, 204, 206, 194, 39],⟨areaIndex (2,7,9),true,(130271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 29, 193, 7, 232, 53, 18],⟨areaIndex (0,1,7),true,(1227/5000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1227/5000)⟩, ⟨areaIndex (2,7,9),true,(130271/1000000)⟩, ⟨areaIndex (4,5,8),true,(65047/500000)⟩,
   ⟨areaIndex (2,7,8),true,(102573/1000000)⟩, ⟨areaIndex (3,8,9),true,(125897/1000000)⟩, ⟨areaIndex (3,5,8),true,(117289/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(462363/1000000)⟩, ⟨areaIndex (2,5,7),false,(231271/500000)⟩, ⟨areaIndex (2,3,7),true,(109709/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(61639/125000)⟩, ⟨areaIndex (2,3,4),false,(76177/125000)⟩, ⟨areaIndex (2,4,5),false,(665753/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 30, 194, 8, 12, 52, 15],⟨areaIndex (1,5,7),true,(63849/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 31, 195, 9, 56, 17, 205],⟨areaIndex (1,7,8),true,(129329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 32, 196, 10, 135, 192],⟨areaIndex (3,5,7),false,(147141/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 184, 25, 8, 57, 234, 3],⟨areaIndex (0,1,8),true,(55857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 185, 26, 9, 57, 231, 28],⟨areaIndex (0,2,8),true,(41259/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 186, 27, 10, 42, 17, 215],⟨areaIndex (1,2,8),true,(24391/250000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 4],⟨areaIndex (0,1,3),true,(731301/1000000)⟩⟩, .regular ⟨.polynomial 37,[27, 10],⟨areaIndex (0,2,3),true,(140909/200000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 189],⟨areaIndex (1,3,5),true,(729179/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 190],⟨areaIndex (2,3,5),true,(702423/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[189, 10, 216],⟨areaIndex (0,3,7),false,(542079/1000000)⟩⟩, .regular ⟨.polynomial 1,[190, 7, 234],⟨areaIndex (1,3,8),false,(564051/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(564051/1000000)⟩, ⟨areaIndex (0,3,7),false,(542079/1000000)⟩, ⟨areaIndex (2,3,5),true,(702423/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(729179/1000000)⟩, ⟨areaIndex (0,2,3),true,(140909/200000)⟩, ⟨areaIndex (0,1,3),true,(731301/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(24391/250000)⟩, ⟨areaIndex (0,2,8),true,(41259/200000)⟩, ⟨areaIndex (0,1,8),true,(55857/250000)⟩,
   ⟨areaIndex (3,5,7),false,(147141/250000)⟩, ⟨areaIndex (1,7,8),true,(129329/1000000)⟩, ⟨areaIndex (1,5,7),true,(63849/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[8, 37, 216],⟨areaIndex (0,1,4),true,(204819/500000)⟩⟩, .regular ⟨.polynomial 41,[236, 226, 17],⟨areaIndex (0,3,9),true,(311897/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[220, 12, 36],⟨areaIndex (1,3,8),true,(164287/500000)⟩⟩, .regular ⟨.polynomial 64,[13, 38, 195],⟨areaIndex (1,8,9),true,(318619/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 210, 46],⟨areaIndex (2,3,4),true,(83809/250000)⟩⟩, .regular ⟨.polynomial 44,[45, 43, 19],⟨areaIndex (2,4,5),true,(78697/200000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 19, 198],⟨areaIndex (2,8,9),true,(81461/250000)⟩⟩, .regular ⟨.polynomial 58,[24, 41, 200],⟨areaIndex (3,5,7),true,(158267/500000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 202, 201],⟨areaIndex (4,5,7),true,(158047/500000)⟩⟩, .regular ⟨.polynomial 59,[254, 42, 8, 231, 30],⟨areaIndex (1,2,4),true,(101147/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[255, 218, 14, 230, 198],⟨areaIndex (1,2,3),true,(171/1600)⟩⟩, .regular ⟨.polynomial 5,[13, 217, 31, 5, 33],⟨areaIndex (2,5,7),true,(178029/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(178029/1000000)⟩, ⟨areaIndex (1,2,3),true,(171/1600)⟩, ⟨areaIndex (1,2,4),true,(101147/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(158047/500000)⟩, ⟨areaIndex (3,5,7),true,(158267/500000)⟩, ⟨areaIndex (2,8,9),true,(81461/250000)⟩,
   ⟨areaIndex (2,4,5),true,(78697/200000)⟩, ⟨areaIndex (2,3,4),true,(83809/250000)⟩, ⟨areaIndex (1,8,9),true,(318619/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(164287/500000)⟩, ⟨areaIndex (0,3,9),true,(311897/1000000)⟩, ⟨areaIndex (0,1,4),true,(204819/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 6,[16, 230, 42, 1, 203],⟨areaIndex (2,3,7),true,(27537/250000)⟩⟩, .regular ⟨.polynomial 7,[18, 221, 11, 2, 202],⟨areaIndex (1,3,9),true,(22539/200000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 11, 249, 17, 205],⟨areaIndex (3,5,8),true,(59043/500000)⟩⟩, .regular ⟨.polynomial 47,[19, 217, 58, 10, 160],⟨areaIndex (0,3,4),true,(28229/250000)⟩⟩,
   .regular ⟨.polynomial 48,[255, 218, 249, 18, 39],⟨areaIndex (0,3,5),true,(111113/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 8, 223, 9, 36],⟨areaIndex (3,4,7),true,(34729/250000)⟩⟩,
   .regular ⟨.polynomial 9,[253, 14, 243, 15, 36],⟨areaIndex (3,8,9),true,(2034/15625)⟩⟩, .regular ⟨.polynomial 49,[9, 254, 235, 23, 25, 3, 210],⟨areaIndex (2,4,8),true,(24403/250000)⟩⟩,
   .regular ⟨.polynomial 11,[31, 255, 213, 25, 30, 3, 21],⟨areaIndex (1,5,8),true,(48947/250000)⟩⟩, .regular ⟨.polynomial 12,[9, 256, 214, 25, 36, 4, 22],⟨areaIndex (2,5,8),true,(4311/25000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 250, 224, 29, 16, 257, 167],⟨areaIndex (0,4,8),true,(1498/15625)⟩⟩, .regular ⟨.polynomial 50,[38, 28, 55, 12, 30, 241, 23],⟨areaIndex (0,2,7),true,(2891/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(2891/15625)⟩, ⟨areaIndex (0,4,8),true,(1498/15625)⟩, ⟨areaIndex (2,5,8),true,(4311/25000)⟩,
   ⟨areaIndex (1,5,8),true,(48947/250000)⟩, ⟨areaIndex (2,4,8),true,(24403/250000)⟩, ⟨areaIndex (3,8,9),true,(2034/15625)⟩,
   ⟨areaIndex (3,4,7),true,(34729/250000)⟩, ⟨areaIndex (0,3,5),true,(111113/1000000)⟩, ⟨areaIndex (0,3,4),true,(28229/250000)⟩,
   ⟨areaIndex (3,5,8),true,(59043/500000)⟩, ⟨areaIndex (1,3,9),true,(22539/200000)⟩, ⟨areaIndex (2,3,7),true,(27537/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[16, 4, 217, 19, 9, 230, 47],⟨areaIndex (3,7,8),true,(21947/200000)⟩⟩, .regular ⟨.polynomial 52,[14, 16, 28, 231, 49, 7, 170],⟨areaIndex (1,4,7),true,(64161/500000)⟩⟩,
   .regular ⟨.polynomial 53,[30, 219, 9, 41, 265, 1, 171],⟨areaIndex (0,7,8),true,(48029/500000)⟩⟩, .regular ⟨.polynomial 24,[35, 4, 243],⟨areaIndex (0,1,4),true,(4123/10000)⟩⟩,
   .regular ⟨.polynomial 54,[263, 1, 3],⟨areaIndex (0,3,7),true,(298793/1000000)⟩⟩, .regular ⟨.polynomial 26,[264, 254, 10],⟨areaIndex (0,3,9),true,(19761/62500)⟩⟩,
   .regular ⟨.polynomial 55,[248, 40, 5],⟨areaIndex (1,3,8),true,(10377/31250)⟩⟩, .regular ⟨.polynomial 28,[247, 10, 45],⟨areaIndex (1,4,5),true,(209441/500000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 238, 14],⟨areaIndex (2,3,4),true,(21379/62500)⟩⟩, .regular ⟨.polynomial 31,[13, 11, 47],⟨areaIndex (2,4,5),true,(200073/500000)⟩⟩,
   .regular ⟨.polynomial 33,[23],⟨areaIndex (1,2,5),true,(171/1600)⟩⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(41121/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(41121/62500)⟩, ⟨areaIndex (1,2,5),true,(171/1600)⟩, ⟨areaIndex (2,4,5),true,(200073/500000)⟩,
   ⟨areaIndex (2,3,4),true,(21379/62500)⟩, ⟨areaIndex (1,4,5),true,(209441/500000)⟩, ⟨areaIndex (1,3,8),true,(10377/31250)⟩,
   ⟨areaIndex (0,3,9),true,(19761/62500)⟩, ⟨areaIndex (0,3,7),true,(298793/1000000)⟩, ⟨areaIndex (0,1,4),true,(4123/10000)⟩,
   ⟨areaIndex (0,7,8),true,(48029/500000)⟩, ⟨areaIndex (1,4,7),true,(64161/500000)⟩, ⟨areaIndex (3,7,8),true,(21947/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,4),false,(299927/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[228, 255, 8, 49, 228],⟨areaIndex (0,1,7),false,(244343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[229, 256, 9, 50, 42, 27],⟨areaIndex (2,3,7),true,(22137/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[230, 257, 10, 51, 278, 4, 184],⟨areaIndex (2,5,7),false,(228657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[231, 9, 275, 48, 23, 43],⟨areaIndex (3,5,8),true,(29731/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[232, 10, 276, 49, 11, 27],⟨areaIndex (3,8,9),true,(65573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[232, 258, 19, 50, 18, 264, 248],⟨areaIndex (2,7,8),true,(103251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[44, 18, 16, 278, 276, 245, 34],⟨areaIndex (4,5,8),true,(65637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[44, 19, 54, 262, 264, 252, 37],⟨areaIndex (2,7,9),true,(131391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 27, 251, 6, 290, 50, 17],⟨areaIndex (0,1,7),true,(250877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 28, 252, 7, 11, 49, 14],⟨areaIndex (1,5,7),true,(260927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 29, 253, 8, 53, 16, 263],⟨areaIndex (1,7,8),true,(1639/12500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(1639/12500)⟩, ⟨areaIndex (1,5,7),true,(260927/1000000)⟩, ⟨areaIndex (0,1,7),true,(250877/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(131391/1000000)⟩, ⟨areaIndex (4,5,8),true,(65637/500000)⟩, ⟨areaIndex (2,7,8),true,(103251/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(65573/500000)⟩, ⟨areaIndex (3,5,8),true,(29731/250000)⟩, ⟨areaIndex (2,5,7),false,(228657/500000)⟩,
   ⟨areaIndex (2,3,7),true,(22137/200000)⟩, ⟨areaIndex (0,1,7),false,(244343/500000)⟩, ⟨areaIndex (2,3,4),false,(299927/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 30, 254, 9, 193, 250],⟨areaIndex (3,5,7),false,(581861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 242, 24, 8, 54, 292, 3],⟨areaIndex (0,1,8),true,(28411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 243, 25, 9, 54, 289, 26],⟨areaIndex (0,2,8),true,(13097/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 244, 26, 10, 40, 16, 273],⟨areaIndex (1,2,8),true,(48917/500000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 4],⟨areaIndex (0,1,3),true,(183507/250000)⟩⟩, .regular ⟨.polynomial 37,[26, 10],⟨areaIndex (0,2,3),true,(706159/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 247],⟨areaIndex (1,3,5),true,(73097/100000)⟩⟩, .regular ⟨.polynomial 39,[12, 248],⟨areaIndex (2,3,5),true,(703101/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[247, 10, 274],⟨areaIndex (0,3,7),false,(268301/500000)⟩⟩, .regular ⟨.polynomial 1,[248, 7, 292],⟨areaIndex (1,3,8),false,(560191/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 35, 274],⟨areaIndex (0,1,4),true,(2601/6250)⟩⟩, .regular ⟨.polynomial 56,[35, 285, 14],⟨areaIndex (0,2,9),true,(81883/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(81883/200000)⟩, ⟨areaIndex (0,1,4),true,(2601/6250)⟩, ⟨areaIndex (1,3,8),false,(560191/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(268301/500000)⟩, ⟨areaIndex (2,3,5),true,(703101/1000000)⟩, ⟨areaIndex (1,3,5),true,(73097/100000)⟩,
   ⟨areaIndex (0,2,3),true,(706159/1000000)⟩, ⟨areaIndex (0,1,3),true,(183507/250000)⟩, ⟨areaIndex (1,2,8),true,(48917/500000)⟩,
   ⟨areaIndex (0,2,8),true,(13097/62500)⟩, ⟨areaIndex (0,1,8),true,(28411/125000)⟩, ⟨areaIndex (3,5,7),false,(581861/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[295, 285, 18],⟨areaIndex (0,3,9),true,(158573/500000)⟩⟩, .regular ⟨.polynomial 42,[279, 13, 36],⟨areaIndex (1,3,8),true,(66771/200000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 268, 44],⟨areaIndex (2,3,4),true,(342601/1000000)⟩⟩, .regular ⟨.polynomial 44,[43, 41, 19],⟨areaIndex (2,4,5),true,(200663/500000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 19, 256],⟨areaIndex (2,8,9),true,(163821/500000)⟩⟩, .regular ⟨.polynomial 58,[24, 40, 258],⟨areaIndex (3,5,7),true,(321659/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 260, 259],⟨areaIndex (4,5,7),true,(158637/500000)⟩⟩, .regular ⟨.polynomial 59,[312, 41, 8, 289, 29],⟨areaIndex (1,2,4),true,(51809/500000)⟩⟩,
   .regular ⟨.polynomial 4,[313, 276, 14, 288, 256],⟨areaIndex (1,2,3),true,(107091/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 275, 30, 5, 32],⟨areaIndex (2,5,7),true,(183059/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 288, 41, 1, 261],⟨areaIndex (2,3,7),true,(110929/1000000)⟩⟩, .regular ⟨.polynomial 8,[54, 9, 306, 16, 262],⟨areaIndex (3,5,8),true,(119339/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(119339/1000000)⟩, ⟨areaIndex (2,3,7),true,(110929/1000000)⟩, ⟨areaIndex (2,5,7),true,(183059/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(107091/1000000)⟩, ⟨areaIndex (1,2,4),true,(51809/500000)⟩, ⟨areaIndex (4,5,7),true,(158637/500000)⟩,
   ⟨areaIndex (3,5,7),true,(321659/1000000)⟩, ⟨areaIndex (2,8,9),true,(163821/500000)⟩, ⟨areaIndex (2,4,5),true,(200663/500000)⟩,
   ⟨areaIndex (2,3,4),true,(342601/1000000)⟩, ⟨areaIndex (1,3,8),true,(66771/200000)⟩, ⟨areaIndex (0,3,9),true,(158573/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 47,[18, 274, 55, 9, 217],⟨areaIndex (0,3,4),true,(114377/1000000)⟩⟩, .regular ⟨.polynomial 48,[312, 275, 306, 17, 37],⟨areaIndex (0,3,5),true,(112529/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 7, 280, 8, 34],⟨areaIndex (3,4,7),true,(142373/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 310, 291, 21, 23, 2, 266],⟨areaIndex (2,4,8),true,(98241/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 311, 269, 23, 28, 2, 19],⟨areaIndex (1,5,8),true,(39987/200000)⟩⟩, .regular ⟨.polynomial 12,[7, 312, 270, 23, 34, 3, 20],⟨areaIndex (2,5,8),true,(35153/200000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 306, 280, 27, 14, 313, 223],⟨areaIndex (0,4,8),true,(19553/200000)⟩⟩, .regular ⟨.polynomial 50,[36, 26, 52, 10, 28, 297, 21],⟨areaIndex (0,2,7),true,(188443/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[288, 34, 19, 302, 20, 298, 269],⟨areaIndex (1,7,9),true,(50541/500000)⟩⟩, .regular ⟨.polynomial 51,[15, 5, 274, 18, 9, 287, 45],⟨areaIndex (3,7,8),true,(28331/250000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 15, 27, 288, 47, 7, 227],⟨areaIndex (1,4,7),true,(129187/1000000)⟩⟩, .regular ⟨.polynomial 53,[29, 276, 9, 40, 322, 1, 228],⟨areaIndex (0,7,8),true,(24209/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(24209/250000)⟩, ⟨areaIndex (1,4,7),true,(129187/1000000)⟩, ⟨areaIndex (3,7,8),true,(28331/250000)⟩,
   ⟨areaIndex (1,7,9),true,(50541/500000)⟩, ⟨areaIndex (0,2,7),true,(188443/1000000)⟩, ⟨areaIndex (0,4,8),true,(19553/200000)⟩,
   ⟨areaIndex (2,5,8),true,(35153/200000)⟩, ⟨areaIndex (1,5,8),true,(39987/200000)⟩, ⟨areaIndex (2,4,8),true,(98241/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(142373/1000000)⟩, ⟨areaIndex (0,3,5),true,(112529/1000000)⟩, ⟨areaIndex (0,3,4),true,(114377/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[34, 5, 300],⟨areaIndex (0,1,4),true,(418053/1000000)⟩⟩, .regular ⟨.polynomial 54,[320, 1, 3],⟨areaIndex (0,3,7),true,(7579/25000)⟩⟩,
   .regular ⟨.polynomial 55,[304, 38, 4],⟨areaIndex (1,3,8),true,(84361/250000)⟩⟩, .regular ⟨.polynomial 28,[303, 10, 43],⟨areaIndex (1,4,5),true,(424209/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 294, 13],⟨areaIndex (2,3,4),true,(173151/500000)⟩⟩, .regular ⟨.polynomial 31,[13, 11, 45],⟨areaIndex (2,4,5),true,(2533/6250)⟩⟩,
   .regular ⟨.polynomial 33,[21],⟨areaIndex (1,2,5),true,(107091/1000000)⟩⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(326849/500000)⟩⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,3,4),false,(3717/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[284, 311, 7, 47, 284],⟨areaIndex (0,1,7),false,(484319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[285, 312, 8, 48, 40, 25],⟨areaIndex (2,3,7),true,(5573/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[286, 313, 9, 49, 334, 4, 240],⟨areaIndex (2,5,7),false,(452211/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(452211/1000000)⟩, ⟨areaIndex (2,3,7),true,(5573/50000)⟩, ⟨areaIndex (0,1,7),false,(484319/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(3717/6250)⟩, ⟨areaIndex (2,4,5),false,(326849/500000)⟩, ⟨areaIndex (1,2,5),true,(107091/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(2533/6250)⟩, ⟨areaIndex (2,3,4),true,(173151/500000)⟩, ⟨areaIndex (1,4,5),true,(424209/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(84361/250000)⟩, ⟨areaIndex (0,3,7),true,(7579/25000)⟩, ⟨areaIndex (0,1,4),true,(418053/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[287, 9, 331, 46, 287],⟨areaIndex (0,1,8),false,(90007/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[288, 10, 332, 47, 23, 42],⟨areaIndex (3,5,8),true,(24067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[288, 314, 19, 48, 18, 320, 304],⟨areaIndex (2,7,8),true,(6477/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[42, 17, 15, 334, 332, 301, 32],⟨areaIndex (4,5,8),true,(131869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[42, 18, 52, 318, 320, 308, 35],⟨areaIndex (2,7,9),true,(65977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 26, 307, 6, 346, 48, 16],⟨areaIndex (0,1,7),true,(254161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 27, 308, 7, 11, 47, 14],⟨areaIndex (1,5,7),true,(264083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 28, 309, 8, 51, 16, 319],⟨areaIndex (1,7,8),true,(66191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 29, 310, 9, 249, 306],⟨areaIndex (3,5,7),false,(577751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 298, 23, 7, 52, 348, 3],⟨areaIndex (0,1,8),true,(28719/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 299, 24, 8, 52, 345, 26],⟨areaIndex (0,2,8),true,(105789/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 300, 25, 9, 38, 16, 329],⟨areaIndex (1,2,8),true,(6127/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(6127/62500)⟩, ⟨areaIndex (0,2,8),true,(105789/500000)⟩, ⟨areaIndex (0,1,8),true,(28719/125000)⟩,
   ⟨areaIndex (3,5,7),false,(577751/1000000)⟩, ⟨areaIndex (1,7,8),true,(66191/500000)⟩, ⟨areaIndex (1,5,7),true,(264083/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(254161/1000000)⟩, ⟨areaIndex (2,7,9),true,(65977/500000)⟩, ⟨areaIndex (4,5,8),true,(131869/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6477/62500)⟩, ⟨areaIndex (3,5,8),true,(24067/200000)⟩, ⟨areaIndex (0,1,8),false,(90007/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[24, 4],⟨areaIndex (0,1,3),true,(184017/250000)⟩⟩, .regular ⟨.polynomial 37,[25, 10],⟨areaIndex (0,2,3),true,(353659/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 303],⟨areaIndex (1,3,5),true,(91529/125000)⟩⟩, .regular ⟨.polynomial 39,[12, 304],⟨areaIndex (2,3,5),true,(351741/500000)⟩⟩,
   .regular ⟨.polynomial 0,[303, 10, 330],⟨areaIndex (0,3,7),false,(266659/500000)⟩⟩, .regular ⟨.polynomial 1,[304, 7, 348],⟨areaIndex (1,3,8),false,(557727/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 35, 330],⟨areaIndex (0,1,4),true,(420517/1000000)⟩⟩, .regular ⟨.polynomial 42,[333, 11, 33],⟨areaIndex (1,3,8),true,(169353/500000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 35, 308],⟨areaIndex (1,8,9),true,(5101/15625)⟩⟩, .regular ⟨.polynomial 43,[22, 323, 42],⟨areaIndex (2,3,4),true,(346833/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 40, 18],⟨areaIndex (2,4,5),true,(3247/8000)⟩⟩, .regular ⟨.polynomial 45,[20, 18, 311],⟨areaIndex (2,8,9),true,(164293/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(164293/500000)⟩, ⟨areaIndex (2,4,5),true,(3247/8000)⟩, ⟨areaIndex (2,3,4),true,(346833/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(5101/15625)⟩, ⟨areaIndex (1,3,8),true,(169353/500000)⟩, ⟨areaIndex (0,1,4),true,(420517/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(557727/1000000)⟩, ⟨areaIndex (0,3,7),false,(266659/500000)⟩, ⟨areaIndex (2,3,5),true,(351741/500000)⟩,
   ⟨areaIndex (1,3,5),true,(91529/125000)⟩, ⟨areaIndex (0,2,3),true,(353659/500000)⟩, ⟨areaIndex (0,1,3),true,(184017/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 58,[22, 38, 313],⟨areaIndex (3,5,7),true,(326659/1000000)⟩⟩, .regular ⟨.polynomial 46,[21, 315, 314],⟨areaIndex (4,5,7),true,(317869/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[367, 39, 7, 344, 28],⟨areaIndex (1,2,4),true,(21111/200000)⟩⟩, .regular ⟨.polynomial 4,[368, 331, 13, 343, 311],⟨areaIndex (1,2,3),true,(107247/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 330, 29, 5, 31],⟨areaIndex (2,5,7),true,(7443/40000)⟩⟩, .regular ⟨.polynomial 6,[15, 343, 39, 1, 316],⟨areaIndex (2,3,7),true,(27909/250000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 10, 361, 15, 317],⟨areaIndex (3,5,8),true,(120629/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 329, 53, 9, 272],⟨areaIndex (0,3,4),true,(28889/250000)⟩⟩,
   .regular ⟨.polynomial 48,[367, 330, 361, 16, 36],⟨areaIndex (0,3,5),true,(113313/1000000)⟩⟩, .regular ⟨.polynomial 60,[3, 7, 335, 8, 33],⟨areaIndex (3,4,7),true,(2913/20000)⟩⟩,
   .regular ⟨.polynomial 9,[365, 13, 355, 14, 33],⟨areaIndex (3,8,9),true,(137457/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 366, 347, 21, 23, 3, 322],⟨areaIndex (2,4,8),true,(3949/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(3949/40000)⟩, ⟨areaIndex (3,8,9),true,(137457/1000000)⟩, ⟨areaIndex (3,4,7),true,(2913/20000)⟩,
   ⟨areaIndex (0,3,5),true,(113313/1000000)⟩, ⟨areaIndex (0,3,4),true,(28889/250000)⟩, ⟨areaIndex (3,5,8),true,(120629/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(27909/250000)⟩, ⟨areaIndex (2,5,7),true,(7443/40000)⟩, ⟨areaIndex (1,2,3),true,(107247/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(21111/200000)⟩, ⟨areaIndex (4,5,7),true,(317869/1000000)⟩, ⟨areaIndex (3,5,7),true,(326659/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 11,[29, 367, 325, 23, 28, 3, 19],⟨areaIndex (1,5,8),true,(202533/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 368, 326, 23, 34, 4, 20],⟨areaIndex (2,5,8),true,(11113/62500)⟩⟩,
   .regular ⟨.polynomial 62,[16, 362, 336, 27, 15, 369, 279],⟨areaIndex (0,4,8),true,(98873/1000000)⟩⟩, .regular ⟨.polynomial 50,[36, 26, 51, 11, 28, 353, 21],⟨areaIndex (0,2,7),true,(19067/100000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 4, 329, 18, 9, 342, 44],⟨areaIndex (3,7,8),true,(57919/500000)⟩⟩, .regular ⟨.polynomial 53,[27, 330, 8, 38, 376, 0, 282],⟨areaIndex (0,7,8),true,(97349/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 3, 354],⟨areaIndex (0,1,4),true,(3373/8000)⟩⟩, .regular ⟨.polynomial 54,[374, 1, 2],⟨areaIndex (0,3,7),true,(306187/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[375, 365, 9],⟨areaIndex (0,3,9),true,(323457/1000000)⟩⟩, .regular ⟨.polynomial 55,[359, 37, 4],⟨areaIndex (1,3,8),true,(17061/50000)⟩⟩,
   .regular ⟨.polynomial 28,[358, 9, 42],⟨areaIndex (1,4,5),true,(213701/500000)⟩⟩, .regular ⟨.polynomial 29,[17, 349, 13],⟨areaIndex (2,3,4),true,(175143/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(175143/500000)⟩, ⟨areaIndex (1,4,5),true,(213701/500000)⟩, ⟨areaIndex (1,3,8),true,(17061/50000)⟩,
   ⟨areaIndex (0,3,9),true,(323457/1000000)⟩, ⟨areaIndex (0,3,7),true,(306187/1000000)⟩, ⟨areaIndex (0,1,4),true,(3373/8000)⟩,
   ⟨areaIndex (0,7,8),true,(97349/1000000)⟩, ⟨areaIndex (3,7,8),true,(57919/500000)⟩, ⟨areaIndex (0,2,7),true,(19067/100000)⟩,
   ⟨areaIndex (0,4,8),true,(98873/1000000)⟩, ⟨areaIndex (2,5,8),true,(11113/62500)⟩, ⟨areaIndex (1,5,8),true,(202533/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[12, 10, 44],⟨areaIndex (2,4,5),true,(204201/500000)⟩⟩, .regular ⟨.polynomial 33,[21],⟨areaIndex (1,2,5),true,(107247/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[34],⟨areaIndex (3,4,5),false,(148259/500000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,5),false,(324857/500000)⟩⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (2,3,4),false,(295799/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[340, 367, 9, 47, 39, 25],⟨areaIndex (2,3,7),true,(22401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[341, 368, 10, 48, 389, 4, 295],⟨areaIndex (2,5,7),false,(448671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[342, 9, 386, 45, 22, 40],⟨areaIndex (3,5,8),true,(60627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[342, 368, 17, 46, 16, 374, 358],⟨areaIndex (2,7,8),true,(2597/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[40, 16, 15, 388, 386, 355, 31],⟨areaIndex (4,5,8),true,(33053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[40, 17, 50, 372, 374, 362, 34],⟨areaIndex (2,7,9),true,(132283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 25, 361, 5, 400, 46, 16],⟨areaIndex (0,1,7),true,(64077/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64077/250000)⟩, ⟨areaIndex (2,7,9),true,(132283/1000000)⟩, ⟨areaIndex (4,5,8),true,(33053/250000)⟩,
   ⟨areaIndex (2,7,8),true,(2597/25000)⟩, ⟨areaIndex (3,5,8),true,(60627/500000)⟩, ⟨areaIndex (2,5,7),false,(448671/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(22401/200000)⟩, ⟨areaIndex (2,3,4),false,(295799/500000)⟩, ⟨areaIndex (2,4,5),false,(324857/500000)⟩,
   ⟨areaIndex (3,4,5),false,(148259/500000)⟩, ⟨areaIndex (1,2,5),true,(107247/1000000)⟩, ⟨areaIndex (2,4,5),true,(204201/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 26, 362, 6, 10, 45, 13],⟨areaIndex (1,5,7),true,(266109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 27, 363, 7, 49, 15, 373],⟨areaIndex (1,7,8),true,(133259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 28, 364, 8, 303, 360],⟨areaIndex (3,5,7),false,(575093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 29, 365, 9, 11, 12],⟨areaIndex (4,5,7),false,(29449/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 353, 23, 8, 51, 403, 4],⟨areaIndex (0,1,8),true,(3616/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 354, 24, 9, 51, 400, 25],⟨areaIndex (0,2,8),true,(26617/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 355, 356, 8, 39, 16, 384],⟨areaIndex (1,2,8),true,(9829/100000)⟩⟩, .regular ⟨.polynomial 36,[25, 5],⟨areaIndex (0,1,3),true,(368729/500000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 11],⟨areaIndex (0,2,3),true,(708079/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 358],⟨areaIndex (1,3,5),true,(733109/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 359],⟨areaIndex (2,3,5),true,(70373/100000)⟩⟩, .regular ⟨.polynomial 0,[358, 11, 385],⟨areaIndex (0,3,7),false,(531171/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(531171/1000000)⟩, ⟨areaIndex (2,3,5),true,(70373/100000)⟩, ⟨areaIndex (1,3,5),true,(733109/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(708079/1000000)⟩, ⟨areaIndex (0,1,3),true,(368729/500000)⟩, ⟨areaIndex (1,2,8),true,(9829/100000)⟩,
   ⟨areaIndex (0,2,8),true,(26617/125000)⟩, ⟨areaIndex (0,1,8),true,(3616/15625)⟩, ⟨areaIndex (4,5,7),false,(29449/62500)⟩,
   ⟨areaIndex (3,5,7),false,(575093/1000000)⟩, ⟨areaIndex (1,7,8),true,(133259/1000000)⟩, ⟨areaIndex (1,5,7),true,(266109/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 1,[359, 7, 403],⟨areaIndex (1,3,8),false,(111211/200000)⟩⟩, .regular ⟨.polynomial 56,[33, 395, 14],⟨areaIndex (0,2,9),true,(415953/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[388, 12, 33],⟨areaIndex (1,3,8),true,(342097/1000000)⟩⟩, .regular ⟨.polynomial 43,[21, 377, 41],⟨areaIndex (2,3,4),true,(70131/200000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 38, 18],⟨areaIndex (2,4,5),true,(81749/200000)⟩⟩, .regular ⟨.polynomial 45,[20, 18, 365],⟨areaIndex (2,8,9),true,(329163/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 37, 367],⟨areaIndex (3,5,7),true,(82523/250000)⟩⟩, .regular ⟨.polynomial 46,[21, 369, 368],⟨areaIndex (4,5,7),true,(79553/250000)⟩⟩,
   .regular ⟨.polynomial 4,[421, 384, 11, 396, 364],⟨areaIndex (1,2,3),true,(107349/1000000)⟩⟩, .regular ⟨.polynomial 65,[31, 383, 399, 4, 26],⟨areaIndex (1,2,4),true,(53477/500000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 384, 28, 5, 29],⟨areaIndex (2,5,7),true,(188013/1000000)⟩⟩, .regular ⟨.polynomial 6,[14, 397, 39, 2, 370],⟨areaIndex (2,3,7),true,(112121/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(112121/1000000)⟩, ⟨areaIndex (2,5,7),true,(188013/1000000)⟩, ⟨areaIndex (1,2,4),true,(53477/500000)⟩,
   ⟨areaIndex (1,2,3),true,(107349/1000000)⟩, ⟨areaIndex (4,5,7),true,(79553/250000)⟩, ⟨areaIndex (3,5,7),true,(82523/250000)⟩,
   ⟨areaIndex (2,8,9),true,(329163/1000000)⟩, ⟨areaIndex (2,4,5),true,(81749/200000)⟩, ⟨areaIndex (2,3,4),true,(70131/200000)⟩,
   ⟨areaIndex (1,3,8),true,(342097/1000000)⟩, ⟨areaIndex (0,2,9),true,(415953/1000000)⟩, ⟨areaIndex (1,3,8),false,(111211/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 8,[51, 9, 415, 14, 371],⟨areaIndex (3,5,8),true,(6073/50000)⟩⟩, .regular ⟨.polynomial 47,[16, 383, 52, 9, 326],⟨areaIndex (0,3,4),true,(116411/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[421, 384, 415, 15, 34],⟨areaIndex (0,3,5),true,(114043/1000000)⟩⟩, .regular ⟨.polynomial 60,[3, 7, 389, 8, 32],⟨areaIndex (3,4,7),true,(7397/50000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 419, 400, 19, 21, 2, 375],⟨areaIndex (2,4,8),true,(49541/500000)⟩⟩, .regular ⟨.polynomial 11,[28, 420, 378, 21, 27, 2, 17],⟨areaIndex (1,5,8),true,(1277/6250)⟩⟩,
   .regular ⟨.polynomial 12,[7, 421, 379, 21, 33, 3, 18],⟨areaIndex (2,5,8),true,(35839/200000)⟩⟩, .regular ⟨.polynomial 62,[15, 415, 389, 25, 14, 422, 332],⟨areaIndex (0,4,8),true,(99699/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[35, 24, 50, 11, 26, 406, 19],⟨areaIndex (0,2,7),true,(12011/62500)⟩⟩, .regular ⟨.polynomial 63,[397, 33, 48, 411, 19, 407, 378],⟨areaIndex (1,7,9),true,(25743/250000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 5, 383, 18, 9, 396, 42],⟨areaIndex (3,7,8),true,(117917/1000000)⟩⟩, .regular ⟨.polynomial 53,[26, 384, 8, 38, 430, 0, 336],⟨areaIndex (0,7,8),true,(19551/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19551/200000)⟩, ⟨areaIndex (3,7,8),true,(117917/1000000)⟩, ⟨areaIndex (1,7,9),true,(25743/250000)⟩,
   ⟨areaIndex (0,2,7),true,(12011/62500)⟩, ⟨areaIndex (0,4,8),true,(99699/1000000)⟩, ⟨areaIndex (2,5,8),true,(35839/200000)⟩,
   ⟨areaIndex (1,5,8),true,(1277/6250)⟩, ⟨areaIndex (2,4,8),true,(49541/500000)⟩, ⟨areaIndex (3,4,7),true,(7397/50000)⟩,
   ⟨areaIndex (0,3,5),true,(114043/1000000)⟩, ⟨areaIndex (0,3,4),true,(116411/1000000)⟩, ⟨areaIndex (3,5,8),true,(6073/50000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 24,[31, 4, 408],⟨areaIndex (0,1,4),true,(424123/1000000)⟩⟩, .regular ⟨.polynomial 54,[428, 1, 2],⟨areaIndex (0,3,7),true,(4823/15625)⟩⟩,
   .regular ⟨.polynomial 55,[412, 36, 3],⟨areaIndex (1,3,8),true,(21511/62500)⟩⟩, .regular ⟨.polynomial 28,[411, 9, 41],⟨areaIndex (1,4,5),true,(107383/250000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 402, 12],⟨areaIndex (2,3,4),true,(353061/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 10, 43],⟨areaIndex (2,4,5),true,(410489/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21],⟨areaIndex (1,2,5),true,(107349/1000000)⟩⟩, .regular ⟨.polynomial 34,[32],⟨areaIndex (3,4,5),false,(29627/100000)⟩⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,5),false,(646939/1000000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (2,3,4),false,(589511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[393, 420, 8, 46, 37, 25],⟨areaIndex (2,3,7),true,(14053/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[394, 421, 9, 47, 442, 4, 348],⟨areaIndex (2,5,7),false,(445773/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(445773/1000000)⟩, ⟨areaIndex (2,3,7),true,(14053/125000)⟩, ⟨areaIndex (2,3,4),false,(589511/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(646939/1000000)⟩, ⟨areaIndex (3,4,5),false,(29627/100000)⟩, ⟨areaIndex (1,2,5),true,(107349/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(410489/1000000)⟩, ⟨areaIndex (2,3,4),true,(353061/1000000)⟩, ⟨areaIndex (1,4,5),true,(107383/250000)⟩,
   ⟨areaIndex (1,3,8),true,(21511/62500)⟩, ⟨areaIndex (0,3,7),true,(4823/15625)⟩, ⟨areaIndex (0,1,4),true,(424123/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[395, 9, 439, 43, 395],⟨areaIndex (0,1,8),false,(443303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[396, 10, 440, 44, 22, 39],⟨areaIndex (3,5,8),true,(122013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[396, 422, 18, 45, 17, 428, 412],⟨areaIndex (2,7,8),true,(6503/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[39, 16, 15, 442, 440, 409, 31],⟨areaIndex (4,5,8),true,(132431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[39, 17, 50, 426, 428, 416, 34],⟨areaIndex (2,7,9),true,(66249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 25, 415, 6, 454, 45, 16],⟨areaIndex (0,1,7),true,(51563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 26, 416, 7, 11, 44, 14],⟨areaIndex (1,5,7),true,(26751/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 27, 417, 8, 48, 16, 427],⟨areaIndex (1,7,8),true,(2093/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 28, 418, 9, 357, 414],⟨areaIndex (3,5,7),false,(573207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 29, 419, 10, 12, 13],⟨areaIndex (4,5,7),false,(468243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 407, 23, 8, 50, 457, 4],⟨areaIndex (0,1,8),true,(116321/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 408, 24, 9, 50, 454, 26],⟨areaIndex (0,2,8),true,(13369/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(13369/62500)⟩, ⟨areaIndex (0,1,8),true,(116321/500000)⟩, ⟨areaIndex (4,5,7),false,(468243/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(573207/1000000)⟩, ⟨areaIndex (1,7,8),true,(2093/15625)⟩, ⟨areaIndex (1,5,7),true,(26751/100000)⟩,
   ⟨areaIndex (0,1,7),true,(51563/200000)⟩, ⟨areaIndex (2,7,9),true,(66249/500000)⟩, ⟨areaIndex (4,5,8),true,(132431/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6503/62500)⟩, ⟨areaIndex (3,5,8),true,(122013/1000000)⟩, ⟨areaIndex (0,1,8),false,(443303/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 409, 410, 8, 38, 17, 438],⟨areaIndex (1,2,8),true,(98621/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 5],⟨areaIndex (0,1,3),true,(738557/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 11],⟨areaIndex (0,2,3),true,(708653/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 412],⟨areaIndex (1,3,5),true,(366901/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 413],⟨areaIndex (2,3,5),true,(351949/500000)⟩⟩, .regular ⟨.polynomial 0,[412, 11, 439],⟨areaIndex (0,3,7),false,(8276/15625)⟩⟩,
   .regular ⟨.polynomial 1,[413, 7, 457],⟨areaIndex (1,3,8),false,(554837/1000000)⟩⟩, .regular ⟨.polynomial 42,[441, 11, 32],⟨areaIndex (1,3,8),true,(344869/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 34, 416],⟨areaIndex (1,8,9),true,(82481/250000)⟩⟩, .regular ⟨.polynomial 43,[22, 431, 41],⟨areaIndex (2,3,4),true,(88341/250000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 39, 18],⟨areaIndex (2,4,5),true,(102677/250000)⟩⟩, .regular ⟨.polynomial 45,[20, 18, 419],⟨areaIndex (2,8,9),true,(164773/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(164773/500000)⟩, ⟨areaIndex (2,4,5),true,(102677/250000)⟩, ⟨areaIndex (2,3,4),true,(88341/250000)⟩,
   ⟨areaIndex (1,8,9),true,(82481/250000)⟩, ⟨areaIndex (1,3,8),true,(344869/1000000)⟩, ⟨areaIndex (1,3,8),false,(554837/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(8276/15625)⟩, ⟨areaIndex (2,3,5),true,(351949/500000)⟩, ⟨areaIndex (1,3,5),true,(366901/500000)⟩,
   ⟨areaIndex (0,2,3),true,(708653/1000000)⟩, ⟨areaIndex (0,1,3),true,(738557/1000000)⟩, ⟨areaIndex (1,2,8),true,(98621/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 58,[22, 37, 421],⟨areaIndex (3,5,7),true,(33293/100000)⟩⟩, .regular ⟨.polynomial 46,[21, 423, 422],⟨areaIndex (4,5,7),true,(318431/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[475, 438, 11, 450, 418],⟨areaIndex (1,2,3),true,(53713/500000)⟩⟩, .regular ⟨.polynomial 65,[32, 437, 453, 4, 27],⟨areaIndex (1,2,4),true,(1351/12500)⟩⟩,
   .regular ⟨.polynomial 5,[11, 438, 29, 5, 30],⟨areaIndex (2,5,7),true,(18937/100000)⟩⟩, .regular ⟨.polynomial 6,[14, 451, 39, 2, 424],⟨areaIndex (2,3,7),true,(112511/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 10, 469, 14, 425],⟨areaIndex (3,5,8),true,(1909/15625)⟩⟩, .regular ⟨.polynomial 47,[16, 437, 52, 9, 380],⟨areaIndex (0,3,4),true,(117093/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[475, 438, 469, 15, 35],⟨areaIndex (0,3,5),true,(114557/1000000)⟩⟩, .regular ⟨.polynomial 60,[3, 7, 443, 8, 33],⟨areaIndex (3,4,7),true,(37457/250000)⟩⟩,
   .regular ⟨.polynomial 9,[473, 13, 463, 14, 33],⟨areaIndex (3,8,9),true,(35391/250000)⟩⟩, .regular ⟨.polynomial 49,[7, 474, 455, 20, 22, 3, 430],⟨areaIndex (2,4,8),true,(49691/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(49691/500000)⟩, ⟨areaIndex (3,8,9),true,(35391/250000)⟩, ⟨areaIndex (3,4,7),true,(37457/250000)⟩,
   ⟨areaIndex (0,3,5),true,(114557/1000000)⟩, ⟨areaIndex (0,3,4),true,(117093/1000000)⟩, ⟨areaIndex (3,5,8),true,(1909/15625)⟩,
   ⟨areaIndex (2,3,7),true,(112511/1000000)⟩, ⟨areaIndex (2,5,7),true,(18937/100000)⟩, ⟨areaIndex (1,2,4),true,(1351/12500)⟩,
   ⟨areaIndex (1,2,3),true,(53713/500000)⟩, ⟨areaIndex (4,5,7),true,(318431/1000000)⟩, ⟨areaIndex (3,5,7),true,(33293/100000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 11,[29, 475, 433, 22, 28, 3, 18],⟨areaIndex (1,5,8),true,(205619/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 476, 434, 22, 34, 4, 19],⟨areaIndex (2,5,8),true,(180181/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[16, 470, 444, 26, 15, 477, 387],⟨areaIndex (0,4,8),true,(100277/1000000)⟩⟩, .regular ⟨.polynomial 50,[36, 25, 51, 12, 27, 461, 20],⟨areaIndex (0,2,7),true,(193281/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 4, 437, 18, 9, 450, 43],⟨areaIndex (3,7,8),true,(23901/200000)⟩⟩, .regular ⟨.polynomial 53,[26, 438, 8, 38, 484, 0, 390],⟨areaIndex (0,7,8),true,(98057/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[31, 3, 462],⟨areaIndex (0,1,4),true,(425919/1000000)⟩⟩, .regular ⟨.polynomial 54,[482, 1, 2],⟨areaIndex (0,3,7),true,(155281/500000)⟩⟩,
   .regular ⟨.polynomial 26,[483, 473, 9],⟨areaIndex (0,3,9),true,(81891/250000)⟩⟩, .regular ⟨.polynomial 55,[467, 37, 4],⟨areaIndex (1,3,8),true,(346457/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[466, 9, 42],⟨areaIndex (1,4,5),true,(8621/20000)⟩⟩, .regular ⟨.polynomial 29,[17, 457, 13],⟨areaIndex (2,3,4),true,(355339/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(355339/1000000)⟩, ⟨areaIndex (1,4,5),true,(8621/20000)⟩, ⟨areaIndex (1,3,8),true,(346457/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(81891/250000)⟩, ⟨areaIndex (0,3,7),true,(155281/500000)⟩, ⟨areaIndex (0,1,4),true,(425919/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(98057/1000000)⟩, ⟨areaIndex (3,7,8),true,(23901/200000)⟩, ⟨areaIndex (0,2,7),true,(193281/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(100277/1000000)⟩, ⟨areaIndex (2,5,8),true,(180181/1000000)⟩, ⟨areaIndex (1,5,8),true,(205619/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 31,[12, 10, 44],⟨areaIndex (2,4,5),true,(205997/500000)⟩⟩, .regular ⟨.polynomial 33,[22],⟨areaIndex (1,2,5),true,(53713/500000)⟩⟩,
   .regular ⟨.polynomial 34,[33],⟨areaIndex (3,4,5),false,(148051/500000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,5),false,(644661/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (2,3,4),false,(294003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[448, 475, 9, 47, 38, 26],⟨areaIndex (2,3,7),true,(56371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[449, 476, 10, 48, 497, 4, 403],⟨areaIndex (2,5,7),false,(27723/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[450, 9, 494, 44, 22, 39],⟨areaIndex (3,5,8),true,(15323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[450, 476, 17, 45, 16, 482, 466],⟨areaIndex (2,7,8),true,(104171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[39, 16, 15, 496, 494, 463, 31],⟨areaIndex (4,5,8),true,(132581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[39, 17, 50, 480, 482, 470, 34],⟨areaIndex (2,7,9),true,(132649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 25, 469, 5, 508, 45, 16],⟨areaIndex (0,1,7),true,(129467/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(129467/500000)⟩, ⟨areaIndex (2,7,9),true,(132649/1000000)⟩, ⟨areaIndex (4,5,8),true,(132581/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(104171/1000000)⟩, ⟨areaIndex (3,5,8),true,(15323/125000)⟩, ⟨areaIndex (2,5,7),false,(27723/62500)⟩,
   ⟨areaIndex (2,3,7),true,(56371/500000)⟩, ⟨areaIndex (2,3,4),false,(294003/500000)⟩, ⟨areaIndex (2,4,5),false,(644661/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(148051/500000)⟩, ⟨areaIndex (1,2,5),true,(53713/500000)⟩, ⟨areaIndex (2,4,5),true,(205997/500000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 26, 470, 6, 10, 44, 13],⟨areaIndex (1,5,7),true,(53709/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 27, 471, 7, 48, 15, 481],⟨areaIndex (1,7,8),true,(134519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 28, 472, 8, 411, 468],⟨areaIndex (3,5,7),false,(142953/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 29, 473, 9, 11, 12],⟨areaIndex (4,5,7),false,(58241/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 461, 23, 8, 50, 511, 4],⟨areaIndex (0,1,8),true,(116783/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 462, 24, 9, 50, 508, 25],⟨areaIndex (0,2,8),true,(53657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 463, 464, 8, 38, 16, 492],⟨areaIndex (1,2,8),true,(98889/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 5],⟨areaIndex (0,1,3),true,(369713/500000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 11],⟨areaIndex (0,2,3),true,(354539/500000)⟩⟩, .regular ⟨.polynomial 38,[7, 466],⟨areaIndex (1,3,5),true,(734369/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 467],⟨areaIndex (2,3,5),true,(704021/1000000)⟩⟩, .regular ⟨.polynomial 0,[466, 11, 493],⟨areaIndex (0,3,7),false,(105709/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(105709/200000)⟩, ⟨areaIndex (2,3,5),true,(704021/1000000)⟩, ⟨areaIndex (1,3,5),true,(734369/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(354539/500000)⟩, ⟨areaIndex (0,1,3),true,(369713/500000)⟩, ⟨areaIndex (1,2,8),true,(98889/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(53657/250000)⟩, ⟨areaIndex (0,1,8),true,(116783/500000)⟩, ⟨areaIndex (4,5,7),false,(58241/125000)⟩,
   ⟨areaIndex (3,5,7),false,(142953/250000)⟩, ⟨areaIndex (1,7,8),true,(134519/1000000)⟩, ⟨areaIndex (1,5,7),true,(53709/200000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 1,[467, 7, 511],⟨areaIndex (1,3,8),false,(553913/1000000)⟩⟩, .regular ⟨.polynomial 56,[33, 503, 14],⟨areaIndex (0,2,9),true,(41893/100000)⟩⟩,
   .regular ⟨.polynomial 42,[496, 12, 33],⟨areaIndex (1,3,8),true,(21689/62500)⟩⟩, .regular ⟨.polynomial 43,[21, 485, 41],⟨areaIndex (2,3,4),true,(35557/100000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 38, 18],⟨areaIndex (2,4,5),true,(25759/62500)⟩⟩, .regular ⟨.polynomial 58,[21, 36, 474],⟨areaIndex (3,5,7),true,(335089/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 476, 475],⟨areaIndex (4,5,7),true,(318581/1000000)⟩⟩, .regular ⟨.polynomial 4,[528, 491, 10, 503, 471],⟨areaIndex (1,2,3),true,(107483/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[30, 490, 506, 3, 25],⟨areaIndex (1,2,4),true,(54467/500000)⟩⟩, .regular ⟨.polynomial 5,[10, 491, 27, 4, 28],⟨areaIndex (2,5,7),true,(47593/250000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 504, 38, 2, 477],⟨areaIndex (2,3,7),true,(112807/1000000)⟩⟩, .regular ⟨.polynomial 8,[50, 8, 522, 13, 478],⟨areaIndex (3,5,8),true,(122717/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(122717/1000000)⟩, ⟨areaIndex (2,3,7),true,(112807/1000000)⟩, ⟨areaIndex (2,5,7),true,(47593/250000)⟩,
   ⟨areaIndex (1,2,4),true,(54467/500000)⟩, ⟨areaIndex (1,2,3),true,(107483/1000000)⟩, ⟨areaIndex (4,5,7),true,(318581/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(335089/1000000)⟩, ⟨areaIndex (2,4,5),true,(25759/62500)⟩, ⟨areaIndex (2,3,4),true,(35557/100000)⟩,
   ⟨areaIndex (1,3,8),true,(21689/62500)⟩, ⟨areaIndex (0,2,9),true,(41893/100000)⟩, ⟨areaIndex (1,3,8),false,(553913/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 47,[15, 490, 51, 8, 433],⟨areaIndex (0,3,4),true,(23523/200000)⟩⟩, .regular ⟨.polynomial 48,[528, 491, 522, 14, 33],⟨areaIndex (0,3,5),true,(114979/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[3, 7, 496, 8, 31],⟨areaIndex (3,4,7),true,(37819/250000)⟩⟩, .regular ⟨.polynomial 49,[6, 526, 507, 18, 20, 2, 482],⟨areaIndex (2,4,8),true,(99611/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[27, 527, 485, 20, 26, 2, 16],⟨areaIndex (1,5,8),true,(10331/50000)⟩⟩, .regular ⟨.polynomial 12,[7, 528, 486, 20, 32, 3, 17],⟨areaIndex (2,5,8),true,(180923/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 522, 496, 24, 13, 529, 439],⟨areaIndex (0,4,8),true,(4029/40000)⟩⟩, .regular ⟨.polynomial 50,[34, 23, 49, 11, 25, 513, 18],⟨areaIndex (0,2,7),true,(194121/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[504, 32, 47, 518, 18, 514, 485],⟨areaIndex (1,7,9),true,(12997/125000)⟩⟩, .regular ⟨.polynomial 51,[15, 5, 490, 17, 9, 503, 41],⟨areaIndex (3,7,8),true,(4831/40000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 491, 8, 37, 537, 0, 443],⟨areaIndex (0,7,8),true,(19659/200000)⟩⟩, .regular ⟨.polynomial 24,[30, 4, 515],⟨areaIndex (0,1,4),true,(427291/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(427291/1000000)⟩, ⟨areaIndex (0,7,8),true,(19659/200000)⟩, ⟨areaIndex (3,7,8),true,(4831/40000)⟩,
   ⟨areaIndex (1,7,9),true,(12997/125000)⟩, ⟨areaIndex (0,2,7),true,(194121/1000000)⟩, ⟨areaIndex (0,4,8),true,(4029/40000)⟩,
   ⟨areaIndex (2,5,8),true,(180923/1000000)⟩, ⟨areaIndex (1,5,8),true,(10331/50000)⟩, ⟨areaIndex (2,4,8),true,(99611/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(37819/250000)⟩, ⟨areaIndex (0,3,5),true,(114979/1000000)⟩, ⟨areaIndex (0,3,4),true,(23523/200000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 54,[535, 1, 2],⟨areaIndex (0,3,7),true,(31207/100000)⟩⟩, .regular ⟨.polynomial 55,[519, 35, 3],⟨areaIndex (1,3,8),true,(174147/500000)⟩⟩,
   .regular ⟨.polynomial 28,[518, 9, 40],⟨areaIndex (1,4,5),true,(432201/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 509, 12],⟨areaIndex (2,3,4),true,(357083/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 10, 42],⟨areaIndex (2,4,5),true,(82623/200000)⟩⟩, .regular ⟨.polynomial 33,[21],⟨areaIndex (1,2,5),true,(107483/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[31],⟨areaIndex (3,4,5),false,(295979/1000000)⟩⟩, .regular ⟨.polynomial 35,[3],⟨areaIndex (2,4,5),false,(642917/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (2,3,4),false,(117377/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[500, 527, 8, 45, 36, 25],⟨areaIndex (2,3,7),true,(112991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[501, 528, 9, 46, 549, 4, 455],⟨areaIndex (2,5,7),false,(44181/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[502, 9, 546, 42, 502],⟨areaIndex (0,1,8),false,(87837/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(87837/200000)⟩, ⟨areaIndex (2,5,7),false,(44181/100000)⟩, ⟨areaIndex (2,3,7),true,(112991/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(117377/200000)⟩, ⟨areaIndex (2,4,5),false,(642917/1000000)⟩, ⟨areaIndex (3,4,5),false,(295979/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(107483/1000000)⟩, ⟨areaIndex (2,4,5),true,(82623/200000)⟩, ⟨areaIndex (2,3,4),true,(357083/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(432201/1000000)⟩, ⟨areaIndex (1,3,8),true,(174147/500000)⟩, ⟨areaIndex (0,3,7),true,(31207/100000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[503, 10, 547, 43, 22, 38],⟨areaIndex (3,5,8),true,(123049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[503, 529, 18, 44, 17, 535, 519],⟨areaIndex (2,7,8),true,(20853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[38, 16, 15, 549, 547, 516, 31],⟨areaIndex (4,5,8),true,(33173/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 24, 521, 5, 560, 43, 15],⟨areaIndex (0,1,7),true,(51959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 25, 522, 6, 10, 42, 13],⟨areaIndex (1,5,7),true,(134669/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[8, 26, 523, 7, 46, 15, 533],⟨areaIndex (1,7,8),true,(33743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 27, 524, 8, 463, 520],⟨areaIndex (3,5,7),false,(570747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 28, 525, 9, 11, 12],⟨areaIndex (4,5,7),false,(232081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 513, 22, 7, 48, 563, 4],⟨areaIndex (0,1,8),true,(234291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 514, 23, 8, 48, 560, 25],⟨areaIndex (0,2,8),true,(215187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 515, 516, 7, 37, 16, 544],⟨areaIndex (1,2,8),true,(49547/500000)⟩⟩, .regular ⟨.polynomial 36,[24, 5],⟨areaIndex (0,1,3),true,(740117/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(740117/1000000)⟩, ⟨areaIndex (1,2,8),true,(49547/500000)⟩, ⟨areaIndex (0,2,8),true,(215187/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(234291/1000000)⟩, ⟨areaIndex (4,5,7),false,(232081/500000)⟩, ⟨areaIndex (3,5,7),false,(570747/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(33743/250000)⟩, ⟨areaIndex (1,5,7),true,(134669/500000)⟩, ⟨areaIndex (0,1,7),true,(51959/200000)⟩,
   ⟨areaIndex (4,5,8),true,(33173/250000)⟩, ⟨areaIndex (2,7,8),true,(20853/200000)⟩, ⟨areaIndex (3,5,8),true,(123049/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 37,[25, 10],⟨areaIndex (0,2,3),true,(70941/100000)⟩⟩, .regular ⟨.polynomial 38,[7, 518],⟨areaIndex (1,3,5),true,(367411/500000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 519],⟨areaIndex (2,3,5),true,(140823/200000)⟩⟩, .regular ⟨.polynomial 0,[518, 11, 545],⟨areaIndex (0,3,7),false,(131921/250000)⟩⟩,
   .regular ⟨.polynomial 42,[546, 10, 30],⟨areaIndex (1,3,8),true,(348747/1000000)⟩⟩, .regular ⟨.polynomial 64,[11, 32, 521],⟨areaIndex (1,8,9),true,(82987/250000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 536, 39],⟨areaIndex (2,3,4),true,(357267/1000000)⟩⟩, .regular ⟨.polynomial 44,[39, 37, 16],⟨areaIndex (2,4,5),true,(206613/500000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 34, 525],⟨areaIndex (3,5,7),true,(42103/125000)⟩⟩, .regular ⟨.polynomial 46,[18, 527, 526],⟨areaIndex (4,5,7),true,(79673/250000)⟩⟩,
   .regular ⟨.polynomial 4,[579, 542, 9, 554, 522],⟨areaIndex (1,2,3),true,(107527/1000000)⟩⟩, .regular ⟨.polynomial 65,[29, 541, 557, 3, 24],⟨areaIndex (1,2,4),true,(13701/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(13701/125000)⟩, ⟨areaIndex (1,2,3),true,(107527/1000000)⟩, ⟨areaIndex (4,5,7),true,(79673/250000)⟩,
   ⟨areaIndex (3,5,7),true,(42103/125000)⟩, ⟨areaIndex (2,4,5),true,(206613/500000)⟩, ⟨areaIndex (2,3,4),true,(357267/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(82987/250000)⟩, ⟨areaIndex (1,3,8),true,(348747/1000000)⟩, ⟨areaIndex (0,3,7),false,(131921/250000)⟩,
   ⟨areaIndex (2,3,5),true,(140823/200000)⟩, ⟨areaIndex (1,3,5),true,(367411/500000)⟩, ⟨areaIndex (0,2,3),true,(70941/100000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 5,[9, 542, 26, 4, 27],⟨areaIndex (2,5,7),true,(191133/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 555, 36, 2, 528],⟨areaIndex (2,3,7),true,(56521/500000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 9, 573, 12, 529],⟨areaIndex (3,5,8),true,(30789/250000)⟩⟩, .regular ⟨.polynomial 47,[14, 541, 49, 8, 484],⟨areaIndex (0,3,4),true,(11803/100000)⟩⟩,
   .regular ⟨.polynomial 48,[579, 542, 573, 13, 32],⟨areaIndex (0,3,5),true,(23061/200000)⟩⟩, .regular ⟨.polynomial 60,[3, 7, 547, 8, 30],⟨areaIndex (3,4,7),true,(152441/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[577, 12, 567, 13, 30],⟨areaIndex (3,8,9),true,(144141/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 578, 559, 18, 20, 3, 534],⟨areaIndex (2,4,8),true,(6237/62500)⟩⟩,
   .regular ⟨.polynomial 11,[27, 579, 537, 20, 26, 3, 16],⟨areaIndex (1,5,8),true,(207401/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 580, 538, 20, 31, 4, 17],⟨areaIndex (2,5,8),true,(22687/125000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 574, 548, 24, 14, 581, 491],⟨areaIndex (0,4,8),true,(101067/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 3, 540, 16, 8, 553, 39],⟨areaIndex (3,7,8),true,(4871/40000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(4871/40000)⟩, ⟨areaIndex (0,4,8),true,(101067/1000000)⟩, ⟨areaIndex (2,5,8),true,(22687/125000)⟩,
   ⟨areaIndex (1,5,8),true,(207401/1000000)⟩, ⟨areaIndex (2,4,8),true,(6237/62500)⟩, ⟨areaIndex (3,8,9),true,(144141/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(152441/1000000)⟩, ⟨areaIndex (0,3,5),true,(23061/200000)⟩, ⟨areaIndex (0,3,4),true,(11803/100000)⟩,
   ⟨areaIndex (3,5,8),true,(30789/250000)⟩, ⟨areaIndex (2,3,7),true,(56521/500000)⟩, ⟨areaIndex (2,5,7),true,(191133/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 53,[23, 541, 7, 34, 587, 0, 493],⟨areaIndex (0,7,8),true,(98481/1000000)⟩⟩, .regular ⟨.polynomial 24,[28, 2, 565],⟨areaIndex (0,1,4),true,(214179/500000)⟩⟩,
   .regular ⟨.polynomial 54,[585, 1, 2],⟨areaIndex (0,3,7),true,(39157/125000)⟩⟩, .regular ⟨.polynomial 26,[586, 576, 8],⟨areaIndex (0,3,9),true,(330141/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[568, 7, 37],⟨areaIndex (1,4,5),true,(433093/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 559, 11],⟨areaIndex (2,3,4),true,(358483/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 40, 6],⟨areaIndex (2,3,8),true,(169541/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 9, 40],⟨areaIndex (2,4,5),true,(20699/50000)⟩⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(641517/1000000)⟩⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (2,3,4),false,(29301/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[549, 576, 7, 42, 33, 23],⟨areaIndex (2,3,7),true,(56593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[1, 17, 565, 0, 604, 35, 9],⟨areaIndex (0,1,7),true,(65117/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(65117/250000)⟩, ⟨areaIndex (2,3,7),true,(56593/500000)⟩, ⟨areaIndex (2,3,4),false,(29301/50000)⟩,
   ⟨areaIndex (2,4,5),false,(641517/1000000)⟩, ⟨areaIndex (2,4,5),true,(20699/50000)⟩, ⟨areaIndex (2,3,8),true,(169541/500000)⟩,
   ⟨areaIndex (2,3,4),true,(358483/1000000)⟩, ⟨areaIndex (1,4,5),true,(433093/1000000)⟩, ⟨areaIndex (0,3,9),true,(330141/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(39157/125000)⟩, ⟨areaIndex (0,1,4),true,(214179/500000)⟩, ⟨areaIndex (0,7,8),true,(98481/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(740117/1000000)⟩, ⟨areaIndex (0,1,4),true,(214179/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(65117/250000)⟩, ⟨areaIndex (0,2,3),true,(70941/100000)⟩, ⟨areaIndex (0,3,7),true,(39157/125000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(330141/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(433093/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(207401/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(169541/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(641517/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmpppStage0
