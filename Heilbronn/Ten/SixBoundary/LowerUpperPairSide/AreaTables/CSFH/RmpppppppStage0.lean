module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((45169/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((45169/100000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((2876/15625),(788577/1000000)), ((119863/1000000),(313713/500000)), ((21133/200000),(282321/500000)), ((10339/31250),(448587/500000)), ((71/100),(1)), ((119863/1000000),(10856/15625))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(1347089039/1562500000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(95799283/100000000)⟩,
   ⟨areaIndex (2,3,4),false,(54831/100000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,2,9),false,(346725160087/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,9),false,(345082484767/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(9865675473/12500000000)⟩, ⟨areaIndex (0,1,3),false,(407671031323/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(45169/100000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1347089039/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (95799283/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (54831/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (346725160087/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (345082484767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (9865675473/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (407671031323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (45169/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 7 2 3 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 4 2 3 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 2 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 1 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 8 1 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 0 1 4 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,2,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (4,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 4 2 3 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 7 2 3 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 0 3 4 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 0 3 7 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 7 2 3 5 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 8 1 2 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 7 9 0 2 4 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,2,3,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,2,7,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,4,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (3,5,7) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 9 0 2 3 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 5 0 3 4 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hbox hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 37, 36],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 36, 16],⟨areaIndex (1,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 30, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 30, 34, 33, 5],⟨areaIndex (2,4,9),true,(5093/50000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 30, 33, 32, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 5,[37, 26, 36, 29, 8],⟨areaIndex (3,5,9),true,(33371/250000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 22, 43, 36, 10],⟨areaIndex (2,4,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 7,[64, 37, 58, 51, 11],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 24, 46, 3, 9],⟨areaIndex (1,5,7),true,(56133/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 20, 0, 24, 8],⟨areaIndex (1,5,8),true,(107799/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 21, 5, 25, 9],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 58, 5, 65, 42, 60, 11],⟨areaIndex (0,3,7),true,(99293/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(99293/1000000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (1,5,8),true,(107799/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(56133/500000)⟩, ⟨areaIndex (0,2,5),true,(25661/250000)⟩, ⟨areaIndex (2,4,7),true,(25661/250000)⟩,
   ⟨areaIndex (3,5,9),true,(33371/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,9),true,(5093/50000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 49, 32, 57, 7, 52, 16],⟨areaIndex (2,3,7),true,(120017/1000000)⟩⟩, .regular ⟨.polynomial 13,[24, 58, 39, 51, 2, 50, 11],⟨areaIndex (2,5,7),true,(11951/100000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 3, 36, 6, 64, 46, 15],⟨areaIndex (0,3,8),true,(2463/25000)⟩⟩, .regular ⟨.polynomial 15,[55, 1, 38, 59, 52, 47, 16],⟨areaIndex (1,3,7),true,(51377/500000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 42, 32, 58, 53, 5, 13],⟨areaIndex (1,5,7),true,(72189/500000)⟩⟩, .regular ⟨.polynomial 17,[55, 64, 68, 51, 74, 30, 26],⟨areaIndex (5,7,9),true,(125609/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[74, 6, 2],⟨areaIndex (0,1,3),true,(295047/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 45, 37],⟨areaIndex (2,3,8),true,(306017/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 46, 34],⟨areaIndex (2,4,8),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 46, 3],⟨areaIndex (2,5,9),true,(338119/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[52],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 23,[74],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,9),true,(338119/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(72161/250000)⟩, ⟨areaIndex (2,3,8),true,(306017/1000000)⟩, ⟨areaIndex (0,1,3),true,(295047/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(125609/1000000)⟩, ⟨areaIndex (1,5,7),true,(72189/500000)⟩, ⟨areaIndex (1,3,7),true,(51377/500000)⟩,
   ⟨areaIndex (0,3,8),true,(2463/25000)⟩, ⟨areaIndex (2,5,7),true,(11951/100000)⟩, ⟨areaIndex (2,3,7),true,(120017/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[57],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[56],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[37, 11, 15, 83, 80, 68, 58],⟨areaIndex (2,7,9),true,(2911/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[36, 62, 75, 84, 80, 68, 49],⟨areaIndex (3,4,7),true,(103647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[34, 1, 76, 83, 14, 9, 46],⟨areaIndex (3,7,8),true,(24499/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[35, 2, 77, 84, 80, 9, 42],⟨areaIndex (4,7,8),true,(59619/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[35, 47, 14, 68, 77, 64, 63],⟨areaIndex (2,3,7),true,(40141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[36, 48, 15, 69, 73, 28, 10],⟨areaIndex (2,7,9),true,(120309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 53, 19, 1, 8],⟨areaIndex (3,5,7),false,(313463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 53, 23, 14, 92, 15, 91],⟨areaIndex (0,1,8),true,(116803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 54, 24, 15, 10],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (0,1,8),true,(116803/1000000)⟩, ⟨areaIndex (3,5,7),false,(313463/500000)⟩,
   ⟨areaIndex (2,7,9),true,(120309/1000000)⟩, ⟨areaIndex (2,3,7),true,(40141/250000)⟩, ⟨areaIndex (4,7,8),true,(59619/500000)⟩,
   ⟨areaIndex (3,7,8),true,(24499/200000)⟩, ⟨areaIndex (3,4,7),true,(103647/1000000)⟩, ⟨areaIndex (2,7,9),true,(2911/25000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 55, 25, 16, 69, 37],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 7, 63, 5, 95, 18, 2],⟨areaIndex (0,1,7),true,(7811/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[39, 54, 24, 31, 93, 14],⟨areaIndex (0,2,7),true,(93717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[40, 55, 25, 32, 70, 60, 33],⟨areaIndex (3,7,9),true,(97713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[3, 9, 66, 33, 16, 91, 88],⟨areaIndex (0,5,7),true,(18953/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[4, 10, 67, 34, 85, 79, 31],⟨areaIndex (1,5,7),true,(8913/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[8, 53, 12, 61, 81, 0],⟨areaIndex (1,5,8),true,(129393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[9, 54, 13, 62, 75, 29],⟨areaIndex (2,5,8),true,(60339/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 32, 12],⟨areaIndex (0,2,3),true,(176787/500000)⟩⟩, .regular ⟨.polynomial 27,[6, 92, 12],⟨areaIndex (0,2,9),true,(153513/500000)⟩⟩,
   .regular ⟨.polynomial 0,[50, 83, 4],⟨areaIndex (4,5,7),false,(610317/1000000)⟩⟩, .regular ⟨.polynomial 1,[51, 4, 62],⟨areaIndex (1,4,8),false,(41199/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(41199/62500)⟩, ⟨areaIndex (4,5,7),false,(610317/1000000)⟩, ⟨areaIndex (0,2,9),true,(153513/500000)⟩,
   ⟨areaIndex (0,2,3),true,(176787/500000)⟩, ⟨areaIndex (2,5,8),true,(60339/500000)⟩, ⟨areaIndex (1,5,8),true,(129393/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(8913/50000)⟩, ⟨areaIndex (0,5,7),true,(18953/125000)⟩, ⟨areaIndex (3,7,9),true,(97713/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(93717/1000000)⟩, ⟨areaIndex (0,1,7),true,(7811/62500)⟩, ⟨areaIndex (2,4,8),false,(673371/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[23, 4, 67],⟨areaIndex (2,3,8),false,(346661/500000)⟩⟩, .regular ⟨.polynomial 29,[17, 75, 19],⟨areaIndex (2,3,8),true,(376059/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[43, 76, 19],⟨areaIndex (2,4,8),true,(157441/500000)⟩⟩, .regular ⟨.polynomial 31,[37, 18, 33],⟨areaIndex (2,5,9),true,(91357/250000)⟩⟩,
   .regular ⟨.polynomial 32,[67, 21, 63],⟨areaIndex (4,5,7),true,(152619/500000)⟩⟩, .regular ⟨.polynomial 33,[111, 85, 29, 99, 60],⟨areaIndex (1,2,5),true,(20553/200000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 40, 30, 22, 29],⟨areaIndex (0,2,7),true,(95979/1000000)⟩⟩, .regular ⟨.polynomial 3,[88, 3, 86, 85, 30],⟨areaIndex (2,4,9),true,(14859/125000)⟩⟩,
   .regular ⟨.polynomial 35,[88, 82, 24, 12, 7],⟨areaIndex (2,5,7),true,(60519/500000)⟩⟩, .regular ⟨.polynomial 5,[89, 78, 88, 81, 30],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 79, 89, 80, 31],⟨areaIndex (3,8,9),true,(142557/1000000)⟩⟩, .regular ⟨.polynomial 37,[114, 80, 111, 3, 32],⟨areaIndex (0,4,9),true,(91843/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(91843/500000)⟩, ⟨areaIndex (3,8,9),true,(142557/1000000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (2,5,7),true,(60519/500000)⟩, ⟨areaIndex (2,4,9),true,(14859/125000)⟩, ⟨areaIndex (0,2,7),true,(95979/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(20553/200000)⟩, ⟨areaIndex (4,5,7),true,(152619/500000)⟩, ⟨areaIndex (2,5,9),true,(91357/250000)⟩,
   ⟨areaIndex (2,4,8),true,(157441/500000)⟩, ⟨areaIndex (2,3,8),true,(376059/1000000)⟩, ⟨areaIndex (2,3,8),false,(346661/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[105, 7, 97, 90, 64],⟨areaIndex (2,4,7),true,(26353/250000)⟩⟩, .regular ⟨.polynomial 38,[91, 82, 5, 85, 34],⟨areaIndex (4,5,9),true,(247049/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 83, 6, 84, 35],⟨areaIndex (4,8,9),true,(131827/1000000)⟩⟩, .regular ⟨.polynomial 9,[101, 74, 21, 78, 16],⟨areaIndex (1,5,8),true,(66457/500000)⟩⟩,
   .regular ⟨.polynomial 10,[94, 75, 7, 79, 17],⟨areaIndex (2,5,8),true,(24839/200000)⟩⟩, .regular ⟨.polynomial 40,[19, 86, 5, 96, 42],⟨areaIndex (0,3,9),true,(149137/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 121, 14, 118, 97, 117, 41],⟨areaIndex (0,4,9),true,(39171/200000)⟩⟩, .regular ⟨.polynomial 11,[99, 114, 9, 12, 98, 26, 67],⟨areaIndex (0,3,7),true,(58923/500000)⟩⟩,
   .regular ⟨.polynomial 13,[79, 113, 94, 106, 3, 105, 20],⟨areaIndex (2,5,7),true,(64277/500000)⟩⟩, .regular ⟨.polynomial 42,[102, 27, 93, 112, 101, 106, 70],⟨areaIndex (1,3,7),true,(13371/125000)⟩⟩,
   .regular ⟨.polynomial 43,[122, 1, 41, 46, 2, 100, 45],⟨areaIndex (0,4,7),true,(69493/500000)⟩⟩, .regular ⟨.polynomial 14,[123, 6, 93, 47, 121, 103, 72],⟨areaIndex (0,3,8),true,(59737/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(59737/500000)⟩, ⟨areaIndex (0,4,7),true,(69493/500000)⟩, ⟨areaIndex (1,3,7),true,(13371/125000)⟩,
   ⟨areaIndex (2,5,7),true,(64277/500000)⟩, ⟨areaIndex (0,3,7),true,(58923/500000)⟩, ⟨areaIndex (0,4,9),true,(39171/200000)⟩,
   ⟨areaIndex (0,3,9),true,(149137/1000000)⟩, ⟨areaIndex (2,5,8),true,(24839/200000)⟩, ⟨areaIndex (1,5,8),true,(66457/500000)⟩,
   ⟨areaIndex (4,8,9),true,(131827/1000000)⟩, ⟨areaIndex (4,5,9),true,(247049/1000000)⟩, ⟨areaIndex (2,4,7),true,(26353/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[32, 48, 119, 104, 6, 3, 72],⟨areaIndex (0,3,7),true,(64361/500000)⟩⟩, .regular ⟨.polynomial 45,[15, 12, 21, 44, 104, 20, 48],⟨areaIndex (4,7,9),true,(20171/200000)⟩⟩,
   .regular ⟨.polynomial 46,[119, 85, 112, 100, 20, 43, 75],⟨areaIndex (1,7,8),true,(48461/500000)⟩⟩, .regular ⟨.polynomial 47,[105, 122, 126, 42, 51, 1, 81],⟨areaIndex (5,7,9),true,(28641/200000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 3, 6],⟨areaIndex (0,1,3),true,(180333/500000)⟩⟩, .regular ⟨.polynomial 48,[22, 4, 45],⟨areaIndex (0,2,3),true,(77053/200000)⟩⟩,
   .regular ⟨.polynomial 49,[23, 125, 45],⟨areaIndex (0,2,9),true,(38661/125000)⟩⟩, .regular ⟨.polynomial 50,[7, 127, 98],⟨areaIndex (0,3,5),true,(152737/500000)⟩⟩,
   .regular ⟨.polynomial 51,[117, 5, 49],⟨areaIndex (1,4,8),true,(7729/25000)⟩⟩, .regular ⟨.polynomial 52,[56, 16, 100],⟨areaIndex (2,3,8),false,(137961/200000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 49, 6],⟨areaIndex (2,5,9),true,(98017/250000)⟩⟩, .regular ⟨.polynomial 22,[27],⟨areaIndex (2,4,5),false,(110141/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(110141/125000)⟩, ⟨areaIndex (2,5,9),true,(98017/250000)⟩, ⟨areaIndex (2,3,8),false,(137961/200000)⟩,
   ⟨areaIndex (1,4,8),true,(7729/25000)⟩, ⟨areaIndex (0,3,5),true,(152737/500000)⟩, ⟨areaIndex (0,2,9),true,(38661/125000)⟩,
   ⟨areaIndex (0,2,3),true,(77053/200000)⟩, ⟨areaIndex (0,1,3),true,(180333/500000)⟩, ⟨areaIndex (5,7,9),true,(28641/200000)⟩,
   ⟨areaIndex (1,7,8),true,(48461/500000)⟩, ⟨areaIndex (4,7,9),true,(20171/200000)⟩, ⟨areaIndex (0,3,7),true,(64361/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[22],⟨areaIndex (2,5,9),false,(752951/1000000)⟩⟩, .regular ⟨.polynomial 53,[2],⟨areaIndex (4,5,9),false,(151983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[95, 123, 15, 48, 7, 127, 30],⟨areaIndex (2,7,9),true,(61291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, false⟩,[95, 121, 134, 49, 137, 6, 24],⟨areaIndex (4,7,8),true,(64579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[93, 1, 135, 33, 8, 120, 30],⟨areaIndex (3,5,7),true,(311899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[94, 2, 136, 34, 17, 39, 30],⟨areaIndex (3,7,8),true,(157079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[95, 3, 137, 35, 141, 120, 28],⟨areaIndex (4,5,7),true,(156319/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[95, 0, 49, 128, 137, 124, 123],⟨areaIndex (2,3,7),true,(161541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[96, 1, 50, 129, 137, 122],⟨areaIndex (2,4,7),true,(106193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[97, 2, 51, 130, 134, 37, 10],⟨areaIndex (2,7,9),true,(6489/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[69, 5, 25, 2, 16, 70],⟨areaIndex (0,2,7),true,(13037/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[70, 6, 26, 3, 70],⟨areaIndex (3,5,7),false,(123381/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(123381/200000)⟩, ⟨areaIndex (0,2,7),true,(13037/125000)⟩, ⟨areaIndex (2,7,9),true,(6489/50000)⟩,
   ⟨areaIndex (2,4,7),true,(106193/1000000)⟩, ⟨areaIndex (2,3,7),true,(161541/1000000)⟩, ⟨areaIndex (4,5,7),true,(156319/500000)⟩,
   ⟨areaIndex (3,7,8),true,(157079/1000000)⟩, ⟨areaIndex (3,5,7),true,(311899/1000000)⟩, ⟨areaIndex (4,7,8),true,(64579/500000)⟩,
   ⟨areaIndex (2,7,9),true,(61291/500000)⟩, ⟨areaIndex (4,5,9),false,(151983/250000)⟩, ⟨areaIndex (2,5,9),false,(752951/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[71, 115, 31, 46, 154, 19, 153],⟨areaIndex (0,1,8),true,(129651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[72, 116, 32, 47, 142, 137, 101],⟨areaIndex (1,4,8),false,(160251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[73, 117, 33, 48, 131, 14],⟨areaIndex (2,4,8),false,(653913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[17, 9, 125, 7, 157, 22, 2],⟨areaIndex (0,1,7),true,(137669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 9, 31, 7, 131, 121, 42],⟨areaIndex (3,7,9),true,(55309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 13, 127, 8, 47, 139, 37],⟨areaIndex (1,5,7),true,(95873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 113, 12, 121, 25, 159, 2],⟨areaIndex (0,1,8),true,(28017/200000)⟩⟩, .regular ⟨.polynomial 54,[28, 114],⟨areaIndex (1,4,5),true,(174193/250000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 31, 12],⟨areaIndex (0,2,3),true,(394559/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 152, 11],⟨areaIndex (0,2,9),true,(81769/250000)⟩⟩,
   .regular ⟨.polynomial 0,[110, 143, 4],⟨areaIndex (4,5,7),false,(596831/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 133, 17],⟨areaIndex (2,3,8),true,(20581/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(20581/50000)⟩, ⟨areaIndex (4,5,7),false,(596831/1000000)⟩, ⟨areaIndex (0,2,9),true,(81769/250000)⟩,
   ⟨areaIndex (0,2,3),true,(394559/1000000)⟩, ⟨areaIndex (1,4,5),true,(174193/250000)⟩, ⟨areaIndex (0,1,8),true,(28017/200000)⟩,
   ⟨areaIndex (1,5,7),true,(95873/500000)⟩, ⟨areaIndex (3,7,9),true,(55309/500000)⟩, ⟨areaIndex (0,1,7),true,(137669/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(653913/1000000)⟩, ⟨areaIndex (1,4,8),false,(160251/250000)⟩, ⟨areaIndex (0,1,8),true,(129651/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[39, 14, 32],⟨areaIndex (2,5,9),true,(401539/1000000)⟩⟩, .regular ⟨.polynomial 55,[128, 19, 120],⟨areaIndex (3,5,7),true,(343079/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[125, 22, 121],⟨areaIndex (4,5,7),true,(157579/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 42, 87, 19, 86],⟨areaIndex (0,2,7),true,(52807/500000)⟩⟩,
   .regular ⟨.polynomial 56,[58, 143, 153, 144, 27],⟨areaIndex (1,2,3),true,(98411/1000000)⟩⟩, .regular ⟨.polynomial 57,[59, 57, 154, 143, 28],⟨areaIndex (1,2,4),true,(50971/500000)⟩⟩,
   .regular ⟨.polynomial 3,[147, 5, 145, 144, 89],⟨areaIndex (2,4,9),true,(123587/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 136, 146, 137, 88],⟨areaIndex (3,8,9),true,(38341/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 5, 153, 146, 120],⟨areaIndex (2,4,7),true,(21931/200000)⟩⟩, .regular ⟨.polynomial 38,[147, 138, 2, 141, 31],⟨areaIndex (2,3,4),true,(7817/62500)⟩⟩,
   .regular ⟨.polynomial 38,[148, 139, 3, 142, 91],⟨areaIndex (4,5,9),true,(124241/500000)⟩⟩, .regular ⟨.polynomial 9,[15, 130, 17, 134, 12],⟨areaIndex (1,5,8),true,(138451/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(138451/1000000)⟩, ⟨areaIndex (4,5,9),true,(124241/500000)⟩, ⟨areaIndex (2,3,4),true,(7817/62500)⟩,
   ⟨areaIndex (2,4,7),true,(21931/200000)⟩, ⟨areaIndex (3,8,9),true,(38341/250000)⟩, ⟨areaIndex (2,4,9),true,(123587/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(50971/500000)⟩, ⟨areaIndex (1,2,3),true,(98411/1000000)⟩, ⟨areaIndex (0,2,7),true,(52807/500000)⟩,
   ⟨areaIndex (4,5,7),true,(157579/500000)⟩, ⟨areaIndex (3,5,7),true,(343079/1000000)⟩, ⟨areaIndex (2,5,9),true,(401539/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[150, 131, 51, 135, 13],⟨areaIndex (2,5,8),true,(32043/250000)⟩⟩, .regular ⟨.polynomial 40,[15, 142, 54, 152, 98],⟨areaIndex (0,3,9),true,(15893/100000)⟩⟩,
   .regular ⟨.polynomial 13,[133, 8, 148, 18, 1, 159, 24],⟨areaIndex (2,5,7),true,(134477/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 21, 147, 166, 155, 160, 39],⟨areaIndex (1,3,7),true,(55141/500000)⟩⟩,
   .regular ⟨.polynomial 14,[176, 3, 146, 100, 174, 156, 40],⟨areaIndex (0,3,8),true,(60037/500000)⟩⟩, .regular ⟨.polynomial 44,[24, 101, 172, 157, 3, 2, 40],⟨areaIndex (0,3,7),true,(38773/250000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 137, 22, 152, 72, 38, 42],⟨areaIndex (1,7,8),true,(19873/200000)⟩⟩, .regular ⟨.polynomial 58,[159, 174, 47, 33, 103, 26, 134],⟨areaIndex (5,7,9),true,(153371/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[28, 2, 4],⟨areaIndex (0,1,3),true,(403043/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 3, 37],⟨areaIndex (0,2,3),true,(422247/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 178, 149],⟨areaIndex (0,3,5),true,(153037/500000)⟩⟩, .regular ⟨.polynomial 51,[168, 4, 43],⟨areaIndex (1,4,8),true,(321523/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(321523/1000000)⟩, ⟨areaIndex (0,3,5),true,(153037/500000)⟩, ⟨areaIndex (0,2,3),true,(422247/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(403043/1000000)⟩, ⟨areaIndex (5,7,9),true,(153371/1000000)⟩, ⟨areaIndex (1,7,8),true,(19873/200000)⟩,
   ⟨areaIndex (0,3,7),true,(38773/250000)⟩, ⟨areaIndex (0,3,8),true,(60037/500000)⟩, ⟨areaIndex (1,3,7),true,(55141/500000)⟩,
   ⟨areaIndex (2,5,7),true,(134477/1000000)⟩, ⟨areaIndex (0,3,9),true,(15893/100000)⟩, ⟨areaIndex (2,5,8),true,(32043/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 52,[107, 11, 151],⟨areaIndex (2,3,8),false,(171457/250000)⟩⟩, .regular ⟨.polynomial 21,[10, 39, 5],⟨areaIndex (2,5,9),true,(104407/250000)⟩⟩,
   .regular ⟨.polynomial 53,[15],⟨areaIndex (2,5,9),false,(375759/500000)⟩⟩, .regular ⟨.polynomial 53,[1],⟨areaIndex (4,5,9),false,(145593/250000)⟩⟩,
   .regular ⟨.polynomial 25,[18],⟨areaIndex (2,4,5),false,(54683/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[147, 13, 11, 37, 187, 5, 159],⟨areaIndex (4,7,8),true,(34117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[143, 44, 185, 26, 13, 30, 22],⟨areaIndex (3,7,8),true,(164243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[143, 28, 37, 176, 26, 21, 171],⟨areaIndex (2,3,7),true,(522/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[144, 29, 38, 177, 181, 25, 6],⟨areaIndex (2,7,9),true,(66949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[116, 31, 18, 1, 11, 117],⟨areaIndex (0,2,7),true,(113987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[117, 32, 19, 2, 117],⟨areaIndex (3,5,7),false,(605483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[118, 162, 22, 35, 29, 183, 147],⟨areaIndex (1,4,8),false,(635583/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(635583/1000000)⟩, ⟨areaIndex (3,5,7),false,(605483/1000000)⟩, ⟨areaIndex (0,2,7),true,(113987/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(66949/500000)⟩, ⟨areaIndex (2,3,7),true,(522/3125)⟩, ⟨areaIndex (3,7,8),true,(164243/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(34117/250000)⟩, ⟨areaIndex (2,4,5),false,(54683/62500)⟩, ⟨areaIndex (4,5,9),false,(145593/250000)⟩,
   ⟨areaIndex (2,5,9),false,(375759/500000)⟩, ⟨areaIndex (2,5,9),true,(104407/250000)⟩, ⟨areaIndex (2,3,8),false,(171457/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[119, 163, 23, 36, 26, 7],⟨areaIndex (2,4,8),false,(643903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 6, 171, 5, 203, 16, 42],⟨areaIndex (0,1,7),true,(14651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 35, 23, 29, 177, 167, 88],⟨areaIndex (3,7,9),true,(111321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 9, 173, 30, 93, 43, 27],⟨areaIndex (1,5,7),true,(38927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 159, 9, 167, 19, 205, 2],⟨areaIndex (0,1,8),true,(3721/25000)⟩⟩, .regular ⟨.polynomial 54,[22, 160],⟨areaIndex (1,4,5),true,(139843/200000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 24, 10],⟨areaIndex (0,2,3),true,(436119/1000000)⟩⟩, .regular ⟨.polynomial 0,[155, 188, 3],⟨areaIndex (4,5,7),false,(296971/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 178, 13],⟨areaIndex (2,3,8),true,(424283/1000000)⟩⟩, .regular ⟨.polynomial 31,[30, 12, 25],⟨areaIndex (2,5,9),true,(210873/500000)⟩⟩,
   .regular ⟨.polynomial 55,[173, 15, 165],⟨areaIndex (3,5,7),true,(350243/1000000)⟩⟩, .regular ⟨.polynomial 32,[170, 17, 166],⟨areaIndex (4,5,7),true,(80617/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(80617/250000)⟩, ⟨areaIndex (3,5,7),true,(350243/1000000)⟩, ⟨areaIndex (2,5,9),true,(210873/500000)⟩,
   ⟨areaIndex (2,3,8),true,(424283/1000000)⟩, ⟨areaIndex (4,5,7),false,(296971/500000)⟩, ⟨areaIndex (0,2,3),true,(436119/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(139843/200000)⟩, ⟨areaIndex (0,1,8),true,(3721/25000)⟩, ⟨areaIndex (1,5,7),true,(38927/200000)⟩,
   ⟨areaIndex (3,7,9),true,(111321/1000000)⟩, ⟨areaIndex (0,1,7),true,(14651/100000)⟩, ⟨areaIndex (2,4,8),false,(643903/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 59,[214, 186, 132, 42, 162],⟨areaIndex (1,2,5),true,(52737/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 34, 133, 17, 132],⟨areaIndex (0,2,7),true,(29011/250000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 189, 199, 190, 23],⟨areaIndex (1,2,3),true,(49467/500000)⟩⟩, .regular ⟨.polynomial 57,[2, 44, 200, 189, 24],⟨areaIndex (1,2,4),true,(103227/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 6, 191, 190, 135],⟨areaIndex (2,4,9),true,(129317/1000000)⟩⟩, .regular ⟨.polynomial 60,[10, 182, 213, 192, 134],⟨areaIndex (0,3,9),true,(168853/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 183, 193, 184, 135],⟨areaIndex (3,8,9),true,(157213/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 7, 200, 193, 167],⟨areaIndex (2,4,7),true,(11097/100000)⟩⟩,
   .regular ⟨.polynomial 38,[194, 185, 3, 188, 28],⟨areaIndex (2,3,4),true,(32869/250000)⟩⟩, .regular ⟨.polynomial 38,[195, 186, 4, 189, 138],⟨areaIndex (4,5,9),true,(250223/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 177, 18, 181, 14],⟨areaIndex (1,5,8),true,(139959/1000000)⟩⟩, .regular ⟨.polynomial 10,[197, 178, 44, 182, 15],⟨areaIndex (2,5,8),true,(129723/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(129723/1000000)⟩, ⟨areaIndex (1,5,8),true,(139959/1000000)⟩, ⟨areaIndex (4,5,9),true,(250223/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(32869/250000)⟩, ⟨areaIndex (2,4,7),true,(11097/100000)⟩, ⟨areaIndex (3,8,9),true,(157213/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(168853/1000000)⟩, ⟨areaIndex (2,4,9),true,(129317/1000000)⟩, ⟨areaIndex (1,2,4),true,(103227/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(49467/500000)⟩, ⟨areaIndex (0,2,7),true,(29011/250000)⟩, ⟨areaIndex (1,2,5),true,(52737/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[179, 8, 194, 18, 0, 205, 24],⟨areaIndex (2,5,7),true,(34099/250000)⟩⟩, .regular ⟨.polynomial 42,[4, 21, 193, 212, 201, 206, 32],⟨areaIndex (1,3,7),true,(112901/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[222, 2, 192, 146, 220, 202, 33],⟨areaIndex (0,3,8),true,(121137/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 147, 218, 203, 9, 2, 36],⟨areaIndex (0,3,7),true,(31571/200000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 183, 22, 198, 15, 34, 35],⟨areaIndex (1,7,8),true,(50873/500000)⟩⟩, .regular ⟨.polynomial 58,[205, 220, 42, 32, 149, 26, 180],⟨areaIndex (5,7,9),true,(155113/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[28, 2, 4],⟨areaIndex (0,1,3),true,(208633/500000)⟩⟩, .regular ⟨.polynomial 48,[17, 3, 35],⟨areaIndex (0,2,3),true,(440939/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 224, 195],⟨areaIndex (0,3,5),true,(307137/1000000)⟩⟩, .regular ⟨.polynomial 51,[214, 4, 39],⟨areaIndex (1,4,8),true,(165607/500000)⟩⟩,
   .regular ⟨.polynomial 52,[153, 10, 197],⟨areaIndex (2,3,8),false,(684277/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 38, 5],⟨areaIndex (2,5,9),true,(425407/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(425407/1000000)⟩, ⟨areaIndex (2,3,8),false,(684277/1000000)⟩, ⟨areaIndex (1,4,8),true,(165607/500000)⟩,
   ⟨areaIndex (0,3,5),true,(307137/1000000)⟩, ⟨areaIndex (0,2,3),true,(440939/1000000)⟩, ⟨areaIndex (0,1,3),true,(208633/500000)⟩,
   ⟨areaIndex (5,7,9),true,(155113/1000000)⟩, ⟨areaIndex (1,7,8),true,(50873/500000)⟩, ⟨areaIndex (0,3,7),true,(31571/200000)⟩,
   ⟨areaIndex (0,3,8),true,(121137/1000000)⟩, ⟨areaIndex (1,3,7),true,(112901/1000000)⟩, ⟨areaIndex (2,5,7),true,(34099/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 53,[14],⟨areaIndex (2,5,9),false,(749777/1000000)⟩⟩, .regular ⟨.polynomial 53,[1],⟨areaIndex (4,5,9),false,(574593/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (2,4,5),false,(217131/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[193, 13, 11, 37, 233, 5, 205],⟨areaIndex (4,7,8),true,(139119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[189, 43, 231, 26, 13, 31, 21],⟨areaIndex (3,7,8),true,(167829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[189, 29, 37, 222, 26, 20, 217],⟨areaIndex (2,3,7),true,(168893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[190, 30, 38, 223, 227, 25, 6],⟨areaIndex (2,7,9),true,(34021/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[162, 32, 18, 1, 11, 163],⟨areaIndex (0,2,7),true,(118261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[163, 33, 19, 2, 163],⟨areaIndex (3,5,7),false,(601711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[164, 208, 21, 36, 29, 229, 193],⟨areaIndex (1,4,8),false,(126739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[165, 209, 22, 37, 25, 7],⟨areaIndex (2,4,8),false,(127289/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 6, 217, 5, 249, 16, 42],⟨areaIndex (0,1,7),true,(150853/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(150853/1000000)⟩, ⟨areaIndex (2,4,8),false,(127289/200000)⟩, ⟨areaIndex (1,4,8),false,(126739/200000)⟩,
   ⟨areaIndex (3,5,7),false,(601711/1000000)⟩, ⟨areaIndex (0,2,7),true,(118261/1000000)⟩, ⟨areaIndex (2,7,9),true,(34021/250000)⟩,
   ⟨areaIndex (2,3,7),true,(168893/1000000)⟩, ⟨areaIndex (3,7,8),true,(167829/1000000)⟩, ⟨areaIndex (4,7,8),true,(139119/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(217131/250000)⟩, ⟨areaIndex (4,5,9),false,(574593/1000000)⟩, ⟨areaIndex (2,5,9),false,(749777/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 36, 23, 28, 223, 213, 134],⟨areaIndex (3,7,9),true,(111677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 9, 219, 29, 36, 43, 26],⟨areaIndex (1,5,7),true,(99123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 205, 9, 213, 19, 251, 2],⟨areaIndex (0,1,8),true,(7603/50000)⟩⟩, .regular ⟨.polynomial 54,[22, 206],⟨areaIndex (1,4,5),true,(175399/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 24, 10],⟨areaIndex (0,2,3),true,(445009/1000000)⟩⟩, .regular ⟨.polynomial 0,[201, 234, 3],⟨areaIndex (4,5,7),false,(590331/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 224, 13],⟨areaIndex (2,3,8),true,(214861/500000)⟩⟩, .regular ⟨.polynomial 31,[30, 12, 25],⟨areaIndex (2,5,9),true,(427593/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[219, 15, 211],⟨areaIndex (3,5,7),true,(353829/1000000)⟩⟩, .regular ⟨.polynomial 32,[216, 17, 212],⟨areaIndex (4,5,7),true,(325119/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[260, 232, 178, 42, 208],⟨areaIndex (1,2,5),true,(105881/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 34, 179, 17, 178],⟨areaIndex (0,2,7),true,(118873/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(118873/1000000)⟩, ⟨areaIndex (1,2,5),true,(105881/1000000)⟩, ⟨areaIndex (4,5,7),true,(325119/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(353829/1000000)⟩, ⟨areaIndex (2,5,9),true,(427593/1000000)⟩, ⟨areaIndex (2,3,8),true,(214861/500000)⟩,
   ⟨areaIndex (4,5,7),false,(590331/1000000)⟩, ⟨areaIndex (0,2,3),true,(445009/1000000)⟩, ⟨areaIndex (1,4,5),true,(175399/250000)⟩,
   ⟨areaIndex (0,1,8),true,(7603/50000)⟩, ⟨areaIndex (1,5,7),true,(99123/500000)⟩, ⟨areaIndex (3,7,9),true,(111677/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 56,[1, 235, 245, 236, 23],⟨areaIndex (1,2,3),true,(49607/500000)⟩⟩, .regular ⟨.polynomial 57,[2, 44, 246, 235, 24],⟨areaIndex (1,2,4),true,(104343/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[41, 6, 237, 236, 181],⟨areaIndex (2,4,9),true,(66571/500000)⟩⟩, .regular ⟨.polynomial 60,[10, 228, 259, 238, 180],⟨areaIndex (0,3,9),true,(34311/200000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 229, 239, 230, 181],⟨areaIndex (3,8,9),true,(79433/500000)⟩⟩, .regular ⟨.polynomial 6,[3, 7, 246, 239, 213],⟨areaIndex (2,4,7),true,(27923/250000)⟩⟩,
   .regular ⟨.polynomial 38,[240, 231, 3, 234, 28],⟨areaIndex (2,3,4),true,(1071/8000)⟩⟩, .regular ⟨.polynomial 38,[241, 232, 4, 235, 184],⟨areaIndex (4,5,9),true,(125693/500000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 223, 18, 227, 14],⟨areaIndex (1,5,8),true,(141759/1000000)⟩⟩, .regular ⟨.polynomial 10,[243, 224, 44, 228, 15],⟨areaIndex (2,5,8),true,(130819/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[225, 8, 240, 18, 0, 251, 24],⟨areaIndex (2,5,7),true,(137477/1000000)⟩⟩, .regular ⟨.polynomial 42,[4, 21, 239, 258, 247, 252, 32],⟨areaIndex (1,3,7),true,(28707/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(28707/250000)⟩, ⟨areaIndex (2,5,7),true,(137477/1000000)⟩, ⟨areaIndex (2,5,8),true,(130819/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(141759/1000000)⟩, ⟨areaIndex (4,5,9),true,(125693/500000)⟩, ⟨areaIndex (2,3,4),true,(1071/8000)⟩,
   ⟨areaIndex (2,4,7),true,(27923/250000)⟩, ⟨areaIndex (3,8,9),true,(79433/500000)⟩, ⟨areaIndex (0,3,9),true,(34311/200000)⟩,
   ⟨areaIndex (2,4,9),true,(66571/500000)⟩, ⟨areaIndex (1,2,4),true,(104343/1000000)⟩, ⟨areaIndex (1,2,3),true,(49607/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 14,[268, 2, 238, 192, 266, 248, 33],⟨areaIndex (0,3,8),true,(122181/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 193, 264, 249, 9, 2, 36],⟨areaIndex (0,3,7),true,(159093/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 229, 22, 244, 15, 34, 35],⟨areaIndex (1,7,8),true,(51629/500000)⟩⟩, .regular ⟨.polynomial 58,[251, 266, 42, 32, 195, 26, 226],⟨areaIndex (5,7,9),true,(3123/20000)⟩⟩,
   .regular ⟨.polynomial 18,[28, 2, 4],⟨areaIndex (0,1,3),true,(212387/500000)⟩⟩, .regular ⟨.polynomial 48,[17, 3, 35],⟨areaIndex (0,2,3),true,(446859/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 270, 241],⟨areaIndex (0,3,5),true,(308181/1000000)⟩⟩, .regular ⟨.polynomial 51,[260, 4, 39],⟨areaIndex (1,4,8),true,(335377/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[199, 10, 243],⟨areaIndex (2,3,8),false,(683181/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 38, 5],⟨areaIndex (2,5,9),true,(429711/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14],⟨areaIndex (2,5,9),false,(374307/500000)⟩⟩, .regular ⟨.polynomial 53,[1],⟨areaIndex (4,5,9),false,(570289/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(570289/1000000)⟩, ⟨areaIndex (2,5,9),false,(374307/500000)⟩, ⟨areaIndex (2,5,9),true,(429711/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(683181/1000000)⟩, ⟨areaIndex (1,4,8),true,(335377/1000000)⟩, ⟨areaIndex (0,3,5),true,(308181/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(446859/1000000)⟩, ⟨areaIndex (0,1,3),true,(212387/500000)⟩, ⟨areaIndex (5,7,9),true,(3123/20000)⟩,
   ⟨areaIndex (1,7,8),true,(51629/500000)⟩, ⟨areaIndex (0,3,7),true,(159093/1000000)⟩, ⟨areaIndex (0,3,8),true,(122181/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[17],⟨areaIndex (2,4,5),false,(6929/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[239, 13, 11, 37, 279, 5, 251],⟨areaIndex (4,7,8),true,(140293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[235, 43, 277, 26, 13, 31, 21],⟨areaIndex (3,7,8),true,(84857/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[235, 29, 37, 268, 26, 20, 263],⟨areaIndex (2,3,7),true,(84877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[236, 30, 38, 269, 273, 25, 6],⟨areaIndex (2,7,9),true,(137547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[208, 32, 18, 1, 11, 209],⟨areaIndex (0,2,7),true,(119949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[209, 33, 19, 2, 209],⟨areaIndex (3,5,7),false,(599769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[210, 254, 21, 36, 29, 275, 239],⟨areaIndex (1,4,8),false,(31617/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[211, 255, 22, 37, 25, 7],⟨areaIndex (2,4,8),false,(158271/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 6, 263, 5, 295, 16, 42],⟨areaIndex (0,1,7),true,(76419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 36, 23, 28, 269, 259, 180],⟨areaIndex (3,7,9),true,(111851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 9, 265, 29, 36, 43, 26],⟨areaIndex (1,5,7),true,(199721/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(199721/1000000)⟩, ⟨areaIndex (3,7,9),true,(111851/1000000)⟩, ⟨areaIndex (0,1,7),true,(76419/500000)⟩,
   ⟨areaIndex (2,4,8),false,(158271/250000)⟩, ⟨areaIndex (1,4,8),false,(31617/50000)⟩, ⟨areaIndex (3,5,7),false,(599769/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(119949/1000000)⟩, ⟨areaIndex (2,7,9),true,(137547/1000000)⟩, ⟨areaIndex (2,3,7),true,(84877/500000)⟩,
   ⟨areaIndex (3,7,8),true,(84857/500000)⟩, ⟨areaIndex (4,7,8),true,(140293/1000000)⟩, ⟨areaIndex (2,4,5),false,(6929/8000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 251, 9, 259, 19, 297, 2],⟨areaIndex (0,1,8),true,(153723/1000000)⟩⟩, .regular ⟨.polynomial 54,[22, 252],⟨areaIndex (1,4,5),true,(175777/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 24, 10],⟨areaIndex (0,2,3),true,(112199/250000)⟩⟩, .regular ⟨.polynomial 0,[247, 280, 3],⟨areaIndex (4,5,7),false,(73607/125000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 270, 13],⟨areaIndex (2,3,8),true,(108117/250000)⟩⟩, .regular ⟨.polynomial 31,[30, 12, 25],⟨areaIndex (2,5,9),true,(215587/500000)⟩⟩,
   .regular ⟨.polynomial 55,[265, 15, 257],⟨areaIndex (3,5,7),true,(177857/500000)⟩⟩, .regular ⟨.polynomial 32,[262, 17, 258],⟨areaIndex (4,5,7),true,(326293/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[306, 278, 224, 42, 254],⟨areaIndex (1,2,5),true,(53117/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 34, 225, 17, 224],⟨areaIndex (0,2,7),true,(120243/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 281, 291, 282, 23],⟨areaIndex (1,2,3),true,(24853/250000)⟩⟩, .regular ⟨.polynomial 57,[2, 44, 292, 281, 24],⟨areaIndex (1,2,4),true,(105109/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(105109/1000000)⟩, ⟨areaIndex (1,2,3),true,(24853/250000)⟩, ⟨areaIndex (0,2,7),true,(120243/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(53117/500000)⟩, ⟨areaIndex (4,5,7),true,(326293/1000000)⟩, ⟨areaIndex (3,5,7),true,(177857/500000)⟩,
   ⟨areaIndex (2,5,9),true,(215587/500000)⟩, ⟨areaIndex (2,3,8),true,(108117/250000)⟩, ⟨areaIndex (4,5,7),false,(73607/125000)⟩,
   ⟨areaIndex (0,2,3),true,(112199/250000)⟩, ⟨areaIndex (1,4,5),true,(175777/250000)⟩, ⟨areaIndex (0,1,8),true,(153723/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 3,[41, 6, 283, 282, 227],⟨areaIndex (2,4,9),true,(67401/500000)⟩⟩, .regular ⟨.polynomial 60,[10, 274, 305, 284, 226],⟨areaIndex (0,3,9),true,(86353/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 275, 285, 276, 227],⟨areaIndex (3,8,9),true,(159701/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 7, 292, 285, 259],⟨areaIndex (2,4,7),true,(22423/200000)⟩⟩,
   .regular ⟨.polynomial 38,[286, 277, 3, 280, 28],⟨areaIndex (2,3,4),true,(135157/1000000)⟩⟩, .regular ⟨.polynomial 38,[287, 278, 4, 281, 230],⟨areaIndex (4,5,9),true,(25189/100000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 269, 18, 273, 14],⟨areaIndex (1,5,8),true,(71293/500000)⟩⟩, .regular ⟨.polynomial 10,[289, 270, 44, 274, 15],⟨areaIndex (2,5,8),true,(131317/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[271, 8, 286, 18, 0, 297, 24],⟨areaIndex (2,5,7),true,(138179/1000000)⟩⟩, .regular ⟨.polynomial 42,[4, 21, 285, 304, 293, 298, 32],⟨areaIndex (1,3,7),true,(11567/100000)⟩⟩,
   .regular ⟨.polynomial 14,[314, 2, 284, 238, 312, 294, 33],⟨areaIndex (0,3,8),true,(30647/250000)⟩⟩, .regular ⟨.polynomial 44,[24, 239, 310, 295, 9, 2, 36],⟨areaIndex (0,3,7),true,(79889/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(79889/500000)⟩, ⟨areaIndex (0,3,8),true,(30647/250000)⟩, ⟨areaIndex (1,3,7),true,(11567/100000)⟩,
   ⟨areaIndex (2,5,7),true,(138179/1000000)⟩, ⟨areaIndex (2,5,8),true,(131317/1000000)⟩, ⟨areaIndex (1,5,8),true,(71293/500000)⟩,
   ⟨areaIndex (4,5,9),true,(25189/100000)⟩, ⟨areaIndex (2,3,4),true,(135157/1000000)⟩, ⟨areaIndex (2,4,7),true,(22423/200000)⟩,
   ⟨areaIndex (3,8,9),true,(159701/1000000)⟩, ⟨areaIndex (0,3,9),true,(86353/500000)⟩, ⟨areaIndex (2,4,9),true,(67401/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 46,[12, 275, 22, 290, 15, 34, 35],⟨areaIndex (1,7,8),true,(103989/1000000)⟩⟩, .regular ⟨.polynomial 58,[297, 312, 42, 32, 241, 26, 272],⟨areaIndex (5,7,9),true,(156879/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[28, 2, 4],⟨areaIndex (0,1,3),true,(214143/500000)⟩⟩, .regular ⟨.polynomial 48,[17, 3, 35],⟨areaIndex (0,2,3),true,(17991/40000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 316, 287],⟨areaIndex (0,3,5),true,(77147/250000)⟩⟩, .regular ⟨.polynomial 51,[306, 4, 39],⟨areaIndex (1,4,8),true,(168641/500000)⟩⟩,
   .regular ⟨.polynomial 52,[245, 10, 289],⟨areaIndex (2,3,8),false,(682683/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 38, 5],⟨areaIndex (2,5,9),true,(86521/200000)⟩⟩,
   .regular ⟨.polynomial 53,[14],⟨areaIndex (2,5,9),false,(74811/100000)⟩⟩, .regular ⟨.polynomial 53,[1],⟨areaIndex (4,5,9),false,(113479/200000)⟩⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (2,4,5),false,(864843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[285, 13, 11, 37, 325, 5, 297],⟨areaIndex (4,7,8),true,(14087/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(14087/100000)⟩, ⟨areaIndex (2,4,5),false,(864843/1000000)⟩, ⟨areaIndex (4,5,9),false,(113479/200000)⟩,
   ⟨areaIndex (2,5,9),false,(74811/100000)⟩, ⟨areaIndex (2,5,9),true,(86521/200000)⟩, ⟨areaIndex (2,3,8),false,(682683/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(168641/500000)⟩, ⟨areaIndex (0,3,5),true,(77147/250000)⟩, ⟨areaIndex (0,2,3),true,(17991/40000)⟩,
   ⟨areaIndex (0,1,3),true,(214143/500000)⟩, ⟨areaIndex (5,7,9),true,(156879/1000000)⟩, ⟨areaIndex (1,7,8),true,(103989/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[281, 43, 323, 26, 13, 31, 21],⟨areaIndex (3,7,8),true,(170581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[281, 29, 37, 314, 26, 20, 309],⟨areaIndex (2,3,7),true,(85117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[282, 30, 38, 315, 319, 25, 6],⟨areaIndex (2,7,9),true,(17287/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[254, 32, 18, 1, 11, 255],⟨areaIndex (0,2,7),true,(120887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[255, 33, 19, 2, 255],⟨areaIndex (3,5,7),false,(598587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[256, 300, 21, 36, 29, 321, 285],⟨areaIndex (1,4,8),false,(631697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[257, 301, 22, 37, 25, 7],⟨areaIndex (2,4,8),false,(78923/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 6, 309, 5, 341, 16, 42],⟨areaIndex (0,1,7),true,(19227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 36, 23, 28, 315, 305, 226],⟨areaIndex (3,7,9),true,(111951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 9, 311, 29, 36, 43, 26],⟨areaIndex (1,5,7),true,(40121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 297, 9, 305, 19, 343, 2],⟨areaIndex (0,1,8),true,(7727/50000)⟩⟩, .regular ⟨.polynomial 54,[22, 298],⟨areaIndex (1,4,5),true,(703839/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(703839/1000000)⟩, ⟨areaIndex (0,1,8),true,(7727/50000)⟩, ⟨areaIndex (1,5,7),true,(40121/200000)⟩,
   ⟨areaIndex (3,7,9),true,(111951/1000000)⟩, ⟨areaIndex (0,1,7),true,(19227/125000)⟩, ⟨areaIndex (2,4,8),false,(78923/125000)⟩,
   ⟨areaIndex (1,4,8),false,(631697/1000000)⟩, ⟨areaIndex (3,5,7),false,(598587/1000000)⟩, ⟨areaIndex (0,2,7),true,(120887/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(17287/125000)⟩, ⟨areaIndex (2,3,7),true,(85117/500000)⟩, ⟨areaIndex (3,7,8),true,(170581/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 26,[8, 24, 10],⟨areaIndex (0,2,3),true,(450899/1000000)⟩⟩, .regular ⟨.polynomial 0,[293, 326, 3],⟨areaIndex (4,5,7),false,(146993/250000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 316, 13],⟨areaIndex (2,3,8),true,(86763/200000)⟩⟩, .regular ⟨.polynomial 31,[30, 12, 25],⟨areaIndex (2,5,9),true,(216677/500000)⟩⟩,
   .regular ⟨.polynomial 55,[311, 15, 303],⟨areaIndex (3,5,7),true,(356581/1000000)⟩⟩, .regular ⟨.polynomial 32,[308, 17, 304],⟨areaIndex (4,5,7),true,(32687/100000)⟩⟩,
   .regular ⟨.polynomial 59,[352, 324, 270, 42, 300],⟨areaIndex (1,2,5),true,(26619/250000)⟩⟩, .regular ⟨.polynomial 34,[6, 34, 271, 17, 270],⟨areaIndex (0,2,7),true,(60529/500000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 327, 337, 328, 23],⟨areaIndex (1,2,3),true,(99509/1000000)⟩⟩, .regular ⟨.polynomial 57,[2, 44, 338, 327, 24],⟨areaIndex (1,2,4),true,(105459/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[41, 6, 329, 328, 273],⟨areaIndex (2,4,9),true,(16967/125000)⟩⟩, .regular ⟨.polynomial 60,[10, 320, 351, 330, 272],⟨areaIndex (0,3,9),true,(34669/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(34669/200000)⟩, ⟨areaIndex (2,4,9),true,(16967/125000)⟩, ⟨areaIndex (1,2,4),true,(105459/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(99509/1000000)⟩, ⟨areaIndex (0,2,7),true,(60529/500000)⟩, ⟨areaIndex (1,2,5),true,(26619/250000)⟩,
   ⟨areaIndex (4,5,7),true,(32687/100000)⟩, ⟨areaIndex (3,5,7),true,(356581/1000000)⟩, ⟨areaIndex (2,5,9),true,(216677/500000)⟩,
   ⟨areaIndex (2,3,8),true,(86763/200000)⟩, ⟨areaIndex (4,5,7),false,(146993/250000)⟩, ⟨areaIndex (0,2,3),true,(450899/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[9, 321, 331, 322, 273],⟨areaIndex (3,8,9),true,(16011/100000)⟩⟩, .regular ⟨.polynomial 6,[3, 7, 338, 331, 305],⟨areaIndex (2,4,7),true,(112313/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[332, 323, 3, 326, 28],⟨areaIndex (2,3,4),true,(135999/1000000)⟩⟩, .regular ⟨.polynomial 38,[333, 324, 4, 327, 276],⟨areaIndex (4,5,9),true,(126087/500000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 315, 18, 319, 14],⟨areaIndex (1,5,8),true,(8941/62500)⟩⟩, .regular ⟨.polynomial 10,[335, 316, 44, 320, 15],⟨areaIndex (2,5,8),true,(65813/500000)⟩⟩,
   .regular ⟨.polynomial 13,[317, 8, 332, 18, 0, 343, 24],⟨areaIndex (2,5,7),true,(5541/40000)⟩⟩, .regular ⟨.polynomial 42,[4, 21, 331, 350, 339, 344, 32],⟨areaIndex (1,3,7),true,(58087/500000)⟩⟩,
   .regular ⟨.polynomial 14,[360, 2, 330, 284, 358, 340, 33],⟨areaIndex (0,3,8),true,(30703/250000)⟩⟩, .regular ⟨.polynomial 44,[24, 285, 356, 341, 9, 2, 36],⟨areaIndex (0,3,7),true,(80061/500000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 321, 22, 336, 15, 34, 35],⟨areaIndex (1,7,8),true,(10437/100000)⟩⟩, .regular ⟨.polynomial 58,[343, 358, 42, 32, 287, 26, 318],⟨areaIndex (5,7,9),true,(157237/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(157237/1000000)⟩, ⟨areaIndex (1,7,8),true,(10437/100000)⟩, ⟨areaIndex (0,3,7),true,(80061/500000)⟩,
   ⟨areaIndex (0,3,8),true,(30703/250000)⟩, ⟨areaIndex (1,3,7),true,(58087/500000)⟩, ⟨areaIndex (2,5,7),true,(5541/40000)⟩,
   ⟨areaIndex (2,5,8),true,(65813/500000)⟩, ⟨areaIndex (1,5,8),true,(8941/62500)⟩, ⟨areaIndex (4,5,9),true,(126087/500000)⟩,
   ⟨areaIndex (2,3,4),true,(135999/1000000)⟩, ⟨areaIndex (2,4,7),true,(112313/1000000)⟩, ⟨areaIndex (3,8,9),true,(16011/100000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 18,[28, 2, 4],⟨areaIndex (0,1,3),true,(13441/31250)⟩⟩, .regular ⟨.polynomial 48,[17, 3, 35],⟨areaIndex (0,2,3),true,(225707/500000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 362, 333],⟨areaIndex (0,3,5),true,(77203/250000)⟩⟩, .regular ⟨.polynomial 51,[352, 4, 39],⟨areaIndex (1,4,8),true,(1057/3125)⟩⟩,
   .regular ⟨.polynomial 52,[291, 10, 335],⟨areaIndex (2,3,8),false,(341187/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 38, 5],⟨areaIndex (2,5,9),true,(217029/500000)⟩⟩,
   .regular ⟨.polynomial 53,[14],⟨areaIndex (2,5,9),false,(373913/500000)⟩⟩, .regular ⟨.polynomial 53,[1],⟨areaIndex (4,5,9),false,(282971/500000)⟩⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (2,4,5),false,(864001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[331, 13, 11, 37, 371, 5, 343],⟨areaIndex (4,7,8),true,(141161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[327, 43, 369, 26, 13, 31, 21],⟨areaIndex (3,7,8),true,(21379/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[327, 29, 37, 360, 26, 20, 355],⟨areaIndex (2,3,7),true,(85263/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(85263/500000)⟩, ⟨areaIndex (3,7,8),true,(21379/125000)⟩, ⟨areaIndex (4,7,8),true,(141161/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(864001/1000000)⟩, ⟨areaIndex (4,5,9),false,(282971/500000)⟩, ⟨areaIndex (2,5,9),false,(373913/500000)⟩,
   ⟨areaIndex (2,5,9),true,(217029/500000)⟩, ⟨areaIndex (2,3,8),false,(341187/500000)⟩, ⟨areaIndex (1,4,8),true,(1057/3125)⟩,
   ⟨areaIndex (0,3,5),true,(77203/250000)⟩, ⟨areaIndex (0,2,3),true,(225707/500000)⟩, ⟨areaIndex (0,1,3),true,(13441/31250)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[328, 30, 38, 361, 365, 25, 6],⟨areaIndex (2,7,9),true,(138703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[300, 32, 18, 1, 11, 301],⟨areaIndex (0,2,7),true,(60699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[301, 33, 19, 2, 301],⟨areaIndex (3,5,7),false,(597949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[302, 346, 21, 36, 29, 367, 331],⟨areaIndex (1,4,8),false,(631311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[303, 347, 22, 37, 25, 7],⟨areaIndex (2,4,8),false,(39393/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 6, 355, 5, 387, 16, 42],⟨areaIndex (0,1,7),true,(154323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 36, 23, 28, 361, 351, 272],⟨areaIndex (3,7,9),true,(56001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 9, 357, 29, 36, 43, 26],⟨areaIndex (1,5,7),true,(12571/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 343, 9, 351, 19, 389, 2],⟨areaIndex (0,1,8),true,(154969/1000000)⟩⟩, .regular ⟨.polynomial 54,[22, 344],⟨areaIndex (1,4,5),true,(35211/50000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 24, 10],⟨areaIndex (0,2,3),true,(226023/500000)⟩⟩, .regular ⟨.polynomial 0,[339, 372, 3],⟨areaIndex (4,5,7),false,(587441/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(587441/1000000)⟩, ⟨areaIndex (0,2,3),true,(226023/500000)⟩, ⟨areaIndex (1,4,5),true,(35211/50000)⟩,
   ⟨areaIndex (0,1,8),true,(154969/1000000)⟩, ⟨areaIndex (1,5,7),true,(12571/62500)⟩, ⟨areaIndex (3,7,9),true,(56001/500000)⟩,
   ⟨areaIndex (0,1,7),true,(154323/1000000)⟩, ⟨areaIndex (2,4,8),false,(39393/62500)⟩, ⟨areaIndex (1,4,8),false,(631311/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(597949/1000000)⟩, ⟨areaIndex (0,2,7),true,(60699/500000)⟩, ⟨areaIndex (2,7,9),true,(138703/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 29,[12, 362, 13],⟨areaIndex (2,3,8),true,(217279/500000)⟩⟩, .regular ⟨.polynomial 31,[30, 12, 25],⟨areaIndex (2,5,9),true,(86893/200000)⟩⟩,
   .regular ⟨.polynomial 55,[357, 15, 349],⟨areaIndex (3,5,7),true,(44629/125000)⟩⟩, .regular ⟨.polynomial 32,[354, 17, 350],⟨areaIndex (4,5,7),true,(327161/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[398, 370, 316, 42, 346],⟨areaIndex (1,2,5),true,(106587/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 34, 317, 17, 316],⟨areaIndex (0,2,7),true,(24299/200000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 373, 383, 374, 23],⟨areaIndex (1,2,3),true,(99561/1000000)⟩⟩, .regular ⟨.polynomial 57,[2, 44, 384, 373, 24],⟨areaIndex (1,2,4),true,(26413/250000)⟩⟩,
   .regular ⟨.polynomial 3,[41, 6, 375, 374, 319],⟨areaIndex (2,4,9),true,(27261/200000)⟩⟩, .regular ⟨.polynomial 60,[10, 366, 397, 376, 318],⟨areaIndex (0,3,9),true,(86847/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 367, 377, 368, 319],⟨areaIndex (3,8,9),true,(10021/62500)⟩⟩, .regular ⟨.polynomial 6,[3, 7, 384, 377, 351],⟨areaIndex (2,4,7),true,(5621/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(5621/50000)⟩, ⟨areaIndex (3,8,9),true,(10021/62500)⟩, ⟨areaIndex (0,3,9),true,(86847/500000)⟩,
   ⟨areaIndex (2,4,9),true,(27261/200000)⟩, ⟨areaIndex (1,2,4),true,(26413/250000)⟩, ⟨areaIndex (1,2,3),true,(99561/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(24299/200000)⟩, ⟨areaIndex (1,2,5),true,(106587/1000000)⟩, ⟨areaIndex (4,5,7),true,(327161/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(44629/125000)⟩, ⟨areaIndex (2,5,9),true,(86893/200000)⟩, ⟨areaIndex (2,3,8),true,(217279/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 38,[378, 369, 3, 372, 28],⟨areaIndex (2,3,4),true,(68221/500000)⟩⟩, .regular ⟨.polynomial 38,[379, 370, 4, 373, 322],⟨areaIndex (4,5,9),true,(252347/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 361, 18, 365, 14],⟨areaIndex (1,5,8),true,(14333/100000)⟩⟩, .regular ⟨.polynomial 10,[381, 362, 44, 366, 15],⟨areaIndex (2,5,8),true,(659/5000)⟩⟩,
   .regular ⟨.polynomial 13,[363, 8, 378, 18, 0, 389, 24],⟨areaIndex (2,5,7),true,(867/6250)⟩⟩, .regular ⟨.polynomial 42,[4, 21, 377, 396, 385, 390, 32],⟨areaIndex (1,3,7),true,(58237/500000)⟩⟩,
   .regular ⟨.polynomial 14,[406, 2, 376, 330, 404, 386, 33],⟨areaIndex (0,3,8),true,(30739/250000)⟩⟩, .regular ⟨.polynomial 61,[407, 17, 376, 331, 9, 385, 330],⟨areaIndex (0,4,9),true,(13671/62500)⟩⟩,
   .regular ⟨.polynomial 44,[25, 332, 403, 388, 10, 3, 37],⟨areaIndex (0,3,7),true,(160311/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 368, 23, 383, 16, 35, 36],⟨areaIndex (1,7,8),true,(104587/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[390, 405, 43, 33, 334, 27, 365],⟨areaIndex (5,7,9),true,(157431/1000000)⟩⟩, .regular ⟨.polynomial 18,[29, 2, 5],⟨areaIndex (0,1,3),true,(107777/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(107777/250000)⟩, ⟨areaIndex (5,7,9),true,(157431/1000000)⟩, ⟨areaIndex (1,7,8),true,(104587/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(160311/1000000)⟩, ⟨areaIndex (0,4,9),true,(13671/62500)⟩, ⟨areaIndex (0,3,8),true,(30739/250000)⟩,
   ⟨areaIndex (1,3,7),true,(58237/500000)⟩, ⟨areaIndex (2,5,7),true,(867/6250)⟩, ⟨areaIndex (2,5,8),true,(659/5000)⟩,
   ⟨areaIndex (1,5,8),true,(14333/100000)⟩, ⟨areaIndex (4,5,9),true,(252347/1000000)⟩, ⟨areaIndex (2,3,4),true,(68221/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 48,[18, 3, 36],⟨areaIndex (0,2,3),true,(113083/250000)⟩⟩, .regular ⟨.polynomial 50,[6, 409, 380],⟨areaIndex (0,3,5),true,(77239/250000)⟩⟩,
   .regular ⟨.polynomial 51,[399, 4, 40],⟨areaIndex (1,4,8),true,(84687/250000)⟩⟩, .regular ⟨.polynomial 52,[338, 11, 382],⟨areaIndex (2,3,8),false,(3411/5000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 39, 5],⟨areaIndex (2,5,9),true,(217427/500000)⟩⟩, .regular ⟨.polynomial 53,[15],⟨areaIndex (2,5,9),false,(747653/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[1],⟨areaIndex (4,5,9),false,(282573/500000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (2,4,5),false,(431779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[378, 14, 11, 38, 418, 5, 390],⟨areaIndex (4,7,8),true,(70659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[374, 44, 416, 27, 14, 32, 22],⟨areaIndex (3,7,8),true,(85647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[374, 30, 38, 407, 27, 21, 402],⟨areaIndex (2,3,7),true,(42671/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[375, 31, 39, 408, 412, 26, 6],⟨areaIndex (2,7,9),true,(138943/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(138943/1000000)⟩, ⟨areaIndex (2,3,7),true,(42671/250000)⟩, ⟨areaIndex (3,7,8),true,(85647/500000)⟩,
   ⟨areaIndex (4,7,8),true,(70659/500000)⟩, ⟨areaIndex (2,4,5),false,(431779/500000)⟩, ⟨areaIndex (4,5,9),false,(282573/500000)⟩,
   ⟨areaIndex (2,5,9),false,(747653/1000000)⟩, ⟨areaIndex (2,5,9),true,(217427/500000)⟩, ⟨areaIndex (2,3,8),false,(3411/5000)⟩,
   ⟨areaIndex (1,4,8),true,(84687/250000)⟩, ⟨areaIndex (0,3,5),true,(77239/250000)⟩, ⟨areaIndex (0,2,3),true,(113083/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[347, 33, 19, 1, 11, 348],⟨areaIndex (0,2,7),true,(24337/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[348, 34, 20, 2, 348],⟨areaIndex (3,5,7),false,(149399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[349, 393, 22, 37, 30, 414, 378],⟨areaIndex (1,4,8),false,(126219/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[350, 394, 23, 38, 26, 7],⟨areaIndex (2,4,8),false,(629699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 6, 402, 5, 434, 16, 43],⟨areaIndex (0,1,7),true,(38649/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 37, 24, 29, 408, 398, 319],⟨areaIndex (3,7,9),true,(11203/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 9, 404, 30, 37, 44, 27],⟨areaIndex (1,5,7),true,(20141/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 390, 9, 398, 19, 436, 2],⟨areaIndex (0,1,8),true,(155203/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 391],⟨areaIndex (1,4,5),true,(704437/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 24, 10],⟨areaIndex (0,2,3),true,(11317/25000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 429, 10],⟨areaIndex (0,2,9),true,(88407/250000)⟩⟩, .regular ⟨.polynomial 0,[387, 420, 4],⟨areaIndex (4,5,7),false,(587167/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(587167/1000000)⟩, ⟨areaIndex (0,2,9),true,(88407/250000)⟩, ⟨areaIndex (0,2,3),true,(11317/25000)⟩,
   ⟨areaIndex (1,4,5),true,(704437/1000000)⟩, ⟨areaIndex (0,1,8),true,(155203/1000000)⟩, ⟨areaIndex (1,5,7),true,(20141/100000)⟩,
   ⟨areaIndex (3,7,9),true,(11203/100000)⟩, ⟨areaIndex (0,1,7),true,(38649/250000)⟩, ⟨areaIndex (2,4,8),false,(629699/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(126219/200000)⟩, ⟨areaIndex (3,5,7),false,(149399/250000)⟩, ⟨areaIndex (0,2,7),true,(24337/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 29,[13, 410, 14],⟨areaIndex (2,3,8),true,(217489/500000)⟩⟩, .regular ⟨.polynomial 31,[32, 13, 26],⟨areaIndex (2,5,9),true,(217547/500000)⟩⟩,
   .regular ⟨.polynomial 55,[405, 16, 397],⟨areaIndex (3,5,7),true,(178647/500000)⟩⟩, .regular ⟨.polynomial 32,[402, 18, 398],⟨areaIndex (4,5,7),true,(163659/500000)⟩⟩,
   .regular ⟨.polynomial 59,[446, 418, 364, 44, 394],⟨areaIndex (1,2,5),true,(13331/125000)⟩⟩, .regular ⟨.polynomial 34,[7, 36, 365, 18, 364],⟨areaIndex (0,2,7),true,(60869/500000)⟩⟩,
   .regular ⟨.polynomial 56,[1, 421, 431, 422, 24],⟨areaIndex (1,2,3),true,(12449/125000)⟩⟩, .regular ⟨.polynomial 57,[2, 46, 432, 421, 25],⟨areaIndex (1,2,4),true,(105769/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[43, 6, 423, 422, 367],⟨areaIndex (2,4,9),true,(34153/250000)⟩⟩, .regular ⟨.polynomial 36,[8, 414, 424, 415, 366],⟨areaIndex (3,8,9),true,(160463/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 6, 431, 424, 398],⟨areaIndex (2,4,7),true,(56241/500000)⟩⟩, .regular ⟨.polynomial 38,[425, 416, 2, 419, 28],⟨areaIndex (2,3,4),true,(34171/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(34171/250000)⟩, ⟨areaIndex (2,4,7),true,(56241/500000)⟩, ⟨areaIndex (3,8,9),true,(160463/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(34153/250000)⟩, ⟨areaIndex (1,2,4),true,(105769/1000000)⟩, ⟨areaIndex (1,2,3),true,(12449/125000)⟩,
   ⟨areaIndex (0,2,7),true,(60869/500000)⟩, ⟨areaIndex (1,2,5),true,(13331/125000)⟩, ⟨areaIndex (4,5,7),true,(163659/500000)⟩,
   ⟨areaIndex (3,5,7),true,(178647/500000)⟩, ⟨areaIndex (2,5,9),true,(217547/500000)⟩, ⟨areaIndex (2,3,8),true,(217489/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 38,[426, 417, 3, 420, 369],⟨areaIndex (4,5,9),true,(6311/25000)⟩⟩, .regular ⟨.polynomial 9,[16, 408, 18, 412, 13],⟨areaIndex (1,5,8),true,(71737/500000)⟩⟩,
   .regular ⟨.polynomial 10,[428, 409, 45, 413, 14],⟨areaIndex (2,5,8),true,(32973/250000)⟩⟩, .regular ⟨.polynomial 40,[16, 420, 43, 430, 376],⟨areaIndex (0,3,9),true,(173953/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[411, 8, 426, 19, 1, 437, 25],⟨areaIndex (2,5,7),true,(13883/100000)⟩⟩, .regular ⟨.polynomial 42,[5, 22, 425, 444, 433, 438, 33],⟨areaIndex (1,3,7),true,(58317/500000)⟩⟩,
   .regular ⟨.polynomial 14,[454, 3, 424, 378, 452, 434, 34],⟨areaIndex (0,3,8),true,(15379/125000)⟩⟩, .regular ⟨.polynomial 61,[455, 17, 424, 379, 3, 433, 378],⟨areaIndex (0,4,9),true,(219017/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 380, 451, 436, 4, 3, 38],⟨areaIndex (0,3,7),true,(160433/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 416, 24, 431, 16, 36, 37],⟨areaIndex (1,7,8),true,(52353/500000)⟩⟩,
   .regular ⟨.polynomial 58,[438, 453, 44, 34, 382, 28, 413],⟨areaIndex (5,7,9),true,(78773/500000)⟩⟩, .regular ⟨.polynomial 18,[30, 2, 5],⟨areaIndex (0,1,3),true,(431663/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(431663/1000000)⟩, ⟨areaIndex (5,7,9),true,(78773/500000)⟩, ⟨areaIndex (1,7,8),true,(52353/500000)⟩,
   ⟨areaIndex (0,3,7),true,(160433/1000000)⟩, ⟨areaIndex (0,4,9),true,(219017/1000000)⟩, ⟨areaIndex (0,3,8),true,(15379/125000)⟩,
   ⟨areaIndex (1,3,7),true,(58317/500000)⟩, ⟨areaIndex (2,5,7),true,(13883/100000)⟩, ⟨areaIndex (0,3,9),true,(173953/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(32973/250000)⟩, ⟨areaIndex (1,5,8),true,(71737/500000)⟩, ⟨areaIndex (4,5,9),true,(6311/25000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 48,[18, 3, 37],⟨areaIndex (0,2,3),true,(90571/200000)⟩⟩, .regular ⟨.polynomial 50,[6, 457, 428],⟨areaIndex (0,3,5),true,(38629/125000)⟩⟩,
   .regular ⟨.polynomial 51,[447, 4, 41],⟨areaIndex (1,4,8),true,(21189/62500)⟩⟩, .regular ⟨.polynomial 52,[386, 12, 430],⟨areaIndex (2,3,8),false,(170527/250000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 40, 5],⟨areaIndex (2,5,9),true,(435319/1000000)⟩⟩, .regular ⟨.polynomial 53,[16],⟨areaIndex (2,5,9),false,(18689/25000)⟩⟩,
   .regular ⟨.polynomial 53,[1],⟨areaIndex (4,5,9),false,(564681/1000000)⟩⟩, .regular ⟨.polynomial 25,[19],⟨areaIndex (2,4,5),false,(215829/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[426, 14, 11, 39, 466, 5, 438],⟨areaIndex (4,7,8),true,(141409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[422, 45, 464, 27, 14, 32, 23],⟨areaIndex (3,7,8),true,(85719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[422, 30, 39, 455, 27, 22, 450],⟨areaIndex (2,3,7),true,(170771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[423, 31, 40, 456, 460, 26, 6],⟨areaIndex (2,7,9),true,(34769/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(34769/250000)⟩, ⟨areaIndex (2,3,7),true,(170771/1000000)⟩, ⟨areaIndex (3,7,8),true,(85719/500000)⟩,
   ⟨areaIndex (4,7,8),true,(141409/1000000)⟩, ⟨areaIndex (2,4,5),false,(215829/250000)⟩, ⟨areaIndex (4,5,9),false,(564681/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(18689/25000)⟩, ⟨areaIndex (2,5,9),true,(435319/1000000)⟩, ⟨areaIndex (2,3,8),false,(170527/250000)⟩,
   ⟨areaIndex (1,4,8),true,(21189/62500)⟩, ⟨areaIndex (0,3,5),true,(38629/125000)⟩, ⟨areaIndex (0,2,3),true,(90571/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[395, 33, 19, 1, 11, 396],⟨areaIndex (0,2,7),true,(60923/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[396, 440, 22, 36, 29, 461, 425],⟨areaIndex (1,4,8),false,(315489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[397, 441, 23, 37, 26, 6],⟨areaIndex (2,4,8),false,(31469/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 5, 449, 4, 481, 15, 43],⟨areaIndex (0,1,7),true,(154747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 36, 23, 29, 455, 445, 366],⟨areaIndex (3,7,9),true,(56023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 8, 451, 30, 36, 44, 27],⟨areaIndex (1,5,7),true,(201561/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 437],⟨areaIndex (1,4,5),true,(176139/250000)⟩⟩, .regular ⟨.polynomial 26,[6, 22, 8],⟨areaIndex (0,2,3),true,(9061/20000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 475, 8],⟨areaIndex (0,2,9),true,(176961/500000)⟩⟩, .regular ⟨.polynomial 0,[433, 466, 3],⟨areaIndex (4,5,7),false,(73377/125000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 456, 12],⟨areaIndex (2,3,8),true,(435209/1000000)⟩⟩, .regular ⟨.polynomial 31,[30, 11, 24],⟨areaIndex (2,5,9),true,(108863/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(108863/250000)⟩, ⟨areaIndex (2,3,8),true,(435209/1000000)⟩, ⟨areaIndex (4,5,7),false,(73377/125000)⟩,
   ⟨areaIndex (0,2,9),true,(176961/500000)⟩, ⟨areaIndex (0,2,3),true,(9061/20000)⟩, ⟨areaIndex (1,4,5),true,(176139/250000)⟩,
   ⟨areaIndex (1,5,7),true,(201561/1000000)⟩, ⟨areaIndex (3,7,9),true,(56023/500000)⟩, ⟨areaIndex (0,1,7),true,(154747/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(31469/50000)⟩, ⟨areaIndex (1,4,8),false,(315489/500000)⟩, ⟨areaIndex (0,2,7),true,(60923/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 32,[447, 15, 443],⟨areaIndex (4,5,7),true,(327409/1000000)⟩⟩, .regular ⟨.polynomial 59,[491, 463, 409, 41, 439],⟨areaIndex (1,2,5),true,(21337/200000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 33, 410, 15, 409],⟨areaIndex (0,2,7),true,(30469/250000)⟩⟩, .regular ⟨.polynomial 56,[1, 466, 476, 467, 21],⟨areaIndex (1,2,3),true,(99609/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[2, 43, 477, 466, 22],⟨areaIndex (1,2,4),true,(13229/125000)⟩⟩, .regular ⟨.polynomial 3,[41, 5, 468, 467, 412],⟨areaIndex (2,4,9),true,(68391/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 459, 469, 460, 411],⟨areaIndex (3,8,9),true,(80267/500000)⟩⟩, .regular ⟨.polynomial 6,[2, 6, 476, 469, 443],⟨areaIndex (2,4,7),true,(28129/250000)⟩⟩,
   .regular ⟨.polynomial 38,[470, 461, 2, 464, 25],⟨areaIndex (2,3,4),true,(5473/40000)⟩⟩, .regular ⟨.polynomial 9,[14, 452, 15, 456, 11],⟨areaIndex (1,5,8),true,(71777/500000)⟩⟩,
   .regular ⟨.polynomial 10,[472, 453, 41, 457, 12],⟨areaIndex (2,5,8),true,(131943/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 464, 39, 474, 420],⟨areaIndex (0,3,9),true,(10883/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(10883/62500)⟩, ⟨areaIndex (2,5,8),true,(131943/1000000)⟩, ⟨areaIndex (1,5,8),true,(71777/500000)⟩,
   ⟨areaIndex (2,3,4),true,(5473/40000)⟩, ⟨areaIndex (2,4,7),true,(28129/250000)⟩, ⟨areaIndex (3,8,9),true,(80267/500000)⟩,
   ⟨areaIndex (2,4,9),true,(68391/500000)⟩, ⟨areaIndex (1,2,4),true,(13229/125000)⟩, ⟨areaIndex (1,2,3),true,(99609/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(30469/250000)⟩, ⟨areaIndex (1,2,5),true,(21337/200000)⟩, ⟨areaIndex (4,5,7),true,(327409/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 13,[455, 7, 470, 17, 1, 481, 22],⟨areaIndex (2,5,7),true,(13889/100000)⟩⟩, .regular ⟨.polynomial 42,[4, 19, 469, 488, 477, 482, 29],⟨areaIndex (1,3,7),true,(116723/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[498, 3, 468, 422, 496, 478, 30],⟨areaIndex (0,3,8),true,(123073/1000000)⟩⟩, .regular ⟨.polynomial 44,[22, 423, 494, 479, 3, 2, 33],⟨areaIndex (0,3,7),true,(32101/200000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 459, 21, 474, 14, 31, 32],⟨areaIndex (1,7,8),true,(104773/1000000)⟩⟩, .regular ⟨.polynomial 58,[481, 496, 39, 29, 425, 24, 456],⟨areaIndex (5,7,9),true,(15761/100000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 497, 30],⟨areaIndex (0,2,9),true,(11061/31250)⟩⟩, .regular ⟨.polynomial 50,[4, 499, 470],⟨areaIndex (0,3,5),true,(309073/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[489, 3, 35],⟨areaIndex (1,4,8),true,(169591/500000)⟩⟩, .regular ⟨.polynomial 52,[428, 10, 472],⟨areaIndex (2,3,8),false,(682057/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 34, 4],⟨areaIndex (2,5,9),true,(54447/125000)⟩⟩, .regular ⟨.polynomial 53,[0],⟨areaIndex (4,5,9),false,(70553/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(70553/125000)⟩, ⟨areaIndex (2,5,9),true,(54447/125000)⟩, ⟨areaIndex (2,3,8),false,(682057/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(169591/500000)⟩, ⟨areaIndex (0,3,5),true,(309073/1000000)⟩, ⟨areaIndex (0,2,9),true,(11061/31250)⟩,
   ⟨areaIndex (5,7,9),true,(15761/100000)⟩, ⟨areaIndex (1,7,8),true,(104773/1000000)⟩, ⟨areaIndex (0,3,7),true,(32101/200000)⟩,
   ⟨areaIndex (0,3,8),true,(123073/1000000)⟩, ⟨areaIndex (1,3,7),true,(116723/1000000)⟩, ⟨areaIndex (2,5,7),true,(13889/100000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 25,[15],⟨areaIndex (2,4,5),false,(34527/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[467, 11, 9, 33, 507, 4, 479],⟨areaIndex (4,7,8),true,(70731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[463, 38, 505, 23, 11, 27, 19],⟨areaIndex (3,7,8),true,(85759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[463, 26, 33, 496, 23, 18, 491],⟨areaIndex (2,3,7),true,(170821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[435, 479, 17, 29, 19, 3],⟨areaIndex (2,4,8),false,(629197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[7, 2, 487, 1, 437, 9, 509],⟨areaIndex (0,5,7),true,(33847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[8, 3, 488, 2, 21, 1],⟨areaIndex (2,4,7),false,(366523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 5, 489, 23, 29, 36, 21],⟨areaIndex (1,5,7),true,(201647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[34, 475, 6, 479, 494, 19],⟨areaIndex (2,5,8),true,(131953/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(131953/1000000)⟩, ⟨areaIndex (1,5,7),true,(201647/1000000)⟩, ⟨areaIndex (2,4,7),false,(366523/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(33847/200000)⟩, ⟨areaIndex (2,4,8),false,(629197/1000000)⟩, ⟨areaIndex (2,3,7),true,(170821/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(85759/500000)⟩, ⟨areaIndex (4,7,8),true,(70731/500000)⟩, ⟨areaIndex (2,4,5),false,(34527/40000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(11061/31250)⟩, ⟨areaIndex (0,5,7),true,(33847/200000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(176139/250000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(169591/500000)⟩, ⟨areaIndex (1,5,7),true,(201647/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(170821/1000000)⟩, ⟨areaIndex (2,3,8),true,(435209/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(28129/250000)⟩, ⟨areaIndex (2,4,7),false,(366523/1000000)⟩, ⟨areaIndex (2,5,7),true,(13889/100000)⟩,
   ⟨areaIndex (2,5,8),true,(131953/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),false,(70553/125000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppppStage0
