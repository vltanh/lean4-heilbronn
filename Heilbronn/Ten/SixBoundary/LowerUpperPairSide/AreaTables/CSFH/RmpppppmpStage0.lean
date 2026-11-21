module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((45169/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((45169/100000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((541/3125),(788577/1000000)), ((188467/1000000),(543/800)), ((21133/200000),(580613/1000000)), ((419329/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(121213/200000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,8,9),false,(40118268801/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,4),false,(9865675473/12500000000)⟩, ⟨areaIndex (0,1,3),false,(407671031323/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(45169/100000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (40118268801/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 2 3 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 1 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 8 1 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,1,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation20 : Relation := .fan (0,2,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (2,3,5) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,3,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (3,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (4,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 7 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 5 0 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 0 3 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 8 0 2 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 8 1 2 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,1,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,3,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,3,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hbox hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 37, 35],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 35, 16],⟨areaIndex (1,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 28, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[31, 28, 30, 29, 0],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 20, 41, 32, 6],⟨areaIndex (2,4,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[50, 21, 43, 1, 5],⟨areaIndex (1,5,7),true,(56133/500000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 19, 0, 21, 5],⟨areaIndex (1,5,8),true,(107799/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 20, 3, 22, 6],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 45, 27, 54, 4, 49, 10],⟨areaIndex (2,3,7),true,(120017/1000000)⟩⟩, .regular ⟨.polynomial 9,[22, 55, 34, 47, 1, 46, 7],⟨areaIndex (2,5,7),true,(11951/100000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 0, 32, 55, 47, 40, 10],⟨areaIndex (1,3,7),true,(51377/500000)⟩⟩, .regular ⟨.polynomial 11,[49, 36, 27, 54, 48, 3, 8],⟨areaIndex (1,5,7),true,(72189/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(72189/500000)⟩, ⟨areaIndex (1,3,7),true,(51377/500000)⟩, ⟨areaIndex (2,5,7),true,(11951/100000)⟩,
   ⟨areaIndex (2,3,7),true,(120017/1000000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (1,5,8),true,(107799/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(56133/500000)⟩, ⟨areaIndex (2,4,7),true,(25661/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 66, 1],⟨areaIndex (0,1,3),true,(144377/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 6, 28],⟨areaIndex (1,4,8),false,(340389/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 39, 31],⟨areaIndex (2,3,8),true,(306017/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 7, 30],⟨areaIndex (2,4,8),false,(17043/25000)⟩⟩,
   .support 16 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [40, 0] ⟨areaIndex (2,4,9),true,(23269/250000)⟩, .regular ⟨.polynomial 17,[69],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[49],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[48],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[32, 10, 75, 79, 71, 57, 42],⟨areaIndex (4,7,8),true,(22843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[32, 59, 73, 80, 75, 61, 42],⟨areaIndex (3,7,9),true,(28729/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[28, 38, 72, 73, 77, 45, 42],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (3,7,9),true,(28729/250000)⟩, ⟨areaIndex (4,7,8),true,(22843/200000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(23269/250000)⟩, ⟨areaIndex (2,4,8),false,(17043/25000)⟩,
   ⟨areaIndex (2,3,8),true,(306017/1000000)⟩, ⟨areaIndex (1,4,8),false,(340389/500000)⟩, ⟨areaIndex (0,1,3),true,(144377/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[26, 40, 12, 61, 71, 55, 54],⟨areaIndex (2,3,7),true,(40141/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[11, 3, 58, 62, 67, 8, 49],⟨areaIndex (2,7,9),true,(118419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[27, 38, 58, 59, 67, 47, 46],⟨areaIndex (3,4,7),true,(99091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 46, 17, 2, 8],⟨areaIndex (3,5,7),false,(313463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 46, 20, 13, 88, 15, 87],⟨areaIndex (0,1,8),true,(58031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[10, 47, 21, 14, 85, 35, 32],⟨areaIndex (0,8,9),false,(769399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[11, 48, 22, 15, 11],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[12, 49, 23, 16, 62, 31],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 8, 57, 7, 92, 19, 3],⟨areaIndex (0,1,7),true,(123981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[33, 49, 23, 28, 90, 15],⟨areaIndex (0,2,7),true,(93717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 12, 59, 29, 79, 72, 27],⟨areaIndex (1,5,7),true,(8913/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 48, 11, 53, 75, 0],⟨areaIndex (1,5,8),true,(129393/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(129393/1000000)⟩, ⟨areaIndex (1,5,7),true,(8913/50000)⟩, ⟨areaIndex (0,2,7),true,(93717/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(123981/1000000)⟩, ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(769399/1000000)⟩, ⟨areaIndex (0,1,8),true,(58031/500000)⟩, ⟨areaIndex (3,5,7),false,(313463/500000)⟩,
   ⟨areaIndex (3,4,7),true,(99091/1000000)⟩, ⟨areaIndex (2,7,9),true,(118419/1000000)⟩, ⟨areaIndex (2,3,7),true,(40141/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 49, 12, 54, 66, 26],⟨areaIndex (2,5,8),true,(60339/500000)⟩⟩, .regular ⟨.polynomial 20,[3, 91, 12],⟨areaIndex (0,2,3),true,(347281/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[92, 86, 15],⟨areaIndex (0,3,9),true,(75229/250000)⟩⟩, .regular ⟨.polynomial 0,[41, 76, 4],⟨areaIndex (4,5,7),false,(610317/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[42, 4, 55],⟨areaIndex (1,4,8),false,(41199/62500)⟩⟩, .regular ⟨.polynomial 22,[22, 4, 59],⟨areaIndex (2,3,8),false,(346661/500000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 67, 18],⟨areaIndex (2,3,8),true,(368857/1000000)⟩⟩, .regular ⟨.polynomial 24,[38, 68, 21],⟨areaIndex (2,4,8),true,(309859/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[69, 18, 56],⟨areaIndex (2,8,9),true,(304419/1000000)⟩⟩, .regular ⟨.polynomial 26,[63, 21, 58],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[61, 24, 59],⟨areaIndex (4,5,7),true,(60043/200000)⟩⟩, .regular ⟨.polynomial 28,[107, 77, 29, 94, 56],⟨areaIndex (1,2,5),true,(20553/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(20553/200000)⟩, ⟨areaIndex (4,5,7),true,(60043/200000)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(304419/1000000)⟩, ⟨areaIndex (2,4,8),true,(309859/1000000)⟩, ⟨areaIndex (2,3,8),true,(368857/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(346661/500000)⟩, ⟨areaIndex (1,4,8),false,(41199/62500)⟩, ⟨areaIndex (4,5,7),false,(610317/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(75229/250000)⟩, ⟨areaIndex (0,2,3),true,(347281/1000000)⟩, ⟨areaIndex (2,5,8),true,(60339/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[10, 38, 30, 23, 29],⟨areaIndex (0,2,7),true,(95149/1000000)⟩⟩, .regular ⟨.polynomial 30,[80, 4, 78, 5, 7],⟨areaIndex (2,4,9),true,(93559/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[80, 75, 25, 13, 8],⟨areaIndex (2,5,7),true,(60519/500000)⟩⟩, .regular ⟨.polynomial 4,[97, 4, 88, 79, 53],⟨areaIndex (2,4,7),true,(52441/500000)⟩⟩,
   .regular ⟨.polynomial 32,[80, 72, 2, 75, 31],⟨areaIndex (4,5,9),true,(59839/250000)⟩⟩, .regular ⟨.polynomial 6,[91, 66, 18, 68, 13],⟨areaIndex (1,5,8),true,(66457/500000)⟩⟩,
   .regular ⟨.polynomial 7,[82, 67, 3, 69, 14],⟨areaIndex (2,5,8),true,(24839/200000)⟩⟩, .regular ⟨.polynomial 9,[68, 101, 80, 93, 0, 92, 14],⟨areaIndex (2,5,7),true,(64277/500000)⟩⟩,
   .regular ⟨.polynomial 33,[87, 21, 79, 100, 86, 93, 56],⟨areaIndex (1,3,7),true,(13371/125000)⟩⟩, .regular ⟨.polynomial 34,[112, 1, 30, 39, 111, 85, 38],⟨areaIndex (0,4,7),true,(118573/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[113, 3, 79, 40, 108, 88, 58],⟨areaIndex (0,3,8),true,(59737/500000)⟩⟩, .regular ⟨.polynomial 36,[116, 72, 111, 84, 41, 37, 59],⟨areaIndex (0,7,8),true,(113229/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(113229/1000000)⟩, ⟨areaIndex (0,3,8),true,(59737/500000)⟩, ⟨areaIndex (0,4,7),true,(118573/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(13371/125000)⟩, ⟨areaIndex (2,5,7),true,(64277/500000)⟩, ⟨areaIndex (2,5,8),true,(24839/200000)⟩,
   ⟨areaIndex (1,5,8),true,(66457/500000)⟩, ⟨areaIndex (4,5,9),true,(59839/250000)⟩, ⟨areaIndex (2,4,7),true,(52441/500000)⟩,
   ⟨areaIndex (2,5,7),true,(60519/500000)⟩, ⟨areaIndex (2,4,9),true,(93559/1000000)⟩, ⟨areaIndex (0,2,7),true,(95149/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[106, 73, 98, 85, 12, 38, 60],⟨areaIndex (1,7,8),true,(6021/62500)⟩⟩, .regular ⟨.polynomial 38,[28, 3, 98],⟨areaIndex (0,1,4),true,(167777/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 116, 37],⟨areaIndex (0,2,3),true,(348713/1000000)⟩⟩, .regular ⟨.polynomial 13,[65, 9, 78],⟨areaIndex (1,4,8),false,(655663/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[101, 3, 42],⟨areaIndex (1,4,8),true,(303551/1000000)⟩⟩, .regular ⟨.polynomial 15,[65, 10, 80],⟨areaIndex (2,4,8),false,(332191/500000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 91, 44],⟨areaIndex (2,4,8),true,(312097/1000000)⟩⟩, .regular ⟨.polynomial 42,[14],⟨areaIndex (2,5,9),false,(190161/250000)⟩⟩,
   .support 16 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [23, 2] ⟨areaIndex (2,4,9),true,(21343/200000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[80, 12, 123, 36, 119, 4, 90],⟨areaIndex (4,7,8),true,(23403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[78, 18, 12, 21, 31, 99, 90],⟨areaIndex (3,7,9),true,(23547/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[78, 89, 120, 12, 131, 118, 23],⟨areaIndex (1,2,8),true,(3773/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(3773/40000)⟩, ⟨areaIndex (3,7,9),true,(23547/200000)⟩, ⟨areaIndex (4,7,8),true,(23403/200000)⟩,
   ⟨areaIndex (2,4,9),true,(21343/200000)⟩, ⟨areaIndex (2,5,9),false,(190161/250000)⟩, ⟨areaIndex (2,4,8),true,(312097/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(332191/500000)⟩, ⟨areaIndex (1,4,8),true,(303551/1000000)⟩, ⟨areaIndex (1,4,8),false,(655663/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(348713/1000000)⟩, ⟨areaIndex (0,1,4),true,(167777/500000)⟩, ⟨areaIndex (1,7,8),true,(6021/62500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[77, 87, 121, 122, 126, 45, 26],⟨areaIndex (3,7,8),true,(23739/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[43, 85, 121, 13, 133, 1, 115],⟨areaIndex (1,2,7),true,(2329/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[76, 27, 39, 111, 121, 105, 104],⟨areaIndex (2,3,7),true,(161541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[11, 5, 14, 112, 117, 6, 30],⟨areaIndex (2,7,9),true,(125003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[57, 30, 20, 1, 13, 58],⟨areaIndex (0,2,7),true,(24779/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[58, 95, 22, 34, 123, 118, 79],⟨areaIndex (1,4,8),false,(160251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[59, 96, 23, 35, 109, 78],⟨areaIndex (2,4,8),false,(130851/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[79, 94, 24, 12, 139, 17, 138],⟨areaIndex (0,1,8),true,(12717/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[1, 10, 105, 28, 140, 18, 0],⟨areaIndex (0,1,7),true,(26591/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 11, 106, 29, 33, 119, 27],⟨areaIndex (1,5,7),true,(4791/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[42, 95, 12, 97, 20, 141, 1],⟨areaIndex (0,1,8),true,(8503/62500)⟩⟩, .regular ⟨.polynomial 43,[22, 96],⟨areaIndex (1,4,5),true,(348093/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(348093/500000)⟩, ⟨areaIndex (0,1,8),true,(8503/62500)⟩, ⟨areaIndex (1,5,7),true,(4791/25000)⟩,
   ⟨areaIndex (0,1,7),true,(26591/200000)⟩, ⟨areaIndex (0,1,8),true,(12717/100000)⟩, ⟨areaIndex (2,4,8),false,(130851/200000)⟩,
   ⟨areaIndex (1,4,8),false,(160251/250000)⟩, ⟨areaIndex (0,2,7),true,(24779/250000)⟩, ⟨areaIndex (2,7,9),true,(125003/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(161541/1000000)⟩, ⟨areaIndex (1,2,7),true,(2329/25000)⟩, ⟨areaIndex (3,7,8),true,(23739/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[7, 138, 9],⟨areaIndex (0,2,3),true,(353657/1000000)⟩⟩, .regular ⟨.polynomial 21,[139, 133, 14],⟨areaIndex (0,3,9),true,(60747/200000)⟩⟩,
   .regular ⟨.polynomial 0,[88, 123, 4],⟨areaIndex (4,5,7),false,(596937/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 112, 14],⟨areaIndex (2,3,8),true,(93309/250000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 12, 100],⟨areaIndex (2,8,9),true,(311003/1000000)⟩⟩, .regular ⟨.polynomial 26,[107, 16, 102],⟨areaIndex (3,5,7),true,(60939/200000)⟩⟩,
   .regular ⟨.polynomial 27,[105, 20, 103],⟨areaIndex (4,5,7),true,(60603/200000)⟩⟩, .regular ⟨.polynomial 29,[6, 35, 73, 16, 72],⟨areaIndex (0,2,7),true,(12477/125000)⟩⟩,
   .regular ⟨.polynomial 44,[44, 121, 134, 122, 24],⟨areaIndex (1,2,3),true,(12177/125000)⟩⟩, .regular ⟨.polynomial 45,[45, 24, 135, 121, 25],⟨areaIndex (1,2,4),true,(99269/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 3, 131, 122, 96],⟨areaIndex (2,4,7),true,(26833/250000)⟩⟩, .regular ⟨.polynomial 32,[123, 115, 26, 118, 74],⟨areaIndex (4,5,9),true,(121677/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(121677/500000)⟩, ⟨areaIndex (2,4,7),true,(26833/250000)⟩, ⟨areaIndex (1,2,4),true,(99269/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(12177/125000)⟩, ⟨areaIndex (0,2,7),true,(12477/125000)⟩, ⟨areaIndex (4,5,7),true,(60603/200000)⟩,
   ⟨areaIndex (3,5,7),true,(60939/200000)⟩, ⟨areaIndex (2,8,9),true,(311003/1000000)⟩, ⟨areaIndex (2,3,8),true,(93309/250000)⟩,
   ⟨areaIndex (4,5,7),false,(596937/1000000)⟩, ⟨areaIndex (0,3,9),true,(60747/200000)⟩, ⟨areaIndex (0,2,3),true,(353657/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 6,[12, 109, 14, 111, 9],⟨areaIndex (1,5,8),true,(138319/1000000)⟩⟩, .regular ⟨.polynomial 7,[125, 110, 41, 112, 10],⟨areaIndex (2,5,8),true,(2563/20000)⟩⟩,
   .regular ⟨.polynomial 9,[111, 4, 123, 14, 0, 135, 20],⟨areaIndex (2,5,7),true,(134001/1000000)⟩⟩, .regular ⟨.polynomial 33,[130, 17, 122, 25, 129, 136, 99],⟨areaIndex (1,3,7),true,(54391/500000)⟩⟩,
   .regular ⟨.polynomial 34,[155, 1, 73, 82, 154, 128, 81],⟨areaIndex (0,4,7),true,(11929/100000)⟩⟩, .regular ⟨.polynomial 37,[7, 114, 17, 126, 53, 31, 101],⟨areaIndex (1,7,8),true,(19511/200000)⟩⟩,
   .regular ⟨.polynomial 38,[21, 1, 139],⟨areaIndex (0,1,4),true,(69049/200000)⟩⟩, .regular ⟨.polynomial 39,[11, 157, 28],⟨areaIndex (0,2,3),true,(354357/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[141, 2, 34],⟨areaIndex (1,4,8),true,(30757/100000)⟩⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (2,5,9),false,(378323/500000)⟩⟩,
   .support 16 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [17, 27] ⟨areaIndex (2,4,9),true,(56051/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[118, 7, 161, 26, 157, 2, 128],⟨areaIndex (4,7,8),true,(58737/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(58737/500000)⟩, ⟨areaIndex (2,4,9),true,(56051/500000)⟩, ⟨areaIndex (2,5,9),false,(378323/500000)⟩,
   ⟨areaIndex (1,4,8),true,(30757/100000)⟩, ⟨areaIndex (0,2,3),true,(354357/1000000)⟩, ⟨areaIndex (0,1,4),true,(69049/200000)⟩,
   ⟨areaIndex (1,7,8),true,(19511/200000)⟩, ⟨areaIndex (0,4,7),true,(11929/100000)⟩, ⟨areaIndex (1,3,7),true,(54391/500000)⟩,
   ⟨areaIndex (2,5,7),true,(134001/1000000)⟩, ⟨areaIndex (2,5,8),true,(2563/20000)⟩, ⟨areaIndex (1,5,8),true,(138319/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[116, 13, 7, 16, 22, 137, 128],⟨areaIndex (3,7,9),true,(1854/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[114, 124, 158, 159, 163, 82, 19],⟨areaIndex (3,7,8),true,(119103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[114, 124, 158, 9, 170, 16, 152],⟨areaIndex (1,2,7),true,(46831/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[113, 20, 29, 148, 18, 142, 141],⟨areaIndex (2,3,7),true,(164917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[34, 4, 10, 149, 154, 5, 23],⟨areaIndex (2,7,9),true,(7971/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[94, 23, 14, 1, 9, 95],⟨areaIndex (0,2,7),true,(51541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[95, 132, 16, 26, 20, 155, 116],⟨areaIndex (1,4,8),false,(317941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[96, 133, 17, 27, 146, 115],⟨areaIndex (2,4,8),false,(324947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[0, 8, 141, 21, 176, 13, 33],⟨areaIndex (0,1,7),true,(27241/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 9, 142, 22, 69, 33, 20],⟨areaIndex (1,5,7),true,(38711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[31, 131, 10, 133, 15, 177, 1],⟨areaIndex (0,1,8),true,(139029/1000000)⟩⟩, .regular ⟨.polynomial 43,[17, 132],⟨areaIndex (1,4,5),true,(139481/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(139481/200000)⟩, ⟨areaIndex (0,1,8),true,(139029/1000000)⟩, ⟨areaIndex (1,5,7),true,(38711/200000)⟩,
   ⟨areaIndex (0,1,7),true,(27241/200000)⟩, ⟨areaIndex (2,4,8),false,(324947/500000)⟩, ⟨areaIndex (1,4,8),false,(317941/500000)⟩,
   ⟨areaIndex (0,2,7),true,(51541/500000)⟩, ⟨areaIndex (2,7,9),true,(7971/62500)⟩, ⟨areaIndex (2,3,7),true,(164917/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(46831/500000)⟩, ⟨areaIndex (3,7,8),true,(119103/1000000)⟩, ⟨areaIndex (3,7,9),true,(1854/15625)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[6, 174, 8],⟨areaIndex (0,2,3),true,(360999/1000000)⟩⟩, .regular ⟨.polynomial 21,[175, 169, 12],⟨areaIndex (0,3,9),true,(19041/62500)⟩⟩,
   .regular ⟨.polynomial 0,[124, 159, 4],⟨areaIndex (4,5,7),false,(297511/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 148, 13],⟨areaIndex (2,3,8),true,(18851/50000)⟩⟩,
   .regular ⟨.polynomial 25,[149, 11, 136],⟨areaIndex (2,8,9),true,(4899/15625)⟩⟩, .regular ⟨.polynomial 26,[143, 15, 138],⟨areaIndex (3,5,7),true,(305103/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[141, 18, 139],⟨areaIndex (4,5,7),true,(151737/500000)⟩⟩, .regular ⟨.polynomial 46,[187, 155, 109, 33, 135],⟨areaIndex (1,2,5),true,(26157/250000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 29, 110, 16, 109],⟨areaIndex (0,2,7),true,(1626/15625)⟩⟩, .regular ⟨.polynomial 44,[1, 158, 171, 159, 23],⟨areaIndex (1,2,3),true,(1227/12500)⟩⟩,
   .regular ⟨.polynomial 45,[2, 23, 172, 158, 24],⟨areaIndex (1,2,4),true,(100801/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 4, 168, 159, 133],⟨areaIndex (2,4,7),true,(107911/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(107911/1000000)⟩, ⟨areaIndex (1,2,4),true,(100801/1000000)⟩, ⟨areaIndex (1,2,3),true,(1227/12500)⟩,
   ⟨areaIndex (0,2,7),true,(1626/15625)⟩, ⟨areaIndex (1,2,5),true,(26157/250000)⟩, ⟨areaIndex (4,5,7),true,(151737/500000)⟩,
   ⟨areaIndex (3,5,7),true,(305103/1000000)⟩, ⟨areaIndex (2,8,9),true,(4899/15625)⟩, ⟨areaIndex (2,3,8),true,(18851/50000)⟩,
   ⟨areaIndex (4,5,7),false,(297511/500000)⟩, ⟨areaIndex (0,3,9),true,(19041/62500)⟩, ⟨areaIndex (0,2,3),true,(360999/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[160, 152, 25, 155, 111],⟨areaIndex (4,5,9),true,(244991/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 146, 15, 148, 10],⟨areaIndex (1,5,8),true,(69627/500000)⟩⟩,
   .regular ⟨.polynomial 7,[162, 147, 35, 149, 11],⟨areaIndex (2,5,8),true,(129413/1000000)⟩⟩, .regular ⟨.polynomial 9,[148, 4, 160, 15, 0, 172, 20],⟨areaIndex (2,5,7),true,(135667/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[167, 18, 159, 25, 166, 173, 136],⟨areaIndex (1,3,7),true,(109093/1000000)⟩⟩, .regular ⟨.polynomial 34,[192, 1, 110, 119, 191, 165, 118],⟨areaIndex (0,4,7),true,(11951/100000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 151, 18, 163, 10, 30, 138],⟨areaIndex (1,7,8),true,(98147/1000000)⟩⟩, .regular ⟨.polynomial 12,[22, 193, 2],⟨areaIndex (0,1,3),true,(169149/500000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 2, 177],⟨areaIndex (0,1,4),true,(69743/200000)⟩⟩, .regular ⟨.polynomial 39,[12, 195, 29],⟨areaIndex (0,2,3),true,(361981/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[179, 3, 34],⟨areaIndex (1,4,8),true,(308621/1000000)⟩⟩, .regular ⟨.polynomial 47,[124, 8, 161],⟨areaIndex (2,3,8),false,(684587/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(684587/1000000)⟩, ⟨areaIndex (1,4,8),true,(308621/1000000)⟩, ⟨areaIndex (0,2,3),true,(361981/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(69743/200000)⟩, ⟨areaIndex (0,1,3),true,(169149/500000)⟩, ⟨areaIndex (1,7,8),true,(98147/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(11951/100000)⟩, ⟨areaIndex (1,3,7),true,(109093/1000000)⟩, ⟨areaIndex (2,5,7),true,(135667/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(129413/1000000)⟩, ⟨areaIndex (1,5,8),true,(69627/500000)⟩, ⟨areaIndex (4,5,9),true,(244991/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[11],⟨areaIndex (2,5,9),false,(755009/1000000)⟩⟩, .support 16 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 29] ⟨areaIndex (2,4,9),true,(7147/62500)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[157, 9, 200, 29, 196, 3, 167],⟨areaIndex (4,7,8),true,(58797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[155, 15, 9, 18, 25, 176, 167],⟨areaIndex (3,7,9),true,(29727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[153, 163, 197, 198, 202, 121, 22],⟨areaIndex (3,7,8),true,(7447/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[153, 163, 197, 11, 209, 18, 191],⟨areaIndex (1,2,7),true,(1466/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[152, 23, 32, 187, 20, 181, 180],⟨areaIndex (2,3,7),true,(33093/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[36, 4, 12, 188, 193, 5, 26],⟨areaIndex (2,7,9),true,(128549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[133, 26, 16, 1, 10, 134],⟨areaIndex (0,2,7),true,(52521/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[134, 171, 18, 29, 22, 194, 155],⟨areaIndex (1,4,8),false,(126859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[135, 172, 19, 30, 185, 154],⟨areaIndex (2,4,8),false,(324251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 6, 180, 4, 215, 15, 36],⟨areaIndex (0,1,7),true,(17181/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(17181/125000)⟩, ⟨areaIndex (2,4,8),false,(324251/500000)⟩, ⟨areaIndex (1,4,8),false,(126859/200000)⟩,
   ⟨areaIndex (0,2,7),true,(52521/500000)⟩, ⟨areaIndex (2,7,9),true,(128549/1000000)⟩, ⟨areaIndex (2,3,7),true,(33093/200000)⟩,
   ⟨areaIndex (1,2,7),true,(1466/15625)⟩, ⟨areaIndex (3,7,8),true,(7447/62500)⟩, ⟨areaIndex (3,7,9),true,(29727/250000)⟩,
   ⟨areaIndex (4,7,8),true,(58797/500000)⟩, ⟨areaIndex (2,4,9),true,(7147/62500)⟩, ⟨areaIndex (2,5,9),false,(755009/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 9, 181, 24, 28, 36, 22],⟨areaIndex (1,5,7),true,(97699/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[34, 170, 10, 172, 16, 216, 1],⟨areaIndex (0,1,8),true,(69957/500000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 171],⟨areaIndex (1,4,5),true,(697997/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 213, 8],⟨areaIndex (0,2,3),true,(363507/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[214, 208, 12],⟨areaIndex (0,3,9),true,(76227/250000)⟩⟩, .regular ⟨.polynomial 0,[163, 198, 4],⟨areaIndex (4,5,7),false,(593179/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 187, 13],⟨areaIndex (2,3,8),true,(377617/1000000)⟩⟩, .regular ⟨.polynomial 25,[188, 11, 175],⟨areaIndex (2,8,9),true,(314549/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[182, 15, 177],⟨areaIndex (3,5,7),true,(4768/15625)⟩⟩, .regular ⟨.polynomial 27,[180, 18, 178],⟨areaIndex (4,5,7),true,(151797/500000)⟩⟩,
   .regular ⟨.polynomial 46,[226, 194, 148, 35, 174],⟨areaIndex (1,2,5),true,(105113/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 31, 149, 16, 148],⟨areaIndex (0,2,7),true,(10527/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(10527/100000)⟩, ⟨areaIndex (1,2,5),true,(105113/1000000)⟩, ⟨areaIndex (4,5,7),true,(151797/500000)⟩,
   ⟨areaIndex (3,5,7),true,(4768/15625)⟩, ⟨areaIndex (2,8,9),true,(314549/1000000)⟩, ⟨areaIndex (2,3,8),true,(377617/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(593179/1000000)⟩, ⟨areaIndex (0,3,9),true,(76227/250000)⟩, ⟨areaIndex (0,2,3),true,(363507/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(697997/1000000)⟩, ⟨areaIndex (0,1,8),true,(69957/500000)⟩, ⟨areaIndex (1,5,7),true,(97699/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 44,[1, 197, 210, 198, 23],⟨areaIndex (1,2,3),true,(1538/15625)⟩⟩, .regular ⟨.polynomial 45,[2, 23, 211, 197, 24],⟨areaIndex (1,2,4),true,(20281/200000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 4, 207, 198, 172],⟨areaIndex (2,4,7),true,(108133/1000000)⟩⟩, .regular ⟨.polynomial 32,[199, 191, 25, 194, 150],⟨areaIndex (4,5,9),true,(9827/40000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 185, 15, 187, 10],⟨areaIndex (1,5,8),true,(35017/250000)⟩⟩, .regular ⟨.polynomial 7,[201, 186, 37, 188, 11],⟨areaIndex (2,5,8),true,(130077/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[187, 4, 199, 15, 0, 211, 20],⟨areaIndex (2,5,7),true,(136279/1000000)⟩⟩, .regular ⟨.polynomial 33,[206, 18, 198, 25, 205, 212, 175],⟨areaIndex (1,3,7),true,(109357/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[231, 1, 149, 158, 230, 204, 157],⟨areaIndex (0,4,7),true,(11959/100000)⟩⟩, .regular ⟨.polynomial 37,[7, 190, 18, 202, 10, 30, 177],⟨areaIndex (1,7,8),true,(6147/62500)⟩⟩,
   .regular ⟨.polynomial 12,[22, 232, 2],⟨areaIndex (0,1,3),true,(67961/200000)⟩⟩, .regular ⟨.polynomial 38,[23, 2, 216],⟨areaIndex (0,1,4),true,(175019/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(175019/500000)⟩, ⟨areaIndex (0,1,3),true,(67961/200000)⟩, ⟨areaIndex (1,7,8),true,(6147/62500)⟩,
   ⟨areaIndex (0,4,7),true,(11959/100000)⟩, ⟨areaIndex (1,3,7),true,(109357/1000000)⟩, ⟨areaIndex (2,5,7),true,(136279/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(130077/1000000)⟩, ⟨areaIndex (1,5,8),true,(35017/250000)⟩, ⟨areaIndex (4,5,9),true,(9827/40000)⟩,
   ⟨areaIndex (2,4,7),true,(108133/1000000)⟩, ⟨areaIndex (1,2,4),true,(20281/200000)⟩, ⟨areaIndex (1,2,3),true,(1538/15625)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[12, 234, 29],⟨areaIndex (0,2,3),true,(72747/200000)⟩⟩, .regular ⟨.polynomial 40,[218, 3, 34],⟨areaIndex (1,4,8),true,(154473/500000)⟩⟩,
   .regular ⟨.polynomial 47,[163, 8, 200],⟨areaIndex (2,3,8),false,(683923/1000000)⟩⟩, .regular ⟨.polynomial 42,[11],⟨areaIndex (2,5,9),false,(30173/40000)⟩⟩,
   .support 16 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 29] ⟨areaIndex (2,4,9),true,(115149/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[196, 9, 239, 29, 235, 3, 206],⟨areaIndex (4,7,8),true,(117631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[194, 15, 9, 18, 25, 215, 206],⟨areaIndex (3,7,9),true,(7437/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[192, 202, 236, 237, 241, 160, 22],⟨areaIndex (3,7,8),true,(59579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[192, 202, 236, 11, 248, 18, 230],⟨areaIndex (1,2,7),true,(1467/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[191, 23, 32, 226, 20, 220, 219],⟨areaIndex (2,3,7),true,(165691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[36, 4, 12, 227, 232, 5, 26],⟨areaIndex (2,7,9),true,(128917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[172, 26, 16, 1, 10, 173],⟨areaIndex (0,2,7),true,(105619/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(105619/1000000)⟩, ⟨areaIndex (2,7,9),true,(128917/1000000)⟩, ⟨areaIndex (2,3,7),true,(165691/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1467/15625)⟩, ⟨areaIndex (3,7,8),true,(59579/500000)⟩, ⟨areaIndex (3,7,9),true,(7437/62500)⟩,
   ⟨areaIndex (4,7,8),true,(117631/1000000)⟩, ⟨areaIndex (2,4,9),true,(115149/1000000)⟩, ⟨areaIndex (2,5,9),false,(30173/40000)⟩,
   ⟨areaIndex (2,3,8),false,(683923/1000000)⟩, ⟨areaIndex (1,4,8),true,(154473/500000)⟩, ⟨areaIndex (0,2,3),true,(72747/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[173, 210, 18, 29, 22, 233, 194],⟨areaIndex (1,4,8),false,(633481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[174, 211, 19, 30, 224, 193],⟨areaIndex (2,4,8),false,(64777/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 6, 219, 4, 254, 15, 36],⟨areaIndex (0,1,7),true,(68963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 9, 220, 24, 28, 36, 22],⟨areaIndex (1,5,7),true,(49017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[34, 209, 10, 211, 16, 255, 1],⟨areaIndex (0,1,8),true,(70171/500000)⟩⟩, .regular ⟨.polynomial 43,[19, 210],⟨areaIndex (1,4,5),true,(349101/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 252, 8],⟨areaIndex (0,2,3),true,(36431/100000)⟩⟩, .regular ⟨.polynomial 21,[253, 247, 12],⟨areaIndex (0,3,9),true,(9531/31250)⟩⟩,
   .regular ⟨.polynomial 0,[202, 237, 4],⟨areaIndex (4,5,7),false,(592509/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 226, 13],⟨areaIndex (2,3,8),true,(377849/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[227, 11, 214],⟨areaIndex (2,8,9),true,(314917/1000000)⟩⟩, .regular ⟨.polynomial 26,[221, 15, 216],⟨areaIndex (3,5,7),true,(152579/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(152579/500000)⟩, ⟨areaIndex (2,8,9),true,(314917/1000000)⟩, ⟨areaIndex (2,3,8),true,(377849/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(592509/1000000)⟩, ⟨areaIndex (0,3,9),true,(9531/31250)⟩, ⟨areaIndex (0,2,3),true,(36431/100000)⟩,
   ⟨areaIndex (1,4,5),true,(349101/500000)⟩, ⟨areaIndex (0,1,8),true,(70171/500000)⟩, ⟨areaIndex (1,5,7),true,(49017/250000)⟩,
   ⟨areaIndex (0,1,7),true,(68963/500000)⟩, ⟨areaIndex (2,4,8),false,(64777/100000)⟩, ⟨areaIndex (1,4,8),false,(633481/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[219, 18, 217],⟨areaIndex (4,5,7),true,(303631/1000000)⟩⟩, .regular ⟨.polynomial 46,[265, 233, 187, 35, 213],⟨areaIndex (1,2,5),true,(13163/125000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 31, 188, 16, 187],⟨areaIndex (0,2,7),true,(52853/500000)⟩⟩, .regular ⟨.polynomial 44,[1, 236, 249, 237, 23],⟨areaIndex (1,2,3),true,(19709/200000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 23, 250, 236, 24],⟨areaIndex (1,2,4),true,(101637/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 4, 246, 237, 211],⟨areaIndex (2,4,7),true,(108217/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[238, 230, 25, 233, 189],⟨areaIndex (4,5,9),true,(245917/1000000)⟩⟩, .regular ⟨.polynomial 6,[13, 224, 15, 226, 10],⟨areaIndex (1,5,8),true,(35091/250000)⟩⟩,
   .regular ⟨.polynomial 7,[240, 225, 37, 227, 11],⟨areaIndex (2,5,8),true,(1629/12500)⟩⟩, .regular ⟨.polynomial 9,[226, 4, 238, 15, 0, 250, 20],⟨areaIndex (2,5,7),true,(68277/500000)⟩⟩,
   .regular ⟨.polynomial 33,[245, 18, 237, 25, 244, 251, 214],⟨areaIndex (1,3,7),true,(54727/500000)⟩⟩, .regular ⟨.polynomial 34,[270, 1, 188, 197, 269, 243, 196],⟨areaIndex (0,4,7),true,(119627/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(119627/1000000)⟩, ⟨areaIndex (1,3,7),true,(54727/500000)⟩, ⟨areaIndex (2,5,7),true,(68277/500000)⟩,
   ⟨areaIndex (2,5,8),true,(1629/12500)⟩, ⟨areaIndex (1,5,8),true,(35091/250000)⟩, ⟨areaIndex (4,5,9),true,(245917/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(108217/1000000)⟩, ⟨areaIndex (1,2,4),true,(101637/1000000)⟩, ⟨areaIndex (1,2,3),true,(19709/200000)⟩,
   ⟨areaIndex (0,2,7),true,(52853/500000)⟩, ⟨areaIndex (1,2,5),true,(13163/125000)⟩, ⟨areaIndex (4,5,7),true,(303631/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[7, 229, 18, 241, 10, 30, 216],⟨areaIndex (1,7,8),true,(24607/250000)⟩⟩, .regular ⟨.polynomial 12,[22, 271, 2],⟨areaIndex (0,1,3),true,(17019/50000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 2, 255],⟨areaIndex (0,1,4),true,(350553/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 273, 29],⟨areaIndex (0,2,3),true,(364397/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[257, 3, 34],⟨areaIndex (1,4,8),true,(309059/1000000)⟩⟩, .regular ⟨.polynomial 47,[202, 8, 239],⟨areaIndex (2,3,8),false,(4273/6250)⟩⟩,
   .regular ⟨.polynomial 42,[11],⟨areaIndex (2,5,9),false,(754083/1000000)⟩⟩, .support 16 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 29] ⟨areaIndex (2,4,9),true,(115509/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[235, 9, 278, 29, 274, 3, 245],⟨areaIndex (4,7,8),true,(29411/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[233, 15, 9, 18, 25, 254, 245],⟨areaIndex (3,7,9),true,(59511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[231, 241, 275, 276, 280, 199, 22],⟨areaIndex (3,7,8),true,(119159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[231, 241, 275, 11, 287, 18, 269],⟨areaIndex (1,2,7),true,(11739/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11739/125000)⟩, ⟨areaIndex (3,7,8),true,(119159/1000000)⟩, ⟨areaIndex (3,7,9),true,(59511/500000)⟩,
   ⟨areaIndex (4,7,8),true,(29411/250000)⟩, ⟨areaIndex (2,4,9),true,(115509/1000000)⟩, ⟨areaIndex (2,5,9),false,(754083/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(4273/6250)⟩, ⟨areaIndex (1,4,8),true,(309059/1000000)⟩, ⟨areaIndex (0,2,3),true,(364397/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(350553/1000000)⟩, ⟨areaIndex (0,1,3),true,(17019/50000)⟩, ⟨areaIndex (1,7,8),true,(24607/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[230, 23, 32, 265, 20, 259, 258],⟨areaIndex (2,3,7),true,(82891/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[36, 4, 12, 266, 271, 5, 26],⟨areaIndex (2,7,9),true,(32269/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[211, 26, 16, 1, 10, 212],⟨areaIndex (0,2,7),true,(105857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[212, 249, 18, 29, 22, 272, 233],⟨areaIndex (1,4,8),false,(316591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[213, 250, 19, 30, 263, 232],⟨areaIndex (2,4,8),false,(323751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 6, 258, 4, 293, 15, 36],⟨areaIndex (0,1,7),true,(13813/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 9, 259, 24, 28, 36, 22],⟨areaIndex (1,5,7),true,(1227/6250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[34, 248, 10, 250, 16, 294, 1],⟨areaIndex (0,1,8),true,(140509/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[19, 249],⟨areaIndex (1,4,5),true,(349139/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 291, 8],⟨areaIndex (0,2,3),true,(364639/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[292, 286, 12],⟨areaIndex (0,3,9),true,(152511/500000)⟩⟩, .regular ⟨.polynomial 0,[241, 276, 4],⟨areaIndex (4,5,7),false,(592257/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(592257/1000000)⟩, ⟨areaIndex (0,3,9),true,(152511/500000)⟩, ⟨areaIndex (0,2,3),true,(364639/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(349139/500000)⟩, ⟨areaIndex (0,1,8),true,(140509/1000000)⟩, ⟨areaIndex (1,5,7),true,(1227/6250)⟩,
   ⟨areaIndex (0,1,7),true,(13813/100000)⟩, ⟨areaIndex (2,4,8),false,(323751/500000)⟩, ⟨areaIndex (1,4,8),false,(316591/500000)⟩,
   ⟨areaIndex (0,2,7),true,(105857/1000000)⟩, ⟨areaIndex (2,7,9),true,(32269/250000)⟩, ⟨areaIndex (2,3,7),true,(82891/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 23,[11, 265, 13],⟨areaIndex (2,3,8),true,(377941/1000000)⟩⟩, .regular ⟨.polynomial 25,[266, 11, 253],⟨areaIndex (2,8,9),true,(78769/250000)⟩⟩,
   .regular ⟨.polynomial 26,[260, 15, 255],⟨areaIndex (3,5,7),true,(305159/1000000)⟩⟩, .regular ⟨.polynomial 27,[258, 18, 256],⟨areaIndex (4,5,7),true,(75911/250000)⟩⟩,
   .regular ⟨.polynomial 46,[304, 272, 226, 35, 252],⟨areaIndex (1,2,5),true,(105377/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 31, 227, 16, 226],⟨areaIndex (0,2,7),true,(52947/500000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 275, 288, 276, 23],⟨areaIndex (1,2,3),true,(49293/500000)⟩⟩, .regular ⟨.polynomial 45,[2, 23, 289, 275, 24],⟨areaIndex (1,2,4),true,(101731/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 4, 285, 276, 250],⟨areaIndex (2,4,7),true,(108251/1000000)⟩⟩, .regular ⟨.polynomial 32,[277, 269, 25, 272, 228],⟨areaIndex (4,5,9),true,(246027/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 263, 15, 265, 10],⟨areaIndex (1,5,8),true,(5619/40000)⟩⟩, .regular ⟨.polynomial 7,[279, 264, 37, 266, 11],⟨areaIndex (2,5,8),true,(65209/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(65209/500000)⟩, ⟨areaIndex (1,5,8),true,(5619/40000)⟩, ⟨areaIndex (4,5,9),true,(246027/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(108251/1000000)⟩, ⟨areaIndex (1,2,4),true,(101731/1000000)⟩, ⟨areaIndex (1,2,3),true,(49293/500000)⟩,
   ⟨areaIndex (0,2,7),true,(52947/500000)⟩, ⟨areaIndex (1,2,5),true,(105377/1000000)⟩, ⟨areaIndex (4,5,7),true,(75911/250000)⟩,
   ⟨areaIndex (3,5,7),true,(305159/1000000)⟩, ⟨areaIndex (2,8,9),true,(78769/250000)⟩, ⟨areaIndex (2,3,8),true,(377941/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[265, 4, 277, 15, 0, 289, 20],⟨areaIndex (2,5,7),true,(68329/500000)⟩⟩, .regular ⟨.polynomial 33,[284, 18, 276, 25, 283, 290, 253],⟨areaIndex (1,3,7),true,(10949/100000)⟩⟩,
   .regular ⟨.polynomial 34,[309, 1, 227, 236, 308, 282, 235],⟨areaIndex (0,4,7),true,(2991/25000)⟩⟩, .regular ⟨.polynomial 37,[7, 268, 18, 280, 10, 30, 255],⟨areaIndex (1,7,8),true,(98457/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 310, 2],⟨areaIndex (0,1,3),true,(17031/50000)⟩⟩, .regular ⟨.polynomial 38,[23, 2, 294],⟨areaIndex (0,1,4),true,(35077/100000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 312, 29],⟨areaIndex (0,2,3),true,(91169/250000)⟩⟩, .regular ⟨.polynomial 40,[296, 3, 34],⟨areaIndex (1,4,8),true,(309101/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[241, 8, 278],⟨areaIndex (2,3,8),false,(341791/500000)⟩⟩, .regular ⟨.polynomial 42,[11],⟨areaIndex (2,5,9),false,(753973/1000000)⟩⟩,
   .support 16 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [20, 29] ⟨areaIndex (2,4,9),true,(2313/20000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[274, 9, 317, 29, 313, 3, 284],⟨areaIndex (4,7,8),true,(117649/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(117649/1000000)⟩, ⟨areaIndex (2,4,9),true,(2313/20000)⟩, ⟨areaIndex (2,5,9),false,(753973/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(341791/500000)⟩, ⟨areaIndex (1,4,8),true,(309101/1000000)⟩, ⟨areaIndex (0,2,3),true,(91169/250000)⟩,
   ⟨areaIndex (0,1,4),true,(35077/100000)⟩, ⟨areaIndex (0,1,3),true,(17031/50000)⟩, ⟨areaIndex (1,7,8),true,(98457/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(2991/25000)⟩, ⟨areaIndex (1,3,7),true,(10949/100000)⟩, ⟨areaIndex (2,5,7),true,(68329/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[272, 15, 9, 18, 25, 293, 284],⟨areaIndex (3,7,9),true,(59517/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[269, 279, 313, 10, 325, 17, 307],⟨areaIndex (1,2,7),true,(46961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[268, 22, 31, 303, 19, 297, 296],⟨areaIndex (2,3,7),true,(33163/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[35, 3, 11, 304, 309, 4, 25],⟨areaIndex (2,7,9),true,(129139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[249, 25, 15, 1, 9, 250],⟨areaIndex (0,2,7),true,(105951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[250, 287, 17, 28, 21, 310, 271],⟨areaIndex (1,4,8),false,(316531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[251, 288, 18, 29, 301, 270],⟨areaIndex (2,4,8),false,(323697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 44, 296, 4, 331, 14, 35],⟨areaIndex (0,1,7),true,(34553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 8, 297, 23, 27, 35, 21],⟨areaIndex (1,5,7),true,(196417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[33, 286, 9, 288, 15, 332, 1],⟨areaIndex (0,1,8),true,(4393/31250)⟩⟩,
   .regular ⟨.polynomial 43,[18, 287],⟨areaIndex (1,4,5),true,(698307/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 329, 8],⟨areaIndex (0,2,3),true,(182383/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(182383/500000)⟩, ⟨areaIndex (1,4,5),true,(698307/1000000)⟩, ⟨areaIndex (0,1,8),true,(4393/31250)⟩,
   ⟨areaIndex (1,5,7),true,(196417/1000000)⟩, ⟨areaIndex (0,1,7),true,(34553/250000)⟩, ⟨areaIndex (2,4,8),false,(323697/500000)⟩,
   ⟨areaIndex (1,4,8),false,(316531/500000)⟩, ⟨areaIndex (0,2,7),true,(105951/1000000)⟩, ⟨areaIndex (2,7,9),true,(129139/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(33163/200000)⟩, ⟨areaIndex (1,2,7),true,(46961/500000)⟩, ⟨areaIndex (3,7,9),true,(59517/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 21,[330, 324, 11],⟨areaIndex (0,3,9),true,(152517/500000)⟩⟩, .regular ⟨.polynomial 0,[279, 314, 4],⟨areaIndex (4,5,7),false,(3701/6250)⟩⟩,
   .regular ⟨.polynomial 23,[11, 303, 51],⟨areaIndex (2,3,8),true,(188987/500000)⟩⟩, .regular ⟨.polynomial 25,[304, 11, 291],⟨areaIndex (2,8,9),true,(315139/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[295, 16, 293],⟨areaIndex (4,5,7),true,(303649/1000000)⟩⟩, .regular ⟨.polynomial 46,[341, 309, 263, 33, 289],⟨areaIndex (1,2,5),true,(105407/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 29, 264, 15, 263],⟨areaIndex (0,2,7),true,(21193/200000)⟩⟩, .regular ⟨.polynomial 44,[1, 312, 325, 313, 21],⟨areaIndex (1,2,3),true,(24651/250000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 21, 326, 312, 22],⟨areaIndex (1,2,4),true,(10177/100000)⟩⟩, .regular ⟨.polynomial 4,[0, 4, 322, 313, 287],⟨areaIndex (2,4,7),true,(21653/200000)⟩⟩,
   .regular ⟨.polynomial 32,[314, 306, 23, 309, 265],⟨areaIndex (4,5,9),true,(24607/100000)⟩⟩, .regular ⟨.polynomial 6,[12, 300, 14, 302, 9],⟨areaIndex (1,5,8),true,(70259/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(70259/500000)⟩, ⟨areaIndex (4,5,9),true,(24607/100000)⟩, ⟨areaIndex (2,4,7),true,(21653/200000)⟩,
   ⟨areaIndex (1,2,4),true,(10177/100000)⟩, ⟨areaIndex (1,2,3),true,(24651/250000)⟩, ⟨areaIndex (0,2,7),true,(21193/200000)⟩,
   ⟨areaIndex (1,2,5),true,(105407/1000000)⟩, ⟨areaIndex (4,5,7),true,(303649/1000000)⟩, ⟨areaIndex (2,8,9),true,(315139/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(188987/500000)⟩, ⟨areaIndex (4,5,7),false,(3701/6250)⟩, ⟨areaIndex (0,3,9),true,(152517/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 7,[316, 301, 35, 303, 10],⟨areaIndex (2,5,8),true,(16307/125000)⟩⟩, .regular ⟨.polynomial 9,[302, 4, 314, 14, 0, 326, 19],⟨areaIndex (2,5,7),true,(136699/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[321, 17, 313, 24, 320, 327, 290],⟨areaIndex (1,3,7),true,(1711/15625)⟩⟩, .regular ⟨.polynomial 34,[346, 1, 264, 273, 345, 319, 272],⟨areaIndex (0,4,7),true,(59823/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 305, 17, 317, 10, 28, 292],⟨areaIndex (1,7,8),true,(98469/1000000)⟩⟩, .regular ⟨.polynomial 12,[21, 347, 2],⟨areaIndex (0,1,3),true,(85179/250000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 348, 27],⟨areaIndex (0,2,3),true,(18239/50000)⟩⟩, .regular ⟨.polynomial 40,[332, 2, 31],⟨areaIndex (1,4,8),true,(154559/500000)⟩⟩,
   .regular ⟨.polynomial 47,[277, 7, 314],⟨areaIndex (2,3,8),false,(85443/125000)⟩⟩, .regular ⟨.polynomial 42,[10],⟨areaIndex (2,5,9),false,(75393/100000)⟩⟩,
   .support 16 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 27] ⟨areaIndex (2,4,9),true,(57853/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[310, 8, 353, 27, 349, 3, 320],⟨areaIndex (4,7,8),true,(2353/20000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(2353/20000)⟩, ⟨areaIndex (2,4,9),true,(57853/500000)⟩, ⟨areaIndex (2,5,9),false,(75393/100000)⟩,
   ⟨areaIndex (2,3,8),false,(85443/125000)⟩, ⟨areaIndex (1,4,8),true,(154559/500000)⟩, ⟨areaIndex (0,2,3),true,(18239/50000)⟩,
   ⟨areaIndex (0,1,3),true,(85179/250000)⟩, ⟨areaIndex (1,7,8),true,(98469/1000000)⟩, ⟨areaIndex (0,4,7),true,(59823/500000)⟩,
   ⟨areaIndex (1,3,7),true,(1711/15625)⟩, ⟨areaIndex (2,5,7),true,(136699/1000000)⟩, ⟨areaIndex (2,5,8),true,(16307/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[308, 14, 8, 17, 23, 329, 320],⟨areaIndex (3,7,9),true,(119039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[305, 315, 349, 9, 361, 16, 343],⟨areaIndex (1,2,7),true,(46963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[304, 21, 29, 339, 18, 333, 332],⟨areaIndex (2,3,7),true,(165829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[33, 3, 10, 340, 345, 4, 23],⟨areaIndex (2,7,9),true,(25833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[285, 61, 14, 1, 9, 286],⟨areaIndex (0,2,7),true,(26497/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[286, 323, 16, 26, 20, 346, 307],⟨areaIndex (1,4,8),false,(126603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[287, 324, 17, 27, 337, 306],⟨areaIndex (2,4,8),false,(80919/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 80, 332, 4, 367, 13, 33],⟨areaIndex (0,1,7),true,(27649/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[1, 8, 333, 22, 26, 33, 20],⟨areaIndex (1,5,7),true,(24557/125000)⟩⟩, .regular ⟨.polynomial 43,[16, 322],⟨areaIndex (1,4,5),true,(698319/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 364, 7],⟨areaIndex (0,2,3),true,(364817/1000000)⟩⟩, .regular ⟨.polynomial 21,[365, 359, 10],⟨areaIndex (0,3,9),true,(305039/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(305039/1000000)⟩, ⟨areaIndex (0,2,3),true,(364817/1000000)⟩, ⟨areaIndex (1,4,5),true,(698319/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(24557/125000)⟩, ⟨areaIndex (0,1,7),true,(27649/200000)⟩, ⟨areaIndex (2,4,8),false,(80919/125000)⟩,
   ⟨areaIndex (1,4,8),false,(126603/200000)⟩, ⟨areaIndex (0,2,7),true,(26497/250000)⟩, ⟨areaIndex (2,7,9),true,(25833/200000)⟩,
   ⟨areaIndex (2,3,7),true,(165829/1000000)⟩, ⟨areaIndex (1,2,7),true,(46963/500000)⟩, ⟨areaIndex (3,7,9),true,(119039/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 0,[314, 349, 3],⟨areaIndex (4,5,7),false,(592121/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 338, 86],⟨areaIndex (2,3,8),true,(94497/250000)⟩⟩,
   .regular ⟨.polynomial 25,[339, 10, 326],⟨areaIndex (2,8,9),true,(63033/200000)⟩⟩, .regular ⟨.polynomial 27,[330, 15, 328],⟨areaIndex (4,5,7),true,(6073/20000)⟩⟩,
   .regular ⟨.polynomial 46,[376, 344, 298, 31, 324],⟨areaIndex (1,2,5),true,(105419/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 27, 299, 14, 298],⟨areaIndex (0,2,7),true,(105993/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 347, 360, 348, 20],⟨areaIndex (1,2,3),true,(98611/1000000)⟩⟩, .regular ⟨.polynomial 45,[2, 20, 361, 347, 21],⟨areaIndex (1,2,4),true,(50893/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 4, 357, 348, 322],⟨areaIndex (2,4,7),true,(108271/1000000)⟩⟩, .regular ⟨.polynomial 32,[349, 341, 22, 344, 300],⟨areaIndex (4,5,9),true,(246087/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 335, 13, 337, 9],⟨areaIndex (1,5,8),true,(28107/200000)⟩⟩, .regular ⟨.polynomial 7,[351, 336, 33, 338, 10],⟨areaIndex (2,5,8),true,(130471/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(130471/1000000)⟩, ⟨areaIndex (1,5,8),true,(28107/200000)⟩, ⟨areaIndex (4,5,9),true,(246087/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(108271/1000000)⟩, ⟨areaIndex (1,2,4),true,(50893/500000)⟩, ⟨areaIndex (1,2,3),true,(98611/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(105993/1000000)⟩, ⟨areaIndex (1,2,5),true,(105419/1000000)⟩, ⟨areaIndex (4,5,7),true,(6073/20000)⟩,
   ⟨areaIndex (2,8,9),true,(63033/200000)⟩, ⟨areaIndex (2,3,8),true,(94497/250000)⟩, ⟨areaIndex (4,5,7),false,(592121/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 9,[337, 4, 349, 14, 0, 361, 18],⟨areaIndex (2,5,7),true,(34179/250000)⟩⟩, .regular ⟨.polynomial 33,[356, 16, 348, 23, 355, 362, 325],⟨areaIndex (1,3,7),true,(10951/100000)⟩⟩,
   .regular ⟨.polynomial 34,[381, 1, 299, 308, 380, 354, 307],⟨areaIndex (0,4,7),true,(3739/31250)⟩⟩, .regular ⟨.polynomial 36,[384, 340, 379, 352, 309, 27, 327],⟨areaIndex (0,7,8),true,(28579/250000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 341, 18, 353, 11, 28, 328],⟨areaIndex (1,7,8),true,(98473/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 377, 341],⟨areaIndex (0,8,9),true,(75079/250000)⟩⟩,
   .regular ⟨.polynomial 40,[367, 1, 30],⟨areaIndex (1,4,8),true,(309123/1000000)⟩⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (2,5,9),false,(753913/1000000)⟩⟩,
   .support 16 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [17, 25] ⟨areaIndex (2,4,9),true,(115729/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[344, 7, 387, 25, 383, 2, 354],⟨areaIndex (4,7,8),true,(117651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[342, 13, 7, 16, 22, 363, 354],⟨areaIndex (3,7,9),true,(119041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[337, 19, 26, 372, 16, 366, 365],⟨areaIndex (2,3,7),true,(33167/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(33167/200000)⟩, ⟨areaIndex (3,7,9),true,(119041/1000000)⟩, ⟨areaIndex (4,7,8),true,(117651/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(115729/1000000)⟩, ⟨areaIndex (2,5,9),false,(753913/1000000)⟩, ⟨areaIndex (1,4,8),true,(309123/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(75079/250000)⟩, ⟨areaIndex (1,7,8),true,(98473/1000000)⟩, ⟨areaIndex (0,7,8),true,(28579/250000)⟩,
   ⟨areaIndex (0,4,7),true,(3739/31250)⟩, ⟨areaIndex (1,3,7),true,(10951/100000)⟩, ⟨areaIndex (2,5,7),true,(34179/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[317, 354, 12, 22, 16, 377, 338],⟨areaIndex (1,4,8),false,(158249/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[318, 355, 13, 23, 368, 337],⟨areaIndex (2,4,8),false,(129467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[0, 4, 363, 17, 21, 28, 15],⟨areaIndex (1,5,7),true,(196471/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 352],⟨areaIndex (1,4,5),true,(698323/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[394, 388, 5],⟨areaIndex (0,3,9),true,(305041/1000000)⟩⟩, .regular ⟨.polynomial 0,[343, 378, 2],⟨areaIndex (4,5,7),false,(296053/500000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 367, 115],⟨areaIndex (2,3,8),true,(188997/500000)⟩⟩, .regular ⟨.polynomial 27,[358, 9, 356],⟨areaIndex (4,5,7),true,(303651/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[404, 372, 326, 24, 352],⟨areaIndex (1,2,5),true,(4217/40000)⟩⟩, .regular ⟨.polynomial 44,[0, 374, 387, 375, 13],⟨areaIndex (1,2,3),true,(49307/500000)⟩⟩,
   .regular ⟨.polynomial 45,[1, 13, 388, 374, 14],⟨areaIndex (1,2,4),true,(3181/31250)⟩⟩, .regular ⟨.polynomial 4,[0, 3, 384, 375, 349],⟨areaIndex (2,4,7),true,(108273/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(108273/1000000)⟩, ⟨areaIndex (1,2,4),true,(3181/31250)⟩, ⟨areaIndex (1,2,3),true,(49307/500000)⟩,
   ⟨areaIndex (1,2,5),true,(4217/40000)⟩, ⟨areaIndex (4,5,7),true,(303651/1000000)⟩, ⟨areaIndex (2,3,8),true,(188997/500000)⟩,
   ⟨areaIndex (4,5,7),false,(296053/500000)⟩, ⟨areaIndex (0,3,9),true,(305041/1000000)⟩, ⟨areaIndex (1,4,5),true,(698323/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(196471/1000000)⟩, ⟨areaIndex (2,4,8),false,(129467/200000)⟩, ⟨areaIndex (1,4,8),false,(158249/250000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 6,[8, 361, 9, 363, 6],⟨areaIndex (1,5,8),true,(70271/500000)⟩⟩, .regular ⟨.polynomial 7,[377, 362, 24, 364, 7],⟨areaIndex (2,5,8),true,(130477/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[363, 3, 375, 10, 0, 387, 13],⟨areaIndex (2,5,7),true,(68361/500000)⟩⟩, .regular ⟨.polynomial 35,[406, 1, 372, 333, 401, 381, 351],⟨areaIndex (0,3,8),true,(4813/40000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 365, 12, 377, 7, 18, 352],⟨areaIndex (1,7,8),true,(3939/40000)⟩⟩, .regular ⟨.polynomial 49,[1, 402, 371],⟨areaIndex (0,3,5),true,(12253/40000)⟩⟩,
   .regular ⟨.polynomial 40,[391, 1, 20],⟨areaIndex (1,4,8),true,(154563/500000)⟩⟩, .regular ⟨.polynomial 47,[336, 5, 373],⟨areaIndex (2,3,8),false,(683523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[358, 12, 17, 393, 10, 387, 386],⟨areaIndex (2,3,7),true,(165837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[338, 375, 7, 14, 388, 357],⟨areaIndex (2,4,8),false,(647329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[2, 131, 383, 1, 340, 4, 407],⟨areaIndex (0,5,7),true,(3089/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[3, 132, 384, 2, 390, 1],⟨areaIndex (2,4,7),false,(107573/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(107573/250000)⟩, ⟨areaIndex (0,5,7),true,(3089/20000)⟩, ⟨areaIndex (2,4,8),false,(647329/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(165837/1000000)⟩, ⟨areaIndex (2,3,8),false,(683523/1000000)⟩, ⟨areaIndex (1,4,8),true,(154563/500000)⟩,
   ⟨areaIndex (0,3,5),true,(12253/40000)⟩, ⟨areaIndex (1,7,8),true,(3939/40000)⟩, ⟨areaIndex (0,3,8),true,(4813/40000)⟩,
   ⟨areaIndex (2,5,7),true,(68361/500000)⟩, ⟨areaIndex (2,5,8),true,(130477/1000000)⟩, ⟨areaIndex (1,5,8),true,(70271/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 26, 385, 12, 15, 20, 11],⟨areaIndex (1,5,7),true,(98239/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(98239/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(305041/1000000)⟩, ⟨areaIndex (0,5,7),true,(3089/20000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(75079/250000)⟩, ⟨areaIndex (1,4,5),true,(698323/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(154563/500000)⟩, ⟨areaIndex (1,5,7),true,(98239/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(108273/1000000)⟩, ⟨areaIndex (2,4,7),false,(107573/250000)⟩, ⟨areaIndex (2,5,7),true,(68361/500000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(303651/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmpStage0
