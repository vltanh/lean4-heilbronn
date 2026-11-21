module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppppppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((61203/500000),(677629/1000000)), ((105971/1000000),(589857/1000000)), ((176139/250000),(865461/1000000)), ((565683/1000000),(907/1000)), ((176139/250000),(865461/1000000)), ((565683/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((338033/1000000),(650027/1000000)), ((232807/1000000),(277879/500000)), ((105971/1000000),(62083/125000)), ((342191/1000000),(892543/1000000)), ((87737/100000),(1)), ((26969/125000),(29611/50000))]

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
   Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(663975620973/1000000000000)⟩, ⟨areaIndex (2,8,9),false,(77273810349/125000000000)⟩, ⟨areaIndex (2,5,9),false,(8908701929/12500000000)⟩,
   ⟨areaIndex (2,4,9),false,(73861/250000)⟩, ⟨areaIndex (2,4,5),false,(865461/1000000)⟩, ⟨areaIndex (2,3,9),false,(3191016783/15625000000)⟩,
   ⟨areaIndex (2,3,4),false,(73861/250000)⟩, ⟨areaIndex (1,4,5),false,(865461/1000000)⟩, ⟨areaIndex (0,2,9),false,(154363394149/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(865461/1000000)⟩, ⟨areaIndex (0,2,3),false,(876140655031/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(194153565729/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(46570077249/500000000000)⟩,
   ⟨areaIndex (4,5,9),true,(3591298071/12500000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(176139/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(134539/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(40042543/250000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(114699/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(171507033837/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(123859344969/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(176139/250000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (663975620973/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (77273810349/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (8908701929/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (73861/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (865461/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (3191016783/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (73861/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (865461/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (154363394149/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (865461/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (876140655031/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (194153565729/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,7,9) true true
      [((-1),[8, 13]), ((1),[8]), ((1),[4, 13]), ((1),[9, 12]), ((-1),[4, 9]), ((-1),[12])] (46570077249/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (3591298071/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (176139/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (134539/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (40042543/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (114699/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (171507033837/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (123859344969/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (176139/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 9 2 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 2 3 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 2 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 0 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 0 4 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 8 1 4 5 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 1 2 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 2 3 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 9 0 1 4 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,2,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,2,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,4,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨0,2,4,5,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 2 1 3 4 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 4 0 5 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 3 4 5 7 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 7 9 0 2 3 4

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 0 2 4 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 9 2 3 4 5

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

def relation54 : Relation := .fan (2,5,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .affine (2,3,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (2,3,5) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 7 9 0 2 3 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 7 8 0 2 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 7 9 0 2 3 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,2,4,7)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,4,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 35, 16],⟨areaIndex (1,4,8),false,(679461/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 27, 17],⟨areaIndex (2,4,8),false,(679461/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 49, 54, 52, 13],⟨areaIndex (0,2,5),true,(117781/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 40, 55, 44, 14],⟨areaIndex (1,2,5),true,(48421/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 31, 54, 43, 12],⟨areaIndex (1,2,4),true,(60063/500000)⟩⟩, .regular ⟨.polynomial 5,[55, 36, 54, 38, 15],⟨areaIndex (2,4,9),true,(117629/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 32, 3, 34, 10],⟨areaIndex (0,2,8),true,(56839/500000)⟩⟩, .regular ⟨.polynomial 7,[57, 32, 0, 36, 5],⟨areaIndex (0,2,7),true,(55997/500000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 39, 47, 40, 10],⟨areaIndex (1,2,3),true,(103197/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 34, 38, 35, 7],⟨areaIndex (2,5,7),true,(27291/250000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 30, 41, 32, 16],⟨areaIndex (3,5,9),true,(61933/250000)⟩⟩, .regular ⟨.polynomial 11,[6, 28, 47, 41, 18],⟨areaIndex (2,4,7),true,(57217/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(57217/500000)⟩, ⟨areaIndex (3,5,9),true,(61933/250000)⟩, ⟨areaIndex (2,5,7),true,(27291/250000)⟩,
   ⟨areaIndex (1,2,3),true,(103197/1000000)⟩, ⟨areaIndex (0,2,7),true,(55997/500000)⟩, ⟨areaIndex (0,2,8),true,(56839/500000)⟩,
   ⟨areaIndex (2,4,9),true,(117629/1000000)⟩, ⟨areaIndex (1,2,4),true,(60063/500000)⟩, ⟨areaIndex (1,2,5),true,(48421/500000)⟩,
   ⟨areaIndex (0,2,5),true,(117781/1000000)⟩, ⟨areaIndex (2,4,8),false,(679461/1000000)⟩, ⟨areaIndex (1,4,8),false,(679461/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 32, 6, 33, 18],⟨areaIndex (4,8,9),true,(124851/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 30, 50, 3, 17],⟨areaIndex (1,5,7),true,(29689/250000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 27, 0, 30, 14],⟨areaIndex (1,5,8),true,(56919/500000)⟩⟩, .regular ⟨.polynomial 15,[45, 28, 5, 31, 15],⟨areaIndex (2,5,8),true,(56987/500000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 3, 39, 36, 19],⟨areaIndex (3,8,9),true,(31781/250000)⟩⟩, .regular ⟨.polynomial 17,[5, 59, 42, 62, 45, 60, 25],⟨areaIndex (4,7,8),true,(55461/500000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 54, 37, 13, 8, 56, 25],⟨areaIndex (2,3,7),true,(133503/1000000)⟩⟩, .regular ⟨.polynomial 19,[32, 14, 44, 56, 3, 55, 18],⟨areaIndex (2,5,7),true,(15879/125000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 4, 41, 17, 66, 52, 24],⟨areaIndex (0,3,8),true,(51771/500000)⟩⟩, .regular ⟨.polynomial 21,[35, 18, 64, 51, 66, 1, 23],⟨areaIndex (0,4,7),true,(168469/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 47, 39, 62, 58, 6, 20],⟨areaIndex (1,5,7),true,(148777/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 36, 60, 48, 19, 5, 27],⟨areaIndex (1,7,8),true,(19979/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(19979/200000)⟩, ⟨areaIndex (1,5,7),true,(148777/1000000)⟩, ⟨areaIndex (0,4,7),true,(168469/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(51771/500000)⟩, ⟨areaIndex (2,5,7),true,(15879/125000)⟩, ⟨areaIndex (2,3,7),true,(133503/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(55461/500000)⟩, ⟨areaIndex (3,8,9),true,(31781/250000)⟩, ⟨areaIndex (2,5,8),true,(56987/500000)⟩,
   ⟨areaIndex (1,5,8),true,(56919/500000)⟩, ⟨areaIndex (1,5,7),true,(29689/250000)⟩, ⟨areaIndex (4,8,9),true,(124851/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[57, 36, 44, 49, 55, 6, 27],⟨areaIndex (3,7,8),true,(5327/50000)⟩⟩, .regular ⟨.polynomial 25,[62, 68, 72, 59, 77, 39, 36],⟨areaIndex (5,7,9),true,(12767/100000)⟩⟩,
   .regular ⟨.polynomial 26,[77, 4, 62],⟨areaIndex (0,1,4),true,(354469/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 70, 51],⟨areaIndex (0,2,9),true,(148997/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 72, 46],⟨areaIndex (0,3,5),true,(144771/500000)⟩⟩, .regular ⟨.polynomial 29,[10, 54, 4],⟨areaIndex (2,3,8),true,(333043/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 55, 12],⟨areaIndex (2,4,8),true,(79589/250000)⟩⟩, .regular ⟨.polynomial 31,[11, 55, 5],⟨areaIndex (2,5,9),true,(173851/500000)⟩⟩,
   .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [1, 33] ⟨areaIndex (4,8,9),true,(15747/125000)⟩, .regular ⟨.polynomial 33,[24],⟨areaIndex (1,2,5),true,(103197/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[81],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 35,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(103197/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(15747/125000)⟩, ⟨areaIndex (2,5,9),true,(173851/500000)⟩, ⟨areaIndex (2,4,8),true,(79589/250000)⟩,
   ⟨areaIndex (2,3,8),true,(333043/1000000)⟩, ⟨areaIndex (0,3,5),true,(144771/500000)⟩, ⟨areaIndex (0,2,9),true,(148997/500000)⟩,
   ⟨areaIndex (0,1,4),true,(354469/1000000)⟩, ⟨areaIndex (5,7,9),true,(12767/100000)⟩, ⟨areaIndex (3,7,8),true,(5327/50000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[47, 72, 14, 87, 8, 75, 30],⟨areaIndex (2,7,9),true,(120497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[45, 0, 80, 29, 8, 69, 26],⟨areaIndex (3,5,7),true,(323107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[46, 1, 81, 30, 17, 8, 21],⟨areaIndex (3,7,8),true,(71193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[47, 2, 82, 31, 86, 69, 54],⟨areaIndex (4,5,7),true,(172301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[48, 3, 83, 32, 86, 9, 7],⟨areaIndex (4,7,8),true,(33231/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[48, 1, 18, 77, 32, 74, 73],⟨areaIndex (2,3,7),true,(17207/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[49, 2, 19, 78, 37, 72],⟨areaIndex (2,4,7),true,(6177/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[50, 3, 20, 79, 82, 37, 11],⟨areaIndex (2,7,9),true,(124603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 6, 24, 2, 8],⟨areaIndex (3,5,7),false,(303949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 63, 29, 15, 78, 49],⟨areaIndex (2,4,8),false,(32553/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[10, 64, 30, 16, 51, 48],⟨areaIndex (2,8,9),false,(23029/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[51, 7, 27, 4, 97, 12],⟨areaIndex (0,2,7),true,(3581/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3581/25000)⟩, ⟨areaIndex (2,8,9),false,(23029/40000)⟩, ⟨areaIndex (2,4,8),false,(32553/50000)⟩,
   ⟨areaIndex (3,5,7),false,(303949/500000)⟩, ⟨areaIndex (2,7,9),true,(124603/1000000)⟩, ⟨areaIndex (2,4,7),true,(6177/50000)⟩,
   ⟨areaIndex (2,3,7),true,(17207/100000)⟩, ⟨areaIndex (4,7,8),true,(33231/250000)⟩, ⟨areaIndex (4,5,7),true,(172301/500000)⟩,
   ⟨areaIndex (3,7,8),true,(71193/500000)⟩, ⟨areaIndex (3,5,7),true,(323107/1000000)⟩, ⟨areaIndex (2,7,9),true,(120497/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[52, 8, 28, 5, 43, 55],⟨areaIndex (1,4,7),false,(345997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[53, 9, 29, 6, 53],⟨areaIndex (2,4,7),false,(393827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[54, 10, 30, 7, 81, 70, 39],⟨areaIndex (3,7,9),true,(115087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[55, 11, 31, 8, 55],⟨areaIndex (4,5,7),false,(614889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[56, 68, 36, 21, 105, 25, 104],⟨areaIndex (0,1,8),true,(127433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[7, 12, 78, 10, 106, 26, 0],⟨areaIndex (0,1,7),true,(136883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[8, 13, 79, 11, 19, 101, 98],⟨areaIndex (0,5,7),true,(157543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[9, 14, 80, 12, 21, 92, 40],⟨areaIndex (1,5,7),true,(23701/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[11, 69, 17, 74, 94, 63, 7],⟨areaIndex (1,4,8),false,(629083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[12, 70, 18, 75, 90, 61, 7],⟨areaIndex (2,4,8),false,(320161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 71, 17, 74, 108, 23, 10],⟨areaIndex (0,2,8),true,(51497/200000)⟩⟩, .regular ⟨.polynomial 36,[35, 72],⟨areaIndex (1,3,5),true,(139949/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(139949/200000)⟩, ⟨areaIndex (0,2,8),true,(51497/200000)⟩, ⟨areaIndex (2,4,8),false,(320161/500000)⟩,
   ⟨areaIndex (1,4,8),false,(629083/1000000)⟩, ⟨areaIndex (1,5,7),true,(23701/125000)⟩, ⟨areaIndex (0,5,7),true,(157543/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(136883/1000000)⟩, ⟨areaIndex (0,1,8),true,(127433/1000000)⟩, ⟨areaIndex (4,5,7),false,(614889/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(115087/1000000)⟩, ⟨areaIndex (2,4,7),false,(393827/1000000)⟩, ⟨areaIndex (1,4,7),false,(345997/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[36, 73],⟨areaIndex (1,4,5),true,(139949/200000)⟩⟩, .regular ⟨.polynomial 38,[13, 104, 17],⟨areaIndex (0,2,9),true,(360843/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[69, 98, 6],⟨areaIndex (4,5,7),false,(582853/1000000)⟩⟩, .regular ⟨.polynomial 40,[21, 88, 24],⟨areaIndex (2,3,8),true,(12733/31250)⟩⟩,
   .regular ⟨.polynomial 41,[82, 25, 77],⟨areaIndex (3,5,7),true,(164193/500000)⟩⟩, .regular ⟨.polynomial 42,[30, 110, 3, 112, 74],⟨areaIndex (0,5,9),true,(226903/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[119, 96, 31, 61, 75],⟨areaIndex (1,2,5),true,(57217/500000)⟩⟩, .regular ⟨.polynomial 4,[120, 61, 117, 106, 75],⟨areaIndex (1,2,4),true,(30959/250000)⟩⟩,
   .regular ⟨.polynomial 5,[118, 99, 6, 101, 78],⟨areaIndex (2,4,9),true,(130197/1000000)⟩⟩, .regular ⟨.polynomial 7,[119, 94, 10, 26, 11],⟨areaIndex (0,2,7),true,(76003/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 101, 109, 102, 72],⟨areaIndex (1,2,3),true,(26373/250000)⟩⟩, .regular ⟨.polynomial 44,[0, 60, 11, 102, 35],⟨areaIndex (1,3,9),true,(50281/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(50281/500000)⟩, ⟨areaIndex (1,2,3),true,(26373/250000)⟩, ⟨areaIndex (0,2,7),true,(76003/500000)⟩,
   ⟨areaIndex (2,4,9),true,(130197/1000000)⟩, ⟨areaIndex (1,2,4),true,(30959/250000)⟩, ⟨areaIndex (1,2,5),true,(57217/500000)⟩,
   ⟨areaIndex (0,5,9),true,(226903/1000000)⟩, ⟨areaIndex (3,5,7),true,(164193/500000)⟩, ⟨areaIndex (2,3,8),true,(12733/31250)⟩,
   ⟨areaIndex (4,5,7),false,(582853/1000000)⟩, ⟨areaIndex (0,2,9),true,(360843/1000000)⟩, ⟨areaIndex (1,4,5),true,(139949/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[8, 92, 103, 93, 78],⟨areaIndex (3,8,9),true,(157533/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 33, 109, 103, 80],⟨areaIndex (2,4,7),true,(125017/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 87, 18, 90, 11],⟨areaIndex (1,5,8),true,(28381/200000)⟩⟩, .regular ⟨.polynomial 15,[105, 88, 55, 91, 12],⟨areaIndex (2,5,8),true,(8293/62500)⟩⟩,
   .regular ⟨.polynomial 46,[114, 14, 96, 129, 4, 126, 86],⟨areaIndex (1,4,9),true,(78353/500000)⟩⟩, .regular ⟨.polynomial 47,[22, 0, 120, 16, 11, 113, 88],⟨areaIndex (5,7,9),true,(28551/200000)⟩⟩,
   .regular ⟨.polynomial 19,[91, 10, 103, 17, 2, 114, 21],⟨areaIndex (2,5,7),true,(141369/1000000)⟩⟩, .regular ⟨.polynomial 48,[39, 110, 1, 112, 94, 37, 43],⟨areaIndex (4,7,9),true,(55507/500000)⟩⟩,
   .regular ⟨.polynomial 20,[128, 4, 101, 45, 126, 112, 84],⟨areaIndex (0,3,8),true,(24709/200000)⟩⟩, .regular ⟨.polynomial 21,[1, 46, 124, 111, 126, 2, 83],⟨areaIndex (0,4,7),true,(50859/250000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 95, 21, 107, 15, 41, 86],⟨areaIndex (1,7,8),true,(4243/40000)⟩⟩, .regular ⟨.polynomial 49,[116, 126, 131, 39, 133, 32, 93],⟨areaIndex (4,7,9),true,(31111/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(31111/250000)⟩, ⟨areaIndex (1,7,8),true,(4243/40000)⟩, ⟨areaIndex (0,4,7),true,(50859/250000)⟩,
   ⟨areaIndex (0,3,8),true,(24709/200000)⟩, ⟨areaIndex (4,7,9),true,(55507/500000)⟩, ⟨areaIndex (2,5,7),true,(141369/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(28551/200000)⟩, ⟨areaIndex (1,4,9),true,(78353/500000)⟩, ⟨areaIndex (2,5,8),true,(8293/62500)⟩,
   ⟨areaIndex (1,5,8),true,(28381/200000)⟩, ⟨areaIndex (2,4,7),true,(125017/1000000)⟩, ⟨areaIndex (3,8,9),true,(157533/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[114, 127, 131, 40, 49, 0, 93],⟨areaIndex (5,7,9),true,(31199/200000)⟩⟩, .regular ⟨.polynomial 51,[118, 0, 107, 41, 115, 34, 49],⟨areaIndex (4,7,9),true,(25063/200000)⟩⟩,
   .regular ⟨.polynomial 26,[32, 4, 122],⟨areaIndex (0,1,4),true,(433319/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 130, 43],⟨areaIndex (0,2,9),true,(369609/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[52, 12, 106],⟨areaIndex (2,3,8),false,(21291/31250)⟩⟩, .regular ⟨.polynomial 30,[15, 114, 48],⟨areaIndex (2,4,8),true,(350941/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 46, 5],⟨areaIndex (2,5,9),true,(421967/1000000)⟩⟩, .regular ⟨.polynomial 53,[0],⟨areaIndex (4,5,9),false,(578033/1000000)⟩⟩,
   .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [2, 45] ⟨areaIndex (4,8,9),true,(76719/500000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[104, 129, 11, 39, 5, 132, 24],⟨areaIndex (2,7,9),true,(3317/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[102, 0, 137, 24, 13, 30, 21],⟨areaIndex (3,7,8),true,(87337/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[103, 1, 138, 25, 142, 125, 110],⟨areaIndex (4,5,7),true,(17257/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(17257/50000)⟩, ⟨areaIndex (3,7,8),true,(87337/500000)⟩, ⟨areaIndex (2,7,9),true,(3317/25000)⟩,
   ⟨areaIndex (4,8,9),true,(76719/500000)⟩, ⟨areaIndex (4,5,9),false,(578033/1000000)⟩, ⟨areaIndex (2,5,9),true,(421967/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(350941/1000000)⟩, ⟨areaIndex (2,3,8),false,(21291/31250)⟩, ⟨areaIndex (0,2,9),true,(369609/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(433319/1000000)⟩, ⟨areaIndex (4,7,9),true,(25063/200000)⟩, ⟨areaIndex (5,7,9),true,(31199/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[104, 2, 139, 26, 142, 6, 3],⟨areaIndex (4,7,8),true,(146729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[104, 1, 41, 133, 26, 130, 129],⟨areaIndex (2,3,7),true,(35019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[105, 2, 42, 134, 30, 128],⟨areaIndex (2,4,7),true,(62547/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[106, 3, 43, 135, 138, 30, 8],⟨areaIndex (2,7,9),true,(136499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[64, 35, 21, 2, 64],⟨areaIndex (3,5,7),false,(73817/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[65, 119, 25, 37, 33, 139, 108],⟨areaIndex (1,4,8),false,(30699/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[66, 120, 26, 38, 135, 106],⟨areaIndex (2,4,8),false,(630427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[67, 121, 27, 39, 108, 105],⟨areaIndex (2,8,9),false,(282617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[15, 9, 129, 6, 137, 1],⟨areaIndex (2,4,7),false,(18219/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[109, 9, 26, 6, 155, 70],⟨areaIndex (0,2,7),true,(38853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[110, 10, 27, 7, 137, 126, 95],⟨areaIndex (3,7,9),true,(23073/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[111, 123, 31, 17, 160, 20, 159],⟨areaIndex (0,1,8),true,(5807/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(5807/40000)⟩, ⟨areaIndex (3,7,9),true,(23073/200000)⟩, ⟨areaIndex (0,2,7),true,(38853/250000)⟩,
   ⟨areaIndex (2,4,7),false,(18219/50000)⟩, ⟨areaIndex (2,8,9),false,(282617/500000)⟩, ⟨areaIndex (2,4,8),false,(630427/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(30699/50000)⟩, ⟨areaIndex (3,5,7),false,(73817/125000)⟩, ⟨areaIndex (2,7,9),true,(136499/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(62547/500000)⟩, ⟨areaIndex (2,3,7),true,(35019/200000)⟩, ⟨areaIndex (4,7,8),true,(146729/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[5, 11, 133, 9, 161, 21, 0],⟨areaIndex (0,1,7),true,(38389/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[6, 12, 134, 10, 42, 48, 34],⟨areaIndex (1,5,7),true,(206229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[9, 123, 15, 128, 143, 114, 5],⟨areaIndex (2,4,8),false,(125813/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[48, 124, 14, 127, 161, 76, 5],⟨areaIndex (0,2,8),true,(54829/200000)⟩⟩,
   .regular ⟨.polynomial 37,[29, 125],⟨areaIndex (1,4,5),true,(28237/40000)⟩⟩, .regular ⟨.polynomial 39,[120, 149, 3],⟨areaIndex (4,5,7),false,(70779/125000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 139, 19],⟨areaIndex (2,3,8),true,(442769/1000000)⟩⟩, .regular ⟨.polynomial 54,[36, 15, 30],⟨areaIndex (2,5,9),true,(433863/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[169, 146, 81, 48, 125],⟨areaIndex (1,2,5),true,(11563/100000)⟩⟩, .regular ⟨.polynomial 4,[170, 48, 167, 156, 125],⟨areaIndex (1,2,4),true,(125729/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[168, 143, 6, 19, 7],⟨areaIndex (0,2,7),true,(39669/250000)⟩⟩, .regular ⟨.polynomial 8,[2, 150, 158, 151, 121],⟨areaIndex (1,2,3),true,(6603/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(6603/62500)⟩, ⟨areaIndex (0,2,7),true,(39669/250000)⟩, ⟨areaIndex (1,2,4),true,(125729/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(11563/100000)⟩, ⟨areaIndex (2,5,9),true,(433863/1000000)⟩, ⟨areaIndex (2,3,8),true,(442769/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(70779/125000)⟩, ⟨areaIndex (1,4,5),true,(28237/40000)⟩, ⟨areaIndex (0,2,8),true,(54829/200000)⟩,
   ⟨areaIndex (2,4,8),false,(125813/200000)⟩, ⟨areaIndex (1,5,7),true,(206229/1000000)⟩, ⟨areaIndex (0,1,7),true,(38389/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 55,[153, 4, 151, 150, 84],⟨areaIndex (2,4,9),true,(68299/500000)⟩⟩, .regular ⟨.polynomial 45,[6, 141, 152, 142, 127],⟨areaIndex (3,8,9),true,(168649/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[172, 143, 168, 155, 11],⟨areaIndex (0,3,4),true,(2481/20000)⟩⟩, .regular ⟨.polynomial 11,[5, 27, 159, 153, 130],⟨areaIndex (2,4,7),true,(125849/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[154, 144, 3, 146, 32],⟨areaIndex (2,3,4),true,(135333/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 138, 15, 141, 11],⟨areaIndex (1,5,8),true,(29963/200000)⟩⟩,
   .regular ⟨.polynomial 15,[156, 139, 47, 142, 12],⟨areaIndex (2,5,8),true,(138937/1000000)⟩⟩, .regular ⟨.polynomial 19,[140, 9, 152, 14, 0, 163, 25],⟨areaIndex (2,5,7),true,(18377/125000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 1, 149, 93, 174, 160, 132],⟨areaIndex (0,3,8),true,(12447/100000)⟩⟩, .regular ⟨.polynomial 21,[43, 94, 172, 159, 174, 1, 131],⟨areaIndex (0,4,7),true,(26469/125000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 143, 17, 155, 13, 33, 134],⟨areaIndex (1,7,8),true,(10897/100000)⟩⟩, .regular ⟨.polynomial 49,[6, 174, 8, 31, 181, 24, 141],⟨areaIndex (4,7,9),true,(126463/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(126463/1000000)⟩, ⟨areaIndex (1,7,8),true,(10897/100000)⟩, ⟨areaIndex (0,4,7),true,(26469/125000)⟩,
   ⟨areaIndex (0,3,8),true,(12447/100000)⟩, ⟨areaIndex (2,5,7),true,(18377/125000)⟩, ⟨areaIndex (2,5,8),true,(138937/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(29963/200000)⟩, ⟨areaIndex (2,3,4),true,(135333/1000000)⟩, ⟨areaIndex (2,4,7),true,(125849/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(2481/20000)⟩, ⟨areaIndex (3,8,9),true,(168649/1000000)⟩, ⟨areaIndex (2,4,9),true,(68299/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 50,[162, 175, 179, 32, 97, 0, 141],⟨areaIndex (5,7,9),true,(160481/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 176, 33],⟨areaIndex (0,2,9),true,(15527/40000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 159, 37],⟨areaIndex (2,4,8),true,(182789/500000)⟩⟩, .regular ⟨.polynomial 31,[7, 35, 2],⟨areaIndex (2,5,9),true,(110999/250000)⟩⟩,
   .regular ⟨.polynomial 58,[15],⟨areaIndex (2,4,5),false,(431701/500000)⟩⟩, .regular ⟨.polynomial 53,[1],⟨areaIndex (4,5,9),false,(139001/250000)⟩⟩,
   .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [3, 34] ⟨areaIndex (4,8,9),true,(81793/500000)⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[150, 175, 9, 30, 5, 178, 18],⟨areaIndex (2,7,9),true,(136967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[148, 0, 183, 21, 11, 25, 18],⟨areaIndex (3,7,8),true,(36753/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[149, 1, 184, 22, 188, 171, 156],⟨areaIndex (4,5,7),true,(34523/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[150, 2, 185, 23, 188, 7, 3],⟨areaIndex (4,7,8),true,(76097/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[150, 1, 33, 179, 23, 18, 175],⟨areaIndex (2,3,7),true,(21993/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(21993/125000)⟩, ⟨areaIndex (4,7,8),true,(76097/500000)⟩, ⟨areaIndex (4,5,7),true,(34523/100000)⟩,
   ⟨areaIndex (3,7,8),true,(36753/200000)⟩, ⟨areaIndex (2,7,9),true,(136967/1000000)⟩, ⟨areaIndex (4,8,9),true,(81793/500000)⟩,
   ⟨areaIndex (4,5,9),false,(139001/250000)⟩, ⟨areaIndex (2,4,5),false,(431701/500000)⟩, ⟨areaIndex (2,5,9),true,(110999/250000)⟩,
   ⟨areaIndex (2,4,8),true,(182789/500000)⟩, ⟨areaIndex (0,2,9),true,(15527/40000)⟩, ⟨areaIndex (5,7,9),true,(160481/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[151, 2, 34, 180, 26, 174],⟨areaIndex (2,4,7),true,(62931/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[152, 3, 35, 181, 184, 24, 9],⟨areaIndex (2,7,9),true,(28221/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[110, 164, 19, 31, 28, 184, 153],⟨areaIndex (1,4,8),false,(1896/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[111, 165, 20, 32, 22, 10],⟨areaIndex (2,4,8),false,(155471/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[112, 166, 21, 33, 153, 150],⟨areaIndex (2,8,9),false,(561731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 7, 21, 4, 180, 169, 138],⟨areaIndex (3,7,9),true,(23111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[2, 7, 175, 5, 200, 38],⟨areaIndex (0,2,7),true,(80423/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 8, 176, 6, 34, 38, 25],⟨areaIndex (1,5,7),true,(26353/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[38, 165, 9, 168, 202, 117, 1],⟨areaIndex (0,2,8),true,(17619/62500)⟩⟩, .regular ⟨.polynomial 37,[22, 166],⟨areaIndex (1,4,5),true,(35441/50000)⟩⟩,
   .regular ⟨.polynomial 39,[161, 190, 2],⟨areaIndex (4,5,7),false,(561637/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 180, 14],⟨areaIndex (2,3,8),true,(452709/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(452709/1000000)⟩, ⟨areaIndex (4,5,7),false,(561637/1000000)⟩, ⟨areaIndex (1,4,5),true,(35441/50000)⟩,
   ⟨areaIndex (0,2,8),true,(17619/62500)⟩, ⟨areaIndex (1,5,7),true,(26353/125000)⟩, ⟨areaIndex (0,2,7),true,(80423/500000)⟩,
   ⟨areaIndex (3,7,9),true,(23111/200000)⟩, ⟨areaIndex (2,8,9),false,(561731/1000000)⟩, ⟨areaIndex (2,4,8),false,(155471/250000)⟩,
   ⟨areaIndex (1,4,8),false,(1896/3125)⟩, ⟨areaIndex (2,7,9),true,(28221/200000)⟩, ⟨areaIndex (2,4,7),true,(62931/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[28, 10, 23],⟨areaIndex (2,5,9),true,(224301/500000)⟩⟩, .regular ⟨.polynomial 41,[175, 16, 170],⟨areaIndex (3,5,7),true,(73953/200000)⟩⟩,
   .regular ⟨.polynomial 43,[211, 188, 123, 40, 167],⟨areaIndex (1,2,5),true,(116241/1000000)⟩⟩, .regular ⟨.polynomial 4,[212, 38, 209, 198, 167],⟨areaIndex (1,2,4),true,(126693/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[210, 185, 7, 15, 12],⟨areaIndex (0,2,7),true,(162417/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 192, 200, 193, 163],⟨areaIndex (1,2,3),true,(1652/15625)⟩⟩,
   .regular ⟨.polynomial 55,[37, 5, 193, 192, 126],⟨areaIndex (2,4,9),true,(139177/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 183, 194, 184, 169],⟨areaIndex (3,8,9),true,(85889/500000)⟩⟩,
   .regular ⟨.polynomial 56,[214, 185, 210, 39, 16],⟨areaIndex (0,3,4),true,(125601/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 23, 201, 195, 172],⟨areaIndex (2,4,7),true,(126247/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[196, 186, 3, 188, 28],⟨areaIndex (2,3,4),true,(70563/500000)⟩⟩, .regular ⟨.polynomial 14,[13, 180, 15, 183, 12],⟨areaIndex (1,5,8),true,(152281/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(152281/1000000)⟩, ⟨areaIndex (2,3,4),true,(70563/500000)⟩, ⟨areaIndex (2,4,7),true,(126247/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(125601/1000000)⟩, ⟨areaIndex (3,8,9),true,(85889/500000)⟩, ⟨areaIndex (2,4,9),true,(139177/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(1652/15625)⟩, ⟨areaIndex (0,2,7),true,(162417/1000000)⟩, ⟨areaIndex (1,2,4),true,(126693/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(116241/1000000)⟩, ⟨areaIndex (3,5,7),true,(73953/200000)⟩, ⟨areaIndex (2,5,9),true,(224301/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[198, 181, 40, 184, 13],⟨areaIndex (2,5,8),true,(141009/1000000)⟩⟩, .regular ⟨.polynomial 19,[182, 9, 194, 15, 0, 205, 22],⟨areaIndex (2,5,7),true,(37421/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 1, 191, 135, 216, 202, 33],⟨areaIndex (0,3,8),true,(62659/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 184, 17, 196, 12, 28, 34],⟨areaIndex (1,7,8),true,(55243/500000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 215, 7, 26, 222, 22, 182],⟨areaIndex (4,7,9),true,(128133/1000000)⟩⟩, .regular ⟨.polynomial 50,[203, 216, 220, 27, 138, 0, 182],⟨areaIndex (5,7,9),true,(20313/125000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 0, 196, 28, 204, 24, 138],⟨areaIndex (4,7,9),true,(32379/250000)⟩⟩, .regular ⟨.polynomial 59,[31, 5, 17],⟨areaIndex (2,3,5),true,(695393/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[140, 7, 194],⟨areaIndex (2,3,8),false,(672991/1000000)⟩⟩, .regular ⟨.polynomial 30,[11, 202, 34],⟨areaIndex (2,4,8),true,(371441/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 32, 4],⟨areaIndex (2,5,9),true,(453293/1000000)⟩⟩, .regular ⟨.polynomial 53,[0],⟨areaIndex (4,5,9),false,(546707/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(546707/1000000)⟩, ⟨areaIndex (2,5,9),true,(453293/1000000)⟩, ⟨areaIndex (2,4,8),true,(371441/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(672991/1000000)⟩, ⟨areaIndex (2,3,5),true,(695393/1000000)⟩, ⟨areaIndex (4,7,9),true,(32379/250000)⟩,
   ⟨areaIndex (5,7,9),true,(20313/125000)⟩, ⟨areaIndex (4,7,9),true,(128133/1000000)⟩, ⟨areaIndex (1,7,8),true,(55243/500000)⟩,
   ⟨areaIndex (0,3,8),true,(62659/500000)⟩, ⟨areaIndex (2,5,7),true,(37421/250000)⟩, ⟨areaIndex (2,5,8),true,(141009/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [2, 31] ⟨areaIndex (4,8,9),true,(83741/500000)⟩, .regular ⟨.polynomial 60,[14],⟨areaIndex (2,4,5),false,(429437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[190, 36, 225, 21, 11, 26, 18],⟨areaIndex (3,7,8),true,(3737/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[191, 37, 226, 22, 230, 213, 198],⟨areaIndex (4,5,7),true,(1079/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[192, 38, 227, 23, 230, 6, 3],⟨areaIndex (4,7,8),true,(15453/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[192, 1, 33, 221, 23, 18, 9],⟨areaIndex (2,3,7),true,(88857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[193, 2, 34, 222, 26, 216],⟨areaIndex (2,4,7),true,(63127/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[194, 3, 35, 223, 226, 24, 8],⟨areaIndex (2,7,9),true,(35741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[152, 30, 18, 2, 152],⟨areaIndex (3,5,7),false,(289801/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[153, 207, 20, 33, 29, 227, 196],⟨areaIndex (1,4,8),false,(302139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[154, 208, 21, 34, 23, 8],⟨areaIndex (2,4,8),false,(307671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[155, 209, 22, 35, 196, 193],⟨areaIndex (2,8,9),false,(560569/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(560569/1000000)⟩, ⟨areaIndex (2,4,8),false,(307671/500000)⟩, ⟨areaIndex (1,4,8),false,(302139/500000)⟩,
   ⟨areaIndex (3,5,7),false,(289801/500000)⟩, ⟨areaIndex (2,7,9),true,(35741/250000)⟩, ⟨areaIndex (2,4,7),true,(63127/500000)⟩,
   ⟨areaIndex (2,3,7),true,(88857/500000)⟩, ⟨areaIndex (4,7,8),true,(15453/100000)⟩, ⟨areaIndex (4,5,7),true,(1079/3125)⟩,
   ⟨areaIndex (3,7,8),true,(3737/20000)⟩, ⟨areaIndex (2,4,5),false,(429437/500000)⟩, ⟨areaIndex (4,8,9),true,(83741/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[15, 9, 217, 6, 25, 1],⟨areaIndex (2,4,7),false,(339963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 9, 23, 6, 224, 213, 182],⟨areaIndex (3,7,9),true,(23149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 9, 219, 7, 244, 41],⟨areaIndex (0,2,7),true,(164323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[4, 10, 220, 8, 36, 41, 27],⟨areaIndex (1,5,7),true,(42639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[7, 209, 13, 214, 29, 14, 3],⟨areaIndex (2,4,8),false,(307579/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[42, 210, 12, 213, 247, 162, 2],⟨areaIndex (0,2,8),true,(285331/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 211],⟨areaIndex (1,4,5),true,(11099/15625)⟩⟩, .regular ⟨.polynomial 39,[206, 235, 3],⟨areaIndex (4,5,7),false,(279633/500000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 30, 42],⟨areaIndex (2,3,5),true,(697163/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 226, 18],⟨areaIndex (2,3,8),true,(114391/250000)⟩⟩,
   .regular ⟨.polynomial 54,[32, 14, 28],⟨areaIndex (2,5,9),true,(28447/62500)⟩⟩, .regular ⟨.polynomial 41,[221, 20, 216],⟨areaIndex (3,5,7),true,(7457/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(7457/20000)⟩, ⟨areaIndex (2,5,9),true,(28447/62500)⟩, ⟨areaIndex (2,3,8),true,(114391/250000)⟩,
   ⟨areaIndex (2,3,5),true,(697163/1000000)⟩, ⟨areaIndex (4,5,7),false,(279633/500000)⟩, ⟨areaIndex (1,4,5),true,(11099/15625)⟩,
   ⟨areaIndex (0,2,8),true,(285331/1000000)⟩, ⟨areaIndex (2,4,8),false,(307579/500000)⟩, ⟨areaIndex (1,5,7),true,(42639/200000)⟩,
   ⟨areaIndex (0,2,7),true,(164323/1000000)⟩, ⟨areaIndex (3,7,9),true,(23149/200000)⟩, ⟨areaIndex (2,4,7),false,(339963/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 43,[257, 234, 169, 44, 213],⟨areaIndex (1,2,5),true,(116551/1000000)⟩⟩, .regular ⟨.polynomial 4,[258, 42, 255, 244, 213],⟨areaIndex (1,2,4),true,(127081/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[256, 231, 8, 19, 9],⟨areaIndex (0,2,7),true,(41269/250000)⟩⟩, .regular ⟨.polynomial 8,[2, 238, 246, 6, 209],⟨areaIndex (1,2,3),true,(106181/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[41, 5, 239, 238, 172],⟨areaIndex (2,4,9),true,(71531/500000)⟩⟩, .regular ⟨.polynomial 10,[8, 229, 240, 231, 215],⟨areaIndex (3,5,9),true,(248727/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 230, 241, 231, 216],⟨areaIndex (3,8,9),true,(86653/500000)⟩⟩, .regular ⟨.polynomial 56,[261, 232, 257, 44, 14],⟨areaIndex (0,3,4),true,(2557/20000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 28, 248, 242, 219],⟨areaIndex (2,4,7),true,(126409/1000000)⟩⟩, .regular ⟨.polynomial 57,[243, 233, 4, 235, 33],⟨areaIndex (2,3,4),true,(144187/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 227, 18, 230, 14],⟨areaIndex (1,5,8),true,(153573/1000000)⟩⟩, .regular ⟨.polynomial 15,[245, 228, 45, 231, 15],⟨areaIndex (2,5,8),true,(142051/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(142051/1000000)⟩, ⟨areaIndex (1,5,8),true,(153573/1000000)⟩, ⟨areaIndex (2,3,4),true,(144187/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(126409/1000000)⟩, ⟨areaIndex (0,3,4),true,(2557/20000)⟩, ⟨areaIndex (3,8,9),true,(86653/500000)⟩,
   ⟨areaIndex (3,5,9),true,(248727/1000000)⟩, ⟨areaIndex (2,4,9),true,(71531/500000)⟩, ⟨areaIndex (1,2,3),true,(106181/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(41269/250000)⟩, ⟨areaIndex (1,2,4),true,(127081/1000000)⟩, ⟨areaIndex (1,2,5),true,(116551/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[229, 10, 241, 17, 0, 252, 26],⟨areaIndex (2,5,7),true,(75371/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 1, 238, 182, 263, 16, 35],⟨areaIndex (0,3,8),true,(25369/200000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 231, 19, 243, 13, 33, 36],⟨areaIndex (1,7,8),true,(55823/500000)⟩⟩, .regular ⟨.polynomial 50,[249, 262, 266, 31, 184, 44, 228],⟨areaIndex (5,7,9),true,(163549/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 0, 242, 32, 250, 26, 184],⟨areaIndex (4,7,9),true,(130569/1000000)⟩⟩, .regular ⟨.polynomial 59,[35, 4, 17],⟨areaIndex (2,3,5),true,(350653/500000)⟩⟩,
   .regular ⟨.polynomial 52,[186, 6, 240],⟨areaIndex (2,3,8),false,(671949/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 248, 38],⟨areaIndex (2,4,8),true,(373939/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 36, 4],⟨areaIndex (2,5,9),true,(91451/200000)⟩⟩, .regular ⟨.polynomial 53,[0],⟨areaIndex (4,5,9),false,(108549/200000)⟩⟩,
   .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [2, 34] ⟨areaIndex (4,8,9),true,(169033/1000000)⟩, .regular ⟨.polynomial 60,[13],⟨areaIndex (2,4,5),false,(855813/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(855813/1000000)⟩, ⟨areaIndex (4,8,9),true,(169033/1000000)⟩, ⟨areaIndex (4,5,9),false,(108549/200000)⟩,
   ⟨areaIndex (2,5,9),true,(91451/200000)⟩, ⟨areaIndex (2,4,8),true,(373939/1000000)⟩, ⟨areaIndex (2,3,8),false,(671949/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(350653/500000)⟩, ⟨areaIndex (4,7,9),true,(130569/1000000)⟩, ⟨areaIndex (5,7,9),true,(163549/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(55823/500000)⟩, ⟨areaIndex (0,3,8),true,(25369/200000)⟩, ⟨areaIndex (2,5,7),true,(75371/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[236, 40, 271, 21, 10, 26, 17],⟨areaIndex (3,7,8),true,(94539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[237, 41, 272, 22, 276, 259, 244],⟨areaIndex (4,5,7),true,(86329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[238, 42, 273, 23, 276, 6, 3],⟨areaIndex (4,7,8),true,(77821/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[238, 1, 35, 267, 23, 17, 9],⟨areaIndex (2,3,7),true,(179493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[239, 2, 36, 268, 26, 262],⟨areaIndex (2,4,7),true,(63207/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[240, 3, 37, 269, 272, 24, 8],⟨areaIndex (2,7,9),true,(144473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[198, 30, 17, 2, 198],⟨areaIndex (3,5,7),false,(115353/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[199, 253, 19, 33, 29, 273, 242],⟨areaIndex (1,4,8),false,(30153/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[200, 254, 20, 34, 22, 8],⟨areaIndex (2,4,8),false,(305723/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[201, 255, 21, 35, 242, 239],⟨areaIndex (2,8,9),false,(111997/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[15, 9, 263, 6, 24, 1],⟨areaIndex (2,4,7),false,(334811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 9, 22, 6, 270, 259, 29],⟨areaIndex (3,7,9),true,(58001/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(58001/500000)⟩, ⟨areaIndex (2,4,7),false,(334811/1000000)⟩, ⟨areaIndex (2,8,9),false,(111997/200000)⟩,
   ⟨areaIndex (2,4,8),false,(305723/500000)⟩, ⟨areaIndex (1,4,8),false,(30153/50000)⟩, ⟨areaIndex (3,5,7),false,(115353/200000)⟩,
   ⟨areaIndex (2,7,9),true,(144473/1000000)⟩, ⟨areaIndex (2,4,7),true,(63207/500000)⟩, ⟨areaIndex (2,3,7),true,(179493/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(77821/500000)⟩, ⟨areaIndex (4,5,7),true,(86329/250000)⟩, ⟨areaIndex (3,7,8),true,(94539/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 9, 265, 7, 290, 42],⟨areaIndex (0,2,7),true,(20769/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[4, 10, 266, 8, 36, 42, 26],⟨areaIndex (1,5,7),true,(107259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[7, 255, 13, 260, 28, 14, 3],⟨areaIndex (2,4,8),false,(610561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[43, 256, 12, 259, 293, 208, 2],⟨areaIndex (0,2,8),true,(17943/62500)⟩⟩,
   .regular ⟨.polynomial 37,[25, 257],⟨areaIndex (1,4,5),true,(88937/125000)⟩⟩, .regular ⟨.polynomial 39,[252, 281, 3],⟨areaIndex (4,5,7),false,(557943/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 29, 42],⟨areaIndex (2,3,5),true,(140617/200000)⟩⟩, .regular ⟨.polynomial 40,[15, 272, 18],⟨areaIndex (2,3,8),true,(461571/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[31, 14, 28],⟨areaIndex (2,5,9),true,(114691/250000)⟩⟩, .regular ⟨.polynomial 41,[267, 20, 262],⟨areaIndex (3,5,7),true,(187539/500000)⟩⟩,
   .regular ⟨.polynomial 43,[303, 280, 215, 44, 259],⟨areaIndex (1,2,5),true,(29169/250000)⟩⟩, .regular ⟨.polynomial 4,[304, 42, 301, 290, 259],⟨areaIndex (1,2,4),true,(127667/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(127667/1000000)⟩, ⟨areaIndex (1,2,5),true,(29169/250000)⟩, ⟨areaIndex (3,5,7),true,(187539/500000)⟩,
   ⟨areaIndex (2,5,9),true,(114691/250000)⟩, ⟨areaIndex (2,3,8),true,(461571/1000000)⟩, ⟨areaIndex (2,3,5),true,(140617/200000)⟩,
   ⟨areaIndex (4,5,7),false,(557943/1000000)⟩, ⟨areaIndex (1,4,5),true,(88937/125000)⟩, ⟨areaIndex (0,2,8),true,(17943/62500)⟩,
   ⟨areaIndex (2,4,8),false,(610561/1000000)⟩, ⟨areaIndex (1,5,7),true,(107259/500000)⟩, ⟨areaIndex (0,2,7),true,(20769/125000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[302, 277, 8, 19, 9],⟨areaIndex (0,2,7),true,(166757/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 284, 292, 6, 255],⟨areaIndex (1,2,3),true,(10697/100000)⟩⟩,
   .regular ⟨.polynomial 55,[40, 5, 285, 284, 218],⟨areaIndex (2,4,9),true,(36293/250000)⟩⟩, .regular ⟨.polynomial 10,[8, 275, 286, 277, 261],⟨areaIndex (3,5,9),true,(7831/31250)⟩⟩,
   .regular ⟨.polynomial 45,[8, 276, 287, 277, 262],⟨areaIndex (3,8,9),true,(21821/125000)⟩⟩, .regular ⟨.polynomial 56,[307, 278, 303, 43, 14],⟨areaIndex (0,3,4),true,(129279/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 28, 294, 288, 265],⟨areaIndex (2,4,7),true,(15831/125000)⟩⟩, .regular ⟨.polynomial 57,[289, 279, 4, 281, 33],⟨areaIndex (2,3,4),true,(145601/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 273, 18, 276, 14],⟨areaIndex (1,5,8),true,(154351/1000000)⟩⟩, .regular ⟨.polynomial 15,[291, 274, 44, 277, 15],⟨areaIndex (2,5,8),true,(35641/250000)⟩⟩,
   .regular ⟨.polynomial 19,[275, 10, 287, 17, 0, 298, 26],⟨areaIndex (2,5,7),true,(30279/200000)⟩⟩, .regular ⟨.polynomial 20,[5, 1, 284, 228, 309, 16, 35],⟨areaIndex (0,3,8),true,(128257/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(128257/1000000)⟩, ⟨areaIndex (2,5,7),true,(30279/200000)⟩, ⟨areaIndex (2,5,8),true,(35641/250000)⟩,
   ⟨areaIndex (1,5,8),true,(154351/1000000)⟩, ⟨areaIndex (2,3,4),true,(145601/1000000)⟩, ⟨areaIndex (2,4,7),true,(15831/125000)⟩,
   ⟨areaIndex (0,3,4),true,(129279/1000000)⟩, ⟨areaIndex (3,8,9),true,(21821/125000)⟩, ⟨areaIndex (3,5,9),true,(7831/31250)⟩,
   ⟨areaIndex (2,4,9),true,(36293/250000)⟩, ⟨areaIndex (1,2,3),true,(10697/100000)⟩, ⟨areaIndex (0,2,7),true,(166757/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[12, 277, 19, 289, 13, 33, 36],⟨areaIndex (1,7,8),true,(112409/1000000)⟩⟩, .regular ⟨.polynomial 50,[295, 308, 312, 31, 230, 44, 274],⟨areaIndex (5,7,9),true,(263/1600)⟩⟩,
   .regular ⟨.polynomial 51,[6, 0, 288, 32, 296, 26, 230],⟨areaIndex (4,7,9),true,(13131/100000)⟩⟩, .regular ⟨.polynomial 59,[35, 4, 17],⟨areaIndex (2,3,5),true,(352983/500000)⟩⟩,
   .regular ⟨.polynomial 52,[232, 6, 286],⟨areaIndex (2,3,8),false,(167859/250000)⟩⟩, .regular ⟨.polynomial 30,[10, 294, 38],⟨areaIndex (2,4,8),true,(37529/100000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 36, 4],⟨areaIndex (2,5,9),true,(460243/1000000)⟩⟩, .regular ⟨.polynomial 53,[0],⟨areaIndex (4,5,9),false,(539757/1000000)⟩⟩,
   .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [2, 34] ⟨areaIndex (4,8,9),true,(84929/500000)⟩, .regular ⟨.polynomial 60,[13],⟨areaIndex (2,4,5),false,(854399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[282, 40, 317, 21, 10, 26, 17],⟨areaIndex (3,7,8),true,(190967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[283, 41, 318, 22, 322, 305, 290],⟨areaIndex (4,5,7),true,(345339/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(345339/1000000)⟩, ⟨areaIndex (3,7,8),true,(190967/1000000)⟩, ⟨areaIndex (2,4,5),false,(854399/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(84929/500000)⟩, ⟨areaIndex (4,5,9),false,(539757/1000000)⟩, ⟨areaIndex (2,5,9),true,(460243/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(37529/100000)⟩, ⟨areaIndex (2,3,8),false,(167859/250000)⟩, ⟨areaIndex (2,3,5),true,(352983/500000)⟩,
   ⟨areaIndex (4,7,9),true,(13131/100000)⟩, ⟨areaIndex (5,7,9),true,(263/1600)⟩, ⟨areaIndex (1,7,8),true,(112409/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[284, 42, 319, 23, 322, 6, 3],⟨areaIndex (4,7,8),true,(6251/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[284, 1, 35, 313, 23, 17, 9],⟨areaIndex (2,3,7),true,(180911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[285, 2, 36, 314, 26, 308],⟨areaIndex (2,4,7),true,(126651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[286, 3, 37, 315, 318, 24, 8],⟨areaIndex (2,7,9),true,(72697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[244, 30, 17, 2, 244],⟨areaIndex (3,5,7),false,(287347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[245, 299, 19, 33, 29, 319, 288],⟨areaIndex (1,4,8),false,(30121/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[246, 300, 20, 34, 22, 8],⟨areaIndex (2,4,8),false,(609611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[247, 301, 21, 35, 288, 285],⟨areaIndex (2,8,9),false,(559697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[15, 9, 309, 6, 24, 1],⟨areaIndex (2,4,7),false,(2653/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 9, 22, 6, 316, 305, 29],⟨areaIndex (3,7,9),true,(2909/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 9, 311, 7, 336, 42],⟨areaIndex (0,2,7),true,(167129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[4, 10, 312, 8, 36, 42, 26],⟨areaIndex (1,5,7),true,(107623/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(107623/500000)⟩, ⟨areaIndex (0,2,7),true,(167129/1000000)⟩, ⟨areaIndex (3,7,9),true,(2909/25000)⟩,
   ⟨areaIndex (2,4,7),false,(2653/8000)⟩, ⟨areaIndex (2,8,9),false,(559697/1000000)⟩, ⟨areaIndex (2,4,8),false,(609611/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(30121/50000)⟩, ⟨areaIndex (3,5,7),false,(287347/500000)⟩, ⟨areaIndex (2,7,9),true,(72697/500000)⟩,
   ⟨areaIndex (2,4,7),true,(126651/1000000)⟩, ⟨areaIndex (2,3,7),true,(180911/1000000)⟩, ⟨areaIndex (4,7,8),true,(6251/40000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[7, 301, 13, 306, 28, 14, 3],⟨areaIndex (2,4,8),false,(75997/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[43, 302, 12, 305, 339, 254, 2],⟨areaIndex (0,2,8),true,(288043/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 303],⟨areaIndex (1,4,5),true,(712259/1000000)⟩⟩, .regular ⟨.polynomial 39,[298, 327, 3],⟨areaIndex (4,5,7),false,(111443/200000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 29, 42],⟨areaIndex (2,3,5),true,(88423/125000)⟩⟩, .regular ⟨.polynomial 40,[15, 318, 18],⟨areaIndex (2,3,8),true,(232439/500000)⟩⟩,
   .regular ⟨.polynomial 54,[31, 14, 28],⟨areaIndex (2,5,9),true,(115291/250000)⟩⟩, .regular ⟨.polynomial 41,[313, 20, 308],⟨areaIndex (3,5,7),true,(376967/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[349, 326, 261, 44, 305],⟨areaIndex (1,2,5),true,(23373/200000)⟩⟩, .regular ⟨.polynomial 4,[350, 42, 347, 336, 305],⟨areaIndex (1,2,4),true,(7999/62500)⟩⟩,
   .regular ⟨.polynomial 7,[348, 323, 8, 19, 9],⟨areaIndex (0,2,7),true,(167777/1000000)⟩⟩, .regular ⟨.polynomial 8,[2, 330, 338, 6, 301],⟨areaIndex (1,2,3),true,(26889/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(26889/250000)⟩, ⟨areaIndex (0,2,7),true,(167777/1000000)⟩, ⟨areaIndex (1,2,4),true,(7999/62500)⟩,
   ⟨areaIndex (1,2,5),true,(23373/200000)⟩, ⟨areaIndex (3,5,7),true,(376967/1000000)⟩, ⟨areaIndex (2,5,9),true,(115291/250000)⟩,
   ⟨areaIndex (2,3,8),true,(232439/500000)⟩, ⟨areaIndex (2,3,5),true,(88423/125000)⟩, ⟨areaIndex (4,5,7),false,(111443/200000)⟩,
   ⟨areaIndex (1,4,5),true,(712259/1000000)⟩, ⟨areaIndex (0,2,8),true,(288043/1000000)⟩, ⟨areaIndex (2,4,8),false,(75997/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 55,[40, 5, 331, 330, 264],⟨areaIndex (2,4,9),true,(146273/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 321, 332, 322, 307],⟨areaIndex (3,8,9),true,(175609/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[352, 323, 348, 42, 13],⟨areaIndex (0,3,4),true,(26009/200000)⟩⟩, .regular ⟨.polynomial 11,[5, 27, 339, 333, 310],⟨areaIndex (2,4,7),true,(63389/500000)⟩⟩,
   .regular ⟨.polynomial 57,[334, 324, 3, 326, 32],⟨areaIndex (2,3,4),true,(146597/1000000)⟩⟩, .regular ⟨.polynomial 14,[14, 318, 17, 321, 13],⟨areaIndex (1,5,8),true,(154801/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[336, 319, 43, 322, 14],⟨areaIndex (2,5,8),true,(142859/1000000)⟩⟩, .regular ⟨.polynomial 19,[320, 9, 332, 16, 0, 343, 25],⟨areaIndex (2,5,7),true,(18971/125000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 1, 329, 273, 354, 15, 34],⟨areaIndex (0,3,8),true,(12911/100000)⟩⟩, .regular ⟨.polynomial 23,[11, 322, 18, 334, 12, 32, 35],⟨areaIndex (1,7,8),true,(56417/500000)⟩⟩,
   .regular ⟨.polynomial 50,[340, 353, 357, 30, 275, 43, 319],⟨areaIndex (5,7,9),true,(164911/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 0, 333, 31, 341, 25, 275],⟨areaIndex (4,7,9),true,(2639/20000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(2639/20000)⟩, ⟨areaIndex (5,7,9),true,(164911/1000000)⟩, ⟨areaIndex (1,7,8),true,(56417/500000)⟩,
   ⟨areaIndex (0,3,8),true,(12911/100000)⟩, ⟨areaIndex (2,5,7),true,(18971/125000)⟩, ⟨areaIndex (2,5,8),true,(142859/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(154801/1000000)⟩, ⟨areaIndex (2,3,4),true,(146597/1000000)⟩, ⟨areaIndex (2,4,7),true,(63389/500000)⟩,
   ⟨areaIndex (0,3,4),true,(26009/200000)⟩, ⟨areaIndex (3,8,9),true,(175609/1000000)⟩, ⟨areaIndex (2,4,9),true,(146273/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 59,[34, 4, 16],⟨areaIndex (2,3,5),true,(354823/500000)⟩⟩, .regular ⟨.polynomial 52,[277, 6, 331],⟨areaIndex (2,3,8),false,(671141/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 339, 37],⟨areaIndex (2,4,8),true,(376053/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 35, 4],⟨areaIndex (2,5,9),true,(462073/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[0],⟨areaIndex (4,5,9),false,(537927/1000000)⟩⟩, .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [2, 33] ⟨areaIndex (4,8,9),true,(170309/1000000)⟩,
   .regular ⟨.polynomial 60,[13],⟨areaIndex (2,4,5),false,(853403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[327, 39, 362, 20, 10, 25, 17],⟨areaIndex (3,7,8),true,(192317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[328, 40, 363, 21, 367, 350, 335],⟨areaIndex (4,5,7),true,(345353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[329, 41, 364, 22, 367, 6, 3],⟨areaIndex (4,7,8),true,(156639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[329, 1, 34, 358, 22, 17, 9],⟨areaIndex (2,3,7),true,(45491/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[330, 2, 35, 359, 25, 353],⟨areaIndex (2,4,7),true,(6339/50000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(6339/50000)⟩, ⟨areaIndex (2,3,7),true,(45491/250000)⟩, ⟨areaIndex (4,7,8),true,(156639/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(345353/1000000)⟩, ⟨areaIndex (3,7,8),true,(192317/1000000)⟩, ⟨areaIndex (2,4,5),false,(853403/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(170309/1000000)⟩, ⟨areaIndex (4,5,9),false,(537927/1000000)⟩, ⟨areaIndex (2,5,9),true,(462073/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(376053/1000000)⟩, ⟨areaIndex (2,3,8),false,(671141/1000000)⟩, ⟨areaIndex (2,3,5),true,(354823/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[331, 3, 36, 360, 363, 23, 8],⟨areaIndex (2,7,9),true,(36477/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[289, 29, 17, 2, 289],⟨areaIndex (3,5,7),false,(143317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[290, 344, 19, 32, 28, 364, 333],⟨areaIndex (1,4,8),false,(301027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[291, 345, 20, 33, 332, 329],⟨areaIndex (2,8,9),false,(139883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[14, 8, 353, 5, 23, 39],⟨areaIndex (2,4,7),false,(164599/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[40, 7, 354, 5, 379, 39],⟨areaIndex (0,2,7),true,(83919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[41, 8, 355, 6, 33, 39, 24],⟨areaIndex (1,5,7),true,(215851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[5, 344, 11, 349, 26, 12, 2],⟨areaIndex (2,4,8),false,(121227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[40, 345, 10, 348, 382, 297, 2],⟨areaIndex (0,2,8),true,(57733/200000)⟩⟩, .regular ⟨.polynomial 37,[23, 346],⟨areaIndex (1,4,5),true,(178171/250000)⟩⟩,
   .regular ⟨.polynomial 39,[341, 370, 3],⟨areaIndex (4,5,7),false,(55661/100000)⟩⟩, .regular ⟨.polynomial 61,[12, 27, 39],⟨areaIndex (2,3,5),true,(710699/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(710699/1000000)⟩, ⟨areaIndex (4,5,7),false,(55661/100000)⟩, ⟨areaIndex (1,4,5),true,(178171/250000)⟩,
   ⟨areaIndex (0,2,8),true,(57733/200000)⟩, ⟨areaIndex (2,4,8),false,(121227/200000)⟩, ⟨areaIndex (1,5,7),true,(215851/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(83919/500000)⟩, ⟨areaIndex (2,4,7),false,(164599/500000)⟩, ⟨areaIndex (2,8,9),false,(139883/250000)⟩,
   ⟨areaIndex (1,4,8),false,(301027/500000)⟩, ⟨areaIndex (3,5,7),false,(143317/250000)⟩, ⟨areaIndex (2,7,9),true,(36477/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[13, 361, 16],⟨areaIndex (2,3,8),true,(467281/1000000)⟩⟩, .regular ⟨.polynomial 54,[29, 12, 26],⟨areaIndex (2,5,9),true,(462587/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[356, 18, 351],⟨areaIndex (3,5,7),true,(378317/1000000)⟩⟩, .regular ⟨.polynomial 43,[392, 369, 304, 41, 348],⟨areaIndex (1,2,5),true,(14621/125000)⟩⟩,
   .regular ⟨.polynomial 4,[393, 39, 390, 379, 348],⟨areaIndex (1,2,4),true,(2563/20000)⟩⟩, .regular ⟨.polynomial 7,[391, 366, 8, 17, 9],⟨areaIndex (0,2,7),true,(84239/500000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 373, 381, 6, 344],⟨areaIndex (1,2,3),true,(54001/500000)⟩⟩, .regular ⟨.polynomial 55,[38, 5, 374, 373, 307],⟨areaIndex (2,4,9),true,(147009/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 364, 375, 366, 350],⟨areaIndex (3,5,9),true,(63247/250000)⟩⟩, .regular ⟨.polynomial 45,[8, 365, 376, 366, 351],⟨areaIndex (3,8,9),true,(35273/200000)⟩⟩,
   .regular ⟨.polynomial 56,[396, 367, 392, 41, 14],⟨areaIndex (0,3,4),true,(130593/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 26, 383, 377, 354],⟨areaIndex (2,4,7),true,(63423/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(63423/500000)⟩, ⟨areaIndex (0,3,4),true,(130593/1000000)⟩, ⟨areaIndex (3,8,9),true,(35273/200000)⟩,
   ⟨areaIndex (3,5,9),true,(63247/250000)⟩, ⟨areaIndex (2,4,9),true,(147009/1000000)⟩, ⟨areaIndex (1,2,3),true,(54001/500000)⟩,
   ⟨areaIndex (0,2,7),true,(84239/500000)⟩, ⟨areaIndex (1,2,4),true,(2563/20000)⟩, ⟨areaIndex (1,2,5),true,(14621/125000)⟩,
   ⟨areaIndex (3,5,7),true,(378317/1000000)⟩, ⟨areaIndex (2,5,9),true,(462587/1000000)⟩, ⟨areaIndex (2,3,8),true,(467281/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 57,[378, 368, 4, 370, 31],⟨areaIndex (2,3,4),true,(147223/1000000)⟩⟩, .regular ⟨.polynomial 14,[15, 362, 18, 365, 14],⟨areaIndex (1,5,8),true,(77571/500000)⟩⟩,
   .regular ⟨.polynomial 15,[380, 363, 42, 366, 15],⟨areaIndex (2,5,8),true,(143077/1000000)⟩⟩, .regular ⟨.polynomial 19,[364, 10, 376, 17, 0, 387, 24],⟨areaIndex (2,5,7),true,(30397/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 1, 373, 317, 398, 16, 33],⟨areaIndex (0,3,8),true,(129747/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 366, 19, 378, 13, 31, 34],⟨areaIndex (1,7,8),true,(113099/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[384, 397, 401, 29, 319, 42, 363],⟨areaIndex (5,7,9),true,(165283/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 399, 373],⟨areaIndex (0,3,5),true,(315747/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[33, 4, 17],⟨areaIndex (2,3,5),true,(356133/500000)⟩⟩, .regular ⟨.polynomial 52,[321, 6, 375],⟨areaIndex (2,3,8),false,(670923/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 383, 36],⟨areaIndex (2,4,8),true,(75297/200000)⟩⟩, .regular ⟨.polynomial 31,[7, 34, 4],⟨areaIndex (2,5,9),true,(57897/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(57897/125000)⟩, ⟨areaIndex (2,4,8),true,(75297/200000)⟩, ⟨areaIndex (2,3,8),false,(670923/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(356133/500000)⟩, ⟨areaIndex (0,3,5),true,(315747/1000000)⟩, ⟨areaIndex (5,7,9),true,(165283/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(113099/1000000)⟩, ⟨areaIndex (0,3,8),true,(129747/1000000)⟩, ⟨areaIndex (2,5,7),true,(30397/200000)⟩,
   ⟨areaIndex (2,5,8),true,(143077/1000000)⟩, ⟨areaIndex (1,5,8),true,(77571/500000)⟩, ⟨areaIndex (2,3,4),true,(147223/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 53,[0],⟨areaIndex (4,5,9),false,(67103/125000)⟩⟩, .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [2, 33] ⟨areaIndex (4,8,9),true,(34113/200000)⟩,
   .regular ⟨.polynomial 60,[13],⟨areaIndex (2,4,5),false,(852777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[371, 38, 406, 21, 10, 26, 17],⟨areaIndex (3,7,8),true,(96653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[372, 39, 407, 22, 411, 394, 379],⟨areaIndex (4,5,7),true,(172681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[373, 40, 408, 23, 411, 6, 3],⟨areaIndex (4,7,8),true,(78431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[373, 1, 35, 402, 23, 17, 9],⟨areaIndex (2,3,7),true,(45679/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[374, 2, 36, 403, 26, 397],⟨areaIndex (2,4,7),true,(126847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[375, 3, 37, 404, 407, 24, 8],⟨areaIndex (2,7,9),true,(18281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[333, 30, 17, 2, 333],⟨areaIndex (3,5,7),false,(572299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[334, 388, 19, 33, 29, 408, 377],⟨areaIndex (1,4,8),false,(60179/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[335, 389, 20, 34, 376, 373],⟨areaIndex (2,8,9),false,(55941/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(55941/100000)⟩, ⟨areaIndex (1,4,8),false,(60179/100000)⟩, ⟨areaIndex (3,5,7),false,(572299/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(18281/125000)⟩, ⟨areaIndex (2,4,7),true,(126847/1000000)⟩, ⟨areaIndex (2,3,7),true,(45679/250000)⟩,
   ⟨areaIndex (4,7,8),true,(78431/500000)⟩, ⟨areaIndex (4,5,7),true,(172681/500000)⟩, ⟨areaIndex (3,7,8),true,(96653/500000)⟩,
   ⟨areaIndex (2,4,5),false,(852777/1000000)⟩, ⟨areaIndex (4,8,9),true,(34113/200000)⟩, ⟨areaIndex (4,5,9),false,(67103/125000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[14, 8, 397, 5, 23, 40],⟨areaIndex (2,4,7),false,(327069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 8, 21, 5, 404, 393, 28],⟨areaIndex (3,7,9),true,(116797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[42, 8, 399, 6, 424, 41],⟨areaIndex (0,2,7),true,(16851/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[43, 9, 400, 7, 35, 41, 25],⟨areaIndex (1,5,7),true,(108179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[6, 389, 12, 394, 27, 13, 3],⟨areaIndex (2,4,8),false,(302423/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[42, 390, 11, 393, 427, 342, 2],⟨areaIndex (0,2,8),true,(72303/250000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 391],⟨areaIndex (1,4,5),true,(712949/1000000)⟩⟩, .regular ⟨.polynomial 39,[386, 415, 3],⟨areaIndex (4,5,7),false,(556103/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 28, 41],⟨areaIndex (2,3,5),true,(356509/500000)⟩⟩, .regular ⟨.polynomial 40,[14, 406, 17],⟨areaIndex (2,3,8),true,(234511/500000)⟩⟩,
   .regular ⟨.polynomial 54,[30, 13, 27],⟨areaIndex (2,5,9),true,(115879/250000)⟩⟩, .regular ⟨.polynomial 41,[401, 19, 396],⟨areaIndex (3,5,7),true,(189653/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(189653/500000)⟩, ⟨areaIndex (2,5,9),true,(115879/250000)⟩, ⟨areaIndex (2,3,8),true,(234511/500000)⟩,
   ⟨areaIndex (2,3,5),true,(356509/500000)⟩, ⟨areaIndex (4,5,7),false,(556103/1000000)⟩, ⟨areaIndex (1,4,5),true,(712949/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(72303/250000)⟩, ⟨areaIndex (2,4,8),false,(302423/500000)⟩, ⟨areaIndex (1,5,7),true,(108179/500000)⟩,
   ⟨areaIndex (0,2,7),true,(16851/100000)⟩, ⟨areaIndex (3,7,9),true,(116797/1000000)⟩, ⟨areaIndex (2,4,7),false,(327069/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 43,[437, 414, 349, 43, 393],⟨areaIndex (1,2,5),true,(117021/1000000)⟩⟩, .regular ⟨.polynomial 4,[438, 41, 435, 424, 393],⟨areaIndex (1,2,4),true,(128261/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[436, 411, 8, 18, 9],⟨areaIndex (0,2,7),true,(21123/125000)⟩⟩, .regular ⟨.polynomial 8,[2, 418, 426, 6, 389],⟨areaIndex (1,2,3),true,(13539/125000)⟩⟩,
   .regular ⟨.polynomial 55,[39, 5, 419, 418, 352],⟨areaIndex (2,4,9),true,(147479/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 409, 420, 411, 395],⟨areaIndex (3,5,9),true,(126859/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 410, 421, 411, 396],⟨areaIndex (3,8,9),true,(176913/1000000)⟩⟩, .regular ⟨.polynomial 56,[441, 412, 437, 42, 14],⟨areaIndex (0,3,4),true,(130967/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 27, 428, 422, 399],⟨areaIndex (2,4,7),true,(31723/250000)⟩⟩, .regular ⟨.polynomial 57,[423, 413, 4, 415, 32],⟨areaIndex (2,3,4),true,(147607/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 407, 18, 410, 14],⟨areaIndex (1,5,8),true,(38853/250000)⟩⟩, .regular ⟨.polynomial 15,[425, 408, 43, 411, 15],⟨areaIndex (2,5,8),true,(143243/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(143243/1000000)⟩, ⟨areaIndex (1,5,8),true,(38853/250000)⟩, ⟨areaIndex (2,3,4),true,(147607/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(31723/250000)⟩, ⟨areaIndex (0,3,4),true,(130967/1000000)⟩, ⟨areaIndex (3,8,9),true,(176913/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(126859/500000)⟩, ⟨areaIndex (2,4,9),true,(147479/1000000)⟩, ⟨areaIndex (1,2,3),true,(13539/125000)⟩,
   ⟨areaIndex (0,2,7),true,(21123/125000)⟩, ⟨areaIndex (1,2,4),true,(128261/1000000)⟩, ⟨areaIndex (1,2,5),true,(117021/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 19,[409, 10, 421, 17, 0, 432, 25],⟨areaIndex (2,5,7),true,(19017/125000)⟩⟩, .regular ⟨.polynomial 20,[5, 1, 418, 362, 443, 16, 34],⟨areaIndex (0,3,8),true,(130183/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 411, 19, 423, 13, 32, 35],⟨areaIndex (1,7,8),true,(113263/1000000)⟩⟩, .regular ⟨.polynomial 62,[18, 442, 43, 30, 364, 25, 409],⟨areaIndex (5,7,9),true,(165583/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[33, 3, 16],⟨areaIndex (2,3,5),true,(357079/500000)⟩⟩, .regular ⟨.polynomial 52,[365, 5, 419],⟨areaIndex (2,3,8),false,(670757/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 427, 36],⟨areaIndex (2,4,8),true,(188377/500000)⟩⟩, .regular ⟨.polynomial 31,[6, 34, 3],⟨areaIndex (2,5,9),true,(463967/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[0],⟨areaIndex (4,5,9),false,(536033/1000000)⟩⟩, .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [2, 33] ⟨areaIndex (4,8,9),true,(42683/250000)⟩,
   .regular ⟨.polynomial 60,[12],⟨areaIndex (2,4,5),false,(852393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[415, 38, 450, 20, 9, 25, 16],⟨areaIndex (3,7,8),true,(194007/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(194007/1000000)⟩, ⟨areaIndex (2,4,5),false,(852393/1000000)⟩, ⟨areaIndex (4,8,9),true,(42683/250000)⟩,
   ⟨areaIndex (4,5,9),false,(536033/1000000)⟩, ⟨areaIndex (2,5,9),true,(463967/1000000)⟩, ⟨areaIndex (2,4,8),true,(188377/500000)⟩,
   ⟨areaIndex (2,3,8),false,(670757/1000000)⟩, ⟨areaIndex (2,3,5),true,(357079/500000)⟩, ⟨areaIndex (5,7,9),true,(165583/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(113263/1000000)⟩, ⟨areaIndex (0,3,8),true,(130183/1000000)⟩, ⟨areaIndex (2,5,7),true,(19017/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[416, 39, 451, 21, 455, 438, 423],⟨areaIndex (4,5,7),true,(345369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[417, 40, 452, 22, 455, 6, 3],⟨areaIndex (4,7,8),true,(39253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[417, 1, 34, 446, 417],⟨areaIndex (1,5,7),false,(106773/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[418, 2, 35, 447, 23, 17, 10],⟨areaIndex (2,3,7),true,(183237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[419, 3, 36, 448, 26, 442],⟨areaIndex (2,4,7),true,(126893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[420, 4, 37, 449, 452, 24, 9],⟨areaIndex (2,7,9),true,(73241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[378, 30, 17, 2, 378],⟨areaIndex (3,5,7),false,(571627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[379, 433, 19, 33, 29, 453, 422],⟨areaIndex (1,4,8),false,(601591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[380, 434, 20, 34, 421, 418],⟨areaIndex (2,8,9),false,(559317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[15, 9, 442, 5, 23, 40],⟨areaIndex (2,4,7),false,(40697/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 9, 21, 5, 449, 438, 28],⟨areaIndex (3,7,9),true,(4677/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[42, 9, 444, 6, 469, 41],⟨areaIndex (0,2,7),true,(84503/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(84503/500000)⟩, ⟨areaIndex (3,7,9),true,(4677/40000)⟩, ⟨areaIndex (2,4,7),false,(40697/125000)⟩,
   ⟨areaIndex (2,8,9),false,(559317/1000000)⟩, ⟨areaIndex (1,4,8),false,(601591/1000000)⟩, ⟨areaIndex (3,5,7),false,(571627/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(73241/500000)⟩, ⟨areaIndex (2,4,7),true,(126893/1000000)⟩, ⟨areaIndex (2,3,7),true,(183237/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(106773/250000)⟩, ⟨areaIndex (4,7,8),true,(39253/250000)⟩, ⟨areaIndex (4,5,7),true,(345369/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[43, 10, 445, 7, 35, 41, 25],⟨areaIndex (1,5,7),true,(216703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[6, 434, 13, 439, 27, 14, 3],⟨areaIndex (2,4,8),false,(60399/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[42, 435, 12, 438, 472, 387, 2],⟨areaIndex (0,2,8),true,(36203/125000)⟩⟩, .regular ⟨.polynomial 37,[24, 436],⟨areaIndex (1,4,5),true,(713113/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[431, 460, 3],⟨areaIndex (4,5,7),false,(277879/500000)⟩⟩, .regular ⟨.polynomial 61,[13, 28, 41],⟨areaIndex (2,3,5),true,(714679/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 451, 18],⟨areaIndex (2,3,8),true,(117561/250000)⟩⟩, .regular ⟨.polynomial 54,[30, 13, 27],⟨areaIndex (2,5,9),true,(464201/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[446, 20, 441],⟨areaIndex (3,5,7),true,(380007/1000000)⟩⟩, .regular ⟨.polynomial 43,[482, 459, 394, 43, 438],⟨areaIndex (1,2,5),true,(117057/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[483, 41, 480, 469, 438],⟨areaIndex (1,2,4),true,(32083/250000)⟩⟩, .regular ⟨.polynomial 7,[481, 456, 8, 18, 9],⟨areaIndex (0,2,7),true,(42333/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(42333/250000)⟩, ⟨areaIndex (1,2,4),true,(32083/250000)⟩, ⟨areaIndex (1,2,5),true,(117057/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(380007/1000000)⟩, ⟨areaIndex (2,5,9),true,(464201/1000000)⟩, ⟨areaIndex (2,3,8),true,(117561/250000)⟩,
   ⟨areaIndex (2,3,5),true,(714679/1000000)⟩, ⟨areaIndex (4,5,7),false,(277879/500000)⟩, ⟨areaIndex (1,4,5),true,(713113/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(36203/125000)⟩, ⟨areaIndex (2,4,8),false,(60399/100000)⟩, ⟨areaIndex (1,5,7),true,(216703/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 8,[2, 463, 471, 6, 434],⟨areaIndex (1,2,3),true,(108533/1000000)⟩⟩, .regular ⟨.polynomial 55,[39, 5, 464, 463, 397],⟨areaIndex (2,4,9),true,(147787/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 454, 465, 455, 440],⟨areaIndex (3,8,9),true,(88649/500000)⟩⟩, .regular ⟨.polynomial 56,[485, 456, 481, 41, 13],⟨areaIndex (0,3,4),true,(32803/250000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 27, 472, 466, 443],⟨areaIndex (2,4,7),true,(126921/1000000)⟩⟩, .regular ⟨.polynomial 57,[467, 457, 3, 459, 32],⟨areaIndex (2,3,4),true,(73939/500000)⟩⟩,
   .regular ⟨.polynomial 15,[468, 451, 41, 454, 13],⟨areaIndex (2,5,8),true,(71679/500000)⟩⟩, .regular ⟨.polynomial 63,[28, 21, 475, 42, 30],⟨areaIndex (1,2,7),false,(361649/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[453, 9, 465, 16, 1, 476, 24],⟨areaIndex (2,5,7),true,(1903/12500)⟩⟩, .regular ⟨.polynomial 20,[5, 2, 462, 406, 487, 15, 34],⟨areaIndex (0,3,8),true,(65241/500000)⟩⟩,
   .regular ⟨.polynomial 64,[492, 455, 489, 467, 407, 32, 35],⟨areaIndex (0,7,8),true,(79351/500000)⟩⟩, .regular ⟨.polynomial 23,[12, 456, 19, 468, 13, 33, 36],⟨areaIndex (1,7,8),true,(113367/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(113367/1000000)⟩, ⟨areaIndex (0,7,8),true,(79351/500000)⟩, ⟨areaIndex (0,3,8),true,(65241/500000)⟩,
   ⟨areaIndex (2,5,7),true,(1903/12500)⟩, ⟨areaIndex (1,2,7),false,(361649/1000000)⟩, ⟨areaIndex (2,5,8),true,(71679/500000)⟩,
   ⟨areaIndex (2,3,4),true,(73939/500000)⟩, ⟨areaIndex (2,4,7),true,(126921/1000000)⟩, ⟨areaIndex (0,3,4),true,(32803/250000)⟩,
   ⟨areaIndex (3,8,9),true,(88649/500000)⟩, ⟨areaIndex (2,4,9),true,(147787/1000000)⟩, ⟨areaIndex (1,2,3),true,(108533/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 65,[17, 487, 2, 30, 21, 25, 454],⟨areaIndex (7,8,9),true,(55191/500000)⟩⟩, .regular ⟨.polynomial 27,[13, 488, 31],⟨areaIndex (0,2,9),true,(204407/500000)⟩⟩,
   .regular ⟨.polynomial 66,[6, 482, 28],⟨areaIndex (1,2,4),false,(23769/40000)⟩⟩, .regular ⟨.polynomial 67,[483, 3, 37],⟨areaIndex (1,4,8),true,(363379/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[36, 7, 19],⟨areaIndex (2,3,5),true,(178871/250000)⟩⟩, .regular ⟨.polynomial 52,[413, 10, 467],⟨areaIndex (2,3,8),false,(335321/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 475, 40],⟨areaIndex (2,4,8),true,(376933/1000000)⟩⟩, .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [0, 34] ⟨areaIndex (4,8,9),true,(170847/1000000)⟩,
   .regular ⟨.polynomial 60,[14],⟨areaIndex (2,4,5),false,(426061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[461, 39, 496, 21, 11, 26, 18],⟨areaIndex (3,7,8),true,(38899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[462, 40, 497, 22, 501, 484, 469],⟨areaIndex (4,5,7),true,(345373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[463, 41, 498, 23, 501, 4, 3],⟨areaIndex (4,7,8),true,(78557/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(78557/500000)⟩, ⟨areaIndex (4,5,7),true,(345373/1000000)⟩, ⟨areaIndex (3,7,8),true,(38899/200000)⟩,
   ⟨areaIndex (2,4,5),false,(426061/500000)⟩, ⟨areaIndex (4,8,9),true,(170847/1000000)⟩, ⟨areaIndex (2,4,8),true,(376933/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(335321/500000)⟩, ⟨areaIndex (2,3,5),true,(178871/250000)⟩, ⟨areaIndex (1,4,8),true,(363379/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(23769/40000)⟩, ⟨areaIndex (0,2,9),true,(204407/500000)⟩, ⟨areaIndex (7,8,9),true,(55191/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[463, 1, 35, 492, 23, 18, 7],⟨areaIndex (2,3,7),true,(36721/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[464, 2, 36, 493, 26, 487],⟨areaIndex (2,4,7),true,(63461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[422, 29, 17, 1, 422],⟨areaIndex (3,5,7),false,(114231/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[9, 5, 484, 2, 21, 37],⟨areaIndex (2,4,7),false,(162281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[38, 4, 485, 2, 510, 37],⟨areaIndex (0,2,7),true,(84673/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[2, 474, 7, 479, 23, 8, 1],⟨areaIndex (2,4,8),false,(603393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[37, 475, 6, 478, 512, 427, 1],⟨areaIndex (0,2,8),true,(144953/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[38, 476, 7, 479, 493, 22],⟨areaIndex (2,5,8),true,(1147/8000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1147/8000)⟩, ⟨areaIndex (0,2,8),true,(144953/500000)⟩, ⟨areaIndex (2,4,8),false,(603393/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(84673/500000)⟩, ⟨areaIndex (2,4,7),false,(162281/500000)⟩, ⟨areaIndex (3,5,7),false,(114231/200000)⟩,
   ⟨areaIndex (2,4,7),true,(63461/500000)⟩, ⟨areaIndex (2,3,7),true,(36721/200000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(144953/500000)⟩,
   ⟨areaIndex (0,2,9),true,(204407/500000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(79351/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(23769/40000)⟩, ⟨areaIndex (1,4,5),true,(713113/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(363379/1000000)⟩, ⟨areaIndex (2,3,8),true,(117561/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(162281/500000)⟩, ⟨areaIndex (2,4,8),false,(603393/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(1903/12500)⟩, ⟨areaIndex (2,5,8),true,(1147/8000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(55191/500000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppppStage1
