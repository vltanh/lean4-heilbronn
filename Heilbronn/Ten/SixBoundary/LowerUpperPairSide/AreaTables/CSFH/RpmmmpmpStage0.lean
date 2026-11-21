module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rpmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(11491/40000)), ((21139/200000),(278923/500000)), ((214713/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(15283/25000)), ((438147/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((36521/100000),(907/1000)), ((320993/1000000),(873039/1000000)), ((153327/1000000),(324461/500000)), ((2067/4000),(907/1000)), ((788513/1000000),(1)), ((119863/1000000),(744007/1000000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(7192666253/12500000000)⟩, ⟨areaIndex (2,3,4),false,(864198017/1000000000)⟩, ⟨areaIndex (1,4,5),false,(15283/25000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(849183185209/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(11464154867/20000000000)⟩, ⟨areaIndex (0,1,3),false,(12659722247/20000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(209295929493/500000000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(106443215007/250000000000)⟩, ⟨areaIndex (1,3,4),true,(196826541/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(13457047079/40000000000)⟩, ⟨areaIndex (0,2,3),true,(61754224363/250000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (7192666253/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (864198017/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (15283/25000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (849183185209/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (11464154867/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (12659722247/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (209295929493/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (106443215007/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (196826541/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (13457047079/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (61754224363/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 2 4 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 4 7 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 2 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 1 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 4 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 0 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 3 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 8 9 0 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,4,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,4,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,8,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,3,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,8,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 4 1 3 5 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 4 0 3 5 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 1 4 0 3 7 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 4 0 7 8 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 7 0 1 3 4

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 3 7 0 1 4 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 3 7 0 2 4 9

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 4 7 0 1 2 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 4 7 1 2 3 5

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 4 8 0 1 2 3

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,7,8,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,3,4,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .fan (1,3,5) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 0 3 1 7 8 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 0 4 1 3 7 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 0 4 1 5 7 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 4 0 3 7 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 4 8 0 1 2 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 5 8 1 2 4 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 8 9 0 1 3 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,2,4,7)

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,4,7,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (1,7,8,9)

def clause81 : Clause := [(relation81.index facts false).getD []]

def terms82 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms83 : SignedPoly := [((1),[(1,2,8),(1,2,7)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,7,8)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 8) (c := 4) (d := 7) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation84 : Relation := .fan (0,1,4) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨0,1,4,8,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨3,0,1,7,9⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨9,0,1,2,7⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨9,0,2,7,8⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 0 1 2 4 7 9

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 0 3 1 2 4 9

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 1 8 0 2 3 4

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 1 8 2 4 7 9

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 3 4 0 7 8 9

def clause107 : Clause := [(relation107.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   clause82_holds S hs,
   clause83_holds S hs,
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 42, 19],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 43, 11],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 18, 14],⟨areaIndex (3,4,8),false,(194707/500000)⟩⟩, .regular ⟨.polynomial 3,[56, 50, 55, 53, 8],⟨areaIndex (0,1,3),true,(78581/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 45, 56, 52, 9],⟨areaIndex (0,1,9),true,(333/3125)⟩⟩, .regular ⟨.polynomial 5,[58, 43, 57, 45, 12],⟨areaIndex (1,2,4),true,(98827/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 24, 53, 30, 7],⟨areaIndex (0,3,9),true,(50633/500000)⟩⟩, .regular ⟨.polynomial 7,[54, 39, 49, 45, 13],⟨areaIndex (3,4,8),true,(88233/500000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 39, 49, 40, 14],⟨areaIndex (4,8,9),true,(19733/125000)⟩⟩, .regular ⟨.polynomial 9,[46, 21, 43, 25, 9],⟨areaIndex (1,5,8),true,(113907/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 55, 23, 60, 32, 56, 14],⟨areaIndex (2,5,7),true,(5693/40000)⟩⟩, .regular ⟨.polynomial 11,[22, 4, 19, 58, 2, 56, 10],⟨areaIndex (4,7,9),true,(133729/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(133729/1000000)⟩, ⟨areaIndex (2,5,7),true,(5693/40000)⟩, ⟨areaIndex (1,5,8),true,(113907/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(19733/125000)⟩, ⟨areaIndex (3,4,8),true,(88233/500000)⟩, ⟨areaIndex (0,3,9),true,(50633/500000)⟩,
   ⟨areaIndex (1,2,4),true,(98827/1000000)⟩, ⟨areaIndex (0,1,9),true,(333/3125)⟩, ⟨areaIndex (0,1,3),true,(78581/500000)⟩,
   ⟨areaIndex (3,4,8),false,(194707/500000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 54, 28, 61, 37, 56, 16],⟨areaIndex (2,5,8),true,(14161/125000)⟩⟩, .regular ⟨.polynomial 13,[65, 29, 45, 59, 55, 50, 13],⟨areaIndex (0,1,8),true,(159/1000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 30, 25, 60, 56, 31, 14],⟨areaIndex (0,7,8),true,(1644/15625)⟩⟩, .regular ⟨.polynomial 15,[61, 26, 32, 57, 60, 27, 12],⟨areaIndex (0,5,7),true,(111051/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 24, 34, 1, 9, 27, 19],⟨areaIndex (3,7,8),true,(95149/1000000)⟩⟩, .regular ⟨.polynomial 17,[64, 25, 60, 31, 62, 8, 15],⟨areaIndex (3,4,7),true,(18939/125000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 60, 50],⟨areaIndex (0,1,4),true,(69/200)⟩⟩, .regular ⟨.polynomial 19,[64, 3, 36],⟨areaIndex (0,3,5),true,(297051/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[65, 5, 3],⟨areaIndex (0,3,8),true,(58673/200000)⟩⟩, .regular ⟨.polynomial 21,[63, 6, 32],⟨areaIndex (0,4,7),true,(18201/62500)⟩⟩,
   .regular ⟨.polynomial 22,[64, 25, 13],⟨areaIndex (0,8,9),false,(629273/1000000)⟩⟩, .regular ⟨.polynomial 23,[59, 53, 6],⟨areaIndex (1,3,8),true,(281149/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(281149/1000000)⟩, ⟨areaIndex (0,8,9),false,(629273/1000000)⟩, ⟨areaIndex (0,4,7),true,(18201/62500)⟩,
   ⟨areaIndex (0,3,8),true,(58673/200000)⟩, ⟨areaIndex (0,3,5),true,(297051/1000000)⟩, ⟨areaIndex (0,1,4),true,(69/200)⟩,
   ⟨areaIndex (3,4,7),true,(18939/125000)⟩, ⟨areaIndex (3,7,8),true,(95149/1000000)⟩, ⟨areaIndex (0,5,7),true,(111051/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1644/15625)⟩, ⟨areaIndex (0,1,8),true,(159/1000)⟩, ⟨areaIndex (2,5,8),true,(14161/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56, 14, 36],⟨areaIndex (1,4,5),true,(299907/1000000)⟩⟩, .regular ⟨.polynomial 25,[58, 54, 13],⟨areaIndex (1,4,9),true,(319729/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[52, 48, 8],⟨areaIndex (2,3,4),true,(42189/125000)⟩⟩, .regular ⟨.polynomial 27,[48, 14, 39],⟨areaIndex (2,4,5),true,(37411/125000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 44, 40],⟨areaIndex (3,4,5),true,(181233/500000)⟩⟩, .regular ⟨.polynomial 29,[76],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[26],⟨areaIndex (0,3,4),false,(421419/500000)⟩⟩, .regular ⟨.polynomial 30,[12],⟨areaIndex (1,3,4),false,(131/200)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,9),false,(87589/125000)⟩⟩, .support 32 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [11, 39] ⟨areaIndex (1,4,7),true,(128041/1000000)⟩,
   .support 33 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [54, 11] ⟨areaIndex (0,2,9),true,(5369/50000)⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,5),false,(318767/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(318767/500000)⟩, ⟨areaIndex (0,2,9),true,(5369/50000)⟩, ⟨areaIndex (1,4,7),true,(128041/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(87589/125000)⟩, ⟨areaIndex (1,3,4),false,(131/200)⟩, ⟨areaIndex (0,3,4),false,(421419/500000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,5),true,(181233/500000)⟩, ⟨areaIndex (2,4,5),true,(37411/125000)⟩,
   ⟨areaIndex (2,3,4),true,(42189/125000)⟩, ⟨areaIndex (1,4,9),true,(319729/1000000)⟩, ⟨areaIndex (1,4,5),true,(299907/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[9],⟨areaIndex (2,4,5),false,(82811/125000)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(87589/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[44, 70, 80, 24, 34, 7],⟨areaIndex (0,3,8),false,(67981/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[45, 71, 81, 25, 34, 42],⟨areaIndex (0,8,9),false,(577253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[46, 72, 82, 26, 10, 8],⟨areaIndex (1,3,8),false,(492107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[47, 73, 83, 27, 82, 15],⟨areaIndex (4,8,9),true,(20559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[11, 24, 20, 87, 35, 83],⟨areaIndex (0,7,9),true,(55783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[12, 35, 85, 22, 96, 83, 37],⟨areaIndex (1,2,8),true,(23757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[5, 27, 29, 89, 25, 12, 76],⟨areaIndex (1,4,7),false,(70427/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[6, 28, 30, 90, 40, 80, 73],⟨areaIndex (1,7,9),true,(127179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[49, 34, 3, 24, 99, 40, 85],⟨areaIndex (1,2,7),true,(46869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[7, 55, 4, 32, 94, 39, 65],⟨areaIndex (3,4,7),true,(205957/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(205957/1000000)⟩, ⟨areaIndex (1,2,7),true,(46869/500000)⟩, ⟨areaIndex (1,7,9),true,(127179/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(70427/200000)⟩, ⟨areaIndex (1,2,8),true,(23757/250000)⟩, ⟨areaIndex (0,7,9),true,(55783/500000)⟩,
   ⟨areaIndex (4,8,9),true,(20559/125000)⟩, ⟨areaIndex (1,3,8),false,(492107/1000000)⟩, ⟨areaIndex (0,8,9),false,(577253/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(67981/125000)⟩, ⟨areaIndex (2,3,4),false,(87589/125000)⟩, ⟨areaIndex (2,4,5),false,(82811/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[8, 56, 5, 33, 89, 6],⟨areaIndex (4,7,9),true,(35899/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[17, 1, 15, 85, 100, 29, 93],⟨areaIndex (0,5,7),true,(16611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[9, 33, 80, 86, 89, 74, 70],⟨areaIndex (2,7,9),true,(2563/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[53, 63, 41, 83, 4, 73, 40],⟨areaIndex (2,7,8),true,(12577/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 4, 74, 78, 8, 28, 84],⟨areaIndex (1,7,8),true,(118567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[53, 65, 69, 45, 90, 28],⟨areaIndex (1,5,8),true,(58643/500000)⟩⟩,
   .regular ⟨.polynomial 36,[37, 65],⟨areaIndex (0,3,4),true,(694999/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 100, 7],⟨areaIndex (0,4,7),false,(543881/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[101, 6, 73],⟨areaIndex (0,3,5),true,(39861/125000)⟩⟩, .regular ⟨.polynomial 39,[42, 14, 65],⟨areaIndex (0,8,9),true,(154891/500000)⟩⟩,
   .regular ⟨.polynomial 40,[94, 24, 10],⟨areaIndex (1,3,4),true,(213499/500000)⟩⟩, .regular ⟨.polynomial 41,[95, 6, 42],⟨areaIndex (1,3,8),true,(76679/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(76679/250000)⟩, ⟨areaIndex (1,3,4),true,(213499/500000)⟩, ⟨areaIndex (0,8,9),true,(154891/500000)⟩,
   ⟨areaIndex (0,3,5),true,(39861/125000)⟩, ⟨areaIndex (0,4,7),false,(543881/1000000)⟩, ⟨areaIndex (0,3,4),true,(694999/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(58643/500000)⟩, ⟨areaIndex (1,7,8),true,(118567/1000000)⟩, ⟨areaIndex (2,7,8),true,(12577/125000)⟩,
   ⟨areaIndex (2,7,9),true,(2563/20000)⟩, ⟨areaIndex (0,5,7),true,(16611/125000)⟩, ⟨areaIndex (4,7,9),true,(35899/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[92, 6, 72],⟨areaIndex (1,4,5),true,(151643/500000)⟩⟩, .regular ⟨.polynomial 43,[27, 15, 12],⟨areaIndex (1,4,9),true,(12463/31250)⟩⟩,
   .regular ⟨.polynomial 44,[9, 16, 70],⟨areaIndex (1,8,9),true,(169373/500000)⟩⟩, .regular ⟨.polynomial 45,[89, 85, 15],⟨areaIndex (2,3,4),true,(391957/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[90, 12, 47],⟨areaIndex (2,3,8),true,(57753/200000)⟩⟩, .regular ⟨.polynomial 47,[87, 14, 16],⟨areaIndex (2,4,9),true,(182373/500000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 15, 74],⟨areaIndex (2,8,9),true,(160883/500000)⟩⟩, .regular ⟨.polynomial 3,[120, 12, 48, 117, 72],⟨areaIndex (0,1,3),true,(17647/100000)⟩⟩,
   .regular ⟨.polynomial 3,[121, 13, 49, 118, 38],⟨areaIndex (0,2,4),true,(122431/250000)⟩⟩, .regular ⟨.polynomial 3,[39, 74, 122, 14, 50],⟨areaIndex (0,2,3),false,(282921/500000)⟩⟩,
   .regular ⟨.polynomial 49,[123, 49, 56, 120, 40],⟨areaIndex (0,2,8),true,(217511/1000000)⟩⟩, .regular ⟨.polynomial 4,[124, 112, 52, 36, 76],⟨areaIndex (0,1,9),true,(11963/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(11963/100000)⟩, ⟨areaIndex (0,2,8),true,(217511/1000000)⟩, ⟨areaIndex (0,2,3),false,(282921/500000)⟩,
   ⟨areaIndex (0,2,4),true,(122431/250000)⟩, ⟨areaIndex (0,1,3),true,(17647/100000)⟩, ⟨areaIndex (2,8,9),true,(160883/500000)⟩,
   ⟨areaIndex (2,4,9),true,(182373/500000)⟩, ⟨areaIndex (2,3,8),true,(57753/200000)⟩, ⟨areaIndex (2,3,4),true,(391957/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(169373/500000)⟩, ⟨areaIndex (1,4,9),true,(12463/31250)⟩, ⟨areaIndex (1,4,5),true,(151643/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[125, 13, 53, 112, 42],⟨areaIndex (1,2,4),true,(117313/500000)⟩⟩, .regular ⟨.polynomial 50,[126, 110, 124, 113, 43],⟨areaIndex (1,2,5),true,(78833/500000)⟩⟩,
   .regular ⟨.polynomial 51,[124, 26, 119, 10, 43],⟨areaIndex (2,3,7),true,(10361/100000)⟩⟩, .regular ⟨.polynomial 6,[125, 93, 20, 99, 37],⟨areaIndex (0,3,9),true,(62513/500000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 108, 118, 17, 82],⟨areaIndex (3,4,8),true,(91019/500000)⟩⟩, .regular ⟨.polynomial 52,[80, 45, 58, 95, 22],⟨areaIndex (1,4,9),false,(391659/500000)⟩⟩,
   .regular ⟨.polynomial 8,[120, 16, 119, 110, 84],⟨areaIndex (4,8,9),true,(177303/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 2, 111, 15, 47],⟨areaIndex (2,4,8),true,(120859/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 93, 19, 102, 43],⟨areaIndex (1,4,7),true,(28277/200000)⟩⟩, .regular ⟨.polynomial 55,[9, 15, 122, 120, 3],⟨areaIndex (0,2,9),true,(1381/10000)⟩⟩,
   .regular ⟨.polynomial 11,[93, 6, 90, 27, 3, 127, 43],⟨areaIndex (4,7,9),true,(85273/500000)⟩⟩, .regular ⟨.polynomial 56,[120, 125, 99, 64, 23, 127, 52],⟨areaIndex (1,5,8),true,(118891/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(118891/1000000)⟩, ⟨areaIndex (4,7,9),true,(85273/500000)⟩, ⟨areaIndex (0,2,9),true,(1381/10000)⟩,
   ⟨areaIndex (1,4,7),true,(28277/200000)⟩, ⟨areaIndex (2,4,8),true,(120859/1000000)⟩, ⟨areaIndex (4,8,9),true,(177303/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(391659/500000)⟩, ⟨areaIndex (3,4,8),true,(91019/500000)⟩, ⟨areaIndex (0,3,9),true,(62513/500000)⟩,
   ⟨areaIndex (2,3,7),true,(10361/100000)⟩, ⟨areaIndex (1,2,5),true,(78833/500000)⟩, ⟨areaIndex (1,2,4),true,(117313/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[111, 126, 100, 15, 19, 128, 53],⟨areaIndex (2,5,8),true,(132087/1000000)⟩⟩, .regular ⟨.polynomial 57,[28, 4, 102, 66, 130, 24, 53],⟨areaIndex (0,5,7),true,(2011/12500)⟩⟩,
   .regular ⟨.polynomial 58,[131, 24, 101, 67, 10, 5, 54],⟨areaIndex (0,7,9),true,(132597/1000000)⟩⟩, .regular ⟨.polynomial 59,[95, 18, 29, 109, 0, 7, 54],⟨areaIndex (0,7,8),true,(64491/500000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 110, 33, 41, 69, 13, 56],⟨areaIndex (0,2,7),true,(179091/1000000)⟩⟩, .regular ⟨.polynomial 13,[70, 105, 121, 32, 131, 126, 89],⟨areaIndex (0,1,8),true,(88057/500000)⟩⟩,
   .regular ⟨.polynomial 61,[71, 105, 28, 135, 18, 42, 93],⟨areaIndex (1,3,7),true,(106589/1000000)⟩⟩, .regular ⟨.polynomial 62,[22, 106, 25, 136, 9, 43, 94],⟨areaIndex (2,3,7),true,(30651/250000)⟩⟩,
   .regular ⟨.polynomial 63,[145, 9, 131, 70, 20, 114, 47],⟨areaIndex (0,2,9),true,(153547/1000000)⟩⟩, .regular ⟨.polynomial 64,[133, 106, 130, 115, 19, 45, 57],⟨areaIndex (1,4,7),true,(76871/500000)⟩⟩,
   .regular ⟨.polynomial 65,[147, 17, 134, 136, 144, 126, 64],⟨areaIndex (2,4,8),true,(158663/1000000)⟩⟩, .regular ⟨.polynomial 16,[40, 103, 113, 7, 19, 106, 98],⟨areaIndex (3,7,8),true,(100277/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(100277/1000000)⟩, ⟨areaIndex (2,4,8),true,(158663/1000000)⟩, ⟨areaIndex (1,4,7),true,(76871/500000)⟩,
   ⟨areaIndex (0,2,9),true,(153547/1000000)⟩, ⟨areaIndex (2,3,7),true,(30651/250000)⟩, ⟨areaIndex (1,3,7),true,(106589/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(88057/500000)⟩, ⟨areaIndex (0,2,7),true,(179091/1000000)⟩, ⟨areaIndex (0,7,8),true,(64491/500000)⟩,
   ⟨areaIndex (0,7,9),true,(132597/1000000)⟩, ⟨areaIndex (0,5,7),true,(2011/12500)⟩, ⟨areaIndex (2,5,8),true,(132087/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[6, 138, 128],⟨areaIndex (0,1,4),true,(181057/500000)⟩⟩, .regular ⟨.polynomial 19,[142, 11, 114],⟨areaIndex (0,3,5),true,(1084/3125)⟩⟩,
   .regular ⟨.polynomial 21,[140, 10, 109],⟨areaIndex (0,4,7),true,(157491/500000)⟩⟩, .regular ⟨.polynomial 66,[11, 12, 107],⟨areaIndex (0,8,9),true,(354579/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 6, 52],⟨areaIndex (1,3,4),true,(29143/62500)⟩⟩, .regular ⟨.polynomial 23,[10, 48, 5],⟨areaIndex (1,3,8),true,(325433/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[134, 18, 114],⟨areaIndex (1,4,5),true,(304891/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 57, 20],⟨areaIndex (1,4,9),true,(451467/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 126, 56],⟨areaIndex (2,3,4),true,(421561/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 20, 117],⟨areaIndex (2,4,5),true,(307/800)⟩⟩,
   .regular ⟨.polynomial 29,[51],⟨areaIndex (0,1,3),false,(305001/1000000)⟩⟩, .regular ⟨.polynomial 29,[39],⟨areaIndex (0,3,4),false,(82353/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(82353/100000)⟩, ⟨areaIndex (0,1,3),false,(305001/1000000)⟩, ⟨areaIndex (2,4,5),true,(307/800)⟩,
   ⟨areaIndex (2,3,4),true,(421561/1000000)⟩, ⟨areaIndex (1,4,9),true,(451467/1000000)⟩, ⟨areaIndex (1,4,5),true,(304891/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(325433/1000000)⟩, ⟨areaIndex (1,3,4),true,(29143/62500)⟩, ⟨areaIndex (0,8,9),true,(354579/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(157491/500000)⟩, ⟨areaIndex (0,3,5),true,(1084/3125)⟩, ⟨areaIndex (0,1,4),true,(181057/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[7],⟨areaIndex (0,1,4),false,(33357/62500)⟩⟩, .regular ⟨.polynomial 30,[12],⟨areaIndex (1,3,4),false,(318943/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,9),false,(493/800)⟩⟩, .support 68 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [14, 55] ⟨areaIndex (0,1,7),true,(33919/200000)⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(578439/1000000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (2,3,4),false,(493/800)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[5, 146, 156, 24, 167, 119],⟨areaIndex (0,2,8),false,(134259/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[6, 147, 157, 25, 47, 7],⟨areaIndex (0,3,8),false,(252889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[7, 148, 158, 26, 44, 119],⟨areaIndex (0,8,9),false,(276281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[8, 149, 159, 27, 10, 7],⟨areaIndex (1,3,8),false,(58591/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 150, 160, 28, 29, 71, 140],⟨areaIndex (2,7,8),true,(10813/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 151, 161, 29, 64, 18],⟨areaIndex (3,4,8),true,(40471/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(40471/200000)⟩, ⟨areaIndex (2,7,8),true,(10813/100000)⟩, ⟨areaIndex (1,3,8),false,(58591/125000)⟩,
   ⟨areaIndex (0,8,9),false,(276281/500000)⟩, ⟨areaIndex (0,3,8),false,(252889/500000)⟩, ⟨areaIndex (0,2,8),false,(134259/250000)⟩,
   ⟨areaIndex (2,3,4),false,(493/800)⟩, ⟨areaIndex (2,4,5),false,(578439/1000000)⟩, ⟨areaIndex (0,1,7),true,(33919/200000)⟩,
   ⟨areaIndex (2,4,9),false,(493/800)⟩, ⟨areaIndex (1,3,4),false,(318943/500000)⟩, ⟨areaIndex (0,1,4),false,(33357/62500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 152, 162, 30, 161, 16],⟨areaIndex (4,8,9),true,(199599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[126, 26, 163, 50, 45, 145, 139],⟨areaIndex (3,8,9),true,(98983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[6, 26, 34, 167, 25, 12, 154],⟨areaIndex (1,4,7),false,(19077/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[7, 27, 35, 168, 51, 158, 60],⟨areaIndex (1,7,9),true,(71733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[8, 28, 36, 169, 31, 148, 57],⟨areaIndex (2,7,9),true,(36767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[128, 42, 38, 26, 178, 52, 164],⟨areaIndex (1,2,7),true,(3573/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[129, 5, 26, 168, 179, 53, 165],⟨areaIndex (1,2,8),true,(18757/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[10, 135, 40, 39, 72, 7, 145],⟨areaIndex (3,4,7),true,(110281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,2, true⟩,[10, 32, 75, 37, 181, 58, 13],⟨areaIndex (0,2,7),false,(418343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, true⟩,[15, 1, 151, 37, 56, 28],⟨areaIndex (1,4,7),true,(154343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[16, 2, 152, 38, 56, 167, 27],⟨areaIndex (1,5,7),true,(227417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[17, 3, 153, 39, 4, 29, 163],⟨areaIndex (1,7,8),true,(74249/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(74249/500000)⟩, ⟨areaIndex (1,5,7),true,(227417/1000000)⟩, ⟨areaIndex (1,4,7),true,(154343/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(418343/1000000)⟩, ⟨areaIndex (3,4,7),true,(110281/500000)⟩, ⟨areaIndex (1,2,8),true,(18757/125000)⟩,
   ⟨areaIndex (1,2,7),true,(3573/31250)⟩, ⟨areaIndex (2,7,9),true,(36767/250000)⟩, ⟨areaIndex (1,7,9),true,(71733/500000)⟩,
   ⟨areaIndex (1,4,7),false,(19077/62500)⟩, ⟨areaIndex (3,8,9),true,(98983/1000000)⟩, ⟨areaIndex (4,8,9),true,(199599/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[132, 144, 148, 12, 27, 19],⟨areaIndex (2,4,8),false,(5052/15625)⟩⟩, .regular ⟨.polynomial 36,[37, 144],⟨areaIndex (0,3,4),true,(700127/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 179, 6],⟨areaIndex (0,4,7),false,(31873/62500)⟩⟩, .regular ⟨.polynomial 40,[44, 5, 7],⟨areaIndex (1,3,4),true,(240747/500000)⟩⟩,
   .regular ⟨.polynomial 69,[45, 5, 153],⟨areaIndex (1,3,5),true,(213503/500000)⟩⟩, .regular ⟨.polynomial 43,[7, 13, 54],⟨areaIndex (1,4,9),true,(93671/200000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 14, 146],⟨areaIndex (1,8,9),true,(96241/250000)⟩⟩, .regular ⟨.polynomial 45,[47, 161, 11],⟨areaIndex (2,3,4),true,(218083/500000)⟩⟩,
   .regular ⟨.polynomial 47,[162, 15, 57],⟨areaIndex (2,4,9),true,(205307/500000)⟩⟩, .regular ⟨.polynomial 48,[22, 16, 149],⟨areaIndex (2,8,9),true,(174099/500000)⟩⟩,
   .regular ⟨.polynomial 3,[195, 8, 45, 192, 147],⟨areaIndex (0,1,3),true,(18201/100000)⟩⟩, .regular ⟨.polynomial 4,[196, 184, 46, 50, 148],⟨areaIndex (0,1,9),true,(141481/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(141481/1000000)⟩, ⟨areaIndex (0,1,3),true,(18201/100000)⟩, ⟨areaIndex (2,8,9),true,(174099/500000)⟩,
   ⟨areaIndex (2,4,9),true,(205307/500000)⟩, ⟨areaIndex (2,3,4),true,(218083/500000)⟩, ⟨areaIndex (1,8,9),true,(96241/250000)⟩,
   ⟨areaIndex (1,4,9),true,(93671/200000)⟩, ⟨areaIndex (1,3,5),true,(213503/500000)⟩, ⟨areaIndex (1,3,4),true,(240747/500000)⟩,
   ⟨areaIndex (0,4,7),false,(31873/62500)⟩, ⟨areaIndex (0,3,4),true,(700127/1000000)⟩, ⟨areaIndex (2,4,8),false,(5052/15625)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[197, 8, 47, 184, 37],⟨areaIndex (1,2,4),true,(25723/100000)⟩⟩, .regular ⟨.polynomial 70,[0, 169, 184, 5, 34],⟨areaIndex (1,2,3),true,(52321/500000)⟩⟩,
   .regular ⟨.polynomial 6,[196, 164, 12, 170, 32],⟨areaIndex (0,3,9),true,(17867/125000)⟩⟩, .regular ⟨.polynomial 71,[50, 7, 13, 2, 37],⟨areaIndex (0,2,4),true,(52993/100000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 180, 190, 12, 39],⟨areaIndex (3,4,8),true,(102949/500000)⟩⟩, .regular ⟨.polynomial 52,[152, 39, 52, 167, 15],⟨areaIndex (1,4,9),false,(753793/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[192, 12, 191, 182, 41],⟨areaIndex (4,8,9),true,(202541/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 164, 48, 173, 38],⟨areaIndex (1,4,7),true,(17309/100000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 11, 193, 191, 2],⟨areaIndex (0,2,9),true,(162691/1000000)⟩⟩, .regular ⟨.polynomial 72,[21, 6, 161, 10, 14, 198, 37],⟨areaIndex (1,7,9),true,(73109/500000)⟩⟩,
   .regular ⟨.polynomial 11,[165, 7, 162, 20, 3, 199, 38],⟨areaIndex (4,7,9),true,(9613/50000)⟩⟩, .regular ⟨.polynomial 73,[64, 197, 59, 58, 23, 21, 37],⟨areaIndex (0,4,7),true,(40053/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(40053/125000)⟩, ⟨areaIndex (4,7,9),true,(9613/50000)⟩, ⟨areaIndex (1,7,9),true,(73109/500000)⟩,
   ⟨areaIndex (0,2,9),true,(162691/1000000)⟩, ⟨areaIndex (1,4,7),true,(17309/100000)⟩, ⟨areaIndex (4,8,9),true,(202541/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(753793/1000000)⟩, ⟨areaIndex (3,4,8),true,(102949/500000)⟩, ⟨areaIndex (0,2,4),true,(52993/100000)⟩,
   ⟨areaIndex (0,3,9),true,(17867/125000)⟩, ⟨areaIndex (1,2,3),true,(52321/500000)⟩, ⟨areaIndex (1,2,4),true,(25723/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 74,[25, 198, 165, 59, 24, 200, 21],⟨areaIndex (1,5,8),true,(13459/100000)⟩⟩, .regular ⟨.polynomial 75,[202, 16, 172, 9, 10, 179, 43],⟨areaIndex (0,7,9),true,(16351/100000)⟩⟩,
   .regular ⟨.polynomial 59,[166, 10, 58, 180, 0, 63, 47],⟨areaIndex (0,7,8),true,(175581/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 181, 25, 33, 62, 67, 49],⟨areaIndex (0,2,7),true,(221627/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[50, 31, 17, 182, 63, 68, 26],⟨areaIndex (1,2,7),false,(73391/250000)⟩⟩, .regular ⟨.polynomial 13,[64, 177, 193, 63, 203, 24, 161],⟨areaIndex (0,1,8),true,(183603/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[14, 177, 21, 207, 9, 34, 165],⟨areaIndex (2,3,7),true,(140153/1000000)⟩⟩, .regular ⟨.polynomial 63,[216, 8, 202, 7, 19, 185, 40],⟨areaIndex (0,2,9),true,(39863/200000)⟩⟩,
   .regular ⟨.polynomial 65,[217, 15, 18, 206, 214, 196, 57],⟨areaIndex (2,4,8),true,(21251/125000)⟩⟩, .regular ⟨.polynomial 76,[218, 14, 204, 207, 1, 197, 32],⟨areaIndex (0,1,9),true,(142337/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[21, 175, 188, 9, 40, 178, 43],⟨areaIndex (2,5,8),true,(77109/500000)⟩⟩, .regular ⟨.polynomial 16,[33, 175, 185, 8, 20, 178, 170],⟨areaIndex (3,7,8),true,(21527/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(21527/200000)⟩, ⟨areaIndex (2,5,8),true,(77109/500000)⟩, ⟨areaIndex (0,1,9),true,(142337/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(21251/125000)⟩, ⟨areaIndex (0,2,9),true,(39863/200000)⟩, ⟨areaIndex (2,3,7),true,(140153/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(183603/1000000)⟩, ⟨areaIndex (1,2,7),false,(73391/250000)⟩, ⟨areaIndex (0,2,7),true,(221627/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(175581/1000000)⟩, ⟨areaIndex (0,7,9),true,(16351/100000)⟩, ⟨areaIndex (1,5,8),true,(13459/100000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 78,[25, 176, 213, 29, 56, 46, 51],⟨areaIndex (1,3,7),true,(25161/200000)⟩⟩, .regular ⟨.polynomial 18,[7, 211, 201],⟨areaIndex (0,1,4),true,(369603/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[41, 35, 192],⟨areaIndex (0,2,4),false,(835311/1000000)⟩⟩, .regular ⟨.polynomial 21,[213, 12, 182],⟨areaIndex (0,4,7),true,(361581/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 14, 17],⟨areaIndex (0,4,9),true,(717351/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 15, 181],⟨areaIndex (0,8,9),true,(432091/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 22, 46],⟨areaIndex (1,3,4),true,(519457/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 57, 7],⟨areaIndex (1,7,8),false,(29411/125000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 44, 8],⟨areaIndex (1,3,8),true,(190969/500000)⟩⟩, .regular ⟨.polynomial 25,[25, 23, 22],⟨areaIndex (1,4,9),true,(31973/62500)⟩⟩,
   .regular ⟨.polynomial 81,[46, 24, 186],⟨areaIndex (1,8,9),true,(96929/250000)⟩⟩, .regular ⟨.polynomial 27,[14, 12, 191],⟨areaIndex (2,4,5),true,(208613/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(208613/500000)⟩, ⟨areaIndex (1,8,9),true,(96929/250000)⟩, ⟨areaIndex (1,4,9),true,(31973/62500)⟩,
   ⟨areaIndex (1,3,8),true,(190969/500000)⟩, ⟨areaIndex (1,7,8),false,(29411/125000)⟩, ⟨areaIndex (1,3,4),true,(519457/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(432091/1000000)⟩, ⟨areaIndex (0,4,9),true,(717351/1000000)⟩, ⟨areaIndex (0,4,7),true,(361581/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(835311/1000000)⟩, ⟨areaIndex (0,1,4),true,(369603/1000000)⟩, ⟨areaIndex (1,3,7),true,(25161/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[46],⟨areaIndex (0,1,3),false,(299873/1000000)⟩⟩, .regular ⟨.polynomial 29,[38],⟨areaIndex (0,3,4),false,(81799/100000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (0,1,4),false,(480543/1000000)⟩⟩, .regular ⟨.polynomial 30,[13],⟨areaIndex (1,3,4),false,(630397/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,9),false,(291387/500000)⟩⟩, .support 82 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [38, 4] ⟨areaIndex (1,3,9),true,(101037/1000000)⟩,
   .support 68 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [16, 51] ⟨areaIndex (0,1,7),true,(37071/200000)⟩, .support 32 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [15, 4] ⟨areaIndex (1,4,7),true,(47933/250000)⟩,
   .support 83 ⟨areaIndex (1,2,8), areaIndex (1,2,7), areaIndex (1,7,8), (1023/1000)⟩ [12, 27] ⟨areaIndex (1,2,8),false,(329981/1000000)⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(291387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[7, 222, 232, 28, 7],⟨areaIndex (0,1,8),false,(294543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,3, true⟩,[8, 223, 233, 29, 48, 9],⟨areaIndex (0,3,8),false,(466153/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(466153/1000000)⟩, ⟨areaIndex (0,1,8),false,(294543/1000000)⟩, ⟨areaIndex (2,3,4),false,(291387/500000)⟩,
   ⟨areaIndex (1,2,8),false,(329981/1000000)⟩, ⟨areaIndex (1,4,7),true,(47933/250000)⟩, ⟨areaIndex (0,1,7),true,(37071/200000)⟩,
   ⟨areaIndex (1,3,9),true,(101037/1000000)⟩, ⟨areaIndex (2,4,9),false,(291387/500000)⟩, ⟨areaIndex (1,3,4),false,(630397/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(480543/1000000)⟩, ⟨areaIndex (0,3,4),false,(81799/100000)⟩, ⟨areaIndex (0,1,3),false,(299873/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[9, 224, 234, 30, 26, 195],⟨areaIndex (0,8,9),false,(511923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[10, 225, 235, 31, 12, 9],⟨areaIndex (1,3,8),false,(444429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[11, 226, 236, 32, 34, 68, 216],⟨areaIndex (2,7,8),true,(61011/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[12, 227, 237, 33, 61, 20],⟨areaIndex (3,4,8),true,(236027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,7, true⟩,[13, 228, 238, 34, 24, 8],⟨areaIndex (4,7,8),true,(107083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[14, 229, 239, 35, 24, 19],⟨areaIndex (4,8,9),true,(118917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[16, 70, 26, 243, 16],⟨areaIndex (0,4,7),false,(126107/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,1, true⟩,[7, 31, 40, 244, 18, 8],⟨areaIndex (0,1,7),false,(229569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,4, false⟩,[8, 32, 41, 245, 30, 16, 232],⟨areaIndex (1,4,7),false,(10207/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[9, 33, 42, 246, 35, 15, 22],⟨areaIndex (1,7,9),true,(167767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[10, 34, 43, 247, 38, 226, 60],⟨areaIndex (2,7,9),true,(168461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, true⟩,[4, 6, 44, 245, 3, 2],⟨areaIndex (1,7,8),false,(101347/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(101347/500000)⟩, ⟨areaIndex (2,7,9),true,(168461/1000000)⟩, ⟨areaIndex (1,7,9),true,(167767/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(10207/40000)⟩, ⟨areaIndex (0,1,7),false,(229569/1000000)⟩, ⟨areaIndex (0,4,7),false,(126107/250000)⟩,
   ⟨areaIndex (4,8,9),true,(118917/500000)⟩, ⟨areaIndex (4,7,8),true,(107083/1000000)⟩, ⟨areaIndex (3,4,8),true,(236027/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(61011/500000)⟩, ⟨areaIndex (1,3,8),false,(444429/1000000)⟩, ⟨areaIndex (0,8,9),false,(511923/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[207, 49, 46, 32, 257, 59, 243],⟨areaIndex (1,2,7),true,(12351/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, false⟩,[208, 7, 31, 247, 35, 39],⟨areaIndex (0,1,8),true,(196491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[209, 8, 32, 248, 259, 61, 245],⟨areaIndex (1,2,8),true,(86813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,4,9, false⟩,[210, 9, 33, 249, 210],⟨areaIndex (4,8,9),false,(177523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,8, false⟩,[15, 216, 50, 49, 15],⟨areaIndex (0,7,8),false,(255413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[16, 217, 51, 50, 16],⟨areaIndex (0,7,9),false,(121671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[17, 218, 52, 51, 76, 14, 228],⟨areaIndex (3,4,7),true,(124489/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, true⟩,[18, 219, 53, 52, 253, 3],⟨areaIndex (4,7,8),false,(20031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,1, true⟩,[18, 44, 80, 43, 31, 21],⟨areaIndex (0,1,7),false,(225739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, true⟩,[23, 2, 235, 50, 68, 38],⟨areaIndex (1,4,7),true,(192791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[24, 3, 236, 51, 7, 37, 246],⟨areaIndex (1,7,8),true,(86777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[25, 4, 237, 52, 50, 19],⟨areaIndex (4,7,8),true,(110297/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(110297/1000000)⟩, ⟨areaIndex (1,7,8),true,(86777/500000)⟩, ⟨areaIndex (1,4,7),true,(192791/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(225739/1000000)⟩, ⟨areaIndex (4,7,8),false,(20031/125000)⟩, ⟨areaIndex (3,4,7),true,(124489/500000)⟩,
   ⟨areaIndex (0,7,9),false,(121671/500000)⟩, ⟨areaIndex (0,7,8),false,(255413/1000000)⟩, ⟨areaIndex (4,8,9),false,(177523/500000)⟩,
   ⟨areaIndex (1,2,8),true,(86813/500000)⟩, ⟨areaIndex (0,1,8),true,(196491/1000000)⟩, ⟨areaIndex (1,2,7),true,(12351/100000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[48, 0],⟨areaIndex (0,3,4),true,(362391/500000)⟩⟩, .regular ⟨.polynomial 84,[11, 259, 249],⟨areaIndex (0,1,4),true,(382491/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[36, 263, 7],⟨areaIndex (0,4,7),false,(119003/250000)⟩⟩, .regular ⟨.polynomial 1,[261, 45, 21],⟨areaIndex (0,4,9),true,(30517/40000)⟩⟩,
   .regular ⟨.polynomial 40,[51, 6, 9],⟨areaIndex (1,3,4),true,(283787/500000)⟩⟩, .regular ⟨.polynomial 41,[27, 6, 53],⟨areaIndex (1,3,7),false,(4081/25000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 20, 230],⟨areaIndex (1,8,9),true,(434321/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 20, 231],⟨areaIndex (2,8,9),true,(383483/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[277, 4, 6, 60, 53],⟨areaIndex (0,1,9),true,(176207/1000000)⟩⟩, .regular ⟨.polynomial 85,[7, 78, 0, 8, 228],⟨areaIndex (0,1,3),true,(207221/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[45, 229, 8, 79, 9],⟨areaIndex (0,1,9),false,(144359/500000)⟩⟩, .regular ⟨.polynomial 86,[9, 53, 2, 269, 230],⟨areaIndex (0,1,8),true,(206397/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(206397/1000000)⟩, ⟨areaIndex (0,1,9),false,(144359/500000)⟩, ⟨areaIndex (0,1,3),true,(207221/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(176207/1000000)⟩, ⟨areaIndex (2,8,9),true,(383483/1000000)⟩, ⟨areaIndex (1,8,9),true,(434321/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(4081/25000)⟩, ⟨areaIndex (1,3,4),true,(283787/500000)⟩, ⟨areaIndex (0,4,9),true,(30517/40000)⟩,
   ⟨areaIndex (0,4,7),false,(119003/250000)⟩, ⟨areaIndex (0,1,4),true,(382491/1000000)⟩, ⟨areaIndex (0,3,4),true,(362391/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 5,[281, 7, 10, 82, 47],⟨areaIndex (1,2,4),true,(154747/500000)⟩⟩, .regular ⟨.polynomial 87,[282, 6, 1, 268, 40],⟨areaIndex (0,1,9),true,(5643/31250)⟩⟩,
   .regular ⟨.polynomial 87,[283, 7, 2, 269, 3],⟨areaIndex (1,2,8),true,(206383/1000000)⟩⟩, .regular ⟨.polynomial 88,[5, 246, 276, 45, 9],⟨areaIndex (0,3,9),true,(87809/500000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 264, 274, 11, 49],⟨areaIndex (3,4,8),true,(250111/1000000)⟩⟩, .regular ⟨.polynomial 52,[236, 49, 15, 251, 16],⟨areaIndex (1,4,9),false,(358221/500000)⟩⟩,
   .regular ⟨.polynomial 89,[5, 23, 13, 256, 44],⟨areaIndex (1,4,7),true,(222799/1000000)⟩⟩, .regular ⟨.polynomial 89,[6, 24, 14, 257, 34],⟨areaIndex (2,3,4),true,(508833/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 3, 268, 0, 52],⟨areaIndex (2,4,8),true,(98929/500000)⟩⟩, .regular ⟨.polynomial 90,[2, 4, 269, 26, 53],⟨areaIndex (4,7,8),true,(62563/500000)⟩⟩,
   .regular ⟨.polynomial 91,[51, 27, 283, 3, 16],⟨areaIndex (0,4,7),true,(409639/1000000)⟩⟩, .regular ⟨.polynomial 91,[20, 17, 284, 4, 52],⟨areaIndex (3,4,7),false,(38429/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(38429/125000)⟩, ⟨areaIndex (0,4,7),true,(409639/1000000)⟩, ⟨areaIndex (4,7,8),true,(62563/500000)⟩,
   ⟨areaIndex (2,4,8),true,(98929/500000)⟩, ⟨areaIndex (2,3,4),true,(508833/1000000)⟩, ⟨areaIndex (1,4,7),true,(222799/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(358221/500000)⟩, ⟨areaIndex (3,4,8),true,(250111/1000000)⟩, ⟨areaIndex (0,3,9),true,(87809/500000)⟩,
   ⟨areaIndex (1,2,8),true,(206383/1000000)⟩, ⟨areaIndex (0,1,9),true,(5643/31250)⟩, ⟨areaIndex (1,2,4),true,(154747/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 92,[53, 72, 285, 25, 18],⟨areaIndex (0,7,8),true,(55273/250000)⟩⟩, .regular ⟨.polynomial 92,[54, 73, 286, 26, 32],⟨areaIndex (1,3,7),true,(28261/200000)⟩⟩,
   .regular ⟨.polynomial 92,[33, 20, 287, 27, 55],⟨areaIndex (3,7,8),false,(137861/1000000)⟩⟩, .regular ⟨.polynomial 93,[33, 21, 56, 258, 288],⟨areaIndex (1,7,9),false,(15111/62500)⟩⟩,
   .regular ⟨.polynomial 94,[289, 252, 3, 259, 1],⟨areaIndex (0,7,9),true,(52971/250000)⟩⟩, .regular ⟨.polynomial 95,[6, 253, 0, 7, 36],⟨areaIndex (4,7,9),true,(252957/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[41, 35, 4, 268, 45],⟨areaIndex (2,3,7),true,(172009/1000000)⟩⟩, .regular ⟨.polynomial 97,[42, 9, 32, 269, 46],⟨areaIndex (2,7,8),true,(15477/125000)⟩⟩,
   .regular ⟨.polynomial 98,[1, 256, 0, 263, 5],⟨areaIndex (2,7,9),true,(199561/1000000)⟩⟩, .regular ⟨.polynomial 99,[291, 34, 8, 281, 37],⟨areaIndex (0,1,8),true,(28629/125000)⟩⟩,
   .regular ⟨.polynomial 100,[20, 1, 5, 289, 6],⟨areaIndex (0,2,9),true,(57637/250000)⟩⟩, .regular ⟨.polynomial 101,[21, 259, 6, 28, 7],⟨areaIndex (0,8,9),true,(225041/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(225041/500000)⟩, ⟨areaIndex (0,2,9),true,(57637/250000)⟩, ⟨areaIndex (0,1,8),true,(28629/125000)⟩,
   ⟨areaIndex (2,7,9),true,(199561/1000000)⟩, ⟨areaIndex (2,7,8),true,(15477/125000)⟩, ⟨areaIndex (2,3,7),true,(172009/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(252957/1000000)⟩, ⟨areaIndex (0,7,9),true,(52971/250000)⟩, ⟨areaIndex (1,7,9),false,(15111/62500)⟩,
   ⟨areaIndex (3,7,8),false,(137861/1000000)⟩, ⟨areaIndex (1,3,7),true,(28261/200000)⟩, ⟨areaIndex (0,7,8),true,(55273/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 102,[1, 260, 7, 28, 59],⟨areaIndex (2,7,9),true,(100303/500000)⟩⟩, .regular ⟨.polynomial 103,[275, 23, 7, 306, 0, 35, 40],⟨areaIndex (2,4,9),true,(32407/62500)⟩⟩,
   .regular ⟨.polynomial 104,[25, 22, 0, 28, 293, 37, 20],⟨areaIndex (0,2,3),true,(319919/1000000)⟩⟩, .regular ⟨.polynomial 105,[0, 287, 19, 5, 38, 24, 61],⟨areaIndex (0,2,4),true,(33287/50000)⟩⟩,
   .regular ⟨.polynomial 106,[278, 33, 10, 25, 3, 288, 52],⟨areaIndex (2,4,9),true,(548877/1000000)⟩⟩, .regular ⟨.polynomial 75,[302, 0, 272, 1, 25, 279, 67],⟨areaIndex (0,7,9),true,(44371/200000)⟩⟩,
   .regular ⟨.polynomial 59,[266, 2, 6, 280, 0, 21, 73],⟨areaIndex (0,7,8),true,(126693/500000)⟩⟩, .regular ⟨.polynomial 59,[50, 74, 267, 3, 1, 22, 281],⟨areaIndex (0,8,9),false,(23139/50000)⟩⟩,
   .regular ⟨.polynomial 107,[0, 20, 268, 43, 2, 27, 278],⟨areaIndex (0,7,8),false,(208391/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(208391/1000000)⟩, ⟨areaIndex (0,8,9),false,(23139/50000)⟩, ⟨areaIndex (0,7,8),true,(126693/500000)⟩,
   ⟨areaIndex (0,7,9),true,(44371/200000)⟩, ⟨areaIndex (2,4,9),true,(548877/1000000)⟩, ⟨areaIndex (0,2,4),true,(33287/50000)⟩,
   ⟨areaIndex (0,2,3),true,(319919/1000000)⟩, ⟨areaIndex (2,4,9),true,(32407/62500)⟩, ⟨areaIndex (2,7,9),true,(100303/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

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
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (0,7,8)) (low := (126693/500000))
    (high := (208391/1000000)) hb22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmpStage0
