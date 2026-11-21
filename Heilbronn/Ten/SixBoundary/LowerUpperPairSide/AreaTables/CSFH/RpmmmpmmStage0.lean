module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rpmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmmStage0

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
   Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(7192666253/12500000000)⟩, ⟨areaIndex (2,3,4),false,(864198017/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(209295929493/500000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(106443215007/250000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(13457047079/40000000000)⟩,
   ⟨areaIndex (0,2,3),true,(61754224363/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (106443215007/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 2 4 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 4 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 2 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 4 0 3 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 1 2 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 1 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 8 0 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 9 0 1 3 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 1 3 4 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 0 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,7,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,2,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,8,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 4 0 2 3 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 4 2 3 5 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 3 7 1 2 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 8 0 3 4 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,3,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,7,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .fan (0,2,4) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 3 7 0 2 4 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 8 0 2 3 4

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,8,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 38, 17],⟨areaIndex (0,3,8),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 39, 9],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 16, 12],⟨areaIndex (3,4,8),false,(194707/500000)⟩⟩, .regular ⟨.polynomial 3,[53, 32, 51, 38, 7],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 36, 39, 38, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 21, 48, 29, 6],⟨areaIndex (0,3,9),true,(50633/500000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 27, 36, 34, 10],⟨areaIndex (3,4,8),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 27, 36, 28, 11],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 28, 45, 43, 10],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩, .regular ⟨.polynomial 9,[32, 50, 20, 54, 31, 51, 15],⟨areaIndex (2,5,7),true,(5693/40000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 4, 17, 53, 2, 51, 9],⟨areaIndex (4,7,9),true,(127943/1000000)⟩⟩, .regular ⟨.polynomial 11,[38, 49, 25, 55, 36, 51, 17],⟨areaIndex (2,5,8),true,(14161/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(14161/125000)⟩, ⟨areaIndex (4,7,9),true,(127943/1000000)⟩, ⟨areaIndex (2,5,7),true,(5693/40000)⟩,
   ⟨areaIndex (0,2,9),true,(102073/1000000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (3,4,8),true,(116627/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(50633/500000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (3,4,8),false,(194707/500000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,3,8),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 41, 25, 60, 6, 43, 15],⟨areaIndex (0,7,9),true,(114753/1000000)⟩⟩, .regular ⟨.polynomial 13,[52, 27, 22, 55, 51, 28, 13],⟨areaIndex (0,7,8),true,(1644/15625)⟩⟩,
   .regular ⟨.polynomial 14,[50, 28, 35, 47, 44, 41, 14],⟨areaIndex (1,2,8),true,(181561/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 29, 24, 48, 45, 30, 15],⟨areaIndex (1,7,8),true,(64469/500000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 25, 31, 54, 57, 26, 13],⟨areaIndex (0,5,7),true,(111051/1000000)⟩⟩, .regular ⟨.polynomial 17,[66, 6, 58, 46, 63, 33, 22],⟨areaIndex (1,3,7),true,(26283/250000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 25, 34, 2, 50, 27, 20],⟨areaIndex (3,7,8),true,(95249/1000000)⟩⟩, .regular ⟨.polynomial 19,[62, 26, 58, 31, 60, 11, 17],⟨areaIndex (3,4,7),true,(145987/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[26, 61, 0],⟨areaIndex (0,4,7),false,(304927/500000)⟩⟩, .regular ⟨.polynomial 21,[62, 4, 36],⟨areaIndex (0,3,5),true,(297051/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[63, 8, 3],⟨areaIndex (0,3,8),true,(58693/200000)⟩⟩, .regular ⟨.polynomial 23,[61, 9, 32],⟨areaIndex (0,4,7),true,(18201/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(18201/62500)⟩, ⟨areaIndex (0,3,8),true,(58693/200000)⟩, ⟨areaIndex (0,3,5),true,(297051/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(304927/500000)⟩, ⟨areaIndex (3,4,7),true,(145987/1000000)⟩, ⟨areaIndex (3,7,8),true,(95249/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(26283/250000)⟩, ⟨areaIndex (0,5,7),true,(111051/1000000)⟩, ⟨areaIndex (1,7,8),true,(64469/500000)⟩,
   ⟨areaIndex (1,2,8),true,(181561/1000000)⟩, ⟨areaIndex (0,7,8),true,(1644/15625)⟩, ⟨areaIndex (0,7,9),true,(114753/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[10, 11, 31],⟨areaIndex (0,8,9),true,(312969/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 55, 46],⟨areaIndex (1,2,4),true,(367561/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[56, 10, 35],⟨areaIndex (1,4,7),true,(157469/500000)⟩⟩, .regular ⟨.polynomial 27,[53, 46, 8],⟨areaIndex (2,3,8),true,(281249/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[49, 16, 38],⟨areaIndex (2,4,5),true,(37411/125000)⟩⟩, .regular ⟨.polynomial 29,[22, 43, 39],⟨areaIndex (3,4,5),true,(302627/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[73],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,3,5),false,(697373/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3],⟨areaIndex (2,3,4),false,(87589/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[39, 13, 9, 74, 29, 65, 62],⟨areaIndex (1,7,9),true,(159337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,4, false⟩,[13, 43, 20, 72, 77, 14],⟨areaIndex (3,4,8),true,(64047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[14, 44, 21, 73, 72, 24],⟨areaIndex (4,8,9),true,(62671/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(62671/500000)⟩, ⟨areaIndex (3,4,8),true,(64047/500000)⟩, ⟨areaIndex (1,7,9),true,(159337/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(87589/125000)⟩, ⟨areaIndex (2,3,5),false,(697373/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),true,(302627/1000000)⟩, ⟨areaIndex (2,4,5),true,(37411/125000)⟩, ⟨areaIndex (2,3,8),true,(281249/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(157469/500000)⟩, ⟨areaIndex (1,2,4),true,(367561/1000000)⟩, ⟨areaIndex (0,8,9),true,(312969/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[41, 0, 11, 74, 41],⟨areaIndex (0,8,9),false,(132359/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[42, 1, 12, 75, 87, 11, 72],⟨areaIndex (1,2,8),true,(190631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 45, 25, 24, 81, 3, 54],⟨areaIndex (3,4,7),true,(183541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,3, true⟩,[43, 60, 69, 1, 88, 84, 45],⟨areaIndex (0,3,8),false,(74703/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[44, 61, 70, 2, 36, 31, 45],⟨areaIndex (0,8,9),false,(645421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[45, 62, 71, 3, 36, 44],⟨areaIndex (1,3,8),false,(166947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[46, 63, 72, 4, 77, 44],⟨areaIndex (1,8,9),false,(668769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[46, 4, 16, 25, 90, 21, 83],⟨areaIndex (0,5,7),true,(82429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[47, 5, 17, 26, 47],⟨areaIndex (1,4,7),false,(9463/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 26, 29, 27, 80, 69, 63],⟨areaIndex (2,7,9),true,(61141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[1, 55, 30, 76, 80, 7],⟨areaIndex (3,4,8),true,(134753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[4, 54, 13, 31, 81, 0, 63],⟨areaIndex (3,4,7),true,(186523/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(186523/1000000)⟩, ⟨areaIndex (3,4,8),true,(134753/1000000)⟩, ⟨areaIndex (2,7,9),true,(61141/500000)⟩,
   ⟨areaIndex (1,4,7),false,(9463/15625)⟩, ⟨areaIndex (0,5,7),true,(82429/500000)⟩, ⟨areaIndex (1,8,9),false,(668769/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(166947/250000)⟩, ⟨areaIndex (0,8,9),false,(645421/1000000)⟩, ⟨areaIndex (0,3,8),false,(74703/125000)⟩,
   ⟨areaIndex (3,4,7),true,(183541/1000000)⟩, ⟨areaIndex (1,2,8),true,(190631/1000000)⟩, ⟨areaIndex (0,8,9),false,(132359/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 63, 38, 74, 98, 97, 95],⟨areaIndex (0,1,7),true,(104869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[49, 59, 63, 2, 76, 20],⟨areaIndex (2,5,8),true,(4641/40000)⟩⟩,
   .regular ⟨.polynomial 33,[31, 59],⟨areaIndex (0,3,4),true,(695099/1000000)⟩⟩, .regular ⟨.polynomial 34,[32, 60],⟨areaIndex (1,3,4),true,(695099/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[58, 93, 4],⟨areaIndex (0,4,7),false,(284659/500000)⟩⟩, .regular ⟨.polynomial 36,[94, 9, 68],⟨areaIndex (0,3,5),true,(175429/500000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 84, 75],⟨areaIndex (1,2,4),true,(376631/1000000)⟩⟩, .regular ⟨.polynomial 38,[76, 5, 65],⟨areaIndex (2,4,5),true,(12081/40000)⟩⟩,
   .regular ⟨.polynomial 39,[78, 10, 45],⟨areaIndex (2,4,9),true,(13729/40000)⟩⟩, .regular ⟨.polynomial 40,[76, 11, 64],⟨areaIndex (2,8,9),true,(154141/500000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 72, 68],⟨areaIndex (3,4,5),true,(320753/1000000)⟩⟩, .regular ⟨.polynomial 41,[109, 5, 106, 104, 28],⟨areaIndex (0,2,5),true,(181707/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(181707/1000000)⟩, ⟨areaIndex (3,4,5),true,(320753/1000000)⟩, ⟨areaIndex (2,8,9),true,(154141/500000)⟩,
   ⟨areaIndex (2,4,9),true,(13729/40000)⟩, ⟨areaIndex (2,4,5),true,(12081/40000)⟩, ⟨areaIndex (1,2,4),true,(376631/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(175429/500000)⟩, ⟨areaIndex (0,4,7),false,(284659/500000)⟩, ⟨areaIndex (1,3,4),true,(695099/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(695099/1000000)⟩, ⟨areaIndex (2,5,8),true,(4641/40000)⟩, ⟨areaIndex (0,1,7),true,(104869/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[5, 92, 95, 8, 62],⟨areaIndex (1,2,3),true,(2229/20000)⟩⟩, .regular ⟨.polynomial 42,[110, 13, 102, 9, 67],⟨areaIndex (1,3,7),true,(109371/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[107, 78, 11, 86, 29],⟨areaIndex (0,3,9),true,(125039/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 79, 11, 87, 30],⟨areaIndex (1,3,9),true,(53523/500000)⟩⟩,
   .regular ⟨.polynomial 44,[112, 5, 104, 12, 70],⟨areaIndex (1,4,5),true,(23219/200000)⟩⟩, .regular ⟨.polynomial 45,[14, 74, 103, 17, 12],⟨areaIndex (3,4,8),true,(28803/200000)⟩⟩,
   .regular ⟨.polynomial 46,[104, 55, 103, 75, 13],⟨areaIndex (4,8,9),true,(134267/1000000)⟩⟩, .regular ⟨.polynomial 9,[11, 108, 78, 112, 89, 13, 73],⟨areaIndex (2,5,7),true,(152721/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[77, 5, 75, 17, 1, 109, 28],⟨areaIndex (4,7,9),true,(3713/25000)⟩⟩, .regular ⟨.polynomial 47,[114, 99, 41, 117, 46, 14, 72],⟨areaIndex (0,2,8),true,(91259/500000)⟩⟩,
   .regular ⟨.polynomial 12,[111, 99, 83, 118, 7, 43, 73],⟨areaIndex (0,7,9),true,(25439/200000)⟩⟩, .regular ⟨.polynomial 48,[98, 101, 85, 16, 43, 6, 74],⟨areaIndex (2,5,8),true,(59603/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(59603/500000)⟩, ⟨areaIndex (0,7,9),true,(25439/200000)⟩, ⟨areaIndex (0,2,8),true,(91259/500000)⟩,
   ⟨areaIndex (4,7,9),true,(3713/25000)⟩, ⟨areaIndex (2,5,7),true,(152721/1000000)⟩, ⟨areaIndex (4,8,9),true,(134267/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(28803/200000)⟩, ⟨areaIndex (1,4,5),true,(23219/200000)⟩, ⟨areaIndex (1,3,9),true,(53523/500000)⟩,
   ⟨areaIndex (0,3,9),true,(125039/1000000)⟩, ⟨areaIndex (1,3,7),true,(109371/1000000)⟩, ⟨areaIndex (1,2,3),true,(2229/20000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[48, 86, 81, 18, 110, 87, 72],⟨areaIndex (0,7,8),true,(29701/250000)⟩⟩, .regular ⟨.polynomial 14,[18, 87, 94, 106, 103, 100, 73],⟨areaIndex (1,2,8),true,(9867/50000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 88, 83, 107, 104, 89, 74],⟨areaIndex (1,7,8),true,(67373/500000)⟩⟩, .regular ⟨.polynomial 49,[20, 88, 18, 13, 110, 27, 77],⟨areaIndex (2,3,7),true,(50269/500000)⟩⟩,
   .regular ⟨.polynomial 17,[125, 7, 117, 105, 27, 92, 81],⟨areaIndex (1,3,7),true,(687/6250)⟩⟩, .regular ⟨.polynomial 50,[26, 84, 93, 4, 14, 86, 82],⟨areaIndex (3,7,8),true,(99213/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 116, 99],⟨areaIndex (0,2,4),true,(184259/500000)⟩⟩, .regular ⟨.polynomial 23,[117, 6, 88],⟨areaIndex (0,4,7),true,(76201/250000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 9, 87],⟨areaIndex (0,8,9),true,(338999/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 111, 102],⟨areaIndex (1,2,4),true,(19167/50000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 7, 4],⟨areaIndex (1,3,8),true,(343879/1000000)⟩⟩, .regular ⟨.polynomial 26,[113, 8, 92],⟨areaIndex (1,4,7),true,(160373/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(160373/500000)⟩, ⟨areaIndex (1,3,8),true,(343879/1000000)⟩, ⟨areaIndex (1,2,4),true,(19167/50000)⟩,
   ⟨areaIndex (0,8,9),true,(338999/1000000)⟩, ⟨areaIndex (0,4,7),true,(76201/250000)⟩, ⟨areaIndex (0,2,4),true,(184259/500000)⟩,
   ⟨areaIndex (3,7,8),true,(99213/1000000)⟩, ⟨areaIndex (1,3,7),true,(687/6250)⟩, ⟨areaIndex (2,3,7),true,(50269/500000)⟩,
   ⟨areaIndex (1,7,8),true,(67373/500000)⟩, ⟨areaIndex (1,2,8),true,(9867/50000)⟩, ⟨areaIndex (0,7,8),true,(29701/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[9, 50, 91],⟨areaIndex (1,8,9),true,(387083/1000000)⟩⟩, .regular ⟨.polynomial 28,[106, 13, 95],⟨areaIndex (2,4,5),true,(152603/500000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 100, 96],⟨areaIndex (3,4,5),true,(66003/200000)⟩⟩, .regular ⟨.polynomial 30,[36],⟨areaIndex (0,1,3),false,(304901/1000000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [30, 47] ⟨areaIndex (0,2,9),true,(113783/1000000)⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,5),false,(133997/200000)⟩⟩,
   .regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,4),false,(347397/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[97, 43, 11, 132, 87, 27, 120],⟨areaIndex (1,7,9),true,(82703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[52, 14, 19, 133, 3, 116, 34],⟨areaIndex (2,7,9),true,(129951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[40, 102, 20, 131, 130, 24],⟨areaIndex (4,8,9),true,(34407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[99, 0, 13, 132, 144, 12, 129],⟨areaIndex (1,2,8),true,(204829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[54, 102, 24, 22, 44, 29, 111],⟨areaIndex (3,4,7),true,(189811/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(189811/1000000)⟩, ⟨areaIndex (1,2,8),true,(204829/1000000)⟩, ⟨areaIndex (4,8,9),true,(34407/250000)⟩,
   ⟨areaIndex (2,7,9),true,(129951/1000000)⟩, ⟨areaIndex (1,7,9),true,(82703/500000)⟩, ⟨areaIndex (2,3,4),false,(347397/500000)⟩,
   ⟨areaIndex (2,3,5),false,(133997/200000)⟩, ⟨areaIndex (0,2,9),true,(113783/1000000)⟩, ⟨areaIndex (0,1,3),false,(304901/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(66003/200000)⟩, ⟨areaIndex (2,4,5),true,(152603/500000)⟩, ⟨areaIndex (1,8,9),true,(387083/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[99, 0, 12, 19, 143, 42, 136],⟨areaIndex (0,5,7),true,(185481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[100, 31, 127, 14, 144, 43, 137],⟨areaIndex (0,5,8),true,(23963/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[100, 4, 13, 128, 147, 104, 35],⟨areaIndex (0,3,8),false,(74209/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[101, 5, 14, 129, 95, 104],⟨areaIndex (0,8,9),false,(159603/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[102, 6, 15, 130, 102],⟨areaIndex (1,8,9),false,(663677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[0, 108, 9, 26, 49, 35, 117],⟨areaIndex (3,4,7),true,(38017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 117, 34, 26, 152, 151, 149],⟨areaIndex (0,1,7),true,(106257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[103, 113, 117, 37, 148, 24, 43],⟨areaIndex (0,2,8),true,(44491/200000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 113],⟨areaIndex (0,3,4),true,(699063/1000000)⟩⟩, .regular ⟨.polynomial 34,[27, 114],⟨areaIndex (1,3,4),true,(699063/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 144, 127],⟨areaIndex (0,2,4),true,(81691/200000)⟩⟩, .regular ⟨.polynomial 35,[113, 148, 5],⟨areaIndex (0,4,7),false,(141439/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(141439/250000)⟩, ⟨areaIndex (0,2,4),true,(81691/200000)⟩, ⟨areaIndex (1,3,4),true,(699063/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(699063/1000000)⟩, ⟨areaIndex (0,2,8),true,(44491/200000)⟩, ⟨areaIndex (0,1,7),true,(106257/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(38017/200000)⟩, ⟨areaIndex (1,8,9),false,(663677/1000000)⟩, ⟨areaIndex (0,8,9),false,(159603/250000)⟩,
   ⟨areaIndex (0,3,8),false,(74209/125000)⟩, ⟨areaIndex (0,5,8),true,(23963/200000)⟩, ⟨areaIndex (0,5,7),true,(185481/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[149, 11, 123],⟨areaIndex (0,3,5),true,(371481/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 139, 130],⟨areaIndex (1,2,4),true,(390829/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[34, 132, 8],⟨areaIndex (2,3,4),true,(383623/1000000)⟩⟩, .regular ⟨.polynomial 39,[133, 18, 42],⟨areaIndex (2,4,9),true,(371471/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[131, 19, 119],⟨areaIndex (2,8,9),true,(315951/1000000)⟩⟩, .regular ⟨.polynomial 41,[163, 4, 160, 158, 25],⟨areaIndex (0,2,5),true,(47163/250000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 50, 149, 8, 116],⟨areaIndex (1,2,3),true,(119477/1000000)⟩⟩, .regular ⟨.polynomial 5,[160, 131, 10, 139, 24],⟨areaIndex (0,3,9),true,(25327/200000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 132, 10, 140, 25],⟨areaIndex (1,3,9),true,(109563/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 126, 155, 15, 9],⟨areaIndex (3,4,8),true,(146159/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[156, 49, 155, 127, 10],⟨areaIndex (4,8,9),true,(69247/500000)⟩⟩, .regular ⟨.polynomial 10,[128, 3, 126, 14, 0, 160, 20],⟨areaIndex (4,7,9),true,(75521/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(75521/500000)⟩, ⟨areaIndex (4,8,9),true,(69247/500000)⟩, ⟨areaIndex (3,4,8),true,(146159/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(109563/1000000)⟩, ⟨areaIndex (0,3,9),true,(25327/200000)⟩, ⟨areaIndex (1,2,3),true,(119477/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(47163/250000)⟩, ⟨areaIndex (2,8,9),true,(315951/1000000)⟩, ⟨areaIndex (2,4,9),true,(371471/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(383623/1000000)⟩, ⟨areaIndex (1,2,4),true,(390829/1000000)⟩, ⟨areaIndex (0,3,5),true,(371481/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[161, 149, 133, 168, 4, 36, 123],⟨areaIndex (0,7,9),true,(128579/1000000)⟩⟩, .regular ⟨.polynomial 13,[41, 135, 130, 12, 159, 136, 121],⟨areaIndex (0,7,8),true,(62167/500000)⟩⟩,
   .regular ⟨.polynomial 15,[38, 136, 131, 155, 152, 137, 122],⟨areaIndex (1,7,8),true,(27137/200000)⟩⟩, .regular ⟨.polynomial 57,[16, 136, 11, 164, 34, 21, 128],⟨areaIndex (2,3,7),true,(21397/200000)⟩⟩,
   .regular ⟨.polynomial 17,[173, 4, 165, 153, 21, 140, 129],⟨areaIndex (1,3,7),true,(221/2000)⟩⟩, .regular ⟨.polynomial 58,[170, 135, 14, 27, 18, 139, 131],⟨areaIndex (2,5,8),true,(125963/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 133, 142, 4, 10, 135, 131],⟨areaIndex (3,7,8),true,(20077/200000)⟩⟩, .regular ⟨.polynomial 23,[165, 5, 136],⟨areaIndex (0,4,7),true,(155167/500000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 7, 135],⟨areaIndex (0,8,9),true,(345913/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 6, 2],⟨areaIndex (1,3,8),true,(34657/100000)⟩⟩,
   .regular ⟨.polynomial 26,[160, 7, 139],⟨areaIndex (1,4,7),true,(64337/200000)⟩⟩, .regular ⟨.polynomial 53,[8, 39, 138],⟨areaIndex (1,8,9),true,(394091/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(394091/1000000)⟩, ⟨areaIndex (1,4,7),true,(64337/200000)⟩, ⟨areaIndex (1,3,8),true,(34657/100000)⟩,
   ⟨areaIndex (0,8,9),true,(345913/1000000)⟩, ⟨areaIndex (0,4,7),true,(155167/500000)⟩, ⟨areaIndex (3,7,8),true,(20077/200000)⟩,
   ⟨areaIndex (2,5,8),true,(125963/1000000)⟩, ⟨areaIndex (1,3,7),true,(221/2000)⟩, ⟨areaIndex (2,3,7),true,(21397/200000)⟩,
   ⟨areaIndex (1,7,8),true,(27137/200000)⟩, ⟨areaIndex (0,7,8),true,(62167/500000)⟩, ⟨areaIndex (0,7,9),true,(128579/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[153, 6, 142],⟨areaIndex (2,4,5),true,(311963/1000000)⟩⟩, .regular ⟨.polynomial 30,[28],⟨areaIndex (0,1,3),false,(300937/1000000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [21, 34] ⟨areaIndex (0,2,9),true,(118779/1000000)⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(688037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[142, 34, 8, 177, 132, 19, 165],⟨areaIndex (1,7,9),true,(166399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[38, 10, 15, 178, 2, 161, 24],⟨areaIndex (2,7,9),true,(33071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[30, 147, 16, 176, 175, 18],⟨areaIndex (4,8,9),true,(138909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[144, 0, 10, 177, 189, 29, 174],⟨areaIndex (1,2,8),true,(210053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[40, 147, 19, 18, 35, 22, 156],⟨areaIndex (3,4,7),true,(95997/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[144, 0, 10, 16, 188, 32, 181],⟨areaIndex (0,5,7),true,(19317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[145, 24, 172, 12, 189, 33, 182],⟨areaIndex (0,5,8),true,(121959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[145, 4, 11, 173, 192, 149, 27],⟨areaIndex (0,3,8),false,(296037/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(296037/500000)⟩, ⟨areaIndex (0,5,8),true,(121959/1000000)⟩, ⟨areaIndex (0,5,7),true,(19317/100000)⟩,
   ⟨areaIndex (3,4,7),true,(95997/500000)⟩, ⟨areaIndex (1,2,8),true,(210053/1000000)⟩, ⟨areaIndex (4,8,9),true,(138909/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(33071/250000)⟩, ⟨areaIndex (1,7,9),true,(166399/1000000)⟩, ⟨areaIndex (2,3,4),false,(688037/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(118779/1000000)⟩, ⟨areaIndex (0,1,3),false,(300937/1000000)⟩, ⟨areaIndex (2,4,5),true,(311963/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[146, 5, 12, 174, 140, 149],⟨areaIndex (0,8,9),false,(318507/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[145, 155, 159, 27, 190, 38, 31],⟨areaIndex (0,2,8),true,(23361/100000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 155],⟨areaIndex (0,3,4),true,(140047/200000)⟩⟩, .regular ⟨.polynomial 34,[20, 156],⟨areaIndex (1,3,4),true,(140047/200000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 186, 169],⟨areaIndex (0,2,4),true,(41961/100000)⟩⟩, .regular ⟨.polynomial 35,[155, 190, 8],⟨areaIndex (0,4,7),false,(563847/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[191, 8, 165],⟨areaIndex (0,3,5),true,(37917/100000)⟩⟩, .regular ⟨.polynomial 37,[11, 181, 172],⟨areaIndex (1,2,4),true,(396053/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[28, 174, 11],⟨areaIndex (2,3,4),true,(391979/1000000)⟩⟩, .regular ⟨.polynomial 39,[175, 15, 33],⟨areaIndex (2,4,9),true,(188163/500000)⟩⟩,
   .regular ⟨.polynomial 40,[173, 16, 161],⟨areaIndex (2,8,9),true,(79571/250000)⟩⟩, .regular ⟨.polynomial 41,[205, 4, 202, 200, 21],⟨areaIndex (0,2,5),true,(193513/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(193513/1000000)⟩, ⟨areaIndex (2,8,9),true,(79571/250000)⟩, ⟨areaIndex (2,4,9),true,(188163/500000)⟩,
   ⟨areaIndex (2,3,4),true,(391979/1000000)⟩, ⟨areaIndex (1,2,4),true,(396053/1000000)⟩, ⟨areaIndex (0,3,5),true,(37917/100000)⟩,
   ⟨areaIndex (0,4,7),false,(563847/1000000)⟩, ⟨areaIndex (0,2,4),true,(41961/100000)⟩, ⟨areaIndex (1,3,4),true,(140047/200000)⟩,
   ⟨areaIndex (0,3,4),true,(140047/200000)⟩, ⟨areaIndex (0,2,8),true,(23361/100000)⟩, ⟨areaIndex (0,8,9),false,(318507/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[4, 39, 191, 8, 158],⟨areaIndex (1,2,3),true,(121339/1000000)⟩⟩, .regular ⟨.polynomial 42,[206, 16, 198, 9, 163],⟨areaIndex (1,3,7),true,(27727/250000)⟩⟩,
   .regular ⟨.polynomial 5,[203, 174, 11, 182, 22],⟨areaIndex (0,3,9),true,(128037/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 175, 11, 183, 23],⟨areaIndex (1,3,9),true,(111049/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 169, 198, 19, 10],⟨areaIndex (3,4,8),true,(73581/500000)⟩⟩, .regular ⟨.polynomial 46,[199, 41, 198, 170, 11],⟨areaIndex (4,8,9),true,(139379/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[171, 3, 169, 15, 0, 203, 18],⟨areaIndex (4,7,9),true,(151993/1000000)⟩⟩, .regular ⟨.polynomial 12,[204, 192, 176, 211, 4, 32, 166],⟨areaIndex (0,7,9),true,(2019/15625)⟩⟩,
   .regular ⟨.polynomial 13,[36, 178, 173, 13, 202, 179, 164],⟨areaIndex (0,7,8),true,(12647/100000)⟩⟩, .regular ⟨.polynomial 15,[34, 179, 174, 198, 195, 180, 165],⟨areaIndex (1,7,8),true,(135837/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 179, 12, 207, 31, 25, 171],⟨areaIndex (2,3,7),true,(110013/1000000)⟩⟩, .regular ⟨.polynomial 58,[212, 177, 14, 24, 18, 181, 173],⟨areaIndex (2,5,8),true,(64677/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(64677/500000)⟩, ⟨areaIndex (2,3,7),true,(110013/1000000)⟩, ⟨areaIndex (1,7,8),true,(135837/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12647/100000)⟩, ⟨areaIndex (0,7,9),true,(2019/15625)⟩, ⟨areaIndex (4,7,9),true,(151993/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(139379/1000000)⟩, ⟨areaIndex (3,4,8),true,(73581/500000)⟩, ⟨areaIndex (1,3,9),true,(111049/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(128037/1000000)⟩, ⟨areaIndex (1,3,7),true,(27727/250000)⟩, ⟨areaIndex (1,2,3),true,(121339/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 50,[21, 175, 184, 3, 9, 177, 173],⟨areaIndex (3,7,8),true,(100883/1000000)⟩⟩, .regular ⟨.polynomial 23,[207, 4, 178],⟨areaIndex (0,4,7),true,(31247/100000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 6, 177],⟨areaIndex (0,8,9),true,(174343/500000)⟩⟩, .regular ⟨.polynomial 52,[13, 5, 2],⟨areaIndex (1,3,8),true,(86907/250000)⟩⟩,
   .regular ⟨.polynomial 26,[202, 6, 181],⟨areaIndex (1,4,7),true,(321837/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 36, 180],⟨areaIndex (1,8,9),true,(98809/250000)⟩⟩,
   .regular ⟨.polynomial 28,[195, 6, 184],⟨areaIndex (2,4,5),true,(157677/500000)⟩⟩, .regular ⟨.polynomial 30,[28],⟨areaIndex (0,1,3),false,(59953/200000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [21, 31] ⟨areaIndex (0,2,9),true,(120091/1000000)⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(342323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[184, 37, 8, 219, 174, 18, 207],⟨areaIndex (1,7,9),true,(166981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[35, 10, 14, 220, 2, 203, 24],⟨areaIndex (2,7,9),true,(66501/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(66501/500000)⟩, ⟨areaIndex (1,7,9),true,(166981/1000000)⟩, ⟨areaIndex (2,3,4),false,(342323/500000)⟩,
   ⟨areaIndex (0,2,9),true,(120091/1000000)⟩, ⟨areaIndex (0,1,3),false,(59953/200000)⟩, ⟨areaIndex (2,4,5),true,(157677/500000)⟩,
   ⟨areaIndex (1,8,9),true,(98809/250000)⟩, ⟨areaIndex (1,4,7),true,(321837/1000000)⟩, ⟨areaIndex (1,3,8),true,(86907/250000)⟩,
   ⟨areaIndex (0,8,9),true,(174343/500000)⟩, ⟨areaIndex (0,4,7),true,(31247/100000)⟩, ⟨areaIndex (3,7,8),true,(100883/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[30, 189, 15, 218, 217, 17],⟨areaIndex (4,8,9),true,(8721/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[186, 0, 10, 219, 231, 29, 216],⟨areaIndex (1,2,8),true,(213061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[37, 189, 18, 17, 35, 21, 198],⟨areaIndex (3,4,7),true,(192639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[186, 0, 10, 25, 230, 32, 223],⟨areaIndex (0,5,7),true,(39197/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[187, 23, 214, 12, 231, 33, 224],⟨areaIndex (0,5,8),true,(122759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[187, 4, 11, 215, 234, 191, 26],⟨areaIndex (0,3,8),false,(591227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[188, 5, 12, 216, 182, 191],⟨areaIndex (0,8,9),false,(63633/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[187, 197, 201, 26, 232, 38, 31],⟨areaIndex (0,2,8),true,(119351/500000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 197],⟨areaIndex (0,3,4),true,(700733/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 198],⟨areaIndex (1,3,4),true,(700733/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 228, 211],⟨areaIndex (0,2,4),true,(212351/500000)⟩⟩, .regular ⟨.polynomial 35,[197, 232, 8],⟨areaIndex (0,4,7),false,(281601/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(281601/500000)⟩, ⟨areaIndex (0,2,4),true,(212351/500000)⟩, ⟨areaIndex (1,3,4),true,(700733/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(700733/1000000)⟩, ⟨areaIndex (0,2,8),true,(119351/500000)⟩, ⟨areaIndex (0,8,9),false,(63633/100000)⟩,
   ⟨areaIndex (0,3,8),false,(591227/1000000)⟩, ⟨areaIndex (0,5,8),true,(122759/1000000)⟩, ⟨areaIndex (0,5,7),true,(39197/200000)⟩,
   ⟨areaIndex (3,4,7),true,(192639/1000000)⟩, ⟨areaIndex (1,2,8),true,(213061/1000000)⟩, ⟨areaIndex (4,8,9),true,(8721/62500)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[233, 8, 207],⟨areaIndex (0,3,5),true,(76397/200000)⟩⟩, .regular ⟨.polynomial 37,[11, 223, 214],⟨areaIndex (1,2,4),true,(399061/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 216, 11],⟨areaIndex (2,3,4),true,(98913/250000)⟩⟩, .regular ⟨.polynomial 39,[217, 15, 32],⟨areaIndex (2,4,9),true,(75599/200000)⟩⟩,
   .regular ⟨.polynomial 40,[215, 16, 203],⟨areaIndex (2,8,9),true,(159501/500000)⟩⟩, .regular ⟨.polynomial 41,[247, 4, 244, 242, 21],⟨areaIndex (0,2,5),true,(195143/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 38, 233, 8, 200],⟨areaIndex (1,2,3),true,(61211/500000)⟩⟩, .regular ⟨.polynomial 42,[248, 16, 240, 9, 205],⟨areaIndex (1,3,7),true,(111077/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[245, 216, 11, 224, 22],⟨areaIndex (0,3,9),true,(128739/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 217, 11, 225, 23],⟨areaIndex (1,3,9),true,(55907/500000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 211, 240, 19, 10],⟨areaIndex (3,4,8),true,(461/3125)⟩⟩, .regular ⟨.polynomial 46,[241, 40, 240, 212, 11],⟨areaIndex (4,8,9),true,(8731/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(8731/62500)⟩, ⟨areaIndex (3,4,8),true,(461/3125)⟩, ⟨areaIndex (1,3,9),true,(55907/500000)⟩,
   ⟨areaIndex (0,3,9),true,(128739/1000000)⟩, ⟨areaIndex (1,3,7),true,(111077/1000000)⟩, ⟨areaIndex (1,2,3),true,(61211/500000)⟩,
   ⟨areaIndex (0,2,5),true,(195143/1000000)⟩, ⟨areaIndex (2,8,9),true,(159501/500000)⟩, ⟨areaIndex (2,4,9),true,(75599/200000)⟩,
   ⟨areaIndex (2,3,4),true,(98913/250000)⟩, ⟨areaIndex (1,2,4),true,(399061/1000000)⟩, ⟨areaIndex (0,3,5),true,(76397/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 10,[213, 3, 211, 15, 0, 245, 18],⟨areaIndex (4,7,9),true,(3049/20000)⟩⟩, .regular ⟨.polynomial 12,[246, 234, 218, 253, 4, 32, 208],⟨areaIndex (0,7,9),true,(129491/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[36, 220, 215, 13, 244, 221, 206],⟨areaIndex (0,7,8),true,(12727/100000)⟩⟩, .regular ⟨.polynomial 15,[34, 221, 216, 240, 237, 222, 207],⟨areaIndex (1,7,8),true,(135861/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 221, 12, 249, 31, 25, 213],⟨areaIndex (2,3,7),true,(55551/500000)⟩⟩, .regular ⟨.polynomial 58,[254, 219, 14, 24, 18, 223, 215],⟨areaIndex (2,5,8),true,(130813/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 217, 226, 3, 9, 219, 215],⟨areaIndex (3,7,8),true,(50547/500000)⟩⟩, .regular ⟨.polynomial 23,[249, 4, 220],⟨areaIndex (0,4,7),true,(31327/100000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 6, 219],⟨areaIndex (0,8,9),true,(349761/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 5, 2],⟨areaIndex (1,3,8),true,(5438/15625)⟩⟩,
   .regular ⟨.polynomial 26,[244, 6, 223],⟨areaIndex (1,4,7),true,(321861/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 36, 222],⟨areaIndex (1,8,9),true,(197921/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(197921/500000)⟩, ⟨areaIndex (1,4,7),true,(321861/1000000)⟩, ⟨areaIndex (1,3,8),true,(5438/15625)⟩,
   ⟨areaIndex (0,8,9),true,(349761/1000000)⟩, ⟨areaIndex (0,4,7),true,(31327/100000)⟩, ⟨areaIndex (3,7,8),true,(50547/500000)⟩,
   ⟨areaIndex (2,5,8),true,(130813/1000000)⟩, ⟨areaIndex (2,3,7),true,(55551/500000)⟩, ⟨areaIndex (1,7,8),true,(135861/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(12727/100000)⟩, ⟨areaIndex (0,7,9),true,(129491/1000000)⟩, ⟨areaIndex (4,7,9),true,(3049/20000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[237, 6, 226],⟨areaIndex (2,4,5),true,(316813/1000000)⟩⟩, .regular ⟨.polynomial 30,[28],⟨areaIndex (0,1,3),false,(299267/1000000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [21, 31] ⟨areaIndex (0,2,9),true,(4823/40000)⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(683187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[226, 37, 8, 261, 216, 18, 249],⟨areaIndex (1,7,9),true,(167277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[35, 10, 14, 262, 2, 245, 24],⟨areaIndex (2,7,9),true,(26653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[30, 231, 15, 260, 259, 17],⟨areaIndex (4,8,9),true,(139771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[228, 0, 10, 261, 273, 29, 258],⟨areaIndex (1,2,8),true,(107313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[37, 231, 18, 17, 35, 21, 240],⟨areaIndex (3,4,7),true,(38583/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[228, 0, 10, 25, 272, 32, 265],⟨areaIndex (0,5,7),true,(39401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[229, 23, 256, 12, 273, 33, 266],⟨areaIndex (0,5,8),true,(123051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[229, 4, 11, 257, 276, 233, 26],⟨areaIndex (0,3,8),false,(590891/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(590891/1000000)⟩, ⟨areaIndex (0,5,8),true,(123051/1000000)⟩, ⟨areaIndex (0,5,7),true,(39401/200000)⟩,
   ⟨areaIndex (3,4,7),true,(38583/200000)⟩, ⟨areaIndex (1,2,8),true,(107313/500000)⟩, ⟨areaIndex (4,8,9),true,(139771/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(26653/200000)⟩, ⟨areaIndex (1,7,9),true,(167277/1000000)⟩, ⟨areaIndex (2,3,4),false,(683187/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(4823/40000)⟩, ⟨areaIndex (0,1,3),false,(299267/1000000)⟩, ⟨areaIndex (2,4,5),true,(316813/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[230, 5, 12, 258, 224, 233],⟨areaIndex (0,8,9),false,(636073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[229, 239, 243, 26, 274, 38, 31],⟨areaIndex (0,2,8),true,(240629/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 239],⟨areaIndex (0,3,4),true,(43809/62500)⟩⟩, .regular ⟨.polynomial 34,[20, 240],⟨areaIndex (1,3,4),true,(43809/62500)⟩⟩,
   .regular ⟨.polynomial 55,[2, 270, 253],⟨areaIndex (0,2,4),true,(426629/1000000)⟩⟩, .regular ⟨.polynomial 35,[239, 274, 8],⟨areaIndex (0,4,7),false,(281463/500000)⟩⟩,
   .regular ⟨.polynomial 36,[275, 8, 249],⟨areaIndex (0,3,5),true,(76601/200000)⟩⟩, .regular ⟨.polynomial 37,[11, 265, 256],⟨areaIndex (1,2,4),true,(200313/500000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 258, 11],⟨areaIndex (2,3,4),true,(397017/1000000)⟩⟩, .regular ⟨.polynomial 39,[259, 15, 32],⟨areaIndex (2,4,9),true,(75743/200000)⟩⟩,
   .regular ⟨.polynomial 40,[257, 16, 245],⟨areaIndex (2,8,9),true,(63853/200000)⟩⟩, .regular ⟨.polynomial 41,[289, 4, 286, 284, 21],⟨areaIndex (0,2,5),true,(39157/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(39157/200000)⟩, ⟨areaIndex (2,8,9),true,(63853/200000)⟩, ⟨areaIndex (2,4,9),true,(75743/200000)⟩,
   ⟨areaIndex (2,3,4),true,(397017/1000000)⟩, ⟨areaIndex (1,2,4),true,(200313/500000)⟩, ⟨areaIndex (0,3,5),true,(76601/200000)⟩,
   ⟨areaIndex (0,4,7),false,(281463/500000)⟩, ⟨areaIndex (0,2,4),true,(426629/1000000)⟩, ⟨areaIndex (1,3,4),true,(43809/62500)⟩,
   ⟨areaIndex (0,3,4),true,(43809/62500)⟩, ⟨areaIndex (0,2,8),true,(240629/1000000)⟩, ⟨areaIndex (0,8,9),false,(636073/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 4,[4, 38, 275, 8, 242],⟨areaIndex (1,2,3),true,(122981/1000000)⟩⟩, .regular ⟨.polynomial 42,[290, 16, 282, 9, 247],⟨areaIndex (1,3,7),true,(2223/20000)⟩⟩,
   .regular ⟨.polynomial 5,[287, 258, 11, 266, 22],⟨areaIndex (0,3,9),true,(64521/500000)⟩⟩, .regular ⟨.polynomial 43,[2, 259, 11, 267, 23],⟨areaIndex (1,3,9),true,(56079/500000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 253, 282, 19, 10],⟨areaIndex (3,4,8),true,(18459/125000)⟩⟩, .regular ⟨.polynomial 46,[283, 40, 282, 254, 11],⟨areaIndex (4,8,9),true,(437/3125)⟩⟩,
   .regular ⟨.polynomial 10,[255, 3, 253, 15, 0, 287, 18],⟨areaIndex (4,7,9),true,(477/3125)⟩⟩, .regular ⟨.polynomial 12,[288, 276, 260, 295, 4, 32, 250],⟨areaIndex (0,7,9),true,(129603/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[36, 262, 257, 13, 286, 263, 248],⟨areaIndex (0,7,8),true,(31891/250000)⟩⟩, .regular ⟨.polynomial 15,[34, 263, 258, 282, 279, 264, 249],⟨areaIndex (1,7,8),true,(27173/200000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 263, 12, 291, 31, 25, 255],⟨areaIndex (2,3,7),true,(4461/40000)⟩⟩, .regular ⟨.polynomial 58,[296, 261, 14, 24, 18, 265, 257],⟨areaIndex (2,5,8),true,(65679/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(65679/500000)⟩, ⟨areaIndex (2,3,7),true,(4461/40000)⟩, ⟨areaIndex (1,7,8),true,(27173/200000)⟩,
   ⟨areaIndex (0,7,8),true,(31891/250000)⟩, ⟨areaIndex (0,7,9),true,(129603/1000000)⟩, ⟨areaIndex (4,7,9),true,(477/3125)⟩,
   ⟨areaIndex (4,8,9),true,(437/3125)⟩, ⟨areaIndex (3,4,8),true,(18459/125000)⟩, ⟨areaIndex (1,3,9),true,(56079/500000)⟩,
   ⟨areaIndex (0,3,9),true,(64521/500000)⟩, ⟨areaIndex (1,3,7),true,(2223/20000)⟩, ⟨areaIndex (1,2,3),true,(122981/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 50,[21, 259, 268, 3, 9, 261, 257],⟨areaIndex (3,7,8),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 23,[291, 4, 262],⟨areaIndex (0,4,7),true,(78391/250000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 6, 261],⟨areaIndex (0,8,9),true,(350167/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 5, 2],⟨areaIndex (1,3,8),true,(174097/500000)⟩⟩,
   .regular ⟨.polynomial 26,[286, 6, 265],⟨areaIndex (1,4,7),true,(64373/200000)⟩⟩, .regular ⟨.polynomial 53,[7, 36, 264],⟨areaIndex (1,8,9),true,(198071/500000)⟩⟩,
   .regular ⟨.polynomial 28,[279, 6, 268],⟨areaIndex (2,4,5),true,(158679/500000)⟩⟩, .regular ⟨.polynomial 30,[28],⟨areaIndex (0,1,3),false,(18691/62500)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [21, 31] ⟨areaIndex (0,2,9),true,(60377/500000)⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(341321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[268, 37, 8, 303, 258, 18, 291],⟨areaIndex (1,7,9),true,(16741/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[35, 10, 14, 304, 2, 287, 24],⟨areaIndex (2,7,9),true,(33341/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(33341/250000)⟩, ⟨areaIndex (1,7,9),true,(16741/100000)⟩, ⟨areaIndex (2,3,4),false,(341321/500000)⟩,
   ⟨areaIndex (0,2,9),true,(60377/500000)⟩, ⟨areaIndex (0,1,3),false,(18691/62500)⟩, ⟨areaIndex (2,4,5),true,(158679/500000)⟩,
   ⟨areaIndex (1,8,9),true,(198071/500000)⟩, ⟨areaIndex (1,4,7),true,(64373/200000)⟩, ⟨areaIndex (1,3,8),true,(174097/500000)⟩,
   ⟨areaIndex (0,8,9),true,(350167/1000000)⟩, ⟨areaIndex (0,4,7),true,(78391/250000)⟩, ⟨areaIndex (3,7,8),true,(101179/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[30, 273, 15, 302, 301, 17],⟨areaIndex (4,8,9),true,(139871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[270, 0, 10, 303, 315, 29, 300],⟨areaIndex (1,2,8),true,(21539/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[37, 273, 18, 17, 35, 21, 282],⟨areaIndex (3,4,7),true,(96513/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[270, 0, 10, 25, 314, 32, 307],⟨areaIndex (0,5,7),true,(98687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[271, 23, 298, 12, 315, 33, 308],⟨areaIndex (0,5,8),true,(61579/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[271, 4, 11, 299, 318, 275, 26],⟨areaIndex (0,3,8),false,(147687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[272, 5, 12, 300, 266, 275],⟨areaIndex (0,8,9),false,(158991/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[271, 281, 285, 26, 316, 38, 31],⟨areaIndex (0,2,8),true,(120687/500000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 281],⟨areaIndex (0,3,4),true,(701029/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 282],⟨areaIndex (1,3,4),true,(701029/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 312, 295],⟨areaIndex (0,2,4),true,(213687/500000)⟩⟩, .regular ⟨.polynomial 35,[281, 316, 8],⟨areaIndex (0,4,7),false,(112563/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(112563/200000)⟩, ⟨areaIndex (0,2,4),true,(213687/500000)⟩, ⟨areaIndex (1,3,4),true,(701029/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(701029/1000000)⟩, ⟨areaIndex (0,2,8),true,(120687/500000)⟩, ⟨areaIndex (0,8,9),false,(158991/250000)⟩,
   ⟨areaIndex (0,3,8),false,(147687/250000)⟩, ⟨areaIndex (0,5,8),true,(61579/500000)⟩, ⟨areaIndex (0,5,7),true,(98687/500000)⟩,
   ⟨areaIndex (3,4,7),true,(96513/500000)⟩, ⟨areaIndex (1,2,8),true,(21539/100000)⟩, ⟨areaIndex (4,8,9),true,(139871/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 36,[317, 8, 291],⟨areaIndex (0,3,5),true,(191687/500000)⟩⟩, .regular ⟨.polynomial 37,[11, 307, 298],⟨areaIndex (1,2,4),true,(40139/100000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 300, 11],⟨areaIndex (2,3,4),true,(397551/1000000)⟩⟩, .regular ⟨.polynomial 39,[301, 15, 32],⟨areaIndex (2,4,9),true,(94751/250000)⟩⟩,
   .regular ⟨.polynomial 40,[299, 16, 287],⟨areaIndex (2,8,9),true,(79841/250000)⟩⟩, .regular ⟨.polynomial 41,[331, 4, 328, 326, 21],⟨areaIndex (0,2,5),true,(98019/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 38, 317, 8, 284],⟨areaIndex (1,2,3),true,(3081/25000)⟩⟩, .regular ⟨.polynomial 42,[332, 16, 324, 9, 289],⟨areaIndex (1,3,7),true,(111179/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[329, 300, 11, 308, 22],⟨areaIndex (0,3,9),true,(129157/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 301, 11, 309, 23],⟨areaIndex (1,3,9),true,(56147/500000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 295, 324, 19, 10],⟨areaIndex (3,4,8),true,(73867/500000)⟩⟩, .regular ⟨.polynomial 46,[325, 40, 324, 296, 11],⟨areaIndex (4,8,9),true,(139899/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(139899/1000000)⟩, ⟨areaIndex (3,4,8),true,(73867/500000)⟩, ⟨areaIndex (1,3,9),true,(56147/500000)⟩,
   ⟨areaIndex (0,3,9),true,(129157/1000000)⟩, ⟨areaIndex (1,3,7),true,(111179/1000000)⟩, ⟨areaIndex (1,2,3),true,(3081/25000)⟩,
   ⟨areaIndex (0,2,5),true,(98019/500000)⟩, ⟨areaIndex (2,8,9),true,(79841/250000)⟩, ⟨areaIndex (2,4,9),true,(94751/250000)⟩,
   ⟨areaIndex (2,3,4),true,(397551/1000000)⟩, ⟨areaIndex (1,2,4),true,(40139/100000)⟩, ⟨areaIndex (0,3,5),true,(191687/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[297, 3, 295, 15, 0, 329, 18],⟨areaIndex (4,7,9),true,(76359/500000)⟩⟩, .regular ⟨.polynomial 12,[330, 318, 302, 337, 4, 32, 292],⟨areaIndex (0,7,9),true,(25929/200000)⟩⟩,
   .regular ⟨.polynomial 13,[36, 304, 299, 13, 328, 305, 290],⟨areaIndex (0,7,8),true,(15959/125000)⟩⟩, .regular ⟨.polynomial 15,[34, 305, 300, 324, 321, 306, 291],⟨areaIndex (1,7,8),true,(67933/500000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 305, 12, 333, 31, 25, 297],⟨areaIndex (2,3,7),true,(111689/1000000)⟩⟩, .regular ⟨.polynomial 58,[338, 303, 14, 24, 18, 307, 299],⟨areaIndex (2,5,8),true,(131567/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 301, 310, 3, 9, 303, 299],⟨areaIndex (3,7,8),true,(25303/250000)⟩⟩, .regular ⟨.polynomial 23,[333, 4, 304],⟨areaIndex (0,4,7),true,(39209/125000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 6, 303],⟨areaIndex (0,8,9),true,(350317/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 5, 2],⟨areaIndex (1,3,8),true,(348257/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[328, 6, 307],⟨areaIndex (1,4,7),true,(160933/500000)⟩⟩, .regular ⟨.polynomial 53,[7, 36, 306],⟨areaIndex (1,8,9),true,(99069/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(99069/250000)⟩, ⟨areaIndex (1,4,7),true,(160933/500000)⟩, ⟨areaIndex (1,3,8),true,(348257/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(350317/1000000)⟩, ⟨areaIndex (0,4,7),true,(39209/125000)⟩, ⟨areaIndex (3,7,8),true,(25303/250000)⟩,
   ⟨areaIndex (2,5,8),true,(131567/1000000)⟩, ⟨areaIndex (2,3,7),true,(111689/1000000)⟩, ⟨areaIndex (1,7,8),true,(67933/500000)⟩,
   ⟨areaIndex (0,7,8),true,(15959/125000)⟩, ⟨areaIndex (0,7,9),true,(25929/200000)⟩, ⟨areaIndex (4,7,9),true,(76359/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 28,[321, 6, 310],⟨areaIndex (2,4,5),true,(317567/1000000)⟩⟩, .regular ⟨.polynomial 30,[28],⟨areaIndex (0,1,3),false,(298971/1000000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [21, 31] ⟨areaIndex (0,2,9),true,(60413/500000)⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(682433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[310, 37, 8, 345, 300, 18, 333],⟨areaIndex (1,7,9),true,(83731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[35, 10, 14, 346, 2, 329, 24],⟨areaIndex (2,7,9),true,(133403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[30, 315, 15, 344, 343, 17],⟨areaIndex (4,8,9),true,(17489/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[312, 0, 10, 345, 357, 29, 342],⟨areaIndex (1,2,8),true,(215747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[37, 315, 18, 17, 35, 21, 324],⟨areaIndex (3,4,7),true,(12067/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[312, 0, 10, 25, 356, 32, 349],⟨areaIndex (0,5,7),true,(197507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[313, 23, 340, 12, 357, 33, 350],⟨areaIndex (0,5,8),true,(30799/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[313, 4, 11, 341, 360, 317, 26],⟨areaIndex (0,3,8),false,(59069/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(59069/100000)⟩, ⟨areaIndex (0,5,8),true,(30799/250000)⟩, ⟨areaIndex (0,5,7),true,(197507/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12067/62500)⟩, ⟨areaIndex (1,2,8),true,(215747/1000000)⟩, ⟨areaIndex (4,8,9),true,(17489/125000)⟩,
   ⟨areaIndex (2,7,9),true,(133403/1000000)⟩, ⟨areaIndex (1,7,9),true,(83731/500000)⟩, ⟨areaIndex (2,3,4),false,(682433/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(60413/500000)⟩, ⟨areaIndex (0,1,3),false,(298971/1000000)⟩, ⟨areaIndex (2,4,5),true,(317567/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[314, 5, 12, 342, 308, 317],⟨areaIndex (0,8,9),false,(635919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[313, 323, 327, 26, 358, 38, 31],⟨areaIndex (0,2,8),true,(120833/500000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 323],⟨areaIndex (0,3,4),true,(350531/500000)⟩⟩, .regular ⟨.polynomial 34,[20, 324],⟨areaIndex (1,3,4),true,(350531/500000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 354, 337],⟨areaIndex (0,2,4),true,(213833/500000)⟩⟩, .regular ⟨.polynomial 35,[323, 358, 8],⟨areaIndex (0,4,7),false,(562769/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[359, 8, 333],⟨areaIndex (0,3,5),true,(383507/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 349, 340],⟨areaIndex (1,2,4),true,(401747/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[28, 15, 327],⟨areaIndex (1,8,9),true,(49541/125000)⟩⟩, .regular ⟨.polynomial 56,[28, 343, 12],⟨areaIndex (2,3,4),true,(397761/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[344, 16, 33],⟨areaIndex (2,4,9),true,(379121/1000000)⟩⟩, .regular ⟨.polynomial 41,[373, 4, 370, 368, 21],⟨areaIndex (0,2,5),true,(39227/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(39227/200000)⟩, ⟨areaIndex (2,4,9),true,(379121/1000000)⟩, ⟨areaIndex (2,3,4),true,(397761/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(49541/125000)⟩, ⟨areaIndex (1,2,4),true,(401747/1000000)⟩, ⟨areaIndex (0,3,5),true,(383507/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(562769/1000000)⟩, ⟨areaIndex (0,2,4),true,(213833/500000)⟩, ⟨areaIndex (1,3,4),true,(350531/500000)⟩,
   ⟨areaIndex (0,3,4),true,(350531/500000)⟩, ⟨areaIndex (0,2,8),true,(120833/500000)⟩, ⟨areaIndex (0,8,9),false,(635919/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 4,[4, 38, 359, 8, 326],⟨areaIndex (1,2,3),true,(2467/20000)⟩⟩, .regular ⟨.polynomial 42,[374, 16, 366, 9, 331],⟨areaIndex (1,3,7),true,(111191/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[371, 342, 11, 350, 22],⟨areaIndex (0,3,9),true,(129201/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 343, 11, 351, 23],⟨areaIndex (1,3,9),true,(28087/250000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 337, 366, 19, 10],⟨areaIndex (3,4,8),true,(147759/1000000)⟩⟩, .regular ⟨.polynomial 46,[367, 40, 366, 338, 11],⟨areaIndex (4,8,9),true,(139923/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[339, 3, 337, 15, 0, 371, 18],⟨areaIndex (4,7,9),true,(38187/250000)⟩⟩, .regular ⟨.polynomial 12,[372, 360, 344, 379, 4, 32, 334],⟨areaIndex (0,7,9),true,(129661/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[36, 346, 341, 13, 370, 347, 332],⟨areaIndex (0,7,8),true,(127711/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 346, 10, 374, 30, 24, 338],⟨areaIndex (2,3,7),true,(55877/500000)⟩⟩,
   .regular ⟨.polynomial 58,[379, 344, 12, 23, 17, 348, 340],⟨areaIndex (2,5,8),true,(131647/1000000)⟩⟩, .regular ⟨.polynomial 50,[20, 342, 351, 2, 8, 344, 340],⟨areaIndex (3,7,8),true,(12653/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(12653/125000)⟩, ⟨areaIndex (2,5,8),true,(131647/1000000)⟩, ⟨areaIndex (2,3,7),true,(55877/500000)⟩,
   ⟨areaIndex (0,7,8),true,(127711/1000000)⟩, ⟨areaIndex (0,7,9),true,(129661/1000000)⟩, ⟨areaIndex (4,7,9),true,(38187/250000)⟩,
   ⟨areaIndex (4,8,9),true,(139923/1000000)⟩, ⟨areaIndex (3,4,8),true,(147759/1000000)⟩, ⟨areaIndex (1,3,9),true,(28087/250000)⟩,
   ⟨areaIndex (0,3,9),true,(129201/1000000)⟩, ⟨areaIndex (1,3,7),true,(111191/1000000)⟩, ⟨areaIndex (1,2,3),true,(2467/20000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 23,[374, 3, 345],⟨areaIndex (0,4,7),true,(313711/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 5, 344],⟨areaIndex (0,8,9),true,(87593/250000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 46, 2],⟨areaIndex (1,3,8),true,(348281/1000000)⟩⟩, .regular ⟨.polynomial 28,[360, 4, 349],⟨areaIndex (2,4,5),true,(317647/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (2,3,4),false,(682353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[347, 32, 4, 382, 337, 13, 370],⟨areaIndex (1,7,9),true,(167483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[24, 351, 9, 380, 379, 11],⟨areaIndex (4,8,9),true,(17491/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[348, 0, 5, 381, 393, 23, 378],⟨areaIndex (1,2,8),true,(53977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[31, 351, 12, 11, 29, 15, 360],⟨areaIndex (3,4,7),true,(193091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[348, 0, 46, 19, 392, 26, 385],⟨areaIndex (0,5,7),true,(39511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[349, 17, 376, 7, 393, 27, 386],⟨areaIndex (0,5,8),true,(12321/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[349, 4, 26, 377, 396, 353, 20],⟨areaIndex (0,3,8),false,(590667/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(590667/1000000)⟩, ⟨areaIndex (0,5,8),true,(12321/100000)⟩, ⟨areaIndex (0,5,7),true,(39511/200000)⟩,
   ⟨areaIndex (3,4,7),true,(193091/1000000)⟩, ⟨areaIndex (1,2,8),true,(53977/250000)⟩, ⟨areaIndex (4,8,9),true,(17491/125000)⟩,
   ⟨areaIndex (1,7,9),true,(167483/1000000)⟩, ⟨areaIndex (2,3,4),false,(682353/1000000)⟩, ⟨areaIndex (2,4,5),true,(317647/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(348281/1000000)⟩, ⟨areaIndex (0,8,9),true,(87593/250000)⟩, ⟨areaIndex (0,4,7),true,(313711/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[350, 5, 27, 378, 344, 353],⟨areaIndex (0,8,9),false,(317951/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[349, 359, 363, 20, 394, 32, 25],⟨areaIndex (0,2,8),true,(241779/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 359],⟨areaIndex (0,3,4),true,(350537/500000)⟩⟩, .regular ⟨.polynomial 34,[15, 360],⟨areaIndex (1,3,4),true,(350537/500000)⟩⟩,
   .regular ⟨.polynomial 55,[2, 390, 373],⟨areaIndex (0,2,4),true,(427779/1000000)⟩⟩, .regular ⟨.polynomial 35,[359, 394, 8],⟨areaIndex (0,4,7),false,(2251/4000)⟩⟩,
   .regular ⟨.polynomial 36,[395, 8, 369],⟨areaIndex (0,3,5),true,(76711/200000)⟩⟩, .regular ⟨.polynomial 37,[11, 385, 376],⟨areaIndex (1,2,4),true,(100477/250000)⟩⟩,
   .regular ⟨.polynomial 59,[64, 14, 363],⟨areaIndex (1,8,9),true,(396349/1000000)⟩⟩, .regular ⟨.polynomial 56,[23, 379, 12],⟨areaIndex (2,3,4),true,(79569/200000)⟩⟩,
   .regular ⟨.polynomial 42,[407, 13, 399, 6, 364],⟨areaIndex (1,3,7),true,(22239/200000)⟩⟩, .regular ⟨.polynomial 5,[404, 375, 8, 383, 18],⟨areaIndex (0,3,9),true,(64609/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(64609/500000)⟩, ⟨areaIndex (1,3,7),true,(22239/200000)⟩, ⟨areaIndex (2,3,4),true,(79569/200000)⟩,
   ⟨areaIndex (1,8,9),true,(396349/1000000)⟩, ⟨areaIndex (1,2,4),true,(100477/250000)⟩, ⟨areaIndex (0,3,5),true,(76711/200000)⟩,
   ⟨areaIndex (0,4,7),false,(2251/4000)⟩, ⟨areaIndex (0,2,4),true,(427779/1000000)⟩, ⟨areaIndex (1,3,4),true,(350537/500000)⟩,
   ⟨areaIndex (0,3,4),true,(350537/500000)⟩, ⟨areaIndex (0,2,8),true,(241779/1000000)⟩, ⟨areaIndex (0,8,9),false,(317951/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[9, 369, 398, 15, 6],⟨areaIndex (3,4,8),true,(147769/1000000)⟩⟩, .regular ⟨.polynomial 46,[399, 30, 398, 370, 7],⟨areaIndex (4,8,9),true,(139933/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[371, 2, 369, 11, 0, 403, 14],⟨areaIndex (4,7,9),true,(152761/1000000)⟩⟩, .regular ⟨.polynomial 12,[404, 392, 376, 411, 3, 64, 366],⟨areaIndex (0,7,9),true,(129667/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[27, 378, 373, 9, 402, 379, 364],⟨areaIndex (0,7,8),true,(5109/40000)⟩⟩, .regular ⟨.polynomial 58,[410, 375, 7, 18, 12, 379, 371],⟨areaIndex (2,5,8),true,(131679/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 373, 382, 1, 6, 375, 371],⟨areaIndex (3,7,8),true,(101229/1000000)⟩⟩, .regular ⟨.polynomial 23,[405, 2, 376],⟨areaIndex (0,4,7),true,(12549/40000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 4, 375],⟨areaIndex (0,8,9),true,(43799/125000)⟩⟩, .regular ⟨.polynomial 28,[390, 3, 379],⟨areaIndex (2,4,5),true,(317679/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (2,3,4),false,(682321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[17, 380, 6, 409, 408, 8],⟨areaIndex (4,8,9),true,(27987/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(27987/200000)⟩, ⟨areaIndex (2,3,4),false,(682321/1000000)⟩, ⟨areaIndex (2,4,5),true,(317679/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(43799/125000)⟩, ⟨areaIndex (0,4,7),true,(12549/40000)⟩, ⟨areaIndex (3,7,8),true,(101229/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(131679/1000000)⟩, ⟨areaIndex (0,7,8),true,(5109/40000)⟩, ⟨areaIndex (0,7,9),true,(129667/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(152761/1000000)⟩, ⟨areaIndex (4,8,9),true,(139933/1000000)⟩, ⟨areaIndex (3,4,8),true,(147769/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[377, 0, 3, 410, 422, 16, 407],⟨areaIndex (1,2,8),true,(215979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[24, 380, 9, 8, 22, 12, 389],⟨areaIndex (3,4,7),true,(96549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[377, 0, 75, 15, 421, 19, 414],⟨areaIndex (0,5,7),true,(49393/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[377, 3, 18, 405, 371, 380],⟨areaIndex (0,8,9),false,(317947/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 385],⟨areaIndex (0,3,4),true,(701079/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 386],⟨areaIndex (1,3,4),true,(701079/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[384, 419, 4],⟨areaIndex (0,4,7),false,(562743/1000000)⟩⟩, .regular ⟨.polynomial 36,[420, 4, 394],⟨areaIndex (0,3,5),true,(95893/250000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 410, 401],⟨areaIndex (1,2,4),true,(401979/1000000)⟩⟩, .regular ⟨.polynomial 5,[426, 397, 4, 405, 10],⟨areaIndex (0,3,9),true,(16153/125000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 391, 420, 8, 3],⟨areaIndex (3,4,8),true,(147773/1000000)⟩⟩, .regular ⟨.polynomial 12,[424, 412, 396, 431, 1, 84, 386],⟨areaIndex (0,7,9),true,(129669/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(129669/1000000)⟩, ⟨areaIndex (3,4,8),true,(147773/1000000)⟩, ⟨areaIndex (0,3,9),true,(16153/125000)⟩,
   ⟨areaIndex (1,2,4),true,(401979/1000000)⟩, ⟨areaIndex (0,3,5),true,(95893/250000)⟩, ⟨areaIndex (0,4,7),false,(562743/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(701079/1000000)⟩, ⟨areaIndex (0,3,4),true,(701079/1000000)⟩, ⟨areaIndex (0,8,9),false,(317947/500000)⟩,
   ⟨areaIndex (0,5,7),true,(49393/250000)⟩, ⟨areaIndex (3,4,7),true,(96549/500000)⟩, ⟨areaIndex (1,2,8),true,(215979/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[16, 398, 393, 4, 422, 399, 384],⟨areaIndex (0,7,8),true,(12773/100000)⟩⟩, .regular ⟨.polynomial 23,[423, 0, 394],⟨areaIndex (0,4,7),true,(31373/100000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 400, 396],⟨areaIndex (3,4,5),true,(333773/1000000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (0,1,3),false,(298921/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[10],⟨areaIndex (0,1,4),false,(298921/1000000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,5),false,(666227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[14, 397, 6, 5, 13, 7, 406],⟨areaIndex (3,4,7),true,(193101/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(193101/1000000)⟩, ⟨areaIndex (2,3,5),false,(666227/1000000)⟩, ⟨areaIndex (0,1,4),false,(298921/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(298921/1000000)⟩, ⟨areaIndex (3,4,5),true,(333773/1000000)⟩, ⟨areaIndex (0,4,7),true,(31373/100000)⟩,
   ⟨areaIndex (0,7,8),true,(12773/100000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(298921/1000000)⟩, ⟨areaIndex (0,1,4),false,(298921/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(701079/1000000)⟩, ⟨areaIndex (0,3,5),true,(95893/250000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(31373/100000)⟩,
   ⟨areaIndex (1,2,4),true,(401979/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(701079/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(160933/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,3,5),false,(666227/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(333773/1000000)⟩, ⟨areaIndex (3,4,7),true,(193101/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmmmpmmStage0
