module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((271669/1000000),(88609/125000)), ((127689/1000000),(311323/1000000)), ((603929/1000000),(861133/1000000)), ((310671/500000),(787021/1000000)), ((603929/1000000),(861133/1000000)), ((310491/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((207547/500000),(724533/1000000)), ((152691/1000000),(691/1600)), ((75787/250000),(712583/1000000)), ((713529/1000000),(907/1000)), ((19581/25000),(1)), ((63357/500000),(136661/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(189329/500000)⟩, ⟨areaIndex (2,4,5),false,(861133/1000000)⟩, ⟨areaIndex (1,4,5),false,(861133/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(575993059477/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(3602519287/6250000000)⟩, ⟨areaIndex (1,2,4),false,(183361/250000)⟩,
   ⟨areaIndex (1,2,3),false,(144308957581/250000000000)⟩, ⟨areaIndex (0,3,4),false,(517153334783/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(861133/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(776168682817/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(172039317227/250000000000)⟩, ⟨areaIndex (0,1,4),false,(8763348929/12500000000)⟩,
   ⟨areaIndex (0,1,3),false,(733201581127/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(16247434849/31250000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(191385985743/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(15529985361/25000000000)⟩, ⟨areaIndex (2,3,4),true,(138867/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(2646409173/6250000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(15525699201/25000000000)⟩,
   ⟨areaIndex (1,3,4),true,(25596498399/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(482846665217/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(2168383993/15625000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(316318395697/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,5) true (189329/500000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (861133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (861133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (575993059477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (3602519287/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (183361/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (144308957581/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (517153334783/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (861133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (776168682817/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (172039317227/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (8763348929/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (733201581127/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (16247434849/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (191385985743/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (15529985361/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (138867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (2646409173/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (15525699201/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (25596498399/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (482846665217/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (2168383993/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (316318395697/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 0 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 0 1 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 0 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 8 0 2 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 0 1 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 4 0 3 5 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 5 1 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 1 3 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,2,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,3,5,7)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (1,2,4) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 4 1 2 5 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .six 1 8 2 3 4 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[49, 41, 31],⟨areaIndex (0,1,4),true,(40597/125000)⟩⟩, .regular ⟨.polynomial 1,[9, 42, 25],⟨areaIndex (0,2,8),false,(675133/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 26, 17],⟨areaIndex (2,5,8),false,(675133/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 22, 20],⟨areaIndex (4,5,8),false,(96329/500000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 47, 54, 50, 15],⟨areaIndex (0,2,5),true,(104399/1000000)⟩⟩, .regular ⟨.polynomial 5,[56, 35, 53, 39, 8],⟨areaIndex (0,1,7),true,(2403/25000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 28, 51, 30, 4],⟨areaIndex (2,4,7),true,(108409/1000000)⟩⟩, .regular ⟨.polynomial 7,[35, 29, 34, 30, 4],⟨areaIndex (2,3,7),true,(55967/500000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 26, 52, 41, 12],⟨areaIndex (0,3,9),true,(93041/500000)⟩⟩, .regular ⟨.polynomial 9,[44, 1, 43, 37, 15],⟨areaIndex (3,5,7),true,(55127/250000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 27, 45, 29, 10],⟨areaIndex (1,3,8),true,(215393/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 31, 54, 39, 12],⟨areaIndex (0,3,5),true,(6307/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(6307/62500)⟩, ⟨areaIndex (1,3,8),true,(215393/1000000)⟩, ⟨areaIndex (3,5,7),true,(55127/250000)⟩,
   ⟨areaIndex (0,3,9),true,(93041/500000)⟩, ⟨areaIndex (2,3,7),true,(55967/500000)⟩, ⟨areaIndex (2,4,7),true,(108409/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2403/25000)⟩, ⟨areaIndex (0,2,5),true,(104399/1000000)⟩, ⟨areaIndex (4,5,8),false,(96329/500000)⟩,
   ⟨areaIndex (2,5,8),false,(675133/1000000)⟩, ⟨areaIndex (0,2,8),false,(675133/1000000)⟩, ⟨areaIndex (0,1,4),true,(40597/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 27, 44, 29, 12],⟨areaIndex (1,5,8),true,(128261/500000)⟩⟩, .regular ⟨.polynomial 13,[41, 28, 38, 30, 13],⟨areaIndex (2,5,8),true,(161509/500000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 3, 36, 49, 0, 48, 20],⟨areaIndex (5,7,8),true,(467/2500)⟩⟩, .regular ⟨.polynomial 15,[44, 9, 59, 53, 61, 49, 24],⟨areaIndex (1,4,7),true,(133781/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 33, 47, 4, 57, 51, 16],⟨areaIndex (0,1,8),true,(257077/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 34, 31, 5, 58, 7, 17],⟨areaIndex (0,7,8),true,(29493/200000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 35, 61, 45, 13, 37, 19],⟨areaIndex (0,3,8),true,(53447/500000)⟩⟩, .regular ⟨.polynomial 19,[48, 4, 39, 41, 47, 33, 20],⟨areaIndex (3,7,8),true,(63671/500000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 59, 8, 50, 70, 36, 32],⟨areaIndex (5,7,9),true,(103367/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 62, 52],⟨areaIndex (0,1,4),true,(443077/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 63, 41],⟨areaIndex (0,3,4),true,(146447/500000)⟩⟩, .regular ⟨.polynomial 23,[61, 57, 15],⟨areaIndex (1,2,3),true,(148967/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(148967/500000)⟩, ⟨areaIndex (0,3,4),true,(146447/500000)⟩, ⟨areaIndex (0,1,4),true,(443077/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(103367/1000000)⟩, ⟨areaIndex (3,7,8),true,(63671/500000)⟩, ⟨areaIndex (0,3,8),true,(53447/500000)⟩,
   ⟨areaIndex (0,7,8),true,(29493/200000)⟩, ⟨areaIndex (0,1,8),true,(257077/1000000)⟩, ⟨areaIndex (1,4,7),true,(133781/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(467/2500)⟩, ⟨areaIndex (2,5,8),true,(161509/500000)⟩, ⟨areaIndex (1,5,8),true,(128261/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[62, 8, 17],⟨areaIndex (1,2,4),true,(33519/100000)⟩⟩, .regular ⟨.polynomial 25,[56, 12, 40],⟨areaIndex (1,4,5),true,(221261/500000)⟩⟩,
   .regular ⟨.polynomial 26,[49, 48, 11],⟨areaIndex (2,5,8),true,(233/625)⟩⟩, .regular ⟨.polynomial 27,[50, 48, 6],⟨areaIndex (2,5,9),true,(289367/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(353553/500000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (4,5,9),false,(710633/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(148967/500000)⟩⟩, .regular ⟨.polynomial 31,[51],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 32,[57],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[44, 64, 74, 16, 85, 41],⟨areaIndex (0,2,8),false,(62033/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[45, 65, 75, 17, 47, 39],⟨areaIndex (1,2,8),false,(37989/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[46, 66, 76, 18, 81, 10],⟨areaIndex (2,4,8),true,(68263/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(68263/500000)⟩, ⟨areaIndex (1,2,8),false,(37989/62500)⟩, ⟨areaIndex (0,2,8),false,(62033/100000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(148967/500000)⟩,
   ⟨areaIndex (4,5,9),false,(710633/1000000)⟩, ⟨areaIndex (0,1,3),false,(353553/500000)⟩, ⟨areaIndex (2,5,9),true,(289367/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(233/625)⟩, ⟨areaIndex (1,4,5),true,(221261/500000)⟩, ⟨areaIndex (1,2,4),true,(33519/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[47, 67, 77, 19, 31, 5, 37],⟨areaIndex (2,5,8),false,(115859/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[48, 68, 78, 20, 28, 70, 55],⟨areaIndex (3,8,9),true,(130021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[48, 68, 77, 32, 15, 74, 56],⟨areaIndex (3,4,7),true,(71019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[5, 61, 21, 84, 85, 3],⟨areaIndex (2,4,7),true,(3891/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[47, 59, 81, 21, 34, 74, 24],⟨areaIndex (1,7,8),true,(10199/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[47, 33, 75, 79, 15, 66, 61],⟨areaIndex (4,5,7),true,(37757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[48, 34, 76, 80, 73, 6, 61],⟨areaIndex (4,7,8),true,(25003/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[8, 65, 2, 81, 76, 69, 5],⟨areaIndex (3,7,9),true,(127123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[46, 59, 31, 75, 20, 73, 72],⟨areaIndex (2,3,8),true,(26017/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[46, 3, 68, 5, 14, 19],⟨areaIndex (1,5,7),true,(89211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 31, 68, 69, 74, 1],⟨areaIndex (2,3,7),true,(133141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[10, 32, 69, 70, 15, 64],⟨areaIndex (3,5,7),false,(118643/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(118643/250000)⟩, ⟨areaIndex (2,3,7),true,(133141/1000000)⟩, ⟨areaIndex (1,5,7),true,(89211/500000)⟩,
   ⟨areaIndex (2,3,8),true,(26017/125000)⟩, ⟨areaIndex (3,7,9),true,(127123/1000000)⟩, ⟨areaIndex (4,7,8),true,(25003/250000)⟩,
   ⟨areaIndex (4,5,7),true,(37757/100000)⟩, ⟨areaIndex (1,7,8),true,(10199/100000)⟩, ⟨areaIndex (2,4,7),true,(3891/31250)⟩,
   ⟨areaIndex (3,4,7),true,(71019/500000)⟩, ⟨areaIndex (3,8,9),true,(130021/1000000)⟩, ⟨areaIndex (2,5,8),false,(115859/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[11, 33, 70, 71, 49, 44],⟨areaIndex (4,5,7),false,(61557/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[49, 64, 66, 68, 84, 23],⟨areaIndex (1,5,8),true,(65303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[50, 65, 67, 69, 84, 34, 4],⟨areaIndex (1,7,8),true,(24799/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 36, 8, 66, 80, 79, 4],⟨areaIndex (2,3,8),true,(214173/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[74, 9],⟨areaIndex (0,2,4),true,(349931/500000)⟩⟩, .regular ⟨.polynomial 34,[75, 10],⟨areaIndex (2,4,5),true,(349931/500000)⟩⟩,
   .regular ⟨.polynomial 35,[92, 88, 7],⟨areaIndex (1,2,3),true,(319141/1000000)⟩⟩, .regular ⟨.polynomial 36,[93, 4, 77],⟨areaIndex (1,2,8),true,(61999/200000)⟩⟩,
   .regular ⟨.polynomial 37,[90, 86, 12],⟨areaIndex (1,3,9),true,(313123/1000000)⟩⟩, .regular ⟨.polynomial 38,[88, 7, 72],⟨areaIndex (1,4,5),true,(111803/250000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 4, 27, 87, 26],⟨areaIndex (1,2,4),true,(367167/1000000)⟩⟩, .regular ⟨.polynomial 40,[28, 81, 3, 82, 22],⟨areaIndex (1,2,7),true,(24399/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24399/250000)⟩, ⟨areaIndex (1,2,4),true,(367167/1000000)⟩, ⟨areaIndex (1,4,5),true,(111803/250000)⟩,
   ⟨areaIndex (1,3,9),true,(313123/1000000)⟩, ⟨areaIndex (1,2,8),true,(61999/200000)⟩, ⟨areaIndex (1,2,3),true,(319141/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(349931/500000)⟩, ⟨areaIndex (0,2,4),true,(349931/500000)⟩, ⟨areaIndex (2,3,8),true,(214173/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24799/200000)⟩, ⟨areaIndex (1,5,8),true,(65303/250000)⟩, ⟨areaIndex (4,5,7),false,(61557/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[89, 32, 86, 6, 28],⟨areaIndex (2,4,9),true,(73003/500000)⟩⟩, .regular ⟨.polynomial 7,[89, 83, 9, 84, 24],⟨areaIndex (2,3,7),true,(13411/100000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 84, 26, 85, 25],⟨areaIndex (2,4,7),true,(134273/1000000)⟩⟩, .regular ⟨.polynomial 43,[110, 81, 40, 89, 30],⟨areaIndex (0,3,9),true,(58941/250000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 81, 99, 12, 32],⟨areaIndex (1,3,8),true,(225641/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 96, 106, 6, 76],⟨areaIndex (2,4,8),true,(70773/500000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 84, 5, 86, 36],⟨areaIndex (2,3,4),true,(148913/1000000)⟩⟩, .regular ⟨.polynomial 47,[117, 13, 110, 36, 69],⟨areaIndex (0,2,5),true,(107759/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 85, 108, 96, 31],⟨areaIndex (0,3,5),true,(58513/500000)⟩⟩, .regular ⟨.polynomial 12,[104, 84, 11, 86, 69],⟨areaIndex (1,5,8),true,(65591/250000)⟩⟩,
   .regular ⟨.polynomial 14,[93, 5, 92, 105, 43, 104, 76],⟨areaIndex (5,7,8),true,(196471/1000000)⟩⟩, .regular ⟨.polynomial 49,[2, 5, 88, 18, 111, 4, 72],⟨areaIndex (0,3,8),true,(110901/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(110901/1000000)⟩, ⟨areaIndex (5,7,8),true,(196471/1000000)⟩, ⟨areaIndex (1,5,8),true,(65591/250000)⟩,
   ⟨areaIndex (0,3,5),true,(58513/500000)⟩, ⟨areaIndex (0,2,5),true,(107759/1000000)⟩, ⟨areaIndex (2,3,4),true,(148913/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70773/500000)⟩, ⟨areaIndex (1,3,8),true,(225641/1000000)⟩, ⟨areaIndex (0,3,9),true,(58941/250000)⟩,
   ⟨areaIndex (2,4,7),true,(134273/1000000)⟩, ⟨areaIndex (2,3,7),true,(13411/100000)⟩, ⟨areaIndex (2,4,9),true,(73003/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[108, 95, 33, 41, 106, 18, 40],⟨areaIndex (1,4,7),true,(181983/1000000)⟩⟩, .regular ⟨.polynomial 51,[107, 46, 53, 42, 8, 96, 41],⟨areaIndex (1,7,8),true,(32453/250000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 91, 105, 5, 115, 109, 74],⟨areaIndex (0,1,8),true,(29009/100000)⟩⟩, .regular ⟨.polynomial 20,[110, 114, 6, 105, 125, 31, 46],⟨areaIndex (5,7,9),true,(113789/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 117, 107],⟨areaIndex (0,1,4),true,(47609/100000)⟩⟩, .regular ⟨.polynomial 22,[5, 118, 96],⟨areaIndex (0,3,4),true,(296901/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 112, 16],⟨areaIndex (1,2,3),true,(162353/500000)⟩⟩, .regular ⟨.polynomial 24,[19, 6, 16],⟨areaIndex (1,2,4),true,(103463/250000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 6, 102],⟨areaIndex (1,2,8),true,(40051/125000)⟩⟩, .regular ⟨.polynomial 53,[116, 115, 33],⟨areaIndex (1,5,7),true,(47891/200000)⟩⟩,
   .regular ⟨.polynomial 26,[105, 104, 11],⟨areaIndex (2,5,8),true,(382471/1000000)⟩⟩, .regular ⟨.polynomial 27,[106, 104, 7],⟨areaIndex (2,5,9),true,(299789/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(299789/1000000)⟩, ⟨areaIndex (2,5,8),true,(382471/1000000)⟩, ⟨areaIndex (1,5,7),true,(47891/200000)⟩,
   ⟨areaIndex (1,2,8),true,(40051/125000)⟩, ⟨areaIndex (1,2,4),true,(103463/250000)⟩, ⟨areaIndex (1,2,3),true,(162353/500000)⟩,
   ⟨areaIndex (0,3,4),true,(296901/1000000)⟩, ⟨areaIndex (0,1,4),true,(47609/100000)⟩, ⟨areaIndex (5,7,9),true,(113789/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(29009/100000)⟩, ⟨areaIndex (1,7,8),true,(32453/250000)⟩, ⟨areaIndex (1,4,7),true,(181983/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[6],⟨areaIndex (0,1,3),false,(703099/1000000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (4,5,9),false,(700211/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(162353/500000)⟩⟩, .regular ⟨.polynomial 32,[20],⟨areaIndex (2,4,5),false,(851087/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[34],⟨areaIndex (2,3,4),false,(150069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[100, 120, 130, 14, 36, 9],⟨areaIndex (2,4,8),true,(147739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[101, 121, 131, 15, 22, 3, 2],⟨areaIndex (2,5,8),false,(567917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[102, 122, 132, 16, 27, 34, 109],⟨areaIndex (3,8,9),true,(70569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[98, 30, 126, 32, 123, 2, 111],⟨areaIndex (4,7,8),true,(101819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[58, 115, 19, 33, 36, 119, 1],⟨areaIndex (3,7,9),true,(134409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[96, 109, 24, 125, 15, 27, 122],⟨areaIndex (2,3,8),true,(218903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 24, 117, 118, 8, 14],⟨areaIndex (1,2,7),true,(105641/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(105641/1000000)⟩, ⟨areaIndex (2,3,8),true,(218903/1000000)⟩, ⟨areaIndex (3,7,9),true,(134409/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(101819/1000000)⟩, ⟨areaIndex (3,8,9),true,(70569/500000)⟩, ⟨areaIndex (2,5,8),false,(567917/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(147739/1000000)⟩, ⟨areaIndex (2,3,4),false,(150069/500000)⟩, ⟨areaIndex (2,4,5),false,(851087/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(162353/500000)⟩, ⟨areaIndex (4,5,9),false,(700211/1000000)⟩, ⟨areaIndex (0,1,3),false,(703099/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 25, 118, 119, 124, 1],⟨areaIndex (2,3,7),true,(34393/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 26, 119, 120, 43, 7],⟨areaIndex (2,4,7),true,(347/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 27, 120, 121, 31, 118, 117],⟨areaIndex (3,4,7),true,(142801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[8, 28, 121, 122, 67, 116],⟨areaIndex (3,5,7),false,(93927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 29, 122, 123, 12, 96],⟨areaIndex (4,5,7),false,(120779/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[101, 116, 118, 120, 135, 28, 19],⟨areaIndex (1,7,8),true,(18853/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 31, 9, 117, 35, 130, 5],⟨areaIndex (2,3,8),true,(222803/1000000)⟩⟩, .regular ⟨.polynomial 33,[125, 10],⟨areaIndex (0,2,4),true,(701669/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[126, 11],⟨areaIndex (2,4,5),true,(701669/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 139, 8],⟨areaIndex (1,2,3),true,(336213/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 33, 8],⟨areaIndex (1,2,4),true,(53303/125000)⟩⟩, .regular ⟨.polynomial 36,[11, 5, 129],⟨areaIndex (1,2,8),true,(69893/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(69893/200000)⟩, ⟨areaIndex (1,2,4),true,(53303/125000)⟩, ⟨areaIndex (1,2,3),true,(336213/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(701669/1000000)⟩, ⟨areaIndex (0,2,4),true,(701669/1000000)⟩, ⟨areaIndex (2,3,8),true,(222803/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(18853/125000)⟩, ⟨areaIndex (4,5,7),false,(120779/200000)⟩, ⟨areaIndex (3,5,7),false,(93927/200000)⟩,
   ⟨areaIndex (3,4,7),true,(142801/1000000)⟩, ⟨areaIndex (2,4,7),true,(347/2500)⟩, ⟨areaIndex (2,3,7),true,(34393/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[142, 138, 14],⟨areaIndex (1,3,9),true,(320409/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 131, 1, 132, 18],⟨areaIndex (1,2,7),true,(110399/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[43, 26, 136, 5, 78],⟨areaIndex (2,4,9),true,(152423/1000000)⟩⟩, .regular ⟨.polynomial 7,[139, 133, 8, 134, 20],⟨areaIndex (2,3,7),true,(13821/100000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 134, 22, 135, 21],⟨areaIndex (2,4,7),true,(27819/200000)⟩⟩, .regular ⟨.polynomial 43,[160, 131, 35, 139, 24],⟨areaIndex (0,3,9),true,(24161/100000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 134, 149, 47, 82],⟨areaIndex (1,3,4),true,(129183/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 132, 150, 12, 83],⟨areaIndex (1,3,8),true,(58819/250000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 147, 157, 9, 127],⟨areaIndex (2,4,8),true,(74823/500000)⟩⟩, .regular ⟨.polynomial 46,[12, 135, 6, 137, 31],⟨areaIndex (2,3,4),true,(76963/500000)⟩⟩,
   .regular ⟨.polynomial 47,[168, 13, 161, 31, 120],⟨areaIndex (0,2,5),true,(22169/200000)⟩⟩, .regular ⟨.polynomial 48,[0, 136, 159, 147, 28],⟨areaIndex (0,3,5),true,(29969/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(29969/250000)⟩, ⟨areaIndex (0,2,5),true,(22169/200000)⟩, ⟨areaIndex (2,3,4),true,(76963/500000)⟩,
   ⟨areaIndex (2,4,8),true,(74823/500000)⟩, ⟨areaIndex (1,3,8),true,(58819/250000)⟩, ⟨areaIndex (1,3,4),true,(129183/500000)⟩,
   ⟨areaIndex (0,3,9),true,(24161/100000)⟩, ⟨areaIndex (2,4,7),true,(27819/200000)⟩, ⟨areaIndex (2,3,7),true,(13821/100000)⟩,
   ⟨areaIndex (2,4,9),true,(152423/1000000)⟩, ⟨areaIndex (1,2,7),true,(110399/1000000)⟩, ⟨areaIndex (1,3,9),true,(320409/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 56,[33, 161, 37, 43, 12, 163, 128],⟨areaIndex (1,5,8),true,(284263/1000000)⟩⟩, .regular ⟨.polynomial 14,[144, 5, 143, 156, 38, 155, 127],⟨areaIndex (5,7,8),true,(99791/500000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 5, 139, 18, 162, 4, 34],⟨areaIndex (0,3,8),true,(11457/100000)⟩⟩, .regular ⟨.polynomial 50,[8, 146, 24, 36, 157, 18, 91],⟨areaIndex (1,4,7),true,(188143/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 141, 155, 4, 165, 159, 124],⟨areaIndex (0,1,8),true,(149449/500000)⟩⟩, .regular ⟨.polynomial 20,[160, 164, 5, 155, 175, 31, 40],⟨areaIndex (5,7,9),true,(115779/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 167, 157],⟨areaIndex (0,1,4),true,(242449/500000)⟩⟩, .regular ⟨.polynomial 22,[4, 168, 146],⟨areaIndex (0,3,4),true,(30057/100000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 162, 16],⟨areaIndex (1,2,3),true,(341609/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 5, 16],⟨areaIndex (1,2,4),true,(437637/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 28, 152],⟨areaIndex (1,2,8),true,(354223/1000000)⟩⟩, .regular ⟨.polynomial 53,[166, 165, 31],⟨areaIndex (1,5,7),true,(30549/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(30549/125000)⟩, ⟨areaIndex (1,2,8),true,(354223/1000000)⟩, ⟨areaIndex (1,2,4),true,(437637/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(341609/1000000)⟩, ⟨areaIndex (0,3,4),true,(30057/100000)⟩, ⟨areaIndex (0,1,4),true,(242449/500000)⟩,
   ⟨areaIndex (5,7,9),true,(115779/1000000)⟩, ⟨areaIndex (0,1,8),true,(149449/500000)⟩, ⟨areaIndex (1,4,7),true,(188143/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(11457/100000)⟩, ⟨areaIndex (5,7,8),true,(99791/500000)⟩, ⟨areaIndex (1,5,8),true,(284263/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[155, 154, 10],⟨areaIndex (2,5,8),true,(192791/500000)⟩⟩, .regular ⟨.polynomial 27,[156, 154, 7],⟨areaIndex (2,5,9),true,(301779/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (0,1,3),false,(69943/100000)⟩⟩, .regular ⟨.polynomial 57,[8],⟨areaIndex (1,3,4),false,(257551/500000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(698221/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (1,2,5),true,(341609/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (2,4,5),false,(423037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[150, 170, 180, 14, 35, 9],⟨areaIndex (2,4,8),true,(75567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[151, 171, 181, 15, 21, 2, 1],⟨areaIndex (2,5,8),false,(561583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[152, 172, 182, 16, 27, 32, 159],⟨areaIndex (3,8,9),true,(893/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[148, 30, 176, 32, 173, 2, 161],⟨areaIndex (4,7,8),true,(51183/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[108, 165, 41, 33, 34, 169, 1],⟨areaIndex (3,7,9),true,(68427/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(68427/500000)⟩, ⟨areaIndex (4,7,8),true,(51183/500000)⟩, ⟨areaIndex (3,8,9),true,(893/6250)⟩,
   ⟨areaIndex (2,5,8),false,(561583/1000000)⟩, ⟨areaIndex (2,4,8),true,(75567/500000)⟩, ⟨areaIndex (2,4,5),false,(423037/500000)⟩,
   ⟨areaIndex (1,2,5),true,(341609/1000000)⟩, ⟨areaIndex (4,5,9),false,(698221/1000000)⟩, ⟨areaIndex (1,3,4),false,(257551/500000)⟩,
   ⟨areaIndex (0,1,3),false,(69943/100000)⟩, ⟨areaIndex (2,5,9),true,(301779/1000000)⟩, ⟨areaIndex (2,5,8),true,(192791/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[146, 159, 23, 175, 15, 26, 172],⟨areaIndex (2,3,8),true,(224659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[4, 23, 167, 168, 7, 14],⟨areaIndex (1,2,7),true,(3601/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 24, 168, 169, 174, 1],⟨areaIndex (2,3,7),true,(35019/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 25, 169, 170, 42, 7],⟨areaIndex (2,4,7),true,(70613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 26, 170, 171, 30, 168, 167],⟨areaIndex (3,4,7),true,(72727/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[8, 27, 171, 172, 117, 166],⟨areaIndex (3,5,7),false,(466799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 28, 172, 173, 11, 146],⟨areaIndex (4,5,7),false,(298877/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[151, 166, 168, 170, 22, 21, 13],⟨areaIndex (1,2,8),true,(365193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[152, 167, 169, 171, 186, 28, 20],⟨areaIndex (1,7,8),true,(3071/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 31, 10, 168, 35, 181, 6],⟨areaIndex (2,3,8),true,(227093/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[176, 11],⟨areaIndex (0,2,4),true,(87777/125000)⟩⟩, .regular ⟨.polynomial 34,[177, 12],⟨areaIndex (2,4,5),true,(87777/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(87777/125000)⟩, ⟨areaIndex (0,2,4),true,(87777/125000)⟩, ⟨areaIndex (2,3,8),true,(227093/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(3071/20000)⟩, ⟨areaIndex (1,2,8),true,(365193/1000000)⟩, ⟨areaIndex (4,5,7),false,(298877/500000)⟩,
   ⟨areaIndex (3,5,7),false,(466799/1000000)⟩, ⟨areaIndex (3,4,7),true,(72727/500000)⟩, ⟨areaIndex (2,4,7),true,(70613/500000)⟩,
   ⟨areaIndex (2,3,7),true,(35019/250000)⟩, ⟨areaIndex (1,2,7),true,(3601/31250)⟩, ⟨areaIndex (2,3,8),true,(224659/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[10, 190, 9],⟨areaIndex (1,2,3),true,(87077/250000)⟩⟩, .regular ⟨.polynomial 54,[11, 33, 9],⟨areaIndex (1,2,4),true,(444601/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[192, 188, 14],⟨areaIndex (1,3,9),true,(161427/500000)⟩⟩, .regular ⟨.polynomial 40,[21, 181, 7, 182, 18],⟨areaIndex (1,2,7),true,(14631/125000)⟩⟩,
   .regular ⟨.polynomial 41,[42, 26, 186, 4, 128],⟨areaIndex (2,4,9),true,(155003/1000000)⟩⟩, .regular ⟨.polynomial 7,[189, 183, 7, 184, 20],⟨areaIndex (2,3,7),true,(439/3125)⟩⟩,
   .regular ⟨.polynomial 42,[6, 184, 22, 185, 21],⟨areaIndex (2,4,7),true,(141317/1000000)⟩⟩, .regular ⟨.polynomial 8,[214, 181, 35, 4, 27],⟨areaIndex (0,3,9),true,(491/2000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 184, 199, 46, 132],⟨areaIndex (1,3,4),true,(53473/200000)⟩⟩, .regular ⟨.polynomial 44,[8, 182, 200, 11, 133],⟨areaIndex (1,3,8),true,(60133/250000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 197, 207, 8, 177],⟨areaIndex (2,4,8),true,(15213/100000)⟩⟩, .regular ⟨.polynomial 46,[11, 185, 6, 187, 30],⟨areaIndex (2,3,4),true,(155469/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(155469/1000000)⟩, ⟨areaIndex (2,4,8),true,(15213/100000)⟩, ⟨areaIndex (1,3,8),true,(60133/250000)⟩,
   ⟨areaIndex (1,3,4),true,(53473/200000)⟩, ⟨areaIndex (0,3,9),true,(491/2000)⟩, ⟨areaIndex (2,4,7),true,(141317/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(439/3125)⟩, ⟨areaIndex (2,4,9),true,(155003/1000000)⟩, ⟨areaIndex (1,2,7),true,(14631/125000)⟩,
   ⟨areaIndex (1,3,9),true,(161427/500000)⟩, ⟨areaIndex (1,2,4),true,(444601/1000000)⟩, ⟨areaIndex (1,2,3),true,(87077/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[218, 12, 211, 30, 170],⟨areaIndex (0,2,5),true,(11273/100000)⟩⟩, .regular ⟨.polynomial 48,[0, 186, 209, 197, 28],⟨areaIndex (0,3,5),true,(121541/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[32, 211, 37, 43, 18, 213, 178],⟨areaIndex (1,5,8),true,(293451/1000000)⟩⟩, .regular ⟨.polynomial 14,[194, 5, 193, 206, 38, 205, 177],⟨areaIndex (5,7,8),true,(20093/100000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 1, 192, 20, 200, 203, 33],⟨areaIndex (1,3,8),true,(242629/1000000)⟩⟩, .regular ⟨.polynomial 49,[3, 6, 190, 18, 213, 5, 34],⟨areaIndex (0,3,8),true,(11613/100000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 197, 25, 36, 208, 18, 142],⟨areaIndex (1,4,7),true,(193979/1000000)⟩⟩, .regular ⟨.polynomial 16,[48, 192, 206, 5, 216, 210, 175],⟨areaIndex (0,1,8),true,(301471/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[211, 215, 6, 206, 226, 32, 41],⟨areaIndex (5,7,9),true,(29233/250000)⟩⟩, .regular ⟨.polynomial 21,[1, 218, 208],⟨areaIndex (0,1,4),true,(487471/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 219, 197],⟨areaIndex (0,3,4),true,(30213/100000)⟩⟩, .regular ⟨.polynomial 23,[19, 213, 17],⟨areaIndex (1,2,3),true,(5477/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(5477/15625)⟩, ⟨areaIndex (0,3,4),true,(30213/100000)⟩, ⟨areaIndex (0,1,4),true,(487471/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(29233/250000)⟩, ⟨areaIndex (0,1,8),true,(301471/1000000)⟩, ⟨areaIndex (1,4,7),true,(193979/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(11613/100000)⟩, ⟨areaIndex (1,3,8),true,(242629/1000000)⟩, ⟨areaIndex (5,7,8),true,(20093/100000)⟩,
   ⟨areaIndex (1,5,8),true,(293451/1000000)⟩, ⟨areaIndex (0,3,5),true,(121541/1000000)⟩, ⟨areaIndex (0,2,5),true,(11273/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[20, 5, 17],⟨areaIndex (1,2,4),true,(56543/125000)⟩⟩, .regular ⟨.polynomial 53,[216, 215, 31],⟨areaIndex (1,5,7),true,(61807/250000)⟩⟩,
   .regular ⟨.polynomial 26,[205, 204, 10],⟨areaIndex (2,5,8),true,(38693/100000)⟩⟩, .regular ⟨.polynomial 27,[206, 204, 6],⟨areaIndex (2,5,9),true,(75733/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(69787/100000)⟩⟩, .regular ⟨.polynomial 57,[7],⟨areaIndex (1,3,4),false,(512529/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(174267/250000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(5477/15625)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (2,4,5),false,(844531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[200, 220, 230, 13, 34, 8],⟨areaIndex (2,4,8),true,(153157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[201, 221, 231, 14, 21, 2, 1],⟨areaIndex (2,5,8),false,(69877/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[202, 222, 232, 15, 27, 32, 209],⟨areaIndex (3,8,9),true,(143721/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(143721/1000000)⟩, ⟨areaIndex (2,5,8),false,(69877/125000)⟩, ⟨areaIndex (2,4,8),true,(153157/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(844531/1000000)⟩, ⟨areaIndex (1,2,5),true,(5477/15625)⟩, ⟨areaIndex (4,5,9),false,(174267/250000)⟩,
   ⟨areaIndex (1,3,4),false,(512529/1000000)⟩, ⟨areaIndex (0,1,3),false,(69787/100000)⟩, ⟨areaIndex (2,5,9),true,(75733/250000)⟩,
   ⟨areaIndex (2,5,8),true,(38693/100000)⟩, ⟨areaIndex (1,5,7),true,(61807/250000)⟩, ⟨areaIndex (1,2,4),true,(56543/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[198, 30, 226, 32, 223, 2, 211],⟨areaIndex (4,7,8),true,(25673/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[158, 215, 40, 33, 34, 219, 1],⟨areaIndex (3,7,9),true,(8621/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 22, 216, 217, 6, 42],⟨areaIndex (1,2,7),true,(11907/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 23, 217, 218, 223, 41],⟨areaIndex (2,3,7),true,(1129/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 24, 218, 219, 40, 6],⟨areaIndex (2,4,7),true,(142303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 25, 219, 220, 29, 217, 216],⟨areaIndex (3,4,7),true,(146397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[7, 26, 220, 221, 166, 215],⟨areaIndex (3,5,7),false,(14551/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[8, 27, 221, 222, 10, 195],⟨areaIndex (4,5,7),false,(9306/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[200, 215, 217, 219, 20, 19, 12],⟨areaIndex (1,2,8),true,(187767/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[201, 216, 218, 220, 235, 26, 19],⟨areaIndex (1,7,8),true,(155679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 30, 9, 217, 34, 230, 6],⟨areaIndex (2,3,8),true,(228739/1000000)⟩⟩, .regular ⟨.polynomial 33,[225, 10],⟨areaIndex (0,2,4),true,(351271/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(351271/500000)⟩, ⟨areaIndex (2,3,8),true,(228739/1000000)⟩, ⟨areaIndex (1,7,8),true,(155679/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(187767/500000)⟩, ⟨areaIndex (4,5,7),false,(9306/15625)⟩, ⟨areaIndex (3,5,7),false,(14551/31250)⟩,
   ⟨areaIndex (3,4,7),true,(146397/1000000)⟩, ⟨areaIndex (2,4,7),true,(142303/1000000)⟩, ⟨areaIndex (2,3,7),true,(1129/8000)⟩,
   ⟨areaIndex (1,2,7),true,(11907/100000)⟩, ⟨areaIndex (3,7,9),true,(8621/62500)⟩, ⟨areaIndex (4,7,8),true,(25673/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[226, 11],⟨areaIndex (2,4,5),true,(351271/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 239, 9],⟨areaIndex (1,2,3),true,(70639/200000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 31, 9],⟨areaIndex (1,2,4),true,(56919/125000)⟩⟩, .regular ⟨.polynomial 37,[241, 237, 13],⟨areaIndex (1,3,9),true,(10123/31250)⟩⟩,
   .regular ⟨.polynomial 40,[20, 230, 7, 231, 17],⟨areaIndex (1,2,7),true,(12079/100000)⟩⟩, .regular ⟨.polynomial 41,[41, 25, 235, 4, 177],⟨areaIndex (2,4,9),true,(7797/50000)⟩⟩,
   .regular ⟨.polynomial 7,[238, 232, 7, 233, 19],⟨areaIndex (2,3,7),true,(70699/500000)⟩⟩, .regular ⟨.polynomial 42,[6, 233, 21, 234, 20],⟨areaIndex (2,4,7),true,(142357/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[263, 230, 33, 4, 26],⟨areaIndex (0,3,9),true,(248353/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 233, 248, 45, 181],⟨areaIndex (1,3,4),true,(54117/200000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 245, 255, 7, 225],⟨areaIndex (2,4,8),true,(96/625)⟩⟩, .regular ⟨.polynomial 46,[10, 233, 5, 235, 28],⟨areaIndex (2,3,4),true,(9759/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(9759/62500)⟩, ⟨areaIndex (2,4,8),true,(96/625)⟩, ⟨areaIndex (1,3,4),true,(54117/200000)⟩,
   ⟨areaIndex (0,3,9),true,(248353/1000000)⟩, ⟨areaIndex (2,4,7),true,(142357/1000000)⟩, ⟨areaIndex (2,3,7),true,(70699/500000)⟩,
   ⟨areaIndex (2,4,9),true,(7797/50000)⟩, ⟨areaIndex (1,2,7),true,(12079/100000)⟩, ⟨areaIndex (1,3,9),true,(10123/31250)⟩,
   ⟨areaIndex (1,2,4),true,(56919/125000)⟩, ⟨areaIndex (1,2,3),true,(70639/200000)⟩, ⟨areaIndex (2,4,5),true,(351271/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[266, 11, 259, 28, 218],⟨areaIndex (0,2,5),true,(1777/15625)⟩⟩, .regular ⟨.polynomial 48,[0, 234, 257, 245, 26],⟨areaIndex (0,3,5),true,(24453/200000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 259, 35, 40, 17, 261, 226],⟨areaIndex (1,5,8),true,(148723/500000)⟩⟩, .regular ⟨.polynomial 14,[242, 46, 241, 254, 36, 253, 225],⟨areaIndex (5,7,8),true,(40297/200000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 1, 240, 19, 248, 251, 31],⟨areaIndex (1,3,8),true,(123731/500000)⟩⟩, .regular ⟨.polynomial 49,[3, 6, 238, 17, 261, 5, 32],⟨areaIndex (0,3,8),true,(23359/200000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 245, 24, 34, 256, 17, 190],⟨areaIndex (1,4,7),true,(98347/500000)⟩⟩, .regular ⟨.polynomial 16,[45, 240, 254, 5, 264, 258, 223],⟨areaIndex (0,1,8),true,(7557/25000)⟩⟩,
   .regular ⟨.polynomial 20,[259, 263, 6, 254, 274, 30, 39],⟨areaIndex (5,7,9),true,(58717/500000)⟩⟩, .regular ⟨.polynomial 21,[1, 266, 256],⟨areaIndex (0,1,4),true,(12207/25000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 267, 245],⟨areaIndex (0,3,4),true,(60559/200000)⟩⟩, .regular ⟨.polynomial 23,[18, 261, 16],⟨areaIndex (1,2,3),true,(88797/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(88797/250000)⟩, ⟨areaIndex (0,3,4),true,(60559/200000)⟩, ⟨areaIndex (0,1,4),true,(12207/25000)⟩,
   ⟨areaIndex (5,7,9),true,(58717/500000)⟩, ⟨areaIndex (0,1,8),true,(7557/25000)⟩, ⟨areaIndex (1,4,7),true,(98347/500000)⟩,
   ⟨areaIndex (0,3,8),true,(23359/200000)⟩, ⟨areaIndex (1,3,8),true,(123731/500000)⟩, ⟨areaIndex (5,7,8),true,(40297/200000)⟩,
   ⟨areaIndex (1,5,8),true,(148723/500000)⟩, ⟨areaIndex (0,3,5),true,(24453/200000)⟩, ⟨areaIndex (0,2,5),true,(1777/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[19, 5, 16],⟨areaIndex (1,2,4),true,(459841/1000000)⟩⟩, .regular ⟨.polynomial 53,[264, 263, 30],⟨areaIndex (1,5,7),true,(49679/200000)⟩⟩,
   .regular ⟨.polynomial 26,[253, 252, 10],⟨areaIndex (2,5,8),true,(77497/200000)⟩⟩, .regular ⟨.polynomial 27,[254, 252, 6],⟨areaIndex (2,5,9),true,(151717/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(139441/200000)⟩⟩, .regular ⟨.polynomial 57,[7],⟨areaIndex (1,3,4),false,(12793/25000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(348283/500000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(88797/250000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (2,4,5),false,(52741/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[248, 268, 278, 13, 33, 8],⟨areaIndex (2,4,8),true,(30839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[249, 269, 279, 14, 21, 2, 1],⟨areaIndex (2,5,8),false,(55777/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[250, 270, 280, 15, 26, 31, 257],⟨areaIndex (3,8,9),true,(144243/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(144243/1000000)⟩, ⟨areaIndex (2,5,8),false,(55777/100000)⟩, ⟨areaIndex (2,4,8),true,(30839/200000)⟩,
   ⟨areaIndex (2,4,5),false,(52741/62500)⟩, ⟨areaIndex (1,2,5),true,(88797/250000)⟩, ⟨areaIndex (4,5,9),false,(348283/500000)⟩,
   ⟨areaIndex (1,3,4),false,(12793/25000)⟩, ⟨areaIndex (0,1,3),false,(139441/200000)⟩, ⟨areaIndex (2,5,9),true,(151717/500000)⟩,
   ⟨areaIndex (2,5,8),true,(77497/200000)⟩, ⟨areaIndex (1,5,7),true,(49679/200000)⟩, ⟨areaIndex (1,2,4),true,(459841/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[246, 29, 274, 31, 271, 2, 259],⟨areaIndex (4,7,8),true,(102859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[206, 263, 39, 32, 33, 267, 1],⟨areaIndex (3,7,9),true,(138517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 22, 264, 265, 6, 41],⟨areaIndex (1,2,7),true,(121837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 23, 265, 266, 271, 40],⟨areaIndex (2,3,7),true,(70857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 24, 266, 267, 39, 6],⟨areaIndex (2,4,7),true,(2232/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 25, 267, 268, 29, 265, 264],⟨areaIndex (3,4,7),true,(73411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[7, 26, 268, 269, 214, 263],⟨areaIndex (3,5,7),false,(232531/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[8, 27, 269, 270, 10, 243],⟨areaIndex (4,5,7),false,(297289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[248, 263, 265, 267, 20, 19, 12],⟨areaIndex (1,2,8),true,(380891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[249, 264, 266, 268, 283, 26, 19],⟨areaIndex (1,7,8),true,(156633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 30, 9, 265, 34, 278, 6],⟨areaIndex (2,3,8),true,(14347/62500)⟩⟩, .regular ⟨.polynomial 33,[273, 10],⟨areaIndex (0,2,4),true,(702709/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(702709/1000000)⟩, ⟨areaIndex (2,3,8),true,(14347/62500)⟩, ⟨areaIndex (1,7,8),true,(156633/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(380891/1000000)⟩, ⟨areaIndex (4,5,7),false,(297289/500000)⟩, ⟨areaIndex (3,5,7),false,(232531/500000)⟩,
   ⟨areaIndex (3,4,7),true,(73411/500000)⟩, ⟨areaIndex (2,4,7),true,(2232/15625)⟩, ⟨areaIndex (2,3,7),true,(70857/500000)⟩,
   ⟨areaIndex (1,2,7),true,(121837/1000000)⟩, ⟨areaIndex (3,7,9),true,(138517/1000000)⟩, ⟨areaIndex (4,7,8),true,(102859/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[274, 11],⟨areaIndex (2,4,5),true,(702709/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 287, 9],⟨areaIndex (1,2,3),true,(356551/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 31, 9],⟨areaIndex (1,2,4),true,(461379/1000000)⟩⟩, .regular ⟨.polynomial 37,[289, 285, 13],⟨areaIndex (1,3,9),true,(324517/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 278, 7, 279, 17],⟨areaIndex (1,2,7),true,(12273/100000)⟩⟩, .regular ⟨.polynomial 41,[41, 25, 283, 4, 225],⟨areaIndex (2,4,9),true,(78177/500000)⟩⟩,
   .regular ⟨.polynomial 7,[286, 280, 7, 281, 19],⟨areaIndex (2,3,7),true,(2837/20000)⟩⟩, .regular ⟨.polynomial 42,[6, 281, 21, 282, 20],⟨areaIndex (2,4,7),true,(35719/250000)⟩⟩,
   .regular ⟨.polynomial 8,[311, 278, 33, 4, 26],⟨areaIndex (0,3,9),true,(24951/100000)⟩⟩, .regular ⟨.polynomial 55,[7, 281, 296, 45, 229],⟨areaIndex (1,3,4),true,(54493/200000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 293, 303, 7, 273],⟨areaIndex (2,4,8),true,(154421/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 281, 5, 283, 28],⟨areaIndex (2,3,4),true,(31289/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(31289/200000)⟩, ⟨areaIndex (2,4,8),true,(154421/1000000)⟩, ⟨areaIndex (1,3,4),true,(54493/200000)⟩,
   ⟨areaIndex (0,3,9),true,(24951/100000)⟩, ⟨areaIndex (2,4,7),true,(35719/250000)⟩, ⟨areaIndex (2,3,7),true,(2837/20000)⟩,
   ⟨areaIndex (2,4,9),true,(78177/500000)⟩, ⟨areaIndex (1,2,7),true,(12273/100000)⟩, ⟨areaIndex (1,3,9),true,(324517/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(461379/1000000)⟩, ⟨areaIndex (1,2,3),true,(356551/1000000)⟩, ⟨areaIndex (2,4,5),true,(702709/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 47,[314, 11, 307, 28, 266],⟨areaIndex (0,2,5),true,(114249/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 282, 305, 293, 26],⟨areaIndex (0,3,5),true,(981/8000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 307, 35, 40, 17, 309, 274],⟨areaIndex (1,5,8),true,(149603/500000)⟩⟩, .regular ⟨.polynomial 14,[290, 46, 289, 302, 36, 301, 273],⟨areaIndex (5,7,8),true,(202353/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 1, 288, 19, 296, 299, 31],⟨areaIndex (1,3,8),true,(31233/125000)⟩⟩, .regular ⟨.polynomial 49,[3, 6, 286, 17, 309, 5, 32],⟨areaIndex (0,3,8),true,(937/8000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 293, 24, 34, 304, 17, 238],⟨areaIndex (1,4,7),true,(99057/500000)⟩⟩, .regular ⟨.polynomial 16,[45, 288, 302, 5, 312, 306, 271],⟨areaIndex (0,1,8),true,(302567/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[307, 311, 6, 302, 322, 30, 39],⟨areaIndex (5,7,9),true,(14709/125000)⟩⟩, .regular ⟨.polynomial 21,[1, 314, 304],⟨areaIndex (0,1,4),true,(488567/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 315, 293],⟨areaIndex (0,3,4),true,(97/320)⟩⟩, .regular ⟨.polynomial 23,[18, 309, 16],⟨areaIndex (1,2,3),true,(17879/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(17879/50000)⟩, ⟨areaIndex (0,3,4),true,(97/320)⟩, ⟨areaIndex (0,1,4),true,(488567/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(14709/125000)⟩, ⟨areaIndex (0,1,8),true,(302567/1000000)⟩, ⟨areaIndex (1,4,7),true,(99057/500000)⟩,
   ⟨areaIndex (0,3,8),true,(937/8000)⟩, ⟨areaIndex (1,3,8),true,(31233/125000)⟩, ⟨areaIndex (5,7,8),true,(202353/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(149603/500000)⟩, ⟨areaIndex (0,3,5),true,(981/8000)⟩, ⟨areaIndex (0,2,5),true,(114249/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[19, 5, 16],⟨areaIndex (1,2,4),true,(11593/25000)⟩⟩, .regular ⟨.polynomial 53,[312, 311, 30],⟨areaIndex (1,5,7),true,(49793/200000)⟩⟩,
   .regular ⟨.polynomial 26,[301, 300, 10],⟨areaIndex (2,5,8),true,(388353/1000000)⟩⟩, .regular ⟨.polynomial 27,[302, 300, 6],⟨areaIndex (2,5,9),true,(37959/125000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(223/320)⟩⟩, .regular ⟨.polynomial 57,[7],⟨areaIndex (1,3,4),false,(511433/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(87041/125000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(17879/50000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (2,4,5),false,(168711/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[296, 316, 326, 13, 33, 8],⟨areaIndex (2,4,8),true,(38683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[297, 317, 327, 14, 21, 2, 1],⟨areaIndex (2,5,8),false,(278581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[298, 318, 328, 15, 26, 31, 305],⟨areaIndex (3,8,9),true,(144473/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(144473/1000000)⟩, ⟨areaIndex (2,5,8),false,(278581/500000)⟩, ⟨areaIndex (2,4,8),true,(38683/250000)⟩,
   ⟨areaIndex (2,4,5),false,(168711/200000)⟩, ⟨areaIndex (1,2,5),true,(17879/50000)⟩, ⟨areaIndex (4,5,9),false,(87041/125000)⟩,
   ⟨areaIndex (1,3,4),false,(511433/1000000)⟩, ⟨areaIndex (0,1,3),false,(223/320)⟩, ⟨areaIndex (2,5,9),true,(37959/125000)⟩,
   ⟨areaIndex (2,5,8),true,(388353/1000000)⟩, ⟨areaIndex (1,5,7),true,(49793/200000)⟩, ⟨areaIndex (1,2,4),true,(11593/25000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[294, 29, 322, 31, 319, 2, 307],⟨areaIndex (4,7,8),true,(20589/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[254, 311, 39, 32, 33, 315, 1],⟨areaIndex (3,7,9),true,(2169/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 22, 312, 313, 6, 41],⟨areaIndex (1,2,7),true,(123263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 23, 313, 314, 319, 40],⟨areaIndex (2,3,7),true,(28401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 24, 314, 315, 39, 6],⟨areaIndex (2,4,7),true,(143121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 25, 315, 316, 29, 313, 312],⟨areaIndex (3,4,7),true,(9193/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[7, 26, 316, 317, 262, 311],⟨areaIndex (3,5,7),false,(232391/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[8, 27, 317, 318, 10, 291],⟨areaIndex (4,5,7),false,(297053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[296, 311, 313, 315, 20, 19, 12],⟨areaIndex (1,2,8),true,(11989/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[297, 312, 314, 316, 331, 26, 19],⟨areaIndex (1,7,8),true,(78561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 30, 9, 313, 34, 326, 6],⟨areaIndex (2,3,8),true,(57489/250000)⟩⟩, .regular ⟨.polynomial 33,[321, 10],⟨areaIndex (0,2,4),true,(140559/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(140559/200000)⟩, ⟨areaIndex (2,3,8),true,(57489/250000)⟩, ⟨areaIndex (1,7,8),true,(78561/500000)⟩,
   ⟨areaIndex (1,2,8),true,(11989/31250)⟩, ⟨areaIndex (4,5,7),false,(297053/500000)⟩, ⟨areaIndex (3,5,7),false,(232391/500000)⟩,
   ⟨areaIndex (3,4,7),true,(9193/62500)⟩, ⟨areaIndex (2,4,7),true,(143121/1000000)⟩, ⟨areaIndex (2,3,7),true,(28401/200000)⟩,
   ⟨areaIndex (1,2,7),true,(123263/1000000)⟩, ⟨areaIndex (3,7,9),true,(2169/15625)⟩, ⟨areaIndex (4,7,8),true,(20589/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 34,[322, 11],⟨areaIndex (2,4,5),true,(140559/200000)⟩⟩, .regular ⟨.polynomial 35,[10, 335, 9],⟨areaIndex (1,2,3),true,(89567/250000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 31, 9],⟨areaIndex (1,2,4),true,(232249/500000)⟩⟩, .regular ⟨.polynomial 37,[337, 333, 13],⟨areaIndex (1,3,9),true,(20301/62500)⟩⟩,
   .regular ⟨.polynomial 40,[20, 326, 7, 327, 17],⟨areaIndex (1,2,7),true,(123723/1000000)⟩⟩, .regular ⟨.polynomial 41,[41, 25, 331, 4, 273],⟨areaIndex (2,4,9),true,(156543/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[334, 328, 7, 329, 19],⟨areaIndex (2,3,7),true,(17759/125000)⟩⟩, .regular ⟨.polynomial 42,[6, 329, 21, 330, 20],⟨areaIndex (2,4,7),true,(4473/31250)⟩⟩,
   .regular ⟨.polynomial 8,[359, 326, 33, 4, 26],⟨areaIndex (0,3,9),true,(250037/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 329, 344, 45, 277],⟨areaIndex (1,3,4),true,(273389/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 341, 351, 7, 321],⟨areaIndex (2,4,8),true,(77423/500000)⟩⟩, .regular ⟨.polynomial 46,[10, 329, 5, 331, 28],⟨areaIndex (2,3,4),true,(78293/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(78293/500000)⟩, ⟨areaIndex (2,4,8),true,(77423/500000)⟩, ⟨areaIndex (1,3,4),true,(273389/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(250037/1000000)⟩, ⟨areaIndex (2,4,7),true,(4473/31250)⟩, ⟨areaIndex (2,3,7),true,(17759/125000)⟩,
   ⟨areaIndex (2,4,9),true,(156543/1000000)⟩, ⟨areaIndex (1,2,7),true,(123723/1000000)⟩, ⟨areaIndex (1,3,9),true,(20301/62500)⟩,
   ⟨areaIndex (1,2,4),true,(232249/500000)⟩, ⟨areaIndex (1,2,3),true,(89567/250000)⟩, ⟨areaIndex (2,4,5),true,(140559/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[362, 11, 355, 28, 314],⟨areaIndex (0,2,5),true,(114517/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 330, 353, 341, 26],⟨areaIndex (0,3,5),true,(122803/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 355, 35, 40, 17, 357, 322],⟨areaIndex (1,5,8),true,(9387/31250)⟩⟩, .regular ⟨.polynomial 14,[338, 46, 337, 350, 36, 349, 321],⟨areaIndex (5,7,8),true,(634/3125)⟩⟩,
   .regular ⟨.polynomial 58,[4, 1, 336, 19, 344, 347, 31],⟨areaIndex (1,3,8),true,(251133/1000000)⟩⟩, .regular ⟨.polynomial 49,[3, 6, 334, 17, 357, 5, 32],⟨areaIndex (0,3,8),true,(58643/500000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 341, 24, 34, 352, 17, 286],⟨areaIndex (1,4,7),true,(198863/1000000)⟩⟩, .regular ⟨.polynomial 16,[45, 336, 350, 5, 360, 354, 319],⟨areaIndex (0,1,8),true,(151341/500000)⟩⟩,
   .regular ⟨.polynomial 20,[355, 359, 6, 350, 370, 30, 39],⟨areaIndex (5,7,9),true,(117791/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 362, 352],⟨areaIndex (0,1,4),true,(244341/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 363, 341],⟨areaIndex (0,3,4),true,(151643/500000)⟩⟩, .regular ⟨.polynomial 23,[18, 357, 16],⟨areaIndex (1,2,3),true,(71759/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(71759/200000)⟩, ⟨areaIndex (0,3,4),true,(151643/500000)⟩, ⟨areaIndex (0,1,4),true,(244341/500000)⟩,
   ⟨areaIndex (5,7,9),true,(117791/1000000)⟩, ⟨areaIndex (0,1,8),true,(151341/500000)⟩, ⟨areaIndex (1,4,7),true,(198863/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(58643/500000)⟩, ⟨areaIndex (1,3,8),true,(251133/1000000)⟩, ⟨areaIndex (5,7,8),true,(634/3125)⟩,
   ⟨areaIndex (1,5,8),true,(9387/31250)⟩, ⟨areaIndex (0,3,5),true,(122803/1000000)⟩, ⟨areaIndex (0,2,5),true,(114517/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 24,[19, 5, 16],⟨areaIndex (1,2,4),true,(232861/500000)⟩⟩, .regular ⟨.polynomial 53,[360, 359, 30],⟨areaIndex (1,5,7),true,(49849/200000)⟩⟩,
   .regular ⟨.polynomial 26,[349, 348, 10],⟨areaIndex (2,5,8),true,(4861/12500)⟩⟩, .regular ⟨.polynomial 27,[350, 348, 6],⟨areaIndex (2,5,9),true,(303791/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(348357/500000)⟩⟩, .regular ⟨.polynomial 57,[7],⟨areaIndex (1,3,4),false,(255659/500000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(696209/1000000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(71759/200000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (2,4,5),false,(421707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[344, 364, 374, 13, 33, 8],⟨areaIndex (2,4,8),true,(155009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[345, 365, 375, 14, 21, 2, 1],⟨areaIndex (2,5,8),false,(278431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[346, 366, 376, 15, 26, 31, 353],⟨areaIndex (3,8,9),true,(144583/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(144583/1000000)⟩, ⟨areaIndex (2,5,8),false,(278431/500000)⟩, ⟨areaIndex (2,4,8),true,(155009/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(421707/500000)⟩, ⟨areaIndex (1,2,5),true,(71759/200000)⟩, ⟨areaIndex (4,5,9),false,(696209/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(255659/500000)⟩, ⟨areaIndex (0,1,3),false,(348357/500000)⟩, ⟨areaIndex (2,5,9),true,(303791/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(4861/12500)⟩, ⟨areaIndex (1,5,7),true,(49849/200000)⟩, ⟨areaIndex (1,2,4),true,(232861/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[342, 29, 370, 31, 367, 2, 355],⟨areaIndex (4,7,8),true,(10299/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[302, 359, 39, 32, 33, 363, 1],⟨areaIndex (3,7,9),true,(17371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 22, 360, 361, 6, 41],⟨areaIndex (1,2,7),true,(123993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 23, 361, 362, 367, 40],⟨areaIndex (2,3,7),true,(142149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 24, 362, 363, 39, 6],⟨areaIndex (2,4,7),true,(143259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 25, 363, 364, 29, 361, 360],⟨areaIndex (3,4,7),true,(147229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[7, 26, 364, 365, 310, 359],⟨areaIndex (3,5,7),false,(116161/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[8, 27, 365, 366, 10, 339],⟨areaIndex (4,5,7),false,(593877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[344, 359, 361, 363, 20, 19, 12],⟨areaIndex (1,2,8),true,(12033/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[345, 360, 362, 364, 379, 26, 19],⟨areaIndex (1,7,8),true,(78687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 30, 9, 361, 34, 374, 6],⟨areaIndex (2,3,8),true,(230157/1000000)⟩⟩, .regular ⟨.polynomial 33,[369, 10],⟨areaIndex (0,2,4),true,(17571/25000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(17571/25000)⟩, ⟨areaIndex (2,3,8),true,(230157/1000000)⟩, ⟨areaIndex (1,7,8),true,(78687/500000)⟩,
   ⟨areaIndex (1,2,8),true,(12033/31250)⟩, ⟨areaIndex (4,5,7),false,(593877/1000000)⟩, ⟨areaIndex (3,5,7),false,(116161/250000)⟩,
   ⟨areaIndex (3,4,7),true,(147229/1000000)⟩, ⟨areaIndex (2,4,7),true,(143259/1000000)⟩, ⟨areaIndex (2,3,7),true,(142149/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(123993/1000000)⟩, ⟨areaIndex (3,7,9),true,(17371/125000)⟩, ⟨areaIndex (4,7,8),true,(10299/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 34,[370, 11],⟨areaIndex (2,4,5),true,(17571/25000)⟩⟩, .regular ⟨.polynomial 35,[10, 383, 9],⟨areaIndex (1,2,3),true,(179571/500000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 31, 9],⟨areaIndex (1,2,4),true,(93223/200000)⟩⟩, .regular ⟨.polynomial 37,[385, 381, 13],⟨areaIndex (1,3,9),true,(40621/125000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 374, 7, 375, 17],⟨areaIndex (1,2,7),true,(31057/250000)⟩⟩, .regular ⟨.polynomial 41,[41, 25, 379, 4, 321],⟨areaIndex (2,4,9),true,(78317/500000)⟩⟩,
   .regular ⟨.polynomial 7,[382, 376, 7, 377, 19],⟨areaIndex (2,3,7),true,(71091/500000)⟩⟩, .regular ⟨.polynomial 42,[6, 377, 21, 378, 20],⟨areaIndex (2,4,7),true,(143267/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[407, 374, 33, 4, 26],⟨areaIndex (0,3,9),true,(125143/500000)⟩⟩, .regular ⟨.polynomial 55,[7, 377, 392, 45, 325],⟨areaIndex (1,3,4),true,(34231/125000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 389, 399, 7, 369],⟨areaIndex (2,4,8),true,(155067/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 377, 5, 379, 28],⟨areaIndex (2,3,4),true,(31331/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(31331/200000)⟩, ⟨areaIndex (2,4,8),true,(155067/1000000)⟩, ⟨areaIndex (1,3,4),true,(34231/125000)⟩,
   ⟨areaIndex (0,3,9),true,(125143/500000)⟩, ⟨areaIndex (2,4,7),true,(143267/1000000)⟩, ⟨areaIndex (2,3,7),true,(71091/500000)⟩,
   ⟨areaIndex (2,4,9),true,(78317/500000)⟩, ⟨areaIndex (1,2,7),true,(31057/250000)⟩, ⟨areaIndex (1,3,9),true,(40621/125000)⟩,
   ⟨areaIndex (1,2,4),true,(93223/200000)⟩, ⟨areaIndex (1,2,3),true,(179571/500000)⟩, ⟨areaIndex (2,4,5),true,(17571/25000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[410, 11, 403, 28, 362],⟨areaIndex (0,2,5),true,(114653/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 378, 401, 389, 26],⟨areaIndex (0,3,5),true,(30723/250000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 403, 35, 40, 17, 405, 370],⟨areaIndex (1,5,8),true,(150509/500000)⟩⟩, .regular ⟨.polynomial 14,[386, 46, 385, 398, 36, 397, 369],⟨areaIndex (5,7,8),true,(203169/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 1, 384, 19, 392, 395, 31],⟨areaIndex (1,3,8),true,(251783/1000000)⟩⟩, .regular ⟨.polynomial 49,[3, 6, 382, 17, 405, 5, 32],⟨areaIndex (0,3,8),true,(117367/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 389, 24, 34, 400, 17, 334],⟨areaIndex (1,4,7),true,(99623/500000)⟩⟩, .regular ⟨.polynomial 16,[45, 384, 398, 5, 408, 402, 367],⟨areaIndex (0,1,8),true,(75683/250000)⟩⟩,
   .regular ⟨.polynomial 20,[403, 407, 6, 398, 418, 30, 39],⟨areaIndex (5,7,9),true,(117851/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 410, 400],⟨areaIndex (0,1,4),true,(122183/250000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 411, 389],⟨areaIndex (0,3,4),true,(303367/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 405, 16],⟨areaIndex (1,2,3),true,(35941/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(35941/100000)⟩, ⟨areaIndex (0,3,4),true,(303367/1000000)⟩, ⟨areaIndex (0,1,4),true,(122183/250000)⟩,
   ⟨areaIndex (5,7,9),true,(117851/1000000)⟩, ⟨areaIndex (0,1,8),true,(75683/250000)⟩, ⟨areaIndex (1,4,7),true,(99623/500000)⟩,
   ⟨areaIndex (0,3,8),true,(117367/1000000)⟩, ⟨areaIndex (1,3,8),true,(251783/1000000)⟩, ⟨areaIndex (5,7,8),true,(203169/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(150509/500000)⟩, ⟨areaIndex (0,3,5),true,(30723/250000)⟩, ⟨areaIndex (0,2,5),true,(114653/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 24,[19, 5, 16],⟨areaIndex (1,2,4),true,(466741/1000000)⟩⟩, .regular ⟨.polynomial 53,[408, 407, 30],⟨areaIndex (1,5,7),true,(249383/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[397, 396, 10],⟨areaIndex (2,5,8),true,(389169/1000000)⟩⟩, .regular ⟨.polynomial 27,[398, 396, 6],⟨areaIndex (2,5,9),true,(303851/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(696633/1000000)⟩⟩, .regular ⟨.polynomial 57,[7],⟨areaIndex (1,3,4),false,(127817/250000)⟩⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(696149/1000000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(35941/100000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (2,4,5),false,(168669/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[392, 412, 422, 13, 33, 8],⟨areaIndex (2,4,8),true,(3103/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[393, 413, 423, 14, 21, 2, 1],⟨areaIndex (2,5,8),false,(556711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[394, 414, 424, 15, 26, 31, 401],⟨areaIndex (3,8,9),true,(36159/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(36159/250000)⟩, ⟨areaIndex (2,5,8),false,(556711/1000000)⟩, ⟨areaIndex (2,4,8),true,(3103/20000)⟩,
   ⟨areaIndex (2,4,5),false,(168669/200000)⟩, ⟨areaIndex (1,2,5),true,(35941/100000)⟩, ⟨areaIndex (4,5,9),false,(696149/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(127817/250000)⟩, ⟨areaIndex (0,1,3),false,(696633/1000000)⟩, ⟨areaIndex (2,5,9),true,(303851/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(389169/1000000)⟩, ⟨areaIndex (1,5,7),true,(249383/1000000)⟩, ⟨areaIndex (1,2,4),true,(466741/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[390, 29, 418, 31, 415, 2, 403],⟨areaIndex (4,7,8),true,(103013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[350, 407, 39, 32, 33, 411, 1],⟨areaIndex (3,7,9),true,(27809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 22, 408, 409, 6, 41],⟨areaIndex (1,2,7),true,(31091/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 23, 409, 410, 415, 40],⟨areaIndex (2,3,7),true,(142221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 24, 410, 411, 39, 6],⟨areaIndex (2,4,7),true,(143329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[6, 25, 411, 412, 29, 409, 408],⟨areaIndex (3,4,7),true,(73651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[7, 26, 412, 413, 9, 386],⟨areaIndex (4,5,7),false,(148441/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[391, 406, 408, 410, 19, 18, 11],⟨areaIndex (1,2,8),true,(38577/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[392, 407, 409, 411, 426, 25, 18],⟨areaIndex (1,7,8),true,(78751/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 29, 8, 408, 33, 421, 5],⟨areaIndex (2,3,8),true,(115129/500000)⟩⟩,
   .regular ⟨.polynomial 33,[416, 9],⟨areaIndex (0,2,4),true,(702863/1000000)⟩⟩, .regular ⟨.polynomial 34,[417, 10],⟨areaIndex (2,4,5),true,(702863/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(702863/1000000)⟩, ⟨areaIndex (0,2,4),true,(702863/1000000)⟩, ⟨areaIndex (2,3,8),true,(115129/500000)⟩,
   ⟨areaIndex (1,7,8),true,(78751/500000)⟩, ⟨areaIndex (1,2,8),true,(38577/100000)⟩, ⟨areaIndex (4,5,7),false,(148441/250000)⟩,
   ⟨areaIndex (3,4,7),true,(73651/500000)⟩, ⟨areaIndex (2,4,7),true,(143329/1000000)⟩, ⟨areaIndex (2,3,7),true,(142221/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(31091/250000)⟩, ⟨areaIndex (3,7,9),true,(27809/200000)⟩, ⟨areaIndex (4,7,8),true,(103013/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 35,[9, 430, 8],⟨areaIndex (1,2,3),true,(71917/200000)⟩⟩, .regular ⟨.polynomial 54,[10, 30, 8],⟨areaIndex (1,2,4),true,(466939/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[432, 428, 12],⟨areaIndex (1,3,9),true,(65009/200000)⟩⟩, .regular ⟨.polynomial 40,[19, 421, 7, 422, 16],⟨areaIndex (1,2,7),true,(31121/250000)⟩⟩,
   .regular ⟨.polynomial 41,[40, 24, 426, 4, 368],⟨areaIndex (2,4,9),true,(156679/1000000)⟩⟩, .regular ⟨.polynomial 7,[429, 423, 7, 424, 18],⟨areaIndex (2,3,7),true,(71119/500000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 424, 20, 425, 19],⟨areaIndex (2,4,7),true,(143333/1000000)⟩⟩, .regular ⟨.polynomial 8,[454, 421, 32, 4, 25],⟨areaIndex (0,3,9),true,(250407/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 424, 439, 44, 372],⟨areaIndex (1,3,4),true,(274079/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 436, 446, 7, 416],⟨areaIndex (2,4,8),true,(155179/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 424, 5, 426, 27],⟨areaIndex (2,3,4),true,(15669/100000)⟩⟩, .regular ⟨.polynomial 47,[457, 11, 450, 27, 409],⟨areaIndex (0,2,5),true,(57361/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(57361/500000)⟩, ⟨areaIndex (2,3,4),true,(15669/100000)⟩, ⟨areaIndex (2,4,8),true,(155179/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(274079/1000000)⟩, ⟨areaIndex (0,3,9),true,(250407/1000000)⟩, ⟨areaIndex (2,4,7),true,(143333/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(71119/500000)⟩, ⟨areaIndex (2,4,9),true,(156679/1000000)⟩, ⟨areaIndex (1,2,7),true,(31121/250000)⟩,
   ⟨areaIndex (1,3,9),true,(65009/200000)⟩, ⟨areaIndex (1,2,4),true,(466939/1000000)⟩, ⟨areaIndex (1,2,3),true,(71917/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 48,[0, 425, 448, 436, 25],⟨areaIndex (0,3,5),true,(122937/1000000)⟩⟩, .regular ⟨.polynomial 56,[29, 450, 34, 39, 17, 452, 417],⟨areaIndex (1,5,8),true,(75337/250000)⟩⟩,
   .regular ⟨.polynomial 14,[433, 45, 432, 445, 35, 444, 416],⟨areaIndex (5,7,8),true,(5083/25000)⟩⟩, .regular ⟨.polynomial 58,[4, 1, 431, 19, 439, 442, 30],⟨areaIndex (1,3,8),true,(126057/500000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 6, 429, 17, 452, 5, 31],⟨areaIndex (0,3,8),true,(3669/31250)⟩⟩, .regular ⟨.polynomial 50,[8, 436, 23, 33, 447, 17, 381],⟨areaIndex (1,4,7),true,(199441/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 431, 445, 5, 455, 449, 414],⟨areaIndex (0,1,8),true,(60551/200000)⟩⟩, .regular ⟨.polynomial 20,[450, 454, 6, 445, 465, 29, 38],⟨areaIndex (5,7,9),true,(117881/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 457, 447],⟨areaIndex (0,1,4),true,(97751/200000)⟩⟩, .regular ⟨.polynomial 22,[4, 458, 436],⟨areaIndex (0,3,4),true,(18963/62500)⟩⟩,
   .regular ⟨.polynomial 23,[18, 452, 16],⟨areaIndex (1,2,3),true,(179861/500000)⟩⟩, .regular ⟨.polynomial 24,[19, 5, 16],⟨areaIndex (1,2,4),true,(233629/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(233629/500000)⟩, ⟨areaIndex (1,2,3),true,(179861/500000)⟩, ⟨areaIndex (0,3,4),true,(18963/62500)⟩,
   ⟨areaIndex (0,1,4),true,(97751/200000)⟩, ⟨areaIndex (5,7,9),true,(117881/1000000)⟩, ⟨areaIndex (0,1,8),true,(60551/200000)⟩,
   ⟨areaIndex (1,4,7),true,(199441/1000000)⟩, ⟨areaIndex (0,3,8),true,(3669/31250)⟩, ⟨areaIndex (1,3,8),true,(126057/500000)⟩,
   ⟨areaIndex (5,7,8),true,(5083/25000)⟩, ⟨areaIndex (1,5,8),true,(75337/250000)⟩, ⟨areaIndex (0,3,5),true,(122937/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 26,[443, 442, 9],⟨areaIndex (2,5,8),true,(9733/25000)⟩⟩, .regular ⟨.polynomial 27,[444, 442, 5],⟨areaIndex (2,5,9),true,(303881/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[5],⟨areaIndex (1,3,4),false,(102249/200000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (4,5,9),false,(696119/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (1,2,5),true,(179861/500000)⟩⟩, .regular ⟨.polynomial 32,[18],⟨areaIndex (2,4,5),false,(84331/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[437, 457, 467, 11, 31, 6],⟨areaIndex (2,4,8),true,(77611/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[438, 458, 468, 12, 19, 2, 1],⟨areaIndex (2,5,8),false,(111327/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[439, 459, 469, 13, 24, 29, 446],⟨areaIndex (3,8,9),true,(72331/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[435, 27, 463, 29, 460, 2, 448],⟨areaIndex (4,7,8),true,(6439/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[395, 452, 37, 30, 31, 456, 1],⟨areaIndex (3,7,9),true,(34771/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[3, 20, 453, 454, 6, 39],⟨areaIndex (1,2,7),true,(124553/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(124553/1000000)⟩, ⟨areaIndex (3,7,9),true,(34771/250000)⟩, ⟨areaIndex (4,7,8),true,(6439/62500)⟩,
   ⟨areaIndex (3,8,9),true,(72331/500000)⟩, ⟨areaIndex (2,5,8),false,(111327/200000)⟩, ⟨areaIndex (2,4,8),true,(77611/500000)⟩,
   ⟨areaIndex (2,4,5),false,(84331/100000)⟩, ⟨areaIndex (1,2,5),true,(179861/500000)⟩, ⟨areaIndex (4,5,9),false,(696119/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(102249/200000)⟩, ⟨areaIndex (2,5,9),true,(303881/1000000)⟩, ⟨areaIndex (2,5,8),true,(9733/25000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 21, 454, 455, 460, 38],⟨areaIndex (2,3,7),true,(142257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[5, 22, 455, 456, 26, 453, 452],⟨areaIndex (3,4,7),true,(147339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[6, 23, 456, 457, 8, 430],⟨areaIndex (4,5,7),false,(296853/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[435, 450, 452, 454, 16, 15, 10],⟨areaIndex (1,2,8),true,(386133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 25, 6, 451, 29, 464, 3],⟨areaIndex (2,3,8),true,(230309/1000000)⟩⟩, .regular ⟨.polynomial 33,[459, 7],⟨areaIndex (0,2,4),true,(351437/500000)⟩⟩,
   .regular ⟨.polynomial 34,[460, 8],⟨areaIndex (2,4,5),true,(351437/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 473, 6],⟨areaIndex (1,2,3),true,(35981/100000)⟩⟩,
   .regular ⟨.polynomial 37,[474, 470, 9],⟨areaIndex (1,3,9),true,(81271/250000)⟩⟩, .regular ⟨.polynomial 40,[16, 463, 5, 464, 13],⟨areaIndex (1,2,7),true,(62307/500000)⟩⟩,
   .regular ⟨.polynomial 41,[35, 20, 468, 3, 410],⟨areaIndex (2,4,9),true,(78351/500000)⟩⟩, .regular ⟨.polynomial 7,[471, 465, 6, 466, 15],⟨areaIndex (2,3,7),true,(71133/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(71133/500000)⟩, ⟨areaIndex (2,4,9),true,(78351/500000)⟩, ⟨areaIndex (1,2,7),true,(62307/500000)⟩,
   ⟨areaIndex (1,3,9),true,(81271/250000)⟩, ⟨areaIndex (1,2,3),true,(35981/100000)⟩, ⟨areaIndex (2,4,5),true,(351437/500000)⟩,
   ⟨areaIndex (0,2,4),true,(351437/500000)⟩, ⟨areaIndex (2,3,8),true,(230309/1000000)⟩, ⟨areaIndex (1,2,8),true,(386133/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(296853/500000)⟩, ⟨areaIndex (3,4,7),true,(147339/1000000)⟩, ⟨areaIndex (2,3,7),true,(142257/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 42,[5, 466, 17, 467, 16],⟨areaIndex (2,4,7),true,(71683/500000)⟩⟩, .regular ⟨.polynomial 8,[496, 463, 27, 4, 22],⟨areaIndex (0,3,9),true,(62617/250000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 466, 481, 39, 414],⟨areaIndex (1,3,4),true,(68549/250000)⟩⟩, .regular ⟨.polynomial 46,[8, 465, 4, 467, 23],⟨areaIndex (2,3,4),true,(156707/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[498, 9, 491, 23, 450],⟨areaIndex (0,2,5),true,(114757/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 466, 489, 477, 21],⟨areaIndex (0,3,5),true,(1537/12500)⟩⟩,
   .regular ⟨.polynomial 14,[473, 38, 472, 485, 29, 484, 456],⟨areaIndex (5,7,8),true,(101699/500000)⟩⟩, .regular ⟨.polynomial 50,[4, 474, 17, 26, 485, 12, 419],⟨areaIndex (1,4,7),true,(9977/50000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 469, 483, 2, 493, 487, 452],⟨areaIndex (0,1,8),true,(151383/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 494, 484],⟨areaIndex (0,1,4),true,(244383/500000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 488, 10],⟨areaIndex (1,2,3),true,(8997/25000)⟩⟩, .regular ⟨.polynomial 24,[13, 3, 10],⟨areaIndex (1,2,4),true,(1461/3125)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(1461/3125)⟩, ⟨areaIndex (1,2,3),true,(8997/25000)⟩, ⟨areaIndex (0,1,4),true,(244383/500000)⟩,
   ⟨areaIndex (0,1,8),true,(151383/500000)⟩, ⟨areaIndex (1,4,7),true,(9977/50000)⟩, ⟨areaIndex (5,7,8),true,(101699/500000)⟩,
   ⟨areaIndex (0,3,5),true,(1537/12500)⟩, ⟨areaIndex (0,2,5),true,(114757/1000000)⟩, ⟨areaIndex (2,3,4),true,(156707/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(68549/250000)⟩, ⟨areaIndex (0,3,9),true,(62617/250000)⟩, ⟨areaIndex (2,4,7),true,(71683/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 30,[1],⟨areaIndex (1,2,5),true,(8997/25000)⟩⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (2,4,5),false,(843293/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19],⟨areaIndex (2,3,4),false,(148563/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[470, 490, 500, 6, 21, 3],⟨areaIndex (2,4,8),true,(77629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[471, 491, 501, 7, 11, 3, 2],⟨areaIndex (2,5,8),false,(556597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[0, 10, 483, 484, 4, 25],⟨areaIndex (1,2,7),true,(15581/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 11, 484, 485, 23, 2],⟨areaIndex (2,4,7),true,(71691/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(71691/500000)⟩, ⟨areaIndex (1,2,7),true,(15581/125000)⟩, ⟨areaIndex (2,5,8),false,(556597/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(77629/500000)⟩, ⟨areaIndex (2,3,4),false,(148563/500000)⟩, ⟨areaIndex (2,4,5),false,(843293/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(8997/25000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(244383/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(151383/500000)⟩,
   ⟨areaIndex (0,3,9),true,(62617/250000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(1461/3125)⟩,
   ⟨areaIndex (1,2,7),true,(15581/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(81271/250000)⟩, ⟨areaIndex (2,3,4),false,(148563/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(351437/500000)⟩, ⟨areaIndex (2,4,7),true,(71691/500000)⟩,
   ⟨areaIndex (2,4,8),true,(77629/500000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppmStage0
