module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmpppStage0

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
   Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(189329/500000)⟩, ⟨areaIndex (2,5,9),false,(181551291069/250000000000)⟩, ⟨areaIndex (2,4,5),false,(861133/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(396071/1000000)⟩, ⟨areaIndex (1,4,5),false,(861133/1000000)⟩, ⟨areaIndex (1,2,9),false,(25058297621/62500000000)⟩,
   ⟨areaIndex (1,2,3),false,(144308957581/250000000000)⟩, ⟨areaIndex (0,2,9),false,(152724451547/250000000000)⟩, ⟨areaIndex (0,2,4),false,(861133/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(776168682817/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(8763348929/12500000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(191385985743/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(15529985361/25000000000)⟩, ⟨areaIndex (2,3,4),true,(138867/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(2646409173/6250000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(15525699201/25000000000)⟩, ⟨areaIndex (1,3,4),true,(25596498399/100000000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(45425764773/250000000000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(81499322133/250000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(482846665217/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(2168383993/15625000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (181551291069/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (861133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (396071/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (25058297621/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (152724451547/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (8763348929/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (2646409173/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (45425764773/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (81499322133/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (482846665217/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (2168383993/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation5 : Relation := .plucker ⟨1,2,3,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 2 1 3 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 7 0 2 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 2 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 3 4 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 0 1 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 8 2 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 9 1 2 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,5,8) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨7,1,2,3,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 0 4 1 2 5 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 7 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 7 2 3 4 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 8 2 3 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 8 2 3 5 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 9 2 5 7 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 5 7 2 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,3,5,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[45, 39, 28],⟨areaIndex (0,1,4),true,(40597/125000)⟩⟩, .regular ⟨.polynomial 1,[9, 40, 22],⟨areaIndex (0,2,8),false,(675133/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 23, 14],⟨areaIndex (2,5,8),false,(675133/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 19, 17],⟨areaIndex (4,5,8),false,(96329/500000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 44, 51, 47, 14],⟨areaIndex (0,2,5),true,(104399/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 35, 39, 36, 11],⟨areaIndex (1,5,7),true,(12933/100000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 29, 47, 32, 15],⟨areaIndex (2,4,9),true,(133071/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 26, 49, 28, 5],⟨areaIndex (2,4,7),true,(108409/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 27, 32, 28, 5],⟨areaIndex (2,3,7),true,(55967/500000)⟩⟩, .regular ⟨.polynomial 9,[45, 24, 41, 32, 12],⟨areaIndex (1,3,9),true,(125613/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 24, 41, 26, 10],⟨areaIndex (1,3,8),true,(215393/1000000)⟩⟩, .regular ⟨.polynomial 11,[36, 26, 34, 28, 14],⟨areaIndex (3,5,9),true,(52843/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(52843/250000)⟩, ⟨areaIndex (1,3,8),true,(215393/1000000)⟩, ⟨areaIndex (1,3,9),true,(125613/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(55967/500000)⟩, ⟨areaIndex (2,4,7),true,(108409/1000000)⟩, ⟨areaIndex (2,4,9),true,(133071/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(12933/100000)⟩, ⟨areaIndex (0,2,5),true,(104399/1000000)⟩, ⟨areaIndex (4,5,8),false,(96329/500000)⟩,
   ⟨areaIndex (2,5,8),false,(675133/1000000)⟩, ⟨areaIndex (0,2,8),false,(675133/1000000)⟩, ⟨areaIndex (0,1,4),true,(40597/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 29, 52, 37, 14],⟨areaIndex (0,3,5),true,(6307/62500)⟩⟩, .regular ⟨.polynomial 13,[44, 25, 42, 27, 13],⟨areaIndex (1,5,8),true,(128261/500000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 26, 36, 28, 14],⟨areaIndex (2,5,8),true,(161509/500000)⟩⟩, .regular ⟨.polynomial 15,[28, 63, 42, 59, 5, 57, 22],⟨areaIndex (1,3,7),true,(53393/500000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 5, 35, 47, 1, 0, 22],⟨areaIndex (5,7,8),true,(97257/500000)⟩⟩, .regular ⟨.polynomial 17,[60, 44, 10, 63, 55, 51, 24],⟨areaIndex (1,4,7),true,(175537/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 45, 6, 52, 41, 12, 19],⟨areaIndex (1,3,7),true,(123183/1000000)⟩⟩, .regular ⟨.polynomial 19,[31, 0, 33, 1, 35, 13, 19],⟨areaIndex (1,7,8),true,(10513/100000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 34, 48, 7, 59, 51, 20],⟨areaIndex (0,1,8),true,(257077/1000000)⟩⟩, .regular ⟨.polynomial 21,[36, 6, 14, 35, 44, 33, 24],⟨areaIndex (5,8,9),true,(128929/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[47, 49, 53, 40, 57, 35, 28],⟨areaIndex (5,7,9),true,(229413/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 62, 51],⟨areaIndex (0,1,4),true,(443077/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(443077/1000000)⟩, ⟨areaIndex (5,7,9),true,(229413/1000000)⟩, ⟨areaIndex (5,8,9),true,(128929/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(257077/1000000)⟩, ⟨areaIndex (1,7,8),true,(10513/100000)⟩, ⟨areaIndex (1,3,7),true,(123183/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(175537/1000000)⟩, ⟨areaIndex (5,7,8),true,(97257/500000)⟩, ⟨areaIndex (1,3,7),true,(53393/500000)⟩,
   ⟨areaIndex (2,5,8),true,(161509/500000)⟩, ⟨areaIndex (1,5,8),true,(128261/500000)⟩, ⟨areaIndex (0,3,5),true,(6307/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[58, 5, 15],⟨areaIndex (1,2,3),true,(328117/1000000)⟩⟩, .regular ⟨.polynomial 25,[59, 7, 17],⟨areaIndex (1,2,4),true,(188473/500000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 6, 45],⟨areaIndex (1,2,8),true,(29113/100000)⟩⟩, .regular ⟨.polynomial 27,[55, 13, 39],⟨areaIndex (1,4,5),true,(221261/500000)⟩⟩,
   .regular ⟨.polynomial 28,[48, 47, 11],⟨areaIndex (2,5,8),true,(190257/500000)⟩⟩, .regular ⟨.polynomial 29,[49, 47, 6],⟨areaIndex (2,5,9),true,(415413/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[42, 41, 8],⟨areaIndex (4,5,9),true,(314929/1000000)⟩⟩, .regular ⟨.polynomial 31,[53],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(685071/1000000)⟩⟩, .regular ⟨.polynomial 32,[3],⟨areaIndex (4,5,9),false,(584587/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9],⟨areaIndex (1,2,5),true,(328117/1000000)⟩⟩, .regular ⟨.polynomial 34,[52],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(328117/1000000)⟩, ⟨areaIndex (4,5,9),false,(584587/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(685071/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(314929/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(415413/1000000)⟩, ⟨areaIndex (2,5,8),true,(190257/500000)⟩, ⟨areaIndex (1,4,5),true,(221261/500000)⟩,
   ⟨areaIndex (1,2,8),true,(29113/100000)⟩, ⟨areaIndex (1,2,4),true,(188473/500000)⟩, ⟨areaIndex (1,2,3),true,(328117/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[58],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[47, 65, 76, 16, 80, 11],⟨areaIndex (2,4,8),true,(71033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[48, 66, 77, 17, 33, 3, 40],⟨areaIndex (2,5,8),false,(575291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[44, 57, 66, 73, 70, 64, 27],⟨areaIndex (3,5,7),true,(200729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[45, 58, 67, 74, 12, 62, 9],⟨areaIndex (4,5,7),true,(216227/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[46, 59, 68, 75, 69, 3, 52],⟨areaIndex (4,7,8),true,(104381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[46, 54, 28, 70, 17, 68, 67],⟨areaIndex (2,3,8),true,(52849/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[47, 55, 29, 71, 76, 36, 13],⟨areaIndex (2,8,9),true,(179323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[8, 4, 64, 35, 9, 75],⟨areaIndex (1,5,7),true,(131401/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,8, true⟩,[9, 5, 65, 36, 16, 59],⟨areaIndex (5,7,8),true,(55967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[48, 58, 17, 8, 69, 61, 34],⟨areaIndex (3,8,9),true,(7033/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[8, 1, 66, 67, 12, 20],⟨areaIndex (1,2,7),true,(20021/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(20021/200000)⟩, ⟨areaIndex (3,8,9),true,(7033/62500)⟩, ⟨areaIndex (5,7,8),true,(55967/250000)⟩,
   ⟨areaIndex (1,5,7),true,(131401/500000)⟩, ⟨areaIndex (2,8,9),true,(179323/1000000)⟩, ⟨areaIndex (2,3,8),true,(52849/250000)⟩,
   ⟨areaIndex (4,7,8),true,(104381/1000000)⟩, ⟨areaIndex (4,5,7),true,(216227/500000)⟩, ⟨areaIndex (3,5,7),true,(200729/500000)⟩,
   ⟨areaIndex (2,5,8),false,(575291/1000000)⟩, ⟨areaIndex (2,4,8),true,(71033/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,3, false⟩,[9, 2, 67, 68, 54, 79, 37],⟨areaIndex (1,3,7),false,(127697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 3, 68, 69, 74, 6],⟨areaIndex (2,3,7),true,(26919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[11, 4, 69, 70, 20, 6],⟨areaIndex (2,7,9),true,(96143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[12, 5, 70, 71, 15, 65],⟨areaIndex (3,5,7),false,(472857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 6, 71, 72, 75, 40, 5],⟨areaIndex (3,7,9),true,(28823/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[14, 7, 72, 73, 55, 49],⟨areaIndex (4,5,7),false,(613861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,9, false⟩,[15, 8, 73, 74, 21, 32],⟨areaIndex (5,7,9),false,(27671/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[55, 67, 69, 71, 36, 37, 10],⟨areaIndex (1,7,8),true,(42583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 10, 14, 68, 82, 81, 6],⟨areaIndex (2,3,8),true,(43779/200000)⟩⟩, .regular ⟨.polynomial 36,[76, 15],⟨areaIndex (2,4,5),true,(704231/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 2, 77],⟨areaIndex (1,2,8),true,(363437/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 79, 19],⟨areaIndex (2,3,5),true,(629053/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(629053/1000000)⟩, ⟨areaIndex (1,2,8),true,(363437/1000000)⟩, ⟨areaIndex (2,4,5),true,(704231/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(43779/200000)⟩, ⟨areaIndex (1,7,8),true,(42583/250000)⟩, ⟨areaIndex (5,7,9),false,(27671/62500)⟩,
   ⟨areaIndex (4,5,7),false,(613861/1000000)⟩, ⟨areaIndex (3,7,9),true,(28823/250000)⟩, ⟨areaIndex (3,5,7),false,(472857/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(96143/1000000)⟩, ⟨areaIndex (2,3,7),true,(26919/200000)⟩, ⟨areaIndex (1,3,7),false,(127697/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[80, 79, 14],⟨areaIndex (2,5,8),true,(102467/250000)⟩⟩, .regular ⟨.polynomial 40,[81, 10, 38],⟨areaIndex (2,5,9),true,(104639/250000)⟩⟩,
   .regular ⟨.polynomial 41,[27, 81, 3, 82, 23],⟨areaIndex (1,2,7),true,(55897/500000)⟩⟩, .regular ⟨.polynomial 42,[89, 1, 86, 5, 27],⟨areaIndex (2,4,9),true,(42863/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 83, 7, 84, 25],⟨areaIndex (2,3,7),true,(34269/250000)⟩⟩, .regular ⟨.polynomial 11,[5, 80, 88, 82, 28],⟨areaIndex (3,5,9),true,(34497/125000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 81, 2, 83, 32],⟨areaIndex (2,3,4),true,(9693/50000)⟩⟩, .regular ⟨.polynomial 44,[114, 9, 107, 32, 71],⟨areaIndex (0,2,5),true,(11149/100000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 82, 105, 8, 29],⟨areaIndex (0,3,5),true,(59857/500000)⟩⟩, .regular ⟨.polynomial 46,[34, 3, 100, 7, 33],⟨areaIndex (1,5,9),true,(15191/31250)⟩⟩,
   .regular ⟨.polynomial 47,[7, 17, 97, 5, 21],⟨areaIndex (2,7,9),true,(50191/500000)⟩⟩, .regular ⟨.polynomial 48,[26, 18, 98, 31, 16],⟨areaIndex (1,3,7),true,(38191/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(38191/250000)⟩, ⟨areaIndex (2,7,9),true,(50191/500000)⟩, ⟨areaIndex (1,5,9),true,(15191/31250)⟩,
   ⟨areaIndex (0,3,5),true,(59857/500000)⟩, ⟨areaIndex (0,2,5),true,(11149/100000)⟩, ⟨areaIndex (2,3,4),true,(9693/50000)⟩,
   ⟨areaIndex (3,5,9),true,(34497/125000)⟩, ⟨areaIndex (2,3,7),true,(34269/250000)⟩, ⟨areaIndex (2,4,9),true,(42863/250000)⟩,
   ⟨areaIndex (1,2,7),true,(55897/500000)⟩, ⟨areaIndex (2,5,9),true,(104639/250000)⟩, ⟨areaIndex (2,5,8),true,(102467/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[27, 19, 99, 32, 23],⟨areaIndex (5,7,9),true,(33103/125000)⟩⟩, .regular ⟨.polynomial 49,[38, 112, 12, 49, 14, 113, 81],⟨areaIndex (1,5,8),true,(142787/500000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 29, 91, 11, 16, 2, 38],⟨areaIndex (1,4,7),true,(65783/250000)⟩⟩, .regular ⟨.polynomial 51,[8, 102, 90, 12, 98, 0, 43],⟨areaIndex (1,3,7),true,(86433/500000)⟩⟩,
   .regular ⟨.polynomial 18,[16, 103, 10, 13, 99, 31, 27],⟨areaIndex (2,5,9),true,(222783/500000)⟩⟩, .regular ⟨.polynomial 52,[10, 3, 94, 18, 17, 105, 79],⟨areaIndex (1,3,8),true,(9999/40000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 19, 1, 0, 101, 4, 42],⟨areaIndex (1,8,9),true,(82607/250000)⟩⟩, .regular ⟨.polynomial 54,[99, 0, 98, 9, 18, 106, 84],⟨areaIndex (5,7,8),true,(71119/250000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 94, 108, 11, 119, 111, 80],⟨areaIndex (0,1,8),true,(1163/4000)⟩⟩, .regular ⟨.polynomial 55,[14, 8, 96, 101, 104, 40, 29],⟨areaIndex (2,4,9),true,(52979/250000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 6, 17],⟨areaIndex (1,2,3),true,(52717/125000)⟩⟩, .regular ⟨.polynomial 56,[18, 103, 43],⟨areaIndex (2,3,5),true,(315767/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(315767/500000)⟩, ⟨areaIndex (1,2,3),true,(52717/125000)⟩, ⟨areaIndex (2,4,9),true,(52979/250000)⟩,
   ⟨areaIndex (0,1,8),true,(1163/4000)⟩, ⟨areaIndex (5,7,8),true,(71119/250000)⟩, ⟨areaIndex (1,8,9),true,(82607/250000)⟩,
   ⟨areaIndex (1,3,8),true,(9999/40000)⟩, ⟨areaIndex (2,5,9),true,(222783/500000)⟩, ⟨areaIndex (1,3,7),true,(86433/500000)⟩,
   ⟨areaIndex (1,4,7),true,(65783/250000)⟩, ⟨areaIndex (1,5,8),true,(142787/500000)⟩, ⟨areaIndex (5,7,9),true,(33103/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[104, 103, 4],⟨areaIndex (2,5,8),true,(117619/250000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (2,4,5),false,(197021/250000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (1,2,5),true,(52717/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[97, 115, 126, 6, 19, 0, 1],⟨areaIndex (2,5,8),false,(508263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[93, 17, 115, 25, 119, 4, 22],⟨areaIndex (3,5,7),true,(444841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,8, true⟩,[53, 0, 109, 24, 4, 103],⟨areaIndex (5,7,8),true,(302269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[2, 0, 109, 110, 54, 104],⟨areaIndex (3,5,7),false,(110033/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(110033/250000)⟩, ⟨areaIndex (5,7,8),true,(302269/1000000)⟩, ⟨areaIndex (3,5,7),true,(444841/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(508263/1000000)⟩, ⟨areaIndex (1,2,5),true,(52717/125000)⟩, ⟨areaIndex (2,4,5),false,(197021/250000)⟩,
   ⟨areaIndex (2,5,8),true,(117619/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 2) (u := 0)
    (index := areaIndex (3,5,7)) (low := (444841/1000000))
    (high := (110033/250000)) hb8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmpppStage0
