module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((547051/1000000),(386099/500000)), ((205321/1000000),(370159/1000000)), ((484321/1000000),(219771/250000)), ((76347/125000),(907/1000)), ((111251/500000),(370159/1000000)), ((774853/1000000),(62479/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((37603/125000),(711917/1000000)), ((145733/1000000),(286371/500000)), ((490291/1000000),(219771/250000)), ((347479/1000000),(797701/1000000)), ((90521/100000),(1)), ((34469/250000),(157/250))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(285881578243/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(19389677479/40000000000)⟩, ⟨areaIndex (2,3,5),false,(119348109857/125000000000)⟩,
   ⟨areaIndex (1,4,9),false,(198077538111/250000000000)⟩, ⟨areaIndex (1,4,5),false,(370159/1000000)⟩, ⟨areaIndex (1,3,5),false,(122579766857/125000000000)⟩,
   ⟨areaIndex (1,3,4),false,(98023157193/125000000000)⟩, ⟨areaIndex (0,4,9),false,(24176352353/40000000000)⟩, ⟨areaIndex (0,3,4),false,(8775401201/20000000000)⟩,
   ⟨areaIndex (0,2,4),false,(24027042793/40000000000)⟩, ⟨areaIndex (0,2,3),false,(111337535171/125000000000)⟩, ⟨areaIndex (0,1,5),false,(167538775467/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(370159/1000000)⟩, ⟨areaIndex (0,1,3),false,(411048086759/500000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(23773018927/250000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(2158775879/5000000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(218633749393/1000000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(88951913241/500000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (285881578243/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (19389677479/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119348109857/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (198077538111/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (370159/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (122579766857/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (98023157193/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (24176352353/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (8775401201/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (24027042793/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (111337535171/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (167538775467/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (370159/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (411048086759/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (23773018927/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (2158775879/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (218633749393/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (88951913241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 3 1 2 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 2 4 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 0 1 3 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 0 1 3 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 7 1 4 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 8 0 1 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 7 0 1 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 8 0 1 3 5

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 9 1 3 7 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 0 1 2 3

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 0 1 4 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 8 1 3 4 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,1,3,5)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,1,3,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,5,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-231117/200000),[(0,1,3)]), ((231117/200000),[(0,1,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      have hl := UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at hl
      rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hl
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hl
      have hu := box_seed hbox hs (0,1,4) true false
          [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (370159/1000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hu
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
      have hg : (323841/1000000) ≤ sarea (W 3) (W 4) (W 1) - sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [hl,hu]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (38/125)) (g := (323841/1000000)) h0 h1 h2 (by norm_num) (fun _ => hg)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,1,3) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,1,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,4,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 8 0 2 3 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 3 8 2 4 5 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,3,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,4,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,4,8,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (3,4,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,5,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 3 8 0 4 5 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,3,4,7)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,5) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (3,4,7) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 5 0 3 4 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,2,4,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,3,7) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (2,3,5,7)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def terms72 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation73 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,2,4,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (1,2,3,7)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (2,3,5,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (0,2,3) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 3 7 0 1 2 4

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .affine (0,1,3,7)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,2,3,7)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,2,7,8)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (1,3,5,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (2,5,7,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hbox hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 38, 34],⟨areaIndex (3,4,7),false,(299093/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 38, 22],⟨areaIndex (1,4,8),false,(299093/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 36, 32],⟨areaIndex (4,7,9),false,(606311/1000000)⟩⟩, .regular ⟨.polynomial 3,[29, 27, 20],⟨areaIndex (2,4,5),true,(70273/250000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 49, 55, 53, 16],⟨areaIndex (0,3,5),true,(10953/50000)⟩⟩, .regular ⟨.polynomial 5,[58, 40, 56, 47, 17],⟨areaIndex (1,2,5),true,(125027/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 41, 57, 45, 11],⟨areaIndex (0,1,4),true,(220543/1000000)⟩⟩, .regular ⟨.polynomial 7,[49, 43, 47, 46, 10],⟨areaIndex (1,2,3),true,(114209/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 39, 45, 42, 6],⟨areaIndex (1,3,7),true,(61177/500000)⟩⟩, .regular ⟨.polynomial 9,[38, 33, 37, 35, 10],⟨areaIndex (2,3,7),true,(215981/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 37, 56, 2, 20],⟨areaIndex (1,3,9),true,(27059/250000)⟩⟩, .regular ⟨.polynomial 11,[63, 34, 6, 50, 16],⟨areaIndex (0,3,4),true,(44169/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(44169/200000)⟩, ⟨areaIndex (1,3,9),true,(27059/250000)⟩, ⟨areaIndex (2,3,7),true,(215981/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(61177/500000)⟩, ⟨areaIndex (1,2,3),true,(114209/1000000)⟩, ⟨areaIndex (0,1,4),true,(220543/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(125027/1000000)⟩, ⟨areaIndex (0,3,5),true,(10953/50000)⟩, ⟨areaIndex (2,4,5),true,(70273/250000)⟩,
   ⟨areaIndex (4,7,9),false,(606311/1000000)⟩, ⟨areaIndex (1,4,8),false,(299093/500000)⟩, ⟨areaIndex (3,4,7),false,(299093/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 49, 59, 51, 25],⟨areaIndex (3,4,8),true,(25873/250000)⟩⟩, .regular ⟨.polynomial 13,[61, 40, 59, 3, 23],⟨areaIndex (3,7,9),true,(6049/62500)⟩⟩,
   .regular ⟨.polynomial 14,[53, 33, 5, 1, 13],⟨areaIndex (1,3,8),true,(16133/125000)⟩⟩, .regular ⟨.polynomial 15,[8, 38, 60, 54, 19],⟨areaIndex (0,3,4),true,(57443/250000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 30, 49, 36, 19],⟨areaIndex (3,4,8),true,(114209/1000000)⟩⟩, .regular ⟨.polynomial 17,[68, 13, 62, 11, 21],⟨areaIndex (0,2,5),true,(51017/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 66, 42, 70, 59, 13, 28],⟨areaIndex (1,5,7),true,(134497/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 67, 43, 3, 45, 14, 29],⟨areaIndex (4,5,7),true,(134911/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[72, 44, 11, 2, 68, 14, 22],⟨areaIndex (0,1,7),true,(14651/125000)⟩⟩, .regular ⟨.polynomial 21,[73, 45, 16, 62, 72, 11, 26],⟨areaIndex (0,2,7),true,(107073/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[55, 8, 36, 13, 54, 41, 21],⟨areaIndex (1,8,9),true,(172059/1000000)⟩⟩, .regular ⟨.polynomial 23,[58, 70, 68, 8, 74, 6, 35],⟨areaIndex (3,5,8),true,(116051/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(116051/1000000)⟩, ⟨areaIndex (1,8,9),true,(172059/1000000)⟩, ⟨areaIndex (0,2,7),true,(107073/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(14651/125000)⟩, ⟨areaIndex (4,5,7),true,(134911/1000000)⟩, ⟨areaIndex (1,5,7),true,(134497/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(51017/500000)⟩, ⟨areaIndex (3,4,8),true,(114209/1000000)⟩, ⟨areaIndex (0,3,4),true,(57443/250000)⟩,
   ⟨areaIndex (1,3,8),true,(16133/125000)⟩, ⟨areaIndex (3,7,9),true,(6049/62500)⟩, ⟨areaIndex (3,4,8),true,(25873/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[76, 4, 19, 58, 75, 46, 29],⟨areaIndex (0,4,7),true,(14271/100000)⟩⟩, .regular ⟨.polynomial 25,[77, 41, 20, 58, 76, 8, 30],⟨areaIndex (0,4,8),true,(138971/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 40, 45, 58, 57, 46, 23],⟨areaIndex (1,3,8),true,(69741/500000)⟩⟩, .regular ⟨.polynomial 27,[80, 46, 19, 71, 77, 58, 40],⟨areaIndex (2,7,8),true,(101949/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[63, 72, 73, 59, 79, 43, 40],⟨areaIndex (5,7,8),true,(101661/1000000)⟩⟩, .regular ⟨.polynomial 29,[49, 60, 61, 48, 18, 44, 35],⟨areaIndex (7,8,9),true,(106169/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[82, 41, 25],⟨areaIndex (1,3,5),true,(745521/1000000)⟩⟩, .regular ⟨.polynomial 31,[44, 78, 4],⟨areaIndex (0,1,8),false,(117923/200000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 76, 63],⟨areaIndex (0,1,8),true,(37901/125000)⟩⟩, .regular ⟨.polynomial 33,[14, 64, 4],⟨areaIndex (1,5,8),true,(164579/500000)⟩⟩,
   .regular ⟨.polynomial 34,[60, 58, 14],⟨areaIndex (2,4,5),true,(320911/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 54, 6],⟨areaIndex (3,5,7),true,(38839/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(38839/125000)⟩, ⟨areaIndex (2,4,5),true,(320911/1000000)⟩, ⟨areaIndex (1,5,8),true,(164579/500000)⟩,
   ⟨areaIndex (0,1,8),true,(37901/125000)⟩, ⟨areaIndex (0,1,8),false,(117923/200000)⟩, ⟨areaIndex (1,3,5),true,(745521/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(106169/1000000)⟩, ⟨areaIndex (5,7,8),true,(101661/1000000)⟩, ⟨areaIndex (2,7,8),true,(101949/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(69741/500000)⟩, ⟨areaIndex (0,4,8),true,(138971/1000000)⟩, ⟨areaIndex (0,4,7),true,(14271/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 36 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [78, 37] ⟨areaIndex (1,2,5),true,(146797/1000000)⟩, .regular ⟨.polynomial 37,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[3],⟨areaIndex (2,3,4),false,(679089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,4, false⟩,[52, 12, 86, 6, 51, 47],⟨areaIndex (0,4,8),false,(89141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[53, 13, 87, 7, 24, 79],⟨areaIndex (3,4,8),true,(117493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[54, 14, 88, 8, 36, 10],⟨areaIndex (3,5,8),true,(3797/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[10, 73, 86, 21, 54, 2],⟨areaIndex (0,4,7),false,(19317/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,3, false⟩,[11, 74, 87, 22, 95, 16],⟨areaIndex (1,3,7),true,(137191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[12, 75, 88, 23, 90, 33, 62],⟨areaIndex (3,7,9),true,(6237/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[55, 35, 93, 23, 90, 10, 68],⟨areaIndex (4,5,7),true,(16439/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[55, 72, 21, 24, 56, 30],⟨areaIndex (0,3,7),false,(553069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,4, false⟩,[0, 66, 91, 94, 55, 4],⟨areaIndex (0,4,8),false,(343181/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(343181/1000000)⟩, ⟨areaIndex (0,3,7),false,(553069/1000000)⟩, ⟨areaIndex (4,5,7),true,(16439/100000)⟩,
   ⟨areaIndex (3,7,9),true,(6237/50000)⟩, ⟨areaIndex (1,3,7),true,(137191/1000000)⟩, ⟨areaIndex (0,4,7),false,(19317/62500)⟩,
   ⟨areaIndex (3,5,8),true,(3797/31250)⟩, ⟨areaIndex (3,4,8),true,(117493/1000000)⟩, ⟨areaIndex (0,4,8),false,(89141/250000)⟩,
   ⟨areaIndex (2,3,4),false,(679089/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(146797/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,3, false⟩,[1, 67, 92, 95, 100, 4],⟨areaIndex (1,3,8),true,(69883/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[56, 63, 92, 23, 42, 52],⟨areaIndex (1,4,8),false,(514551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[56, 9, 83, 1, 54, 50],⟨areaIndex (4,5,8),false,(274201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[1, 66, 82, 85, 63, 3],⟨areaIndex (0,4,7),false,(298381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[2, 67, 83, 86, 91, 3],⟨areaIndex (1,3,7),true,(75347/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[3, 68, 84, 87, 85, 30],⟨areaIndex (1,7,9),true,(156531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[4, 69, 85, 88, 58, 3],⟨areaIndex (4,5,7),false,(285913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[58, 69, 32, 88, 61, 44],⟨areaIndex (1,3,8),false,(377887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[18, 20, 80, 46, 109, 108, 107],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[58, 11, 81, 83, 18, 57],⟨areaIndex (3,4,7),false,(118341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[59, 12, 82, 84, 20, 81],⟨areaIndex (3,5,7),false,(270567/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 74, 78, 18, 51, 101, 100],⟨areaIndex (1,2,8),true,(133709/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(133709/1000000)⟩, ⟨areaIndex (3,5,7),false,(270567/500000)⟩, ⟨areaIndex (3,4,7),false,(118341/250000)⟩,
   ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (1,3,8),false,(377887/1000000)⟩, ⟨areaIndex (4,5,7),false,(285913/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(156531/1000000)⟩, ⟨areaIndex (1,3,7),true,(75347/500000)⟩, ⟨areaIndex (0,4,7),false,(298381/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(274201/1000000)⟩, ⟨areaIndex (1,4,8),false,(514551/1000000)⟩, ⟨areaIndex (1,3,8),true,(69883/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 75, 79, 19, 99, 7],⟨areaIndex (1,3,8),true,(173751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[3, 76, 80, 20, 50, 93, 7],⟨areaIndex (1,8,9),true,(117653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 77, 81, 21, 62, 7],⟨areaIndex (4,5,8),false,(45947/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[4, 34, 82, 21, 71, 108, 11],⟨areaIndex (0,4,8),false,(315857/1000000)⟩⟩,
   .support 39 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (231117/200000)⟩ [116, 70] ⟨areaIndex (0,1,4),true,(27881/125000)⟩, .regular ⟨.polynomial 40,[37, 84],⟨areaIndex (0,2,3),true,(701799/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[97, 36],⟨areaIndex (1,4,9),true,(706019/1000000)⟩⟩, .regular ⟨.polynomial 42,[80, 114, 6],⟨areaIndex (0,1,8),false,(277673/500000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 112, 99],⟨areaIndex (0,1,8),true,(21289/62500)⟩⟩, .regular ⟨.polynomial 44,[72, 7, 83],⟨areaIndex (1,4,8),false,(92801/200000)⟩⟩,
   .regular ⟨.polynomial 3,[96, 94, 24],⟨areaIndex (2,4,5),true,(35039/100000)⟩⟩, .regular ⟨.polynomial 4,[123, 116, 122, 55, 83],⟨areaIndex (0,3,5),true,(232091/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(232091/1000000)⟩, ⟨areaIndex (2,4,5),true,(35039/100000)⟩, ⟨areaIndex (1,4,8),false,(92801/200000)⟩,
   ⟨areaIndex (0,1,8),true,(21289/62500)⟩, ⟨areaIndex (0,1,8),false,(277673/500000)⟩, ⟨areaIndex (1,4,9),true,(706019/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(701799/1000000)⟩, ⟨areaIndex (0,1,4),true,(27881/125000)⟩, ⟨areaIndex (0,4,8),false,(315857/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(45947/200000)⟩, ⟨areaIndex (1,8,9),true,(117653/500000)⟩, ⟨areaIndex (1,3,8),true,(173751/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 7,[114, 61, 112, 111, 75],⟨areaIndex (1,2,3),true,(59787/500000)⟩⟩, .regular ⟨.polynomial 8,[112, 104, 12, 107, 3],⟨areaIndex (1,3,7),true,(86961/500000)⟩⟩,
   .regular ⟨.polynomial 11,[126, 97, 2, 113, 79],⟨areaIndex (0,3,4),true,(230067/1000000)⟩⟩, .regular ⟨.polynomial 12,[0, 14, 122, 114, 88],⟨areaIndex (3,4,8),true,(127133/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 15, 123, 45, 89],⟨areaIndex (3,5,8),true,(13339/100000)⟩⟩, .regular ⟨.polynomial 46,[4, 97, 116, 104, 38],⟨areaIndex (1,3,9),true,(111417/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[117, 97, 4, 2, 20],⟨areaIndex (1,3,8),true,(91529/500000)⟩⟩, .regular ⟨.polynomial 15,[14, 102, 124, 118, 83],⟨areaIndex (0,3,4),true,(115201/500000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 99, 127, 111, 24],⟨areaIndex (0,7,8),true,(106717/1000000)⟩⟩, .regular ⟨.polynomial 48,[114, 100, 112, 5, 25],⟨areaIndex (4,7,8),true,(99951/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[48, 101, 113, 5, 26],⟨areaIndex (5,7,8),true,(22767/200000)⟩⟩, .regular ⟨.polynomial 18,[46, 131, 107, 135, 124, 11, 93],⟨areaIndex (1,5,7),true,(142677/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(142677/1000000)⟩, ⟨areaIndex (5,7,8),true,(22767/200000)⟩, ⟨areaIndex (4,7,8),true,(99951/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(106717/1000000)⟩, ⟨areaIndex (0,3,4),true,(115201/500000)⟩, ⟨areaIndex (1,3,8),true,(91529/500000)⟩,
   ⟨areaIndex (1,3,9),true,(111417/1000000)⟩, ⟨areaIndex (3,5,8),true,(13339/100000)⟩, ⟨areaIndex (3,4,8),true,(127133/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(230067/1000000)⟩, ⟨areaIndex (1,3,7),true,(86961/500000)⟩, ⟨areaIndex (1,2,3),true,(59787/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[18, 115, 132, 24, 62, 5, 16],⟨areaIndex (2,3,7),true,(219993/1000000)⟩⟩, .regular ⟨.polynomial 21,[137, 109, 13, 126, 136, 0, 90],⟨areaIndex (0,2,7),true,(10869/100000)⟩⟩,
   .regular ⟨.polynomial 22,[119, 41, 100, 12, 19, 105, 28],⟨areaIndex (1,8,9),true,(154/625)⟩⟩, .regular ⟨.polynomial 51,[16, 106, 111, 11, 113, 10, 32],⟨areaIndex (2,3,8),true,(198713/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[141, 107, 15, 7, 22, 119, 101],⟨areaIndex (2,7,8),true,(105433/1000000)⟩⟩, .regular ⟨.polynomial 29,[109, 120, 22, 108, 11, 7, 95],⟨areaIndex (7,8,9),true,(681/6250)⟩⟩,
   .regular ⟨.polynomial 30,[142, 101, 18],⟨areaIndex (1,3,5),true,(94819/125000)⟩⟩, .regular ⟨.polynomial 31,[104, 138, 12],⟨areaIndex (0,1,8),false,(546039/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[35, 11, 123],⟨areaIndex (0,1,8),true,(354341/1000000)⟩⟩, .regular ⟨.polynomial 52,[140, 12, 112],⟨areaIndex (0,3,7),true,(292717/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[128, 125, 12],⟨areaIndex (1,4,8),true,(285951/1000000)⟩⟩, .regular ⟨.polynomial 54,[98, 8, 109],⟨areaIndex (1,4,8),false,(452911/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(452911/1000000)⟩, ⟨areaIndex (1,4,8),true,(285951/1000000)⟩, ⟨areaIndex (0,3,7),true,(292717/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(354341/1000000)⟩, ⟨areaIndex (0,1,8),false,(546039/1000000)⟩, ⟨areaIndex (1,3,5),true,(94819/125000)⟩,
   ⟨areaIndex (7,8,9),true,(681/6250)⟩, ⟨areaIndex (2,7,8),true,(105433/1000000)⟩, ⟨areaIndex (2,3,8),true,(198713/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(154/625)⟩, ⟨areaIndex (0,2,7),true,(10869/100000)⟩, ⟨areaIndex (2,3,7),true,(219993/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[12, 127, 13],⟨areaIndex (1,5,8),true,(43689/125000)⟩⟩, .regular ⟨.polynomial 38,[26],⟨areaIndex (2,3,4),false,(64961/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[111, 19, 145, 5, 18, 137],⟨areaIndex (3,4,8),true,(129813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[7, 130, 18, 42, 33, 26, 11],⟨areaIndex (2,3,7),true,(241147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[8, 131, 19, 43, 146, 22, 118],⟨areaIndex (3,7,9),true,(64139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[111, 1, 7, 15, 146, 30, 124],⟨areaIndex (4,5,7),true,(177587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[108, 3, 7, 23, 108],⟨areaIndex (1,3,8),false,(184211/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[7, 21, 134, 137, 115, 39],⟨areaIndex (0,4,7),false,(283001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[8, 22, 135, 138, 143, 25],⟨areaIndex (1,3,7),true,(180093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[9, 23, 136, 139, 38, 18],⟨areaIndex (1,7,9),true,(12223/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[10, 24, 137, 140, 110, 43],⟨areaIndex (4,5,7),false,(265317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[108, 5, 131, 133, 9, 107],⟨areaIndex (3,4,7),false,(455197/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(455197/1000000)⟩, ⟨areaIndex (4,5,7),false,(265317/1000000)⟩, ⟨areaIndex (1,7,9),true,(12223/62500)⟩,
   ⟨areaIndex (1,3,7),true,(180093/1000000)⟩, ⟨areaIndex (0,4,7),false,(283001/1000000)⟩, ⟨areaIndex (1,3,8),false,(184211/500000)⟩,
   ⟨areaIndex (4,5,7),true,(177587/1000000)⟩, ⟨areaIndex (3,7,9),true,(64139/500000)⟩, ⟨areaIndex (2,3,7),true,(241147/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(129813/1000000)⟩, ⟨areaIndex (2,3,4),false,(64961/100000)⟩, ⟨areaIndex (1,5,8),true,(43689/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[0, 26, 127, 9, 116, 4],⟨areaIndex (0,4,8),false,(60941/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 27, 128, 10, 148, 4],⟨areaIndex (1,3,8),true,(48287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 28, 129, 11, 32, 43, 4],⟨areaIndex (1,8,9),true,(4014/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[3, 29, 130, 12, 111, 4],⟨areaIndex (4,5,8),false,(22161/100000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 131],⟨areaIndex (0,2,3),true,(705283/1000000)⟩⟩, .regular ⟨.polynomial 41,[144, 23],⟨areaIndex (1,4,9),true,(70881/100000)⟩⟩,
   .regular ⟨.polynomial 44,[117, 3, 128],⟨areaIndex (1,4,8),false,(88483/200000)⟩⟩, .regular ⟨.polynomial 3,[141, 139, 13],⟨areaIndex (2,4,5),true,(363587/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[168, 161, 167, 36, 128],⟨areaIndex (0,3,5),true,(232249/1000000)⟩⟩, .regular ⟨.polynomial 7,[159, 39, 157, 156, 120],⟨areaIndex (1,2,3),true,(60347/500000)⟩⟩,
   .regular ⟨.polynomial 8,[157, 149, 8, 152, 3],⟨areaIndex (1,3,7),true,(186487/1000000)⟩⟩, .regular ⟨.polynomial 12,[39, 9, 166, 158, 132],⟨areaIndex (3,4,8),true,(132641/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(132641/1000000)⟩, ⟨areaIndex (1,3,7),true,(186487/1000000)⟩, ⟨areaIndex (1,2,3),true,(60347/500000)⟩,
   ⟨areaIndex (0,3,5),true,(232249/1000000)⟩, ⟨areaIndex (2,4,5),true,(363587/1000000)⟩, ⟨areaIndex (1,4,8),false,(88483/200000)⟩,
   ⟨areaIndex (1,4,9),true,(70881/100000)⟩, ⟨areaIndex (0,2,3),true,(705283/1000000)⟩, ⟨areaIndex (4,5,8),false,(22161/100000)⟩,
   ⟨areaIndex (1,8,9),true,(4014/15625)⟩, ⟨areaIndex (1,3,8),true,(48287/250000)⟩, ⟨areaIndex (0,4,8),false,(60941/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[3, 10, 167, 29, 133],⟨areaIndex (3,5,8),true,(140377/1000000)⟩⟩, .regular ⟨.polynomial 46,[3, 141, 160, 148, 23],⟨areaIndex (1,3,9),true,(116633/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[161, 141, 3, 2, 14],⟨areaIndex (1,3,8),true,(19613/100000)⟩⟩, .regular ⟨.polynomial 47,[30, 142, 170, 154, 20],⟨areaIndex (0,7,8),true,(112921/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[29, 143, 155, 4, 21],⟨areaIndex (4,7,8),true,(1651/15625)⟩⟩, .regular ⟨.polynomial 49,[28, 144, 156, 4, 22],⟨areaIndex (5,7,8),true,(123661/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[178, 150, 9, 167, 177, 26, 131],⟨areaIndex (0,2,7),true,(110711/1000000)⟩⟩, .regular ⟨.polynomial 22,[32, 26, 141, 8, 13, 146, 19],⟨areaIndex (1,8,9),true,(131749/500000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 147, 152, 8, 154, 7, 21],⟨areaIndex (2,3,8),true,(44629/200000)⟩⟩, .regular ⟨.polynomial 27,[182, 148, 11, 5, 16, 160, 142],⟨areaIndex (2,7,8),true,(26721/250000)⟩⟩,
   .regular ⟨.polynomial 29,[150, 161, 16, 149, 8, 5, 136],⟨areaIndex (7,8,9),true,(22161/200000)⟩⟩, .regular ⟨.polynomial 30,[183, 142, 14],⟨areaIndex (1,3,5),true,(75871/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(75871/100000)⟩, ⟨areaIndex (7,8,9),true,(22161/200000)⟩, ⟨areaIndex (2,7,8),true,(26721/250000)⟩,
   ⟨areaIndex (2,3,8),true,(44629/200000)⟩, ⟨areaIndex (1,8,9),true,(131749/500000)⟩, ⟨areaIndex (0,2,7),true,(110711/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(123661/1000000)⟩, ⟨areaIndex (4,7,8),true,(1651/15625)⟩, ⟨areaIndex (0,7,8),true,(112921/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(19613/100000)⟩, ⟨areaIndex (1,3,9),true,(116633/1000000)⟩, ⟨areaIndex (3,5,8),true,(140377/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[145, 179, 9],⟨areaIndex (0,1,8),false,(532967/1000000)⟩⟩, .regular ⟨.polynomial 32,[76, 9, 164],⟨areaIndex (0,1,8),true,(72109/200000)⟩⟩,
   .regular ⟨.polynomial 52,[181, 10, 153],⟨areaIndex (0,3,7),true,(298921/1000000)⟩⟩, .regular ⟨.polynomial 53,[169, 166, 10],⟨areaIndex (1,4,8),true,(18229/62500)⟩⟩,
   .regular ⟨.polynomial 54,[139, 8, 150],⟨areaIndex (1,4,8),false,(435813/1000000)⟩⟩, .regular ⟨.polynomial 55,[17, 156, 12],⟨areaIndex (3,4,7),true,(66261/200000)⟩⟩,
   .regular ⟨.polynomial 38,[22],⟨areaIndex (2,3,4),false,(636413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[152, 16, 186, 5, 59, 178],⟨areaIndex (3,4,8),true,(33369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[153, 17, 187, 6, 23, 8],⟨areaIndex (3,5,8),true,(141237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[8, 172, 17, 84, 28, 23, 12],⟨areaIndex (2,3,7),true,(31553/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[9, 173, 18, 85, 188, 20, 160],⟨areaIndex (3,7,9),true,(130463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[153, 1, 8, 16, 188, 27, 166],⟨areaIndex (4,5,7),true,(183809/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(183809/1000000)⟩, ⟨areaIndex (3,7,9),true,(130463/1000000)⟩, ⟨areaIndex (2,3,7),true,(31553/125000)⟩,
   ⟨areaIndex (3,5,8),true,(141237/1000000)⟩, ⟨areaIndex (3,4,8),true,(33369/250000)⟩, ⟨areaIndex (2,3,4),false,(636413/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(66261/200000)⟩, ⟨areaIndex (1,4,8),false,(435813/1000000)⟩, ⟨areaIndex (1,4,8),true,(18229/62500)⟩,
   ⟨areaIndex (0,3,7),true,(298921/1000000)⟩, ⟨areaIndex (0,1,8),true,(72109/200000)⟩, ⟨areaIndex (0,1,8),false,(532967/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[150, 6, 178, 25, 195, 27, 189],⟨areaIndex (0,5,7),true,(54757/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[151, 7, 179, 26, 151],⟨areaIndex (1,3,7),false,(359881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[152, 6, 10, 23, 152],⟨areaIndex (1,3,8),false,(179523/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[10, 22, 178, 181, 159, 38],⟨areaIndex (0,4,7),false,(138601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[11, 23, 179, 182, 187, 25],⟨areaIndex (1,3,7),true,(47487/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[12, 24, 180, 183, 35, 21],⟨areaIndex (1,7,9),true,(51871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[13, 25, 181, 184, 154, 38],⟨areaIndex (4,5,7),false,(25947/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[152, 7, 175, 177, 12, 151],⟨areaIndex (3,4,7),false,(55883/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[0, 27, 171, 12, 160, 4],⟨areaIndex (0,4,8),false,(149629/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 28, 172, 13, 192, 4],⟨areaIndex (1,3,8),true,(201079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 29, 173, 14, 32, 40, 4],⟨areaIndex (1,8,9),true,(4171/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[3, 30, 174, 15, 155, 4],⟨areaIndex (4,5,8),false,(109263/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(109263/500000)⟩, ⟨areaIndex (1,8,9),true,(4171/15625)⟩, ⟨areaIndex (1,3,8),true,(201079/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(149629/500000)⟩, ⟨areaIndex (3,4,7),false,(55883/125000)⟩, ⟨areaIndex (4,5,7),false,(25947/100000)⟩,
   ⟨areaIndex (1,7,9),true,(51871/250000)⟩, ⟨areaIndex (1,3,7),true,(47487/250000)⟩, ⟨areaIndex (0,4,7),false,(138601/500000)⟩,
   ⟨areaIndex (1,3,8),false,(179523/500000)⟩, ⟨areaIndex (1,3,7),false,(359881/1000000)⟩, ⟨areaIndex (0,5,7),true,(54757/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[26, 175],⟨areaIndex (0,2,3),true,(353367/500000)⟩⟩, .regular ⟨.polynomial 41,[188, 26],⟨areaIndex (1,4,9),true,(142131/200000)⟩⟩,
   .regular ⟨.polynomial 44,[161, 3, 172],⟨areaIndex (1,4,8),false,(432367/1000000)⟩⟩, .regular ⟨.polynomial 3,[185, 183, 15],⟨areaIndex (2,4,5),true,(369809/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 179, 34],⟨areaIndex (3,5,7),true,(178949/500000)⟩⟩, .regular ⟨.polynomial 7,[203, 39, 201, 200, 164],⟨areaIndex (1,2,3),true,(122531/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[201, 193, 8, 196, 3],⟨areaIndex (1,3,7),true,(192527/1000000)⟩⟩, .regular ⟨.polynomial 12,[83, 9, 210, 202, 176],⟨areaIndex (3,4,8),true,(134863/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 184, 203, 191, 25],⟨areaIndex (1,3,9),true,(2983/25000)⟩⟩, .regular ⟨.polynomial 14,[204, 184, 2, 1, 13],⟨areaIndex (1,3,8),true,(202447/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 22, 200, 5, 14],⟨areaIndex (1,5,7),true,(19201/125000)⟩⟩, .regular ⟨.polynomial 58,[0, 186, 198, 6, 21],⟨areaIndex (5,7,8),true,(66091/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(66091/500000)⟩, ⟨areaIndex (1,5,7),true,(19201/125000)⟩, ⟨areaIndex (1,3,8),true,(202447/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(2983/25000)⟩, ⟨areaIndex (3,4,8),true,(134863/1000000)⟩, ⟨areaIndex (1,3,7),true,(192527/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(122531/1000000)⟩, ⟨areaIndex (3,5,7),true,(178949/500000)⟩, ⟨areaIndex (2,4,5),true,(369809/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(432367/1000000)⟩, ⟨areaIndex (1,4,9),true,(142131/200000)⟩, ⟨areaIndex (0,2,3),true,(353367/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[34, 187, 215, 199, 21],⟨areaIndex (0,7,8),true,(117477/1000000)⟩⟩, .regular ⟨.polynomial 48,[33, 188, 200, 5, 22],⟨areaIndex (4,7,8),true,(55239/500000)⟩⟩,
   .regular ⟨.polynomial 21,[222, 194, 53, 211, 221, 28, 175],⟨areaIndex (0,2,7),true,(5589/50000)⟩⟩, .regular ⟨.polynomial 22,[35, 28, 185, 8, 13, 190, 19],⟨areaIndex (1,8,9),true,(272997/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[217, 191, 28, 219, 27, 8, 24],⟨areaIndex (3,5,8),true,(36537/250000)⟩⟩, .regular ⟨.polynomial 51,[13, 192, 197, 9, 199, 0, 22],⟨areaIndex (2,3,8),true,(58317/250000)⟩⟩,
   .regular ⟨.polynomial 27,[227, 193, 12, 5, 17, 205, 187],⟨areaIndex (2,7,8),true,(107979/1000000)⟩⟩, .regular ⟨.polynomial 29,[195, 206, 17, 194, 10, 5, 181],⟨areaIndex (7,8,9),true,(112119/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[189, 223, 10],⟨areaIndex (0,1,8),false,(10533/20000)⟩⟩, .regular ⟨.polynomial 32,[120, 8, 208],⟨areaIndex (0,1,8),true,(365101/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[43, 30, 26],⟨areaIndex (0,3,4),false,(85069/200000)⟩⟩, .regular ⟨.polynomial 52,[226, 10, 198],⟨areaIndex (0,3,7),true,(303477/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(303477/1000000)⟩, ⟨areaIndex (0,3,4),false,(85069/200000)⟩, ⟨areaIndex (0,1,8),true,(365101/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(10533/20000)⟩, ⟨areaIndex (7,8,9),true,(112119/1000000)⟩, ⟨areaIndex (2,7,8),true,(107979/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(58317/250000)⟩, ⟨areaIndex (3,5,8),true,(36537/250000)⟩, ⟨areaIndex (1,8,9),true,(272997/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5589/50000)⟩, ⟨areaIndex (4,7,8),true,(55239/500000)⟩, ⟨areaIndex (0,7,8),true,(117477/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 53,[214, 211, 10],⟨areaIndex (1,4,8),true,(148239/500000)⟩⟩, .regular ⟨.polynomial 54,[184, 9, 195],⟨areaIndex (1,4,8),false,(213157/500000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 201, 12],⟨areaIndex (3,4,7),true,(338341/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 202, 15],⟨areaIndex (3,5,7),true,(37133/100000)⟩⟩,
   .regular ⟨.polynomial 38,[24],⟨areaIndex (2,3,4),false,(630191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[198, 19, 232, 7, 105, 224],⟨areaIndex (3,4,8),true,(135247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[9, 217, 17, 129, 29, 24, 12],⟨areaIndex (2,3,7),true,(129103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[10, 218, 18, 130, 233, 22, 205],⟨areaIndex (3,7,9),true,(32929/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[198, 1, 8, 17, 233, 28, 211],⟨areaIndex (4,5,7),true,(187313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[195, 6, 223, 26, 195],⟨areaIndex (1,3,7),false,(70569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[196, 4, 9, 24, 196],⟨areaIndex (1,3,8),false,(352461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[9, 21, 222, 225, 203, 38],⟨areaIndex (0,4,7),false,(273943/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(273943/1000000)⟩, ⟨areaIndex (1,3,8),false,(352461/1000000)⟩, ⟨areaIndex (1,3,7),false,(70569/200000)⟩,
   ⟨areaIndex (4,5,7),true,(187313/1000000)⟩, ⟨areaIndex (3,7,9),true,(32929/250000)⟩, ⟨areaIndex (2,3,7),true,(129103/500000)⟩,
   ⟨areaIndex (3,4,8),true,(135247/1000000)⟩, ⟨areaIndex (2,3,4),false,(630191/1000000)⟩, ⟨areaIndex (3,5,7),true,(37133/100000)⟩,
   ⟨areaIndex (3,4,7),true,(338341/1000000)⟩, ⟨areaIndex (1,4,8),false,(213157/500000)⟩, ⟨areaIndex (1,4,8),true,(148239/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[10, 22, 223, 226, 231, 26],⟨areaIndex (1,3,7),true,(195559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[11, 23, 224, 227, 197, 37],⟨areaIndex (4,5,7),false,(256331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[9, 8, 219, 20, 9],⟨areaIndex (2,4,8),false,(65419/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[196, 6, 219, 221, 10, 195],⟨areaIndex (3,4,7),false,(443229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,8, false⟩,[197, 7, 220, 222, 1, 40],⟨areaIndex (4,7,8),false,(101597/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 27, 216, 11, 18, 5],⟨areaIndex (0,4,8),false,(289899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 28, 217, 12, 237, 5],⟨areaIndex (1,3,8),true,(20529/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[3, 29, 218, 13, 199, 5],⟨areaIndex (4,5,8),false,(2711/12500)⟩⟩,
   .regular ⟨.polynomial 40,[25, 219],⟨areaIndex (0,2,3),true,(707829/1000000)⟩⟩, .regular ⟨.polynomial 41,[232, 25],⟨areaIndex (1,4,9),true,(711969/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 226, 18],⟨areaIndex (2,3,5),true,(90317/125000)⟩⟩, .regular ⟨.polynomial 3,[229, 227, 14],⟨areaIndex (2,4,5),true,(373313/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(373313/1000000)⟩, ⟨areaIndex (2,3,5),true,(90317/125000)⟩, ⟨areaIndex (1,4,9),true,(711969/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(707829/1000000)⟩, ⟨areaIndex (4,5,8),false,(2711/12500)⟩, ⟨areaIndex (1,3,8),true,(20529/100000)⟩,
   ⟨areaIndex (0,4,8),false,(289899/1000000)⟩, ⟨areaIndex (4,7,8),false,(101597/500000)⟩, ⟨areaIndex (3,4,7),false,(443229/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(65419/250000)⟩, ⟨areaIndex (4,5,7),false,(256331/1000000)⟩, ⟨areaIndex (1,3,7),true,(195559/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 62,[18, 223, 34],⟨areaIndex (3,4,7),true,(13549/40000)⟩⟩, .regular ⟨.polynomial 7,[247, 40, 245, 244, 208],⟨areaIndex (1,2,3),true,(123477/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[245, 237, 7, 240, 24],⟨areaIndex (1,3,7),true,(196179/1000000)⟩⟩, .regular ⟨.polynomial 12,[127, 8, 254, 246, 220],⟨areaIndex (3,4,8),true,(136043/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 228, 247, 235, 23],⟨areaIndex (1,3,9),true,(60319/500000)⟩⟩, .regular ⟨.polynomial 14,[248, 228, 2, 1, 13],⟨areaIndex (1,3,8),true,(25729/125000)⟩⟩,
   .regular ⟨.polynomial 17,[261, 6, 255, 173, 214],⟨areaIndex (0,2,5),true,(65337/500000)⟩⟩, .regular ⟨.polynomial 63,[4, 237, 245, 24, 15],⟨areaIndex (1,2,7),true,(4767/50000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 23, 246, 28, 16],⟨areaIndex (1,5,7),true,(160821/1000000)⟩⟩, .regular ⟨.polynomial 64,[247, 232, 244, 8, 16],⟨areaIndex (1,3,7),true,(49399/250000)⟩⟩,
   .regular ⟨.polynomial 58,[1, 233, 245, 30, 24],⟨areaIndex (5,7,8),true,(7013/50000)⟩⟩, .regular ⟨.polynomial 47,[37, 234, 262, 246, 24],⟨areaIndex (0,7,8),true,(60437/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(60437/500000)⟩, ⟨areaIndex (5,7,8),true,(7013/50000)⟩, ⟨areaIndex (1,3,7),true,(49399/250000)⟩,
   ⟨areaIndex (1,5,7),true,(160821/1000000)⟩, ⟨areaIndex (1,2,7),true,(4767/50000)⟩, ⟨areaIndex (0,2,5),true,(65337/500000)⟩,
   ⟨areaIndex (1,3,8),true,(25729/125000)⟩, ⟨areaIndex (1,3,9),true,(60319/500000)⟩, ⟨areaIndex (3,4,8),true,(136043/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(196179/1000000)⟩, ⟨areaIndex (1,2,3),true,(123477/1000000)⟩, ⟨areaIndex (3,4,7),true,(13549/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[35, 235, 247, 8, 25],⟨areaIndex (4,7,8),true,(28531/250000)⟩⟩, .regular ⟨.polynomial 65,[137, 241, 12, 6, 37, 13, 179],⟨areaIndex (0,4,7),true,(197333/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[270, 242, 101, 6, 269, 31, 223],⟨areaIndex (0,2,7),true,(112883/1000000)⟩⟩, .regular ⟨.polynomial 22,[38, 31, 233, 5, 17, 238, 23],⟨areaIndex (1,8,9),true,(278953/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[265, 239, 31, 267, 75, 12, 28],⟨areaIndex (3,5,8),true,(37387/250000)⟩⟩, .regular ⟨.polynomial 51,[17, 240, 245, 13, 247, 0, 27],⟨areaIndex (2,3,8),true,(119529/500000)⟩⟩,
   .regular ⟨.polynomial 27,[275, 241, 16, 6, 21, 253, 235],⟨areaIndex (2,7,8),true,(108749/1000000)⟩⟩, .regular ⟨.polynomial 29,[243, 254, 21, 242, 14, 6, 229],⟨areaIndex (7,8,9),true,(113021/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[237, 271, 14],⟨areaIndex (0,1,8),false,(104653/200000)⟩⟩, .regular ⟨.polynomial 32,[168, 9, 256],⟨areaIndex (0,1,8),true,(184249/500000)⟩⟩,
   .regular ⟨.polynomial 60,[46, 34, 30],⟨areaIndex (0,3,4),false,(82739/200000)⟩⟩, .regular ⟨.polynomial 52,[274, 11, 246],⟨areaIndex (0,3,7),true,(153437/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(153437/500000)⟩, ⟨areaIndex (0,3,4),false,(82739/200000)⟩, ⟨areaIndex (0,1,8),true,(184249/500000)⟩,
   ⟨areaIndex (0,1,8),false,(104653/200000)⟩, ⟨areaIndex (7,8,9),true,(113021/1000000)⟩, ⟨areaIndex (2,7,8),true,(108749/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(119529/500000)⟩, ⟨areaIndex (3,5,8),true,(37387/250000)⟩, ⟨areaIndex (1,8,9),true,(278953/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(112883/1000000)⟩, ⟨areaIndex (0,4,7),true,(197333/1000000)⟩, ⟨areaIndex (4,7,8),true,(28531/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 66,[16, 262, 254],⟨areaIndex (1,2,4),true,(14067/50000)⟩⟩, .regular ⟨.polynomial 53,[263, 260, 12],⟨areaIndex (1,4,8),true,(75031/250000)⟩⟩,
   .regular ⟨.polynomial 54,[233, 10, 244],⟨areaIndex (1,4,8),false,(210179/500000)⟩⟩, .regular ⟨.polynomial 55,[23, 250, 14],⟨areaIndex (3,4,7),true,(343167/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 251, 17],⟨areaIndex (3,5,7),true,(47851/125000)⟩⟩, .support 36 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 234] ⟨areaIndex (1,2,5),true,(37007/250000)⟩,
   .regular ⟨.polynomial 37,[31],⟨areaIndex (3,4,5),false,(34683/125000)⟩⟩, .regular ⟨.polynomial 38,[31],⟨areaIndex (2,3,4),false,(626687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[249, 26, 283, 10, 156, 275],⟨areaIndex (3,4,8),true,(27239/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[12, 268, 21, 180, 36, 31, 15],⟨areaIndex (2,3,7),true,(16343/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[13, 269, 22, 181, 284, 29, 256],⟨areaIndex (3,7,9),true,(66221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[249, 1, 11, 20, 284, 35, 262],⟨areaIndex (4,5,7),true,(23697/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(23697/125000)⟩, ⟨areaIndex (3,7,9),true,(66221/500000)⟩, ⟨areaIndex (2,3,7),true,(16343/62500)⟩,
   ⟨areaIndex (3,4,8),true,(27239/200000)⟩, ⟨areaIndex (2,3,4),false,(626687/1000000)⟩, ⟨areaIndex (3,4,5),false,(34683/125000)⟩,
   ⟨areaIndex (1,2,5),true,(37007/250000)⟩, ⟨areaIndex (3,5,7),true,(47851/125000)⟩, ⟨areaIndex (3,4,7),true,(343167/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(210179/500000)⟩, ⟨areaIndex (1,4,8),true,(75031/250000)⟩, ⟨areaIndex (1,2,4),true,(14067/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[246, 8, 274, 26, 246],⟨areaIndex (1,3,7),false,(348019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[247, 4, 11, 31, 247],⟨areaIndex (1,3,8),false,(347867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[11, 25, 273, 276, 254, 44],⟨areaIndex (0,4,7),false,(270509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[12, 26, 274, 277, 282, 33],⟨areaIndex (1,3,7),true,(99539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[13, 27, 275, 278, 248, 44],⟨areaIndex (4,5,7),false,(127177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[9, 8, 270, 23, 9],⟨areaIndex (2,4,8),false,(125717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[247, 6, 270, 272, 10, 11],⟨areaIndex (3,4,7),false,(87891/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,8, false⟩,[248, 7, 271, 273, 1, 47],⟨areaIndex (4,7,8),false,(98283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 31, 267, 11, 21, 5],⟨areaIndex (0,4,8),false,(281771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[2, 32, 268, 12, 21, 31],⟨areaIndex (0,7,8),true,(60727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 33, 269, 13, 289, 6],⟨areaIndex (1,3,8),true,(104283/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 34, 270, 14, 16, 6],⟨areaIndex (4,5,8),false,(3306/15625)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(3306/15625)⟩, ⟨areaIndex (1,3,8),true,(104283/500000)⟩, ⟨areaIndex (0,7,8),true,(60727/500000)⟩,
   ⟨areaIndex (0,4,8),false,(281771/1000000)⟩, ⟨areaIndex (4,7,8),false,(98283/500000)⟩, ⟨areaIndex (3,4,7),false,(87891/200000)⟩,
   ⟨areaIndex (2,4,8),false,(125717/500000)⟩, ⟨areaIndex (4,5,7),false,(127177/500000)⟩, ⟨areaIndex (1,3,7),true,(99539/500000)⟩,
   ⟨areaIndex (0,4,7),false,(270509/1000000)⟩, ⟨areaIndex (1,3,8),false,(347867/1000000)⟩, ⟨areaIndex (1,3,7),false,(348019/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 40,[29, 271],⟨areaIndex (0,2,3),true,(708599/1000000)⟩⟩, .regular ⟨.polynomial 41,[284, 29],⟨areaIndex (1,4,9),true,(712871/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[197, 4, 285],⟨areaIndex (0,1,8),true,(184539/500000)⟩⟩, .regular ⟨.polynomial 67,[302, 5, 274],⟨areaIndex (0,3,7),true,(153727/500000)⟩⟩,
   .regular ⟨.polynomial 3,[282, 280, 16],⟨areaIndex (2,4,5),true,(46947/125000)⟩⟩, .regular ⟨.polynomial 62,[20, 276, 40],⟨areaIndex (3,4,7),true,(343319/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[29, 49, 298, 297, 261],⟨areaIndex (1,2,3),true,(124297/1000000)⟩⟩, .regular ⟨.polynomial 8,[298, 290, 8, 293, 28],⟨areaIndex (1,3,7),true,(199683/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[180, 9, 307, 299, 273],⟨areaIndex (3,4,8),true,(68481/500000)⟩⟩, .regular ⟨.polynomial 46,[2, 281, 300, 288, 25],⟨areaIndex (1,3,9),true,(60717/500000)⟩⟩,
   .regular ⟨.polynomial 14,[301, 281, 2, 1, 15],⟨areaIndex (1,3,8),true,(104551/500000)⟩⟩, .regular ⟨.polynomial 17,[314, 6, 308, 29, 267],⟨areaIndex (0,2,5),true,(4111/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(4111/31250)⟩, ⟨areaIndex (1,3,8),true,(104551/500000)⟩, ⟨areaIndex (1,3,9),true,(60717/500000)⟩,
   ⟨areaIndex (3,4,8),true,(68481/500000)⟩, ⟨areaIndex (1,3,7),true,(199683/1000000)⟩, ⟨areaIndex (1,2,3),true,(124297/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(343319/1000000)⟩, ⟨areaIndex (2,4,5),true,(46947/125000)⟩, ⟨areaIndex (0,3,7),true,(153727/500000)⟩,
   ⟨areaIndex (0,1,8),true,(184539/500000)⟩, ⟨areaIndex (1,4,9),true,(712871/1000000)⟩, ⟨areaIndex (0,2,3),true,(708599/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 68,[8, 298, 46, 4, 17],⟨areaIndex (0,1,7),true,(15473/100000)⟩⟩, .regular ⟨.polynomial 63,[5, 291, 299, 27, 18],⟨areaIndex (1,2,7),true,(19519/200000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 26, 300, 33, 19],⟨areaIndex (1,5,7),true,(167153/1000000)⟩⟩, .regular ⟨.polynomial 64,[301, 286, 298, 9, 19],⟨areaIndex (1,3,7),true,(6451/31250)⟩⟩,
   .regular ⟨.polynomial 58,[1, 287, 299, 35, 27],⟨areaIndex (5,7,8),true,(36741/250000)⟩⟩, .regular ⟨.polynomial 69,[295, 36, 293, 11, 24],⟨areaIndex (2,3,7),true,(53099/200000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 289, 317, 301, 28],⟨areaIndex (0,7,8),true,(123533/1000000)⟩⟩, .regular ⟨.polynomial 48,[41, 290, 302, 10, 29],⟨areaIndex (4,7,8),true,(29213/250000)⟩⟩,
   .regular ⟨.polynomial 65,[192, 296, 14, 8, 16, 15, 234],⟨areaIndex (0,4,7),true,(50183/250000)⟩⟩, .regular ⟨.polynomial 21,[325, 297, 156, 7, 324, 3, 278],⟨areaIndex (0,2,7),true,(28527/250000)⟩⟩,
   .regular ⟨.polynomial 22,[44, 35, 288, 6, 20, 293, 27],⟨areaIndex (1,8,9),true,(142499/500000)⟩⟩, .regular ⟨.polynomial 59,[320, 294, 35, 322, 130, 14, 32],⟨areaIndex (3,5,8),true,(38149/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(38149/250000)⟩, ⟨areaIndex (1,8,9),true,(142499/500000)⟩, ⟨areaIndex (0,2,7),true,(28527/250000)⟩,
   ⟨areaIndex (0,4,7),true,(50183/250000)⟩, ⟨areaIndex (4,7,8),true,(29213/250000)⟩, ⟨areaIndex (0,7,8),true,(123533/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53099/200000)⟩, ⟨areaIndex (5,7,8),true,(36741/250000)⟩, ⟨areaIndex (1,3,7),true,(6451/31250)⟩,
   ⟨areaIndex (1,5,7),true,(167153/1000000)⟩, ⟨areaIndex (1,2,7),true,(19519/200000)⟩, ⟨areaIndex (0,1,7),true,(15473/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[19, 295, 300, 15, 302, 0, 31],⟨areaIndex (2,3,8),true,(121597/500000)⟩⟩, .regular ⟨.polynomial 27,[330, 296, 18, 6, 24, 308, 290],⟨areaIndex (2,7,8),true,(54679/500000)⟩⟩,
   .regular ⟨.polynomial 29,[298, 309, 24, 297, 16, 6, 284],⟨areaIndex (7,8,9),true,(56833/500000)⟩⟩, .regular ⟨.polynomial 31,[292, 326, 16],⟨areaIndex (0,1,8),false,(103999/200000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 9, 311],⟨areaIndex (0,1,8),true,(371263/1000000)⟩⟩, .regular ⟨.polynomial 60,[25, 38, 34],⟨areaIndex (0,3,4),false,(40251/100000)⟩⟩,
   .regular ⟨.polynomial 52,[329, 11, 301],⟨areaIndex (0,3,7),true,(309533/1000000)⟩⟩, .regular ⟨.polynomial 66,[17, 317, 309],⟨areaIndex (1,2,4),true,(56719/200000)⟩⟩,
   .regular ⟨.polynomial 53,[318, 315, 12],⟨areaIndex (1,4,8),true,(75713/250000)⟩⟩, .regular ⟨.polynomial 54,[288, 10, 299],⟨areaIndex (1,4,8),false,(414313/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 310, 53],⟨areaIndex (2,3,5),true,(741303/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 306, 15],⟨areaIndex (3,4,7),true,(173407/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(173407/500000)⟩, ⟨areaIndex (2,3,5),true,(741303/1000000)⟩, ⟨areaIndex (1,4,8),false,(414313/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(75713/250000)⟩, ⟨areaIndex (1,2,4),true,(56719/200000)⟩, ⟨areaIndex (0,3,7),true,(309533/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(40251/100000)⟩, ⟨areaIndex (0,1,8),true,(371263/1000000)⟩, ⟨areaIndex (0,1,8),false,(103999/200000)⟩,
   ⟨areaIndex (7,8,9),true,(56833/500000)⟩, ⟨areaIndex (2,7,8),true,(54679/500000)⟩, ⟨areaIndex (2,3,8),true,(121597/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 35,[12, 307, 19],⟨areaIndex (3,5,7),true,(4907/12500)⟩⟩, .support 36 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 290] ⟨areaIndex (1,2,5),true,(29843/200000)⟩,
   .regular ⟨.polynomial 37,[3],⟨areaIndex (3,4,5),false,(258697/1000000)⟩⟩, .regular ⟨.polynomial 38,[34],⟨areaIndex (2,3,4),false,(78053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[305, 29, 339, 11, 212, 331],⟨areaIndex (3,4,8),true,(17139/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[13, 324, 22, 28, 339, 31, 311],⟨areaIndex (3,7,9),true,(6651/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[304, 24, 11, 20, 339, 37, 317],⟨areaIndex (4,5,7),true,(191199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[301, 7, 329, 27, 301],⟨areaIndex (1,3,7),false,(86093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[302, 3, 11, 33, 302],⟨areaIndex (1,3,8),false,(172111/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[11, 25, 328, 331, 309, 48],⟨areaIndex (0,4,7),false,(26723/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[12, 26, 329, 332, 302, 46],⟨areaIndex (4,5,7),false,(62869/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[7, 6, 324, 22, 7],⟨areaIndex (2,4,8),false,(122059/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(122059/500000)⟩, ⟨areaIndex (4,5,7),false,(62869/250000)⟩, ⟨areaIndex (0,4,7),false,(26723/100000)⟩,
   ⟨areaIndex (1,3,8),false,(172111/500000)⟩, ⟨areaIndex (1,3,7),false,(86093/250000)⟩, ⟨areaIndex (4,5,7),true,(191199/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6651/50000)⟩, ⟨areaIndex (3,4,8),true,(17139/125000)⟩, ⟨areaIndex (2,3,4),false,(78053/125000)⟩,
   ⟨areaIndex (3,4,5),false,(258697/1000000)⟩, ⟨areaIndex (1,2,5),true,(29843/200000)⟩, ⟨areaIndex (3,5,7),true,(4907/12500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[301, 5, 324, 326, 8, 9],⟨areaIndex (3,4,7),false,(434459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,8, false⟩,[302, 6, 325, 327, 1, 49],⟨areaIndex (4,7,8),false,(95521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 30, 321, 9, 20, 4],⟨areaIndex (0,4,8),false,(34207/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[2, 31, 322, 10, 20, 30],⟨areaIndex (0,7,8),true,(6311/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 32, 323, 11, 343, 36],⟨areaIndex (1,3,8),true,(42741/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 33, 324, 12, 14, 6],⟨areaIndex (4,5,8),false,(100521/500000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 325],⟨areaIndex (0,2,3),true,(88651/125000)⟩⟩, .regular ⟨.polynomial 41,[338, 28],⟨areaIndex (1,4,9),true,(178379/250000)⟩⟩,
   .regular ⟨.polynomial 67,[355, 4, 327],⟨areaIndex (0,3,7),true,(15611/50000)⟩⟩, .regular ⟨.polynomial 3,[335, 333, 14],⟨areaIndex (2,4,5),true,(377199/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 329, 38],⟨areaIndex (3,4,7),true,(86741/250000)⟩⟩, .regular ⟨.polynomial 7,[27, 49, 351, 350, 314],⟨areaIndex (1,2,3),true,(4997/40000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(4997/40000)⟩, ⟨areaIndex (3,4,7),true,(86741/250000)⟩, ⟨areaIndex (2,4,5),true,(377199/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(15611/50000)⟩, ⟨areaIndex (1,4,9),true,(178379/250000)⟩, ⟨areaIndex (0,2,3),true,(88651/125000)⟩,
   ⟨areaIndex (4,5,8),false,(100521/500000)⟩, ⟨areaIndex (1,3,8),true,(42741/200000)⟩, ⟨areaIndex (0,7,8),true,(6311/50000)⟩,
   ⟨areaIndex (0,4,8),false,(34207/125000)⟩, ⟨areaIndex (4,7,8),false,(95521/500000)⟩, ⟨areaIndex (3,4,7),false,(434459/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 12,[232, 7, 359, 351, 325],⟨areaIndex (3,4,8),true,(69201/500000)⟩⟩, .regular ⟨.polynomial 46,[1, 333, 352, 340, 21],⟨areaIndex (1,3,9),true,(7623/62500)⟩⟩,
   .regular ⟨.polynomial 17,[365, 4, 359, 24, 318],⟨areaIndex (0,2,5),true,(66129/500000)⟩⟩, .regular ⟨.polynomial 68,[6, 349, 42, 47, 14],⟨areaIndex (0,1,7),true,(16221/100000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 335, 7, 347, 20],⟨areaIndex (0,7,8),true,(128123/1000000)⟩⟩, .regular ⟨.polynomial 63,[49, 343, 351, 47, 16],⟨areaIndex (1,2,7),true,(5051/50000)⟩⟩,
   .regular ⟨.polynomial 57,[50, 23, 352, 29, 17],⟨areaIndex (1,5,7),true,(87439/500000)⟩⟩, .regular ⟨.polynomial 64,[353, 338, 350, 8, 17],⟨areaIndex (1,3,7),true,(6693/31250)⟩⟩,
   .regular ⟨.polynomial 58,[1, 339, 351, 31, 24],⟨areaIndex (5,7,8),true,(3831/25000)⟩⟩, .regular ⟨.polynomial 69,[347, 32, 345, 10, 22],⟨areaIndex (2,3,7),true,(17093/62500)⟩⟩,
   .regular ⟨.polynomial 48,[37, 341, 353, 9, 20],⟨areaIndex (1,3,8),true,(53701/250000)⟩⟩, .regular ⟨.polynomial 48,[38, 342, 354, 10, 26],⟨areaIndex (4,7,8),true,(23843/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(23843/200000)⟩, ⟨areaIndex (1,3,8),true,(53701/250000)⟩, ⟨areaIndex (2,3,7),true,(17093/62500)⟩,
   ⟨areaIndex (5,7,8),true,(3831/25000)⟩, ⟨areaIndex (1,3,7),true,(6693/31250)⟩, ⟨areaIndex (1,5,7),true,(87439/500000)⟩,
   ⟨areaIndex (1,2,7),true,(5051/50000)⟩, ⟨areaIndex (0,7,8),true,(128123/1000000)⟩, ⟨areaIndex (0,1,7),true,(16221/100000)⟩,
   ⟨areaIndex (0,2,5),true,(66129/500000)⟩, ⟨areaIndex (1,3,9),true,(7623/62500)⟩, ⟨areaIndex (3,4,8),true,(69201/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 65,[244, 348, 13, 9, 15, 14, 286],⟨areaIndex (0,4,7),true,(204063/1000000)⟩⟩, .regular ⟨.polynomial 21,[377, 349, 208, 7, 376, 3, 330],⟨areaIndex (0,2,7),true,(115677/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 32, 340, 6, 18, 345, 25],⟨areaIndex (1,8,9),true,(145653/500000)⟩⟩, .regular ⟨.polynomial 59,[372, 346, 32, 374, 182, 14, 29],⟨areaIndex (3,5,8),true,(19453/125000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 347, 352, 15, 354, 0, 29],⟨areaIndex (2,3,8),true,(24823/100000)⟩⟩, .regular ⟨.polynomial 27,[382, 348, 17, 12, 22, 360, 342],⟨areaIndex (2,7,8),true,(110219/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[350, 361, 22, 349, 16, 6, 336],⟨areaIndex (7,8,9),true,(11419/100000)⟩⟩, .regular ⟨.polynomial 31,[344, 378, 8],⟨areaIndex (0,1,8),false,(514293/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 15, 363],⟨areaIndex (0,1,8),true,(383333/1000000)⟩⟩, .regular ⟨.polynomial 60,[24, 35, 32],⟨areaIndex (0,3,4),false,(389469/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[381, 17, 353],⟨areaIndex (0,3,7),true,(314123/1000000)⟩⟩, .regular ⟨.polynomial 66,[17, 369, 361],⟨areaIndex (1,2,4),true,(14351/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(14351/50000)⟩, ⟨areaIndex (0,3,7),true,(314123/1000000)⟩, ⟨areaIndex (0,3,4),false,(389469/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(383333/1000000)⟩, ⟨areaIndex (0,1,8),false,(514293/1000000)⟩, ⟨areaIndex (7,8,9),true,(11419/100000)⟩,
   ⟨areaIndex (2,7,8),true,(110219/1000000)⟩, ⟨areaIndex (2,3,8),true,(24823/100000)⟩, ⟨areaIndex (3,5,8),true,(19453/125000)⟩,
   ⟨areaIndex (1,8,9),true,(145653/500000)⟩, ⟨areaIndex (0,2,7),true,(115677/1000000)⟩, ⟨areaIndex (0,4,7),true,(204063/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 53,[370, 367, 12],⟨areaIndex (1,4,8),true,(61043/200000)⟩⟩, .regular ⟨.polynomial 54,[340, 10, 351],⟨areaIndex (1,4,8),false,(81601/200000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 362, 49],⟨areaIndex (2,3,5),true,(94881/125000)⟩⟩, .regular ⟨.polynomial 55,[26, 358, 15],⟨areaIndex (3,4,7),true,(350617/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 359, 19],⟨areaIndex (3,5,7),true,(50233/125000)⟩⟩, .support 36 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 342] ⟨areaIndex (1,2,5),true,(151017/1000000)⟩,
   .support 72 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [9, 4] ⟨areaIndex (0,1,4),true,(230447/1000000)⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (3,4,5),false,(30119/125000)⟩⟩,
   .regular ⟨.polynomial 38,[34],⟨areaIndex (2,3,4),false,(622801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[358, 22, 392, 12, 396, 350],⟨areaIndex (1,5,8),false,(23567/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[359, 23, 393, 13, 266, 385],⟨areaIndex (3,4,8),true,(13871/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[15, 378, 30, 31, 398, 1],⟨areaIndex (1,5,7),false,(319039/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(319039/1000000)⟩, ⟨areaIndex (3,4,8),true,(13871/100000)⟩, ⟨areaIndex (1,5,8),false,(23567/40000)⟩,
   ⟨areaIndex (2,3,4),false,(622801/1000000)⟩, ⟨areaIndex (3,4,5),false,(30119/125000)⟩, ⟨areaIndex (0,1,4),true,(230447/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(151017/1000000)⟩, ⟨areaIndex (3,5,7),true,(50233/125000)⟩, ⟨areaIndex (3,4,7),true,(350617/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(94881/125000)⟩, ⟨areaIndex (1,4,8),false,(81601/200000)⟩, ⟨areaIndex (1,4,8),true,(61043/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[16, 379, 31, 32, 394, 34, 366],⟨areaIndex (3,7,9),true,(133851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[359, 27, 14, 23, 394, 39, 372],⟨areaIndex (4,5,7),true,(48307/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[356, 10, 384, 30, 356],⟨areaIndex (1,3,7),false,(340569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[357, 4, 14, 28, 357],⟨areaIndex (1,3,8),false,(340261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[14, 28, 383, 386, 364, 49],⟨areaIndex (0,4,7),false,(263789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[15, 29, 384, 387, 357, 47],⟨areaIndex (4,5,7),false,(123619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[9, 7, 379, 25, 9],⟨areaIndex (2,4,8),false,(235861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[317, 14, 379, 33, 317],⟨areaIndex (2,3,7),false,(51517/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[357, 6, 380, 382, 11, 12],⟨areaIndex (3,4,7),false,(86011/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,8, false⟩,[358, 7, 381, 383, 2, 51],⟨areaIndex (4,7,8),false,(18393/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 34, 377, 11, 24, 5],⟨areaIndex (0,4,8),false,(264709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[2, 35, 378, 12, 24, 34],⟨areaIndex (0,7,8),true,(65603/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(65603/500000)⟩, ⟨areaIndex (0,4,8),false,(264709/1000000)⟩, ⟨areaIndex (4,7,8),false,(18393/100000)⟩,
   ⟨areaIndex (3,4,7),false,(86011/200000)⟩, ⟨areaIndex (2,3,7),false,(51517/125000)⟩, ⟨areaIndex (2,4,8),false,(235861/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(123619/500000)⟩, ⟨areaIndex (0,4,7),false,(263789/1000000)⟩, ⟨areaIndex (1,3,8),false,(340261/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(340569/1000000)⟩, ⟨areaIndex (4,5,7),true,(48307/250000)⟩, ⟨areaIndex (3,7,9),true,(133851/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 36, 379, 13, 399, 40],⟨areaIndex (1,3,8),true,(109579/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 37, 380, 14, 17, 7],⟨areaIndex (4,5,8),false,(19203/100000)⟩⟩,
   .regular ⟨.polynomial 40,[32, 381],⟨areaIndex (0,2,3),true,(710069/1000000)⟩⟩, .regular ⟨.polynomial 41,[394, 32],⟨areaIndex (1,4,9),true,(17851/25000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 411, 3],⟨areaIndex (0,1,3),true,(695491/1000000)⟩⟩, .regular ⟨.polynomial 67,[412, 5, 384],⟨areaIndex (0,3,7),true,(158603/500000)⟩⟩,
   .regular ⟨.polynomial 3,[392, 390, 16],⟨areaIndex (2,4,5),true,(94807/250000)⟩⟩, .regular ⟨.polynomial 62,[20, 386, 43],⟨areaIndex (3,4,7),true,(14037/40000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 413, 419, 288, 380],⟨areaIndex (0,3,5),true,(14539/62500)⟩⟩, .regular ⟨.polynomial 7,[33, 55, 409, 408, 372],⟨areaIndex (1,2,3),true,(31411/250000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 393, 1, 409, 375],⟨areaIndex (0,3,4),true,(115293/500000)⟩⟩, .regular ⟨.polynomial 12,[0, 10, 418, 410, 384],⟨areaIndex (3,4,8),true,(139979/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(139979/1000000)⟩, ⟨areaIndex (0,3,4),true,(115293/500000)⟩, ⟨areaIndex (1,2,3),true,(31411/250000)⟩,
   ⟨areaIndex (0,3,5),true,(14539/62500)⟩, ⟨areaIndex (3,4,7),true,(14037/40000)⟩, ⟨areaIndex (2,4,5),true,(94807/250000)⟩,
   ⟨areaIndex (0,3,7),true,(158603/500000)⟩, ⟨areaIndex (0,1,3),true,(695491/1000000)⟩, ⟨areaIndex (1,4,9),true,(17851/25000)⟩,
   ⟨areaIndex (0,2,3),true,(710069/1000000)⟩, ⟨areaIndex (4,5,8),false,(19203/100000)⟩, ⟨areaIndex (1,3,8),true,(109579/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 46,[2, 392, 411, 399, 27],⟨areaIndex (1,3,9),true,(122393/1000000)⟩⟩, .regular ⟨.polynomial 15,[30, 396, 418, 412, 377],⟨areaIndex (0,3,4),true,(232261/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[425, 7, 419, 32, 378],⟨areaIndex (0,2,5),true,(6661/50000)⟩⟩, .regular ⟨.polynomial 68,[9, 409, 50, 55, 18],⟨areaIndex (0,1,7),true,(170223/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 395, 10, 407, 25],⟨areaIndex (0,7,8),true,(133103/1000000)⟩⟩, .regular ⟨.polynomial 73,[52, 408, 0, 411, 19],⟨areaIndex (0,1,7),true,(2131/12500)⟩⟩,
   .regular ⟨.polynomial 74,[53, 402, 233, 404, 24],⟨areaIndex (0,2,7),true,(117953/1000000)⟩⟩, .regular ⟨.polynomial 63,[59, 405, 413, 57, 22],⟨areaIndex (1,2,7),true,(52729/500000)⟩⟩,
   .regular ⟨.polynomial 75,[32, 24, 60, 404, 39],⟨areaIndex (1,2,7),false,(277629/1000000)⟩⟩, .regular ⟨.polynomial 57,[61, 31, 415, 40, 24],⟨areaIndex (1,5,7),true,(36627/200000)⟩⟩,
   .regular ⟨.polynomial 64,[416, 401, 413, 14, 24],⟨areaIndex (1,3,7),true,(11223/50000)⟩⟩, .regular ⟨.polynomial 58,[1, 402, 414, 42, 32],⟨areaIndex (5,7,8),true,(159747/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(159747/1000000)⟩, ⟨areaIndex (1,3,7),true,(11223/50000)⟩, ⟨areaIndex (1,5,7),true,(36627/200000)⟩,
   ⟨areaIndex (1,2,7),false,(277629/1000000)⟩, ⟨areaIndex (1,2,7),true,(52729/500000)⟩, ⟨areaIndex (0,2,7),true,(117953/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2131/12500)⟩, ⟨areaIndex (0,7,8),true,(133103/1000000)⟩, ⟨areaIndex (0,1,7),true,(170223/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(6661/50000)⟩, ⟨areaIndex (0,3,4),true,(232261/1000000)⟩, ⟨areaIndex (1,3,9),true,(122393/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 69,[410, 43, 408, 16, 30],⟨areaIndex (2,3,7),true,(56633/200000)⟩⟩, .regular ⟨.polynomial 48,[48, 404, 416, 13, 27],⟨areaIndex (1,3,8),true,(112551/500000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 405, 417, 14, 34],⟨areaIndex (4,7,8),true,(1521/12500)⟩⟩, .regular ⟨.polynomial 65,[13, 411, 19, 12, 21, 20, 349],⟨areaIndex (0,4,7),true,(103993/500000)⟩⟩,
   .regular ⟨.polynomial 22,[51, 39, 402, 5, 24, 407, 31],⟨areaIndex (1,8,9),true,(297947/1000000)⟩⟩, .regular ⟨.polynomial 59,[434, 408, 39, 436, 244, 17, 36],⟨areaIndex (3,5,8),true,(9939/62500)⟩⟩,
   .regular ⟨.polynomial 51,[23, 409, 414, 18, 416, 0, 36],⟨areaIndex (2,3,8),true,(3189/12500)⟩⟩, .regular ⟨.polynomial 27,[444, 410, 21, 14, 28, 422, 404],⟨areaIndex (2,7,8),true,(11119/100000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 15, 423],⟨areaIndex (0,1,8),true,(396583/1000000)⟩⟩, .regular ⟨.polynomial 76,[14, 5, 419],⟨areaIndex (0,2,4),true,(418939/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[441, 17, 413],⟨areaIndex (0,3,7),true,(319103/1000000)⟩⟩, .regular ⟨.polynomial 77,[14, 12, 39],⟨areaIndex (1,2,3),false,(93061/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(93061/200000)⟩, ⟨areaIndex (0,3,7),true,(319103/1000000)⟩, ⟨areaIndex (0,2,4),true,(418939/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(396583/1000000)⟩, ⟨areaIndex (2,7,8),true,(11119/100000)⟩, ⟨areaIndex (2,3,8),true,(3189/12500)⟩,
   ⟨areaIndex (3,5,8),true,(9939/62500)⟩, ⟨areaIndex (1,8,9),true,(297947/1000000)⟩, ⟨areaIndex (0,4,7),true,(103993/500000)⟩,
   ⟨areaIndex (4,7,8),true,(1521/12500)⟩, ⟨areaIndex (1,3,8),true,(112551/500000)⟩, ⟨areaIndex (2,3,7),true,(56633/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 66,[16, 430, 422],⟨areaIndex (1,2,4),true,(145729/500000)⟩⟩, .regular ⟨.polynomial 53,[431, 428, 10],⟨areaIndex (1,4,8),true,(1923/6250)⟩⟩,
   .regular ⟨.polynomial 54,[401, 9, 412],⟨areaIndex (1,4,8),false,(100341/250000)⟩⟩, .regular ⟨.polynomial 70,[14, 423, 58],⟨areaIndex (2,3,5),true,(778029/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[362, 9, 10],⟨areaIndex (2,5,8),false,(61607/125000)⟩⟩, .regular ⟨.polynomial 55,[29, 420, 14],⟨areaIndex (3,4,7),true,(354659/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 421, 18],⟨areaIndex (3,5,7),true,(411771/1000000)⟩⟩, .support 36 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 404] ⟨areaIndex (1,2,5),true,(19169/125000)⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (3,4,5),false,(221971/1000000)⟩⟩, .regular ⟨.polynomial 38,[38],⟨areaIndex (2,3,4),false,(155193/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,3, true⟩,[419, 23, 11, 28, 419],⟨areaIndex (1,3,7),false,(166257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,3, true⟩,[420, 21, 454, 14, 420],⟨areaIndex (1,3,8),false,(166257/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(166257/500000)⟩, ⟨areaIndex (1,3,7),false,(166257/500000)⟩, ⟨areaIndex (2,3,4),false,(155193/250000)⟩,
   ⟨areaIndex (3,4,5),false,(221971/1000000)⟩, ⟨areaIndex (1,2,5),true,(19169/125000)⟩, ⟨areaIndex (3,5,7),true,(411771/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(354659/1000000)⟩, ⟨areaIndex (2,5,8),false,(61607/125000)⟩, ⟨areaIndex (2,3,5),true,(778029/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(100341/250000)⟩, ⟨areaIndex (1,4,8),true,(1923/6250)⟩, ⟨areaIndex (1,2,4),true,(145729/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[421, 22, 455, 15, 34, 447],⟨areaIndex (3,4,8),true,(28421/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[419, 24, 14, 30, 454, 42, 432],⟨areaIndex (4,5,7),true,(24443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[416, 8, 444, 27, 461, 41, 455],⟨areaIndex (0,5,7),true,(54779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[12, 24, 442, 445, 423, 52],⟨areaIndex (0,4,7),false,(64989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[13, 25, 443, 446, 416, 50],⟨areaIndex (4,5,7),false,(60779/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[416, 427, 24, 15, 17, 7, 440],⟨areaIndex (2,3,8),false,(325343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[8, 5, 439, 23, 8],⟨areaIndex (2,4,8),false,(223547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[377, 12, 439, 30, 377],⟨areaIndex (2,3,7),false,(402229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[417, 6, 440, 442, 10, 11],⟨areaIndex (3,4,7),false,(425163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, false⟩,[16, 33, 25, 441, 2, 55],⟨areaIndex (4,7,8),false,(34851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[1, 31, 437, 9, 23, 30],⟨areaIndex (0,7,8),true,(6841/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 32, 438, 10, 49, 22, 39],⟨areaIndex (1,2,8),true,(1899/12500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(1899/12500)⟩, ⟨areaIndex (0,7,8),true,(6841/50000)⟩, ⟨areaIndex (4,7,8),false,(34851/200000)⟩,
   ⟨areaIndex (3,4,7),false,(425163/1000000)⟩, ⟨areaIndex (2,3,7),false,(402229/1000000)⟩, ⟨areaIndex (2,4,8),false,(223547/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(325343/1000000)⟩, ⟨areaIndex (4,5,7),false,(60779/250000)⟩, ⟨areaIndex (0,4,7),false,(64989/250000)⟩,
   ⟨areaIndex (0,5,7),true,(54779/500000)⟩, ⟨areaIndex (4,5,7),true,(24443/125000)⟩, ⟨areaIndex (3,4,8),true,(28421/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 33, 439, 11, 459, 37],⟨areaIndex (1,3,8),true,(56707/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[4, 34, 440, 12, 16, 8],⟨areaIndex (4,5,8),false,(91943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,5,7, false⟩,[5, 35, 441, 13, 19, 12],⟨areaIndex (5,7,8),true,(8031/50000)⟩⟩, .regular ⟨.polynomial 42,[30, 470, 2],⟨areaIndex (0,1,3),true,(716411/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[45, 29, 39],⟨areaIndex (0,2,3),true,(720221/1000000)⟩⟩, .regular ⟨.polynomial 67,[472, 6, 444],⟨areaIndex (0,3,7),true,(16141/50000)⟩⟩,
   .regular ⟨.polynomial 3,[452, 450, 16],⟨areaIndex (2,4,5),true,(47693/125000)⟩⟩, .regular ⟨.polynomial 62,[18, 446, 40],⟨areaIndex (3,4,7),true,(71357/200000)⟩⟩,
   .regular ⟨.polynomial 56,[38, 447, 5],⟨areaIndex (3,5,7),true,(103161/250000)⟩⟩, .regular ⟨.polynomial 4,[5, 474, 480, 55, 441],⟨areaIndex (0,3,5),true,(238347/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[33, 57, 470, 469, 433],⟨areaIndex (1,2,3),true,(126483/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 454, 1, 470, 436],⟨areaIndex (0,3,4),true,(11831/50000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(11831/50000)⟩, ⟨areaIndex (1,2,3),true,(126483/1000000)⟩, ⟨areaIndex (0,3,5),true,(238347/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(103161/250000)⟩, ⟨areaIndex (3,4,7),true,(71357/200000)⟩, ⟨areaIndex (2,4,5),true,(47693/125000)⟩,
   ⟨areaIndex (0,3,7),true,(16141/50000)⟩, ⟨areaIndex (0,2,3),true,(720221/1000000)⟩, ⟨areaIndex (0,1,3),true,(716411/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(8031/50000)⟩, ⟨areaIndex (4,5,8),false,(91943/500000)⟩, ⟨areaIndex (1,3,8),true,(56707/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 12,[0, 11, 479, 471, 445],⟨areaIndex (3,4,8),true,(28759/200000)⟩⟩, .regular ⟨.polynomial 17,[484, 6, 478, 29, 437],⟨areaIndex (0,2,5),true,(134389/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[8, 468, 46, 51, 17],⟨areaIndex (0,1,7),true,(180417/1000000)⟩⟩, .regular ⟨.polynomial 71,[0, 454, 9, 466, 28],⟨areaIndex (0,7,8),true,(140749/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[48, 467, 0, 470, 18],⟨areaIndex (0,1,7),true,(4653/25000)⟩⟩, .regular ⟨.polynomial 63,[54, 463, 471, 52, 20],⟨areaIndex (1,2,7),true,(111037/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[55, 28, 472, 9, 21],⟨areaIndex (1,5,7),true,(24187/125000)⟩⟩, .regular ⟨.polynomial 64,[473, 458, 470, 11, 21],⟨areaIndex (1,3,7),true,(4801/20000)⟩⟩,
   .regular ⟨.polynomial 58,[1, 459, 471, 11, 33],⟨areaIndex (5,7,8),true,(169529/1000000)⟩⟩, .regular ⟨.polynomial 80,[475, 0, 472, 31, 23],⟨areaIndex (1,5,7),true,(194839/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[468, 13, 466, 14, 29],⟨areaIndex (2,3,7),true,(73583/250000)⟩⟩, .regular ⟨.polynomial 48,[45, 462, 474, 10, 25],⟨areaIndex (1,3,8),true,(30119/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(30119/125000)⟩, ⟨areaIndex (2,3,7),true,(73583/250000)⟩, ⟨areaIndex (1,5,7),true,(194839/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(169529/1000000)⟩, ⟨areaIndex (1,3,7),true,(4801/20000)⟩, ⟨areaIndex (1,5,7),true,(24187/125000)⟩,
   ⟨areaIndex (1,2,7),true,(111037/1000000)⟩, ⟨areaIndex (0,1,7),true,(4653/25000)⟩, ⟨areaIndex (0,7,8),true,(140749/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(180417/1000000)⟩, ⟨areaIndex (0,2,5),true,(134389/1000000)⟩, ⟨areaIndex (3,4,8),true,(28759/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 48,[46, 463, 475, 11, 36],⟨areaIndex (4,7,8),true,(126271/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 469, 17, 11, 19, 18, 407],⟨areaIndex (0,4,7),true,(8517/40000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 470, 16, 8, 497, 3, 451],⟨areaIndex (0,2,7),true,(61421/500000)⟩⟩, .regular ⟨.polynomial 81,[50, 21, 53, 7, 459, 31, 30],⟨areaIndex (0,1,2),true,(107643/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[493, 467, 38, 495, 37, 15, 36],⟨areaIndex (3,5,8),true,(163829/1000000)⟩⟩, .regular ⟨.polynomial 51,[22, 468, 473, 16, 475, 0, 35],⟨areaIndex (4,5,7),true,(197/1000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 469, 474, 17, 476, 1, 37],⟨areaIndex (2,3,8),true,(263629/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 470, 20, 15, 26, 482, 464],⟨areaIndex (2,7,8),true,(115307/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[465, 15, 12],⟨areaIndex (0,3,7),false,(395927/1000000)⟩⟩, .regular ⟨.polynomial 31,[466, 500, 9],⟨areaIndex (0,1,8),false,(97629/200000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 18, 485],⟨areaIndex (0,1,8),true,(419869/1000000)⟩⟩, .regular ⟨.polynomial 83,[8, 29, 12],⟨areaIndex (0,2,3),true,(369997/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(369997/500000)⟩, ⟨areaIndex (0,1,8),true,(419869/1000000)⟩, ⟨areaIndex (0,1,8),false,(97629/200000)⟩,
   ⟨areaIndex (0,3,7),false,(395927/1000000)⟩, ⟨areaIndex (2,7,8),true,(115307/1000000)⟩, ⟨areaIndex (2,3,8),true,(263629/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(197/1000)⟩, ⟨areaIndex (3,5,8),true,(163829/1000000)⟩, ⟨areaIndex (0,1,2),true,(107643/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(61421/500000)⟩, ⟨areaIndex (0,4,7),true,(8517/40000)⟩, ⟨areaIndex (4,7,8),true,(126271/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 76,[9, 10, 482],⟨areaIndex (0,2,4),true,(428767/1000000)⟩⟩, .regular ⟨.polynomial 84,[10, 21, 5],⟨areaIndex (0,2,8),true,(189449/500000)⟩⟩,
   .regular ⟨.polynomial 52,[505, 22, 477],⟨areaIndex (0,3,7),true,(326749/1000000)⟩⟩, .regular ⟨.polynomial 85,[19, 17, 30],⟨areaIndex (1,3,5),true,(847533/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[494, 491, 15],⟨areaIndex (1,4,8),true,(312271/1000000)⟩⟩, .regular ⟨.polynomial 70,[18, 485, 32],⟨areaIndex (2,3,5),true,(99997/125000)⟩⟩,
   .regular ⟨.polynomial 34,[488, 486, 12],⟨areaIndex (2,4,5),true,(383/1000)⟩⟩, .regular ⟨.polynomial 86,[487, 11, 22],⟨areaIndex (2,5,8),true,(94459/250000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 483, 23],⟨areaIndex (3,5,7),true,(213179/500000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (3,4,5),false,(25003/125000)⟩⟩,
   .regular ⟨.polynomial 38,[3],⟨areaIndex (2,3,4),false,(617/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,3, true⟩,[480, 27, 8, 30, 480],⟨areaIndex (1,3,7),false,(77307/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(77307/250000)⟩, ⟨areaIndex (2,3,4),false,(617/1000)⟩, ⟨areaIndex (3,4,5),false,(25003/125000)⟩,
   ⟨areaIndex (3,5,7),true,(213179/500000)⟩, ⟨areaIndex (2,5,8),true,(94459/250000)⟩, ⟨areaIndex (2,4,5),true,(383/1000)⟩,
   ⟨areaIndex (2,3,5),true,(99997/125000)⟩, ⟨areaIndex (1,4,8),true,(312271/1000000)⟩, ⟨areaIndex (1,3,5),true,(847533/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(326749/1000000)⟩, ⟨areaIndex (0,2,8),true,(189449/500000)⟩, ⟨areaIndex (0,2,4),true,(428767/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[481, 24, 515, 13, 36, 507],⟨areaIndex (3,4,8),true,(147861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[482, 25, 516, 14, 39, 9],⟨areaIndex (3,5,8),true,(33147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[16, 501, 34, 33, 14, 39, 19],⟨areaIndex (2,3,7),true,(147829/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,8, false⟩,[17, 502, 35, 34, 13, 51],⟨areaIndex (2,7,8),true,(11599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,4, false⟩,[19, 491, 36, 519, 15, 5, 498],⟨areaIndex (2,4,8),false,(40917/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[435, 8, 497, 2, 6, 7],⟨areaIndex (3,4,7),false,(417813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[436, 4, 10, 23, 436],⟨areaIndex (2,5,8),false,(119409/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, false⟩,[0, 34, 3, 499, 2, 53],⟨areaIndex (4,7,8),false,(39931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[2, 31, 495, 7, 17, 30],⟨areaIndex (0,7,8),true,(4567/31250)⟩⟩, .regular ⟨.polynomial 42,[22, 524, 33],⟨areaIndex (0,1,3),true,(753821/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[525, 1, 497],⟨areaIndex (0,3,7),true,(20759/62500)⟩⟩, .regular ⟨.polynomial 1,[35, 18, 10],⟨areaIndex (1,3,4),true,(175271/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(175271/250000)⟩, ⟨areaIndex (0,3,7),true,(20759/62500)⟩, ⟨areaIndex (0,1,3),true,(753821/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(4567/31250)⟩, ⟨areaIndex (4,7,8),false,(39931/250000)⟩, ⟨areaIndex (2,5,8),false,(119409/250000)⟩,
   ⟨areaIndex (3,4,7),false,(417813/1000000)⟩, ⟨areaIndex (2,4,8),false,(40917/200000)⟩, ⟨areaIndex (2,7,8),true,(11599/100000)⟩,
   ⟨areaIndex (2,3,7),true,(147829/500000)⟩, ⟨areaIndex (3,5,8),true,(33147/200000)⟩, ⟨areaIndex (3,4,8),true,(147861/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 4,[2, 525, 531, 48, 492],⟨areaIndex (0,3,5),true,(248841/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 504, 0, 1, 486],⟨areaIndex (0,3,4),true,(15587/62500)⟩⟩,
   .regular ⟨.polynomial 12,[0, 38, 529, 2, 495],⟨areaIndex (3,4,8),true,(30481/200000)⟩⟩, .regular ⟨.polynomial 68,[4, 517, 37, 43, 9],⟨areaIndex (0,1,7),true,(24533/125000)⟩⟩,
   .regular ⟨.polynomial 71,[0, 503, 5, 515, 16],⟨areaIndex (0,7,8),true,(79459/500000)⟩⟩, .regular ⟨.polynomial 73,[39, 516, 0, 519, 9],⟨areaIndex (0,1,7),true,(216507/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[25, 505, 517, 3, 10],⟨areaIndex (1,3,8),true,(270559/1000000)⟩⟩, .regular ⟨.polynomial 31,[500, 534, 0],⟨areaIndex (0,1,8),false,(229269/500000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 3, 519],⟨areaIndex (0,1,7),false,(10331/50000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(10331/50000)⟩, ⟨areaIndex (0,1,8),false,(229269/500000)⟩, ⟨areaIndex (1,3,8),true,(270559/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(216507/1000000)⟩, ⟨areaIndex (0,7,8),true,(79459/500000)⟩, ⟨areaIndex (0,1,7),true,(24533/125000)⟩,
   ⟨areaIndex (3,4,8),true,(30481/200000)⟩, ⟨areaIndex (0,3,4),true,(15587/62500)⟩, ⟨areaIndex (0,3,5),true,(248841/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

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
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (0,1,7)) (low := (216507/1000000))
    (high := (10331/50000)) hb41
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmmpStage1
