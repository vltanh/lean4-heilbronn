module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((30037/250000),(282377/1000000)), ((108609/1000000),(138193/250000)), ((10923/25000),(55113/62500)), ((16693/40000),(907/1000)), ((175841/1000000),(587523/1000000)), ((408341/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((9313/40000),(352873/500000)), ((70563/250000),(86959/125000)), ((37481/100000),(113043/125000)), ((253693/500000),(436543/500000)), ((122809/200000),(1)), ((30037/250000),(741837/1000000))]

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(146559740483/250000000000)⟩, ⟨areaIndex (2,3,5),false,(23984161/25000000)⟩, ⟨areaIndex (1,3,5),false,(989899363/1000000000)⟩,
   ⟨areaIndex (0,3,5),false,(219963/250000)⟩, ⟨areaIndex (0,3,4),false,(827596099143/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(19406446689/25000000000)⟩,
   ⟨areaIndex (0,2,4),false,(42322512291/50000000000)⟩, ⟨areaIndex (0,2,3),false,(52073409899/62500000000)⟩, ⟨areaIndex (0,1,8),false,(145473335259/250000000000)⟩,
   ⟨areaIndex (0,1,5),false,(30397346859/62500000000)⟩, ⟨areaIndex (0,1,3),false,(156912776239/250000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(4005257141/20000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(18790545101/200000000000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,5),true,(1167242703/5000000000)⟩, ⟨areaIndex (0,2,4),true,(363197295217/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(6249764371/25000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(152424096793/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (146559740483/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (23984161/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989899363/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (219963/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (827596099143/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (19406446689/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (42322512291/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (52073409899/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (145473335259/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (30397346859/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (156912776239/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (4005257141/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (18790545101/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (1167242703/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (363197295217/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (6249764371/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (152424096793/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 8 2 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 0 1 3 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 3 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,1,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,5,8) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (2,4,5) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 7 1 2 3 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 7 1 3 5 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 7 2 3 5 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 8 0 2 5 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 4 0 3 5 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,8) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 32, 14],⟨areaIndex (0,3,8),false,(58659/100000)⟩⟩, .regular ⟨.polynomial 0,[4, 36, 15],⟨areaIndex (0,5,8),false,(126963/250000)⟩⟩,
   .regular ⟨.polynomial 1,[40, 33, 38, 35, 1],⟨areaIndex (0,4,7),true,(124773/1000000)⟩⟩, .regular ⟨.polynomial 2,[49, 29, 47, 33, 13],⟨areaIndex (1,2,5),true,(11661/100000)⟩⟩,
   .regular ⟨.polynomial 3,[49, 18, 39, 30, 7],⟨areaIndex (1,3,8),true,(236177/1000000)⟩⟩, .regular ⟨.polynomial 4,[46, 19, 40, 29, 8],⟨areaIndex (2,3,8),true,(24649/100000)⟩⟩,
   .regular ⟨.polynomial 5,[44, 20, 41, 22, 9],⟨areaIndex (3,4,8),true,(20569/200000)⟩⟩, .regular ⟨.polynomial 6,[45, 18, 4, 0, 7],⟨areaIndex (0,4,8),true,(8249/62500)⟩⟩,
   .regular ⟨.polynomial 7,[6, 10, 52, 22, 45],⟨areaIndex (1,5,8),false,(355961/500000)⟩⟩, .regular ⟨.polynomial 8,[48, 23, 46, 27, 10],⟨areaIndex (0,5,8),true,(224457/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 25, 36, 29, 11],⟨areaIndex (1,5,7),true,(101187/1000000)⟩⟩, .regular ⟨.polynomial 10,[35, 36, 26, 39, 30, 6, 2],⟨areaIndex (2,3,7),true,(157957/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(157957/1000000)⟩, ⟨areaIndex (1,5,7),true,(101187/1000000)⟩, ⟨areaIndex (0,5,8),true,(224457/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(355961/500000)⟩, ⟨areaIndex (0,4,8),true,(8249/62500)⟩, ⟨areaIndex (3,4,8),true,(20569/200000)⟩,
   ⟨areaIndex (2,3,8),true,(24649/100000)⟩, ⟨areaIndex (1,3,8),true,(236177/1000000)⟩, ⟨areaIndex (1,2,5),true,(11661/100000)⟩,
   ⟨areaIndex (0,4,7),true,(124773/1000000)⟩, ⟨areaIndex (0,5,8),false,(126963/250000)⟩, ⟨areaIndex (0,3,8),false,(58659/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[57, 31, 49, 41, 56, 0, 14],⟨areaIndex (0,2,7),true,(2359/25000)⟩⟩, .regular ⟨.polynomial 12,[29, 44, 47, 26, 50, 24, 17],⟨areaIndex (5,7,8),true,(19799/200000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 4, 28],⟨areaIndex (0,3,8),false,(112479/200000)⟩⟩, .regular ⟨.polynomial 14,[9, 35, 8],⟨areaIndex (2,3,4),true,(88467/200000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 33, 2],⟨areaIndex (2,5,8),true,(56999/200000)⟩⟩, .regular ⟨.polynomial 16,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 16,[42],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(111533/200000)⟩⟩,
   .regular ⟨.polynomial 17,[42],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[29, 46, 52, 64, 58, 47, 35],⟨areaIndex (3,5,7),true,(285107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[27, 39, 53, 9, 56, 44, 34],⟨areaIndex (4,5,7),true,(115397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[26, 37, 13, 58, 33, 32],⟨areaIndex (0,1,8),false,(103301/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(103301/200000)⟩, ⟨areaIndex (4,5,7),true,(115397/1000000)⟩, ⟨areaIndex (3,5,7),true,(285107/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(111533/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,8),true,(56999/200000)⟩, ⟨areaIndex (2,3,4),true,(88467/200000)⟩,
   ⟨areaIndex (0,3,8),false,(112479/200000)⟩, ⟨areaIndex (5,7,8),true,(19799/200000)⟩, ⟨areaIndex (0,2,7),true,(2359/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[27, 38, 14, 59, 70, 54, 20],⟨areaIndex (1,2,8),true,(50243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[28, 39, 15, 60, 69, 27],⟨areaIndex (1,5,8),false,(280771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[29, 40, 16, 61, 65, 8],⟨areaIndex (2,5,8),false,(498847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[12, 40, 58, 63, 65, 19],⟨areaIndex (0,4,7),true,(34147/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[2, 14, 53, 17, 37, 26],⟨areaIndex (0,5,7),false,(83991/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 15, 54, 18, 59, 53, 23],⟨areaIndex (2,3,7),true,(6881/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[9, 23, 50, 24, 37, 36],⟨areaIndex (0,2,8),false,(723999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 24, 51, 25, 10],⟨areaIndex (2,3,8),false,(105031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[14, 10, 51, 2, 28, 58],⟨areaIndex (1,5,7),true,(21563/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[15, 47, 16, 27, 74, 36],⟨areaIndex (0,3,8),false,(487539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[16, 48, 17, 28, 73, 71],⟨areaIndex (0,5,8),true,(242003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 12, 54, 56, 14, 16],⟨areaIndex (3,4,7),false,(531553/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(531553/1000000)⟩, ⟨areaIndex (0,5,8),true,(242003/1000000)⟩, ⟨areaIndex (0,3,8),false,(487539/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(21563/200000)⟩, ⟨areaIndex (2,3,8),false,(105031/200000)⟩, ⟨areaIndex (0,2,8),false,(723999/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(6881/31250)⟩, ⟨areaIndex (0,5,7),false,(83991/200000)⟩, ⟨areaIndex (0,4,7),true,(34147/250000)⟩,
   ⟨areaIndex (2,5,8),false,(498847/1000000)⟩, ⟨areaIndex (1,5,8),false,(280771/500000)⟩, ⟨areaIndex (1,2,8),true,(50243/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 22, 53, 55, 82, 80, 78],⟨areaIndex (0,1,7),true,(5107/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 48, 50, 30, 75, 9],⟨areaIndex (0,4,8),true,(18481/125000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 24],⟨areaIndex (0,3,5),true,(139769/200000)⟩⟩, .regular ⟨.polynomial 19,[2, 70, 64],⟨areaIndex (0,1,8),true,(12547/40000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 65, 26],⟨areaIndex (1,5,8),true,(29981/100000)⟩⟩, .regular ⟨.polynomial 21,[62, 60, 18],⟨areaIndex (2,4,5),true,(301397/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[80, 73, 78, 4, 8],⟨areaIndex (0,4,7),true,(32117/200000)⟩⟩, .regular ⟨.polynomial 22,[4, 74, 79, 8, 9],⟨areaIndex (0,5,7),true,(17947/100000)⟩⟩,
   .regular ⟨.polynomial 6,[82, 55, 1, 37, 8],⟨areaIndex (0,4,8),true,(152491/1000000)⟩⟩, .regular ⟨.polynomial 23,[75, 1, 69, 8, 41, 81, 47],⟨areaIndex (0,2,7),true,(58663/500000)⟩⟩,
   .regular ⟨.polynomial 24,[72, 77, 60, 9, 5, 82, 17],⟨areaIndex (1,3,8),true,(49671/200000)⟩⟩, .regular ⟨.polynomial 25,[71, 78, 61, 1, 30, 83, 15],⟨areaIndex (0,5,7),true,(48537/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(48537/250000)⟩, ⟨areaIndex (1,3,8),true,(49671/200000)⟩, ⟨areaIndex (0,2,7),true,(58663/500000)⟩,
   ⟨areaIndex (0,4,8),true,(152491/1000000)⟩, ⟨areaIndex (0,5,7),true,(17947/100000)⟩, ⟨areaIndex (0,4,7),true,(32117/200000)⟩,
   ⟨areaIndex (2,4,5),true,(301397/1000000)⟩, ⟨areaIndex (1,5,8),true,(29981/100000)⟩, ⟨areaIndex (0,1,8),true,(12547/40000)⟩,
   ⟨areaIndex (0,3,5),true,(139769/200000)⟩, ⟨areaIndex (0,4,8),true,(18481/125000)⟩, ⟨areaIndex (0,1,7),true,(5107/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[87, 73, 67, 8, 0, 23, 22],⟨areaIndex (0,2,7),true,(62677/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 69, 63, 89, 84, 7, 28],⟨areaIndex (0,5,8),true,(253619/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[66, 81, 84, 63, 11, 61, 54],⟨areaIndex (5,7,8),true,(4977/50000)⟩⟩, .regular ⟨.polynomial 28,[18, 76, 0],⟨areaIndex (1,5,8),true,(60071/200000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 69, 1],⟨areaIndex (2,5,8),true,(14277/50000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (2,3,4),false,(698603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[30, 79, 85, 17, 63, 52],⟨areaIndex (0,5,7),false,(20627/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[31, 80, 86, 18, 16, 81, 69],⟨areaIndex (3,5,7),true,(3103/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[32, 81, 87, 19, 91, 9],⟨areaIndex (3,7,8),true,(94953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[33, 82, 88, 20, 7, 5],⟨areaIndex (5,7,8),true,(49873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[27, 75, 89, 9, 92, 16, 70],⟨areaIndex (4,5,7),true,(119891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[25, 2, 90, 95, 97, 14],⟨areaIndex (0,4,7),true,(161471/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(161471/1000000)⟩, ⟨areaIndex (4,5,7),true,(119891/1000000)⟩, ⟨areaIndex (5,7,8),true,(49873/500000)⟩,
   ⟨areaIndex (3,7,8),true,(94953/1000000)⟩, ⟨areaIndex (3,5,7),true,(3103/10000)⟩, ⟨areaIndex (0,5,7),false,(20627/50000)⟩,
   ⟨areaIndex (2,3,4),false,(698603/1000000)⟩, ⟨areaIndex (2,5,8),true,(14277/50000)⟩, ⟨areaIndex (1,5,8),true,(60071/200000)⟩,
   ⟨areaIndex (5,7,8),true,(4977/50000)⟩, ⟨areaIndex (0,5,8),true,(253619/1000000)⟩, ⟨areaIndex (0,2,7),true,(62677/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[34, 2, 85, 27, 90, 84, 54],⟨areaIndex (2,3,7),true,(55501/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[7, 54, 81, 55, 68, 67],⟨areaIndex (0,2,8),false,(720073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 55, 82, 56, 8],⟨areaIndex (2,3,8),false,(251379/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[45, 7, 82, 2, 59, 89],⟨areaIndex (1,5,7),true,(55527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[46, 78, 11, 58, 105, 67],⟨areaIndex (0,3,8),false,(48701/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[45, 6, 84, 86, 11, 46],⟨areaIndex (3,4,7),false,(516627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 8, 83, 85, 112, 110, 26],⟨areaIndex (0,1,7),true,(6707/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 78, 10, 60, 105, 7],⟨areaIndex (0,4,8),true,(157073/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[99, 10],⟨areaIndex (0,3,5),true,(174899/250000)⟩⟩, .regular ⟨.polynomial 29,[94, 12],⟨areaIndex (1,3,5),true,(694803/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[87, 13],⟨areaIndex (2,3,5),true,(694803/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 102, 96],⟨areaIndex (0,1,8),true,(16007/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(16007/50000)⟩, ⟨areaIndex (2,3,5),true,(694803/1000000)⟩, ⟨areaIndex (1,3,5),true,(694803/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(174899/250000)⟩, ⟨areaIndex (0,4,8),true,(157073/1000000)⟩, ⟨areaIndex (0,1,7),true,(6707/50000)⟩,
   ⟨areaIndex (3,4,7),false,(516627/1000000)⟩, ⟨areaIndex (0,3,8),false,(48701/100000)⟩, ⟨areaIndex (1,5,7),true,(55527/500000)⟩,
   ⟨areaIndex (2,3,8),false,(251379/500000)⟩, ⟨areaIndex (0,2,8),false,(720073/1000000)⟩, ⟨areaIndex (2,3,7),true,(55501/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 31,[23, 12, 93],⟨areaIndex (0,2,4),true,(15193/40000)⟩⟩, .regular ⟨.polynomial 32,[109, 104, 16],⟨areaIndex (0,3,8),true,(280953/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 99, 16],⟨areaIndex (1,5,8),true,(1519/5000)⟩⟩, .regular ⟨.polynomial 21,[96, 94, 16],⟨areaIndex (2,4,5),true,(305891/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[95, 93, 18],⟨areaIndex (2,5,8),true,(142873/500000)⟩⟩, .regular ⟨.polynomial 1,[115, 108, 113, 9, 12],⟨areaIndex (0,4,7),true,(162521/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[124, 8, 122, 108, 88],⟨areaIndex (1,2,5),true,(116729/1000000)⟩⟩, .regular ⟨.polynomial 5,[117, 93, 5, 95, 82],⟨areaIndex (3,4,8),true,(25763/250000)⟩⟩,
   .regular ⟨.polynomial 6,[118, 91, 2, 0, 14],⟨areaIndex (0,4,8),true,(157347/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 25, 11, 100, 63],⟨areaIndex (1,5,7),true,(111177/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 107, 113, 35, 58],⟨areaIndex (3,7,8),true,(19061/200000)⟩⟩, .regular ⟨.polynomial 35,[33, 108, 114, 8, 59],⟨areaIndex (5,7,8),true,(50183/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(50183/500000)⟩, ⟨areaIndex (3,7,8),true,(19061/200000)⟩, ⟨areaIndex (1,5,7),true,(111177/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(157347/1000000)⟩, ⟨areaIndex (3,4,8),true,(25763/250000)⟩, ⟨areaIndex (1,2,5),true,(116729/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(162521/1000000)⟩, ⟨areaIndex (2,5,8),true,(142873/500000)⟩, ⟨areaIndex (2,4,5),true,(305891/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1519/5000)⟩, ⟨areaIndex (0,3,8),true,(280953/1000000)⟩, ⟨areaIndex (0,2,4),true,(15193/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[14, 115, 98, 17, 9, 120, 29],⟨areaIndex (1,3,8),true,(255357/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 116, 99, 36, 8, 121, 30],⟨areaIndex (2,3,8),true,(124653/500000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 117, 100, 37, 9, 122, 23],⟨areaIndex (0,5,7),true,(204569/1000000)⟩⟩, .regular ⟨.polynomial 26,[126, 112, 106, 15, 0, 62, 61],⟨areaIndex (0,2,7),true,(128289/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 108, 102, 15, 14, 12, 34],⟨areaIndex (0,5,8),true,(266713/1000000)⟩⟩, .regular ⟨.polynomial 13,[92, 15, 103],⟨areaIndex (0,5,8),false,(505899/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[126, 121, 7],⟨areaIndex (0,3,8),true,(56261/200000)⟩⟩, .regular ⟨.polynomial 28,[9, 116, 7],⟨areaIndex (1,5,8),true,(304543/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 112, 12],⟨areaIndex (2,3,4),true,(222679/500000)⟩⟩, .regular ⟨.polynomial 15,[112, 110, 9],⟨areaIndex (2,5,8),true,(143183/500000)⟩⟩,
   .regular ⟨.polynomial 16,[23],⟨areaIndex (3,4,5),false,(305197/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(277321/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(277321/500000)⟩, ⟨areaIndex (3,4,5),false,(305197/1000000)⟩, ⟨areaIndex (2,5,8),true,(143183/500000)⟩,
   ⟨areaIndex (2,3,4),true,(222679/500000)⟩, ⟨areaIndex (1,5,8),true,(304543/1000000)⟩, ⟨areaIndex (0,3,8),true,(56261/200000)⟩,
   ⟨areaIndex (0,5,8),false,(505899/1000000)⟩, ⟨areaIndex (0,5,8),true,(266713/1000000)⟩, ⟨areaIndex (0,2,7),true,(128289/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(204569/1000000)⟩, ⟨areaIndex (2,3,8),true,(124653/500000)⟩, ⟨areaIndex (1,3,8),true,(255357/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[20],⟨areaIndex (2,3,4),false,(694109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[73, 122, 128, 30, 106, 7],⟨areaIndex (0,5,7),false,(411291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[74, 123, 129, 31, 29, 28, 112],⟨areaIndex (3,5,7),true,(310579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[75, 124, 130, 32, 8, 14],⟨areaIndex (3,7,8),true,(96629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[76, 125, 131, 33, 11, 8],⟨areaIndex (5,7,8),true,(51429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 118, 132, 13, 135, 25, 113],⟨areaIndex (4,5,7),true,(60309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[105, 116, 13, 11, 112, 111],⟨areaIndex (0,1,8),false,(103227/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[106, 117, 14, 12, 149, 133, 24],⟨areaIndex (1,2,8),true,(50293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[107, 118, 15, 13, 148, 106],⟨areaIndex (1,5,8),false,(558949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[108, 119, 16, 14, 144, 87],⟨areaIndex (2,5,8),false,(496471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[109, 120, 17, 15, 144, 122],⟨areaIndex (3,4,8),true,(103089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[42, 7, 138, 143, 145, 26],⟨areaIndex (0,4,7),true,(81287/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(81287/500000)⟩, ⟨areaIndex (3,4,8),true,(103089/1000000)⟩, ⟨areaIndex (2,5,8),false,(496471/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(558949/1000000)⟩, ⟨areaIndex (1,2,8),true,(50293/500000)⟩, ⟨areaIndex (0,1,8),false,(103227/200000)⟩,
   ⟨areaIndex (4,5,7),true,(60309/500000)⟩, ⟨areaIndex (5,7,8),true,(51429/500000)⟩, ⟨areaIndex (3,7,8),true,(96629/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(310579/1000000)⟩, ⟨areaIndex (0,5,7),false,(411291/1000000)⟩, ⟨areaIndex (2,3,4),false,(694109/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 7, 133, 26, 138, 37, 22],⟨areaIndex (2,3,7),true,(11211/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[12, 2, 129, 23, 116, 115],⟨areaIndex (0,2,8),false,(718957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 3, 130, 24, 13],⟨areaIndex (2,3,8),false,(24901/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[93, 12, 130, 2, 32, 41],⟨areaIndex (1,5,7),true,(111213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[94, 126, 18, 26, 153, 115],⟨areaIndex (0,3,8),false,(486209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 11, 132, 134, 16, 18],⟨areaIndex (3,4,7),false,(512513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 131, 133, 160, 158, 42],⟨areaIndex (0,1,7),true,(33887/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 126, 15, 8, 153, 7],⟨areaIndex (0,4,8),true,(158633/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[147, 15],⟨areaIndex (0,3,5),true,(175677/250000)⟩⟩, .regular ⟨.polynomial 29,[142, 17],⟨areaIndex (1,3,5),true,(696479/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[135, 18],⟨areaIndex (2,3,5),true,(696479/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 150, 144],⟨areaIndex (0,1,8),true,(80387/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(80387/250000)⟩, ⟨areaIndex (2,3,5),true,(696479/1000000)⟩, ⟨areaIndex (1,3,5),true,(696479/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(175677/250000)⟩, ⟨areaIndex (0,4,8),true,(158633/1000000)⟩, ⟨areaIndex (0,1,7),true,(33887/250000)⟩,
   ⟨areaIndex (3,4,7),false,(512513/1000000)⟩, ⟨areaIndex (0,3,8),false,(486209/1000000)⟩, ⟨areaIndex (1,5,7),true,(111213/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(24901/50000)⟩, ⟨areaIndex (0,2,8),false,(718957/1000000)⟩, ⟨areaIndex (2,3,7),true,(11211/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[32, 12, 141],⟨areaIndex (0,2,4),true,(383863/1000000)⟩⟩, .regular ⟨.polynomial 32,[157, 152, 21],⟨areaIndex (0,3,8),true,(282629/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 147, 21],⟨areaIndex (1,5,8),true,(307071/1000000)⟩⟩, .regular ⟨.polynomial 21,[144, 142, 21],⟨areaIndex (2,4,5),true,(153309/500000)⟩⟩,
   .regular ⟨.polynomial 33,[143, 141, 23],⟨areaIndex (2,5,8),true,(144429/500000)⟩⟩, .regular ⟨.polynomial 1,[163, 156, 161, 9, 12],⟨areaIndex (0,4,7),true,(10193/62500)⟩⟩,
   .regular ⟨.polynomial 2,[172, 8, 170, 156, 136],⟨areaIndex (1,2,5),true,(58489/500000)⟩⟩, .regular ⟨.polynomial 5,[165, 141, 5, 143, 130],⟨areaIndex (3,4,8),true,(103229/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[166, 139, 2, 0, 14],⟨areaIndex (0,4,8),true,(158781/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 30, 11, 148, 111],⟨areaIndex (1,5,7),true,(11147/100000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 155, 161, 45, 27],⟨areaIndex (3,7,8),true,(96937/1000000)⟩⟩, .regular ⟨.polynomial 35,[42, 156, 162, 8, 28],⟨areaIndex (5,7,8),true,(103387/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(103387/1000000)⟩, ⟨areaIndex (3,7,8),true,(96937/1000000)⟩, ⟨areaIndex (1,5,7),true,(11147/100000)⟩,
   ⟨areaIndex (0,4,8),true,(158781/1000000)⟩, ⟨areaIndex (3,4,8),true,(103229/1000000)⟩, ⟨areaIndex (1,2,5),true,(58489/500000)⟩,
   ⟨areaIndex (0,4,7),true,(10193/62500)⟩, ⟨areaIndex (2,5,8),true,(144429/500000)⟩, ⟨areaIndex (2,4,5),true,(153309/500000)⟩,
   ⟨areaIndex (1,5,8),true,(307071/1000000)⟩, ⟨areaIndex (0,3,8),true,(282629/1000000)⟩, ⟨areaIndex (0,2,4),true,(383863/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[14, 163, 146, 17, 9, 168, 34],⟨areaIndex (1,3,8),true,(257569/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 164, 147, 45, 8, 169, 35],⟨areaIndex (2,3,8),true,(25181/100000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 165, 148, 46, 9, 170, 23],⟨areaIndex (0,5,7),true,(207957/1000000)⟩⟩, .regular ⟨.polynomial 26,[174, 160, 154, 15, 0, 31, 30],⟨areaIndex (0,2,7),true,(25953/200000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 156, 150, 15, 14, 12, 39],⟨areaIndex (0,5,8),true,(270433/1000000)⟩⟩, .regular ⟨.polynomial 13,[140, 15, 151],⟨areaIndex (0,5,8),false,(504223/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[174, 169, 7],⟨areaIndex (0,3,8),true,(282937/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 164, 7],⟨areaIndex (1,5,8),true,(307857/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 160, 12],⟨areaIndex (2,3,4),true,(448039/1000000)⟩⟩, .regular ⟨.polynomial 15,[160, 158, 9],⟨areaIndex (2,5,8),true,(289387/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23],⟨areaIndex (3,4,5),false,(303521/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(551961/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(551961/1000000)⟩, ⟨areaIndex (3,4,5),false,(303521/1000000)⟩, ⟨areaIndex (2,5,8),true,(289387/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(448039/1000000)⟩, ⟨areaIndex (1,5,8),true,(307857/1000000)⟩, ⟨areaIndex (0,3,8),true,(282937/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(504223/1000000)⟩, ⟨areaIndex (0,5,8),true,(270433/1000000)⟩, ⟨areaIndex (0,2,7),true,(25953/200000)⟩,
   ⟨areaIndex (0,5,7),true,(207957/1000000)⟩, ⟨areaIndex (2,3,8),true,(25181/100000)⟩, ⟨areaIndex (1,3,8),true,(257569/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[20],⟨areaIndex (2,3,4),false,(346691/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[42, 170, 176, 30, 154, 7],⟨areaIndex (0,5,7),false,(410151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[43, 171, 177, 31, 29, 28, 160],⟨areaIndex (3,5,7),true,(155799/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[44, 172, 178, 32, 8, 14],⟨areaIndex (3,7,8),true,(97391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[45, 173, 179, 33, 11, 8],⟨areaIndex (5,7,8),true,(104199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 166, 180, 13, 183, 25, 161],⟨areaIndex (4,5,7),true,(24151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[153, 164, 13, 11, 160, 159],⟨areaIndex (0,1,8),false,(515873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[154, 165, 14, 12, 197, 181, 24],⟨areaIndex (1,2,8),true,(10071/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[155, 166, 15, 13, 196, 154],⟨areaIndex (1,5,8),false,(557113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[156, 167, 16, 14, 192, 135],⟨areaIndex (2,5,8),false,(123697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[157, 168, 17, 15, 192, 170],⟨areaIndex (3,4,8),true,(103261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[42, 7, 186, 191, 193, 26],⟨areaIndex (0,4,7),true,(40779/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(40779/250000)⟩, ⟨areaIndex (3,4,8),true,(103261/1000000)⟩, ⟨areaIndex (2,5,8),false,(123697/250000)⟩,
   ⟨areaIndex (1,5,8),false,(557113/1000000)⟩, ⟨areaIndex (1,2,8),true,(10071/100000)⟩, ⟨areaIndex (0,1,8),false,(515873/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(24151/200000)⟩, ⟨areaIndex (5,7,8),true,(104199/1000000)⟩, ⟨areaIndex (3,7,8),true,(97391/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(155799/500000)⟩, ⟨areaIndex (0,5,7),false,(410151/1000000)⟩, ⟨areaIndex (2,3,4),false,(346691/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 7, 181, 26, 186, 37, 22],⟨areaIndex (2,3,7),true,(45103/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[12, 2, 177, 23, 164, 163],⟨areaIndex (0,2,8),false,(359307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 3, 178, 24, 13],⟨areaIndex (2,3,8),false,(497121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[141, 12, 178, 2, 32, 41],⟨areaIndex (1,5,7),true,(111601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[142, 174, 18, 26, 201, 163],⟨areaIndex (0,3,8),false,(241639/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 11, 180, 182, 16, 18],⟨areaIndex (3,4,7),false,(510867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 179, 181, 208, 206, 42],⟨areaIndex (0,1,7),true,(135957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 174, 15, 8, 201, 7],⟨areaIndex (0,4,8),true,(39827/250000)⟩⟩,
   .regular ⟨.polynomial 18,[195, 15],⟨areaIndex (0,3,5),true,(704049/1000000)⟩⟩, .regular ⟨.polynomial 29,[190, 17],⟨areaIndex (1,3,5),true,(697241/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[183, 18],⟨areaIndex (2,3,5),true,(697241/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 198, 192],⟨areaIndex (0,1,8),true,(321957/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(321957/1000000)⟩, ⟨areaIndex (2,3,5),true,(697241/1000000)⟩, ⟨areaIndex (1,3,5),true,(697241/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(704049/1000000)⟩, ⟨areaIndex (0,4,8),true,(39827/250000)⟩, ⟨areaIndex (0,1,7),true,(135957/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(510867/1000000)⟩, ⟨areaIndex (0,3,8),false,(241639/500000)⟩, ⟨areaIndex (1,5,7),true,(111601/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(497121/1000000)⟩, ⟨areaIndex (0,2,8),false,(359307/500000)⟩, ⟨areaIndex (2,3,7),true,(45103/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 31,[32, 12, 189],⟨areaIndex (0,2,4),true,(385881/1000000)⟩⟩, .regular ⟨.polynomial 32,[205, 200, 21],⟨areaIndex (0,3,8),true,(283391/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 195, 21],⟨areaIndex (1,5,8),true,(193/625)⟩⟩, .regular ⟨.polynomial 21,[192, 190, 21],⟨areaIndex (2,4,5),true,(61351/200000)⟩⟩,
   .regular ⟨.polynomial 33,[191, 189, 23],⟨areaIndex (2,5,8),true,(290199/1000000)⟩⟩, .regular ⟨.polynomial 1,[211, 204, 209, 9, 12],⟨areaIndex (0,4,7),true,(164207/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[220, 8, 218, 204, 184],⟨areaIndex (1,2,5),true,(117091/1000000)⟩⟩, .regular ⟨.polynomial 5,[213, 189, 5, 191, 178],⟨areaIndex (3,4,8),true,(103309/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[214, 187, 2, 0, 14],⟨areaIndex (0,4,8),true,(19943/125000)⟩⟩, .regular ⟨.polynomial 9,[2, 30, 11, 196, 159],⟨areaIndex (1,5,7),true,(55859/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 203, 209, 45, 27],⟨areaIndex (3,7,8),true,(48761/500000)⟩⟩, .regular ⟨.polynomial 35,[42, 204, 210, 8, 28],⟨areaIndex (5,7,8),true,(52211/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(52211/500000)⟩, ⟨areaIndex (3,7,8),true,(48761/500000)⟩, ⟨areaIndex (1,5,7),true,(55859/500000)⟩,
   ⟨areaIndex (0,4,8),true,(19943/125000)⟩, ⟨areaIndex (3,4,8),true,(103309/1000000)⟩, ⟨areaIndex (1,2,5),true,(117091/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(164207/1000000)⟩, ⟨areaIndex (2,5,8),true,(290199/1000000)⟩, ⟨areaIndex (2,4,5),true,(61351/200000)⟩,
   ⟨areaIndex (1,5,8),true,(193/625)⟩, ⟨areaIndex (0,3,8),true,(283391/1000000)⟩, ⟨areaIndex (0,2,4),true,(385881/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 24,[14, 211, 194, 17, 9, 216, 34],⟨areaIndex (1,3,8),true,(258943/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 212, 195, 45, 8, 217, 35],⟨areaIndex (2,3,8),true,(253321/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 213, 196, 46, 9, 218, 23],⟨areaIndex (0,5,7),true,(209003/1000000)⟩⟩, .regular ⟨.polynomial 26,[222, 208, 202, 15, 0, 31, 30],⟨areaIndex (0,2,7),true,(2039/15625)⟩⟩,
   .regular ⟨.polynomial 27,[19, 204, 198, 15, 14, 12, 39],⟨areaIndex (0,5,8),true,(6789/25000)⟩⟩, .regular ⟨.polynomial 13,[188, 15, 199],⟨areaIndex (0,5,8),false,(503461/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[222, 217, 7],⟨areaIndex (0,3,8),true,(141761/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 212, 7],⟨areaIndex (1,5,8),true,(15457/50000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 208, 12],⟨areaIndex (2,3,4),true,(44963/100000)⟩⟩, .regular ⟨.polynomial 15,[208, 206, 9],⟨areaIndex (2,5,8),true,(145211/500000)⟩⟩,
   .regular ⟨.polynomial 16,[23],⟨areaIndex (3,4,5),false,(302759/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(55037/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(55037/100000)⟩, ⟨areaIndex (3,4,5),false,(302759/1000000)⟩, ⟨areaIndex (2,5,8),true,(145211/500000)⟩,
   ⟨areaIndex (2,3,4),true,(44963/100000)⟩, ⟨areaIndex (1,5,8),true,(15457/50000)⟩, ⟨areaIndex (0,3,8),true,(141761/500000)⟩,
   ⟨areaIndex (0,5,8),false,(503461/1000000)⟩, ⟨areaIndex (0,5,8),true,(6789/25000)⟩, ⟨areaIndex (0,2,7),true,(2039/15625)⟩,
   ⟨areaIndex (0,5,7),true,(209003/1000000)⟩, ⟨areaIndex (2,3,8),true,(253321/1000000)⟩, ⟨areaIndex (1,3,8),true,(258943/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[20],⟨areaIndex (2,3,4),false,(138649/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[42, 218, 224, 30, 202, 7],⟨areaIndex (0,5,7),false,(25601/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[43, 219, 225, 31, 29, 28, 208],⟨areaIndex (3,5,7),true,(39011/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[44, 220, 226, 32, 8, 14],⟨areaIndex (3,7,8),true,(97793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[45, 221, 227, 33, 11, 8],⟨areaIndex (5,7,8),true,(52343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 214, 228, 13, 231, 25, 209],⟨areaIndex (4,5,7),true,(60393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[201, 212, 13, 11, 208, 207],⟨areaIndex (0,1,8),false,(515779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[202, 213, 14, 12, 245, 229, 24],⟨areaIndex (1,2,8),true,(100763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[203, 214, 15, 13, 244, 202],⟨areaIndex (1,5,8),false,(278227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[204, 215, 16, 14, 240, 183],⟨areaIndex (2,5,8),false,(98837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[205, 216, 17, 15, 240, 218],⟨areaIndex (3,4,8),true,(103323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[42, 7, 234, 239, 241, 26],⟨areaIndex (0,4,7),true,(41063/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(41063/250000)⟩, ⟨areaIndex (3,4,8),true,(103323/1000000)⟩, ⟨areaIndex (2,5,8),false,(98837/200000)⟩,
   ⟨areaIndex (1,5,8),false,(278227/500000)⟩, ⟨areaIndex (1,2,8),true,(100763/1000000)⟩, ⟨areaIndex (0,1,8),false,(515779/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(60393/500000)⟩, ⟨areaIndex (5,7,8),true,(52343/500000)⟩, ⟨areaIndex (3,7,8),true,(97793/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(39011/125000)⟩, ⟨areaIndex (0,5,7),false,(25601/62500)⟩, ⟨areaIndex (2,3,4),false,(138649/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 7, 229, 26, 234, 37, 22],⟨areaIndex (2,3,7),true,(226173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[12, 2, 225, 23, 212, 211],⟨areaIndex (0,2,8),false,(718513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 3, 226, 24, 13],⟨areaIndex (2,3,8),false,(248461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[189, 12, 226, 2, 32, 41],⟨areaIndex (1,5,7),true,(111781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[190, 222, 18, 26, 249, 211],⟨areaIndex (0,3,8),false,(241137/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 11, 228, 230, 16, 18],⟨areaIndex (3,4,7),false,(12753/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 227, 229, 256, 254, 42],⟨areaIndex (0,1,7),true,(136087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 222, 15, 8, 249, 7],⟨areaIndex (0,4,8),true,(159791/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[243, 15],⟨areaIndex (0,3,5),true,(88067/125000)⟩⟩, .regular ⟨.polynomial 29,[238, 17],⟨areaIndex (1,3,5),true,(697643/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[231, 18],⟨areaIndex (2,3,5),true,(697643/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 246, 240],⟨areaIndex (0,1,8),true,(322087/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(322087/1000000)⟩, ⟨areaIndex (2,3,5),true,(697643/1000000)⟩, ⟨areaIndex (1,3,5),true,(697643/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(88067/125000)⟩, ⟨areaIndex (0,4,8),true,(159791/1000000)⟩, ⟨areaIndex (0,1,7),true,(136087/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(12753/25000)⟩, ⟨areaIndex (0,3,8),false,(241137/500000)⟩, ⟨areaIndex (1,5,7),true,(111781/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(248461/500000)⟩, ⟨areaIndex (0,2,8),false,(718513/1000000)⟩, ⟨areaIndex (2,3,7),true,(226173/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[32, 12, 237],⟨areaIndex (0,2,4),true,(96937/250000)⟩⟩, .regular ⟨.polynomial 32,[253, 248, 21],⟨areaIndex (0,3,8),true,(283793/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 243, 21],⟨areaIndex (1,5,8),true,(309467/1000000)⟩⟩, .regular ⟨.polynomial 21,[240, 238, 21],⟨areaIndex (2,4,5),true,(153393/500000)⟩⟩,
   .regular ⟨.polynomial 33,[239, 237, 23],⟨areaIndex (2,5,8),true,(145343/500000)⟩⟩, .regular ⟨.polynomial 1,[259, 252, 257, 9, 12],⟨areaIndex (0,4,7),true,(82321/500000)⟩⟩,
   .regular ⟨.polynomial 2,[268, 8, 266, 252, 232],⟨areaIndex (1,2,5),true,(2343/20000)⟩⟩, .regular ⟨.polynomial 5,[261, 237, 5, 239, 226],⟨areaIndex (3,4,8),true,(12919/125000)⟩⟩,
   .regular ⟨.polynomial 6,[262, 235, 2, 0, 14],⟨areaIndex (0,4,8),true,(3997/25000)⟩⟩, .regular ⟨.polynomial 9,[2, 30, 11, 244, 207],⟨areaIndex (1,5,7),true,(111843/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 251, 257, 45, 27],⟨areaIndex (3,7,8),true,(4893/50000)⟩⟩, .regular ⟨.polynomial 35,[42, 252, 258, 8, 28],⟨areaIndex (5,7,8),true,(26191/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26191/250000)⟩, ⟨areaIndex (3,7,8),true,(4893/50000)⟩, ⟨areaIndex (1,5,7),true,(111843/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3997/25000)⟩, ⟨areaIndex (3,4,8),true,(12919/125000)⟩, ⟨areaIndex (1,2,5),true,(2343/20000)⟩,
   ⟨areaIndex (0,4,7),true,(82321/500000)⟩, ⟨areaIndex (2,5,8),true,(145343/500000)⟩, ⟨areaIndex (2,4,5),true,(153393/500000)⟩,
   ⟨areaIndex (1,5,8),true,(309467/1000000)⟩, ⟨areaIndex (0,3,8),true,(283793/1000000)⟩, ⟨areaIndex (0,2,4),true,(96937/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[14, 259, 242, 17, 9, 264, 34],⟨areaIndex (1,3,8),true,(259553/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 260, 243, 45, 8, 265, 35],⟨areaIndex (2,3,8),true,(12701/50000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 261, 244, 46, 9, 266, 23],⟨areaIndex (0,5,7),true,(20939/100000)⟩⟩, .regular ⟨.polynomial 26,[270, 256, 250, 15, 0, 31, 30],⟨areaIndex (0,2,7),true,(65381/500000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 252, 246, 15, 14, 12, 39],⟨areaIndex (0,5,8),true,(6803/25000)⟩⟩, .regular ⟨.polynomial 13,[236, 15, 247],⟨areaIndex (0,5,8),false,(503059/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[270, 265, 7],⟨areaIndex (0,3,8),true,(14193/50000)⟩⟩, .regular ⟨.polynomial 28,[9, 260, 7],⟨areaIndex (1,5,8),true,(309607/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 256, 12],⟨areaIndex (2,3,4),true,(112593/250000)⟩⟩, .regular ⟨.polynomial 15,[256, 254, 9],⟨areaIndex (2,5,8),true,(72691/250000)⟩⟩,
   .regular ⟨.polynomial 16,[23],⟨areaIndex (3,4,5),false,(302357/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(137407/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(137407/250000)⟩, ⟨areaIndex (3,4,5),false,(302357/1000000)⟩, ⟨areaIndex (2,5,8),true,(72691/250000)⟩,
   ⟨areaIndex (2,3,4),true,(112593/250000)⟩, ⟨areaIndex (1,5,8),true,(309607/1000000)⟩, ⟨areaIndex (0,3,8),true,(14193/50000)⟩,
   ⟨areaIndex (0,5,8),false,(503059/1000000)⟩, ⟨areaIndex (0,5,8),true,(6803/25000)⟩, ⟨areaIndex (0,2,7),true,(65381/500000)⟩,
   ⟨areaIndex (0,5,7),true,(20939/100000)⟩, ⟨areaIndex (2,3,8),true,(12701/50000)⟩, ⟨areaIndex (1,3,8),true,(259553/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[20],⟨areaIndex (2,3,4),false,(346607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[42, 266, 272, 30, 250, 7],⟨areaIndex (0,5,7),false,(204671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[43, 267, 273, 31, 29, 28, 256],⟨areaIndex (3,5,7),true,(9759/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[44, 268, 274, 32, 8, 14],⟨areaIndex (3,7,8),true,(48991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[45, 269, 275, 33, 11, 8],⟨areaIndex (5,7,8),true,(104891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 262, 276, 13, 279, 25, 257],⟨areaIndex (4,5,7),true,(60397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[249, 260, 13, 11, 256, 255],⟨areaIndex (0,1,8),false,(20629/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[250, 261, 14, 12, 293, 277, 24],⟨areaIndex (1,2,8),true,(100791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[251, 262, 15, 13, 292, 250],⟨areaIndex (1,5,8),false,(278037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[252, 263, 16, 14, 288, 231],⟨areaIndex (2,5,8),false,(493837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[253, 264, 17, 15, 288, 266],⟨areaIndex (3,4,8),true,(103359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[42, 7, 282, 287, 289, 26],⟨areaIndex (0,4,7),true,(164659/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(164659/1000000)⟩, ⟨areaIndex (3,4,8),true,(103359/1000000)⟩, ⟨areaIndex (2,5,8),false,(493837/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(278037/500000)⟩, ⟨areaIndex (1,2,8),true,(100791/1000000)⟩, ⟨areaIndex (0,1,8),false,(20629/40000)⟩,
   ⟨areaIndex (4,5,7),true,(60397/500000)⟩, ⟨areaIndex (5,7,8),true,(104891/1000000)⟩, ⟨areaIndex (3,7,8),true,(48991/500000)⟩,
   ⟨areaIndex (3,5,7),true,(9759/31250)⟩, ⟨areaIndex (0,5,7),false,(204671/500000)⟩, ⟨areaIndex (2,3,4),false,(346607/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 7, 277, 26, 282, 37, 22],⟨areaIndex (2,3,7),true,(56627/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[12, 2, 273, 23, 260, 259],⟨areaIndex (0,2,8),false,(718463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 3, 274, 24, 13],⟨areaIndex (2,3,8),false,(99371/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[237, 12, 274, 2, 32, 41],⟨areaIndex (1,5,7),true,(111869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[238, 270, 18, 26, 297, 259],⟨areaIndex (0,3,8),false,(240971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 11, 276, 278, 16, 18],⟨areaIndex (3,4,7),false,(63723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 275, 277, 304, 302, 42],⟨areaIndex (0,1,7),true,(136141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 270, 15, 8, 297, 7],⟨areaIndex (0,4,8),true,(159991/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[291, 15],⟨areaIndex (0,3,5),true,(704741/1000000)⟩⟩, .regular ⟨.polynomial 29,[286, 17],⟨areaIndex (1,3,5),true,(87229/125000)⟩⟩,
   .regular ⟨.polynomial 30,[279, 18],⟨areaIndex (2,3,5),true,(87229/125000)⟩⟩, .regular ⟨.polynomial 19,[4, 294, 288],⟨areaIndex (0,1,8),true,(322141/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(322141/1000000)⟩, ⟨areaIndex (2,3,5),true,(87229/125000)⟩, ⟨areaIndex (1,3,5),true,(87229/125000)⟩,
   ⟨areaIndex (0,3,5),true,(704741/1000000)⟩, ⟨areaIndex (0,4,8),true,(159991/1000000)⟩, ⟨areaIndex (0,1,7),true,(136141/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(63723/125000)⟩, ⟨areaIndex (0,3,8),false,(240971/500000)⟩, ⟨areaIndex (1,5,7),true,(111869/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(99371/200000)⟩, ⟨areaIndex (0,2,8),false,(718463/1000000)⟩, ⟨areaIndex (2,3,7),true,(56627/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[32, 12, 285],⟨areaIndex (0,2,4),true,(388421/1000000)⟩⟩, .regular ⟨.polynomial 32,[301, 296, 21],⟨areaIndex (0,3,8),true,(141991/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 291, 21],⟨areaIndex (1,5,8),true,(968/3125)⟩⟩, .regular ⟨.polynomial 21,[288, 286, 21],⟨areaIndex (2,4,5),true,(153397/500000)⟩⟩,
   .regular ⟨.polynomial 33,[287, 285, 23],⟨areaIndex (2,5,8),true,(290891/1000000)⟩⟩, .regular ⟨.polynomial 1,[307, 300, 305, 9, 12],⟨areaIndex (0,4,7),true,(82397/500000)⟩⟩,
   .regular ⟨.polynomial 2,[316, 8, 314, 300, 280],⟨areaIndex (1,2,5),true,(58589/500000)⟩⟩, .regular ⟨.polynomial 5,[309, 285, 5, 287, 274],⟨areaIndex (3,4,8),true,(25843/250000)⟩⟩,
   .regular ⟨.polynomial 6,[310, 283, 2, 0, 14],⟨areaIndex (0,4,8),true,(80011/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 30, 11, 292, 255],⟨areaIndex (1,5,7),true,(55949/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 299, 305, 45, 27],⟨areaIndex (3,7,8),true,(49007/500000)⟩⟩, .regular ⟨.polynomial 35,[42, 300, 306, 8, 28],⟨areaIndex (5,7,8),true,(104929/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(104929/1000000)⟩, ⟨areaIndex (3,7,8),true,(49007/500000)⟩, ⟨areaIndex (1,5,7),true,(55949/500000)⟩,
   ⟨areaIndex (0,4,8),true,(80011/500000)⟩, ⟨areaIndex (3,4,8),true,(25843/250000)⟩, ⟨areaIndex (1,2,5),true,(58589/500000)⟩,
   ⟨areaIndex (0,4,7),true,(82397/500000)⟩, ⟨areaIndex (2,5,8),true,(290891/1000000)⟩, ⟨areaIndex (2,4,5),true,(153397/500000)⟩,
   ⟨areaIndex (1,5,8),true,(968/3125)⟩, ⟨areaIndex (0,3,8),true,(141991/500000)⟩, ⟨areaIndex (0,2,4),true,(388421/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[14, 307, 290, 17, 9, 312, 34],⟨areaIndex (1,3,8),true,(259849/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 308, 291, 45, 8, 313, 35],⟨areaIndex (2,3,8),true,(12717/50000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 309, 292, 46, 9, 314, 23],⟨areaIndex (0,5,7),true,(104771/500000)⟩⟩, .regular ⟨.polynomial 26,[318, 304, 298, 15, 0, 31, 30],⟨areaIndex (0,2,7),true,(130899/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 300, 294, 15, 14, 12, 39],⟨areaIndex (0,5,8),true,(272337/1000000)⟩⟩, .regular ⟨.polynomial 13,[284, 15, 295],⟨areaIndex (0,5,8),false,(50287/100000)⟩⟩,
   .regular ⟨.polynomial 36,[318, 313, 7],⟨areaIndex (0,3,8),true,(142007/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 308, 7],⟨areaIndex (1,5,8),true,(309827/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 304, 12],⟨areaIndex (2,3,4),true,(56339/125000)⟩⟩, .regular ⟨.polynomial 15,[304, 302, 9],⟨areaIndex (2,5,8),true,(290929/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23],⟨areaIndex (3,4,5),false,(37771/125000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(68661/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(68661/125000)⟩, ⟨areaIndex (3,4,5),false,(37771/125000)⟩, ⟨areaIndex (2,5,8),true,(290929/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(56339/125000)⟩, ⟨areaIndex (1,5,8),true,(309827/1000000)⟩, ⟨areaIndex (0,3,8),true,(142007/500000)⟩,
   ⟨areaIndex (0,5,8),false,(50287/100000)⟩, ⟨areaIndex (0,5,8),true,(272337/1000000)⟩, ⟨areaIndex (0,2,7),true,(130899/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(104771/500000)⟩, ⟨areaIndex (2,3,8),true,(12717/50000)⟩, ⟨areaIndex (1,3,8),true,(259849/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[20],⟨areaIndex (2,3,4),false,(346603/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[42, 314, 320, 30, 298, 7],⟨areaIndex (0,5,7),false,(409211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[43, 315, 321, 31, 29, 28, 304],⟨areaIndex (3,5,7),true,(156191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[44, 316, 322, 32, 8, 14],⟨areaIndex (3,7,8),true,(49037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[45, 317, 323, 33, 11, 8],⟨areaIndex (5,7,8),true,(5249/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 310, 324, 13, 327, 25, 305],⟨areaIndex (4,5,7),true,(120797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[297, 308, 13, 11, 304, 303],⟨areaIndex (0,1,8),false,(5157/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[298, 309, 14, 12, 341, 325, 24],⟨areaIndex (1,2,8),true,(25201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[299, 310, 15, 13, 340, 298],⟨areaIndex (1,5,8),false,(555901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[300, 311, 16, 14, 336, 279],⟨areaIndex (2,5,8),false,(246839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[301, 312, 17, 15, 336, 314],⟨areaIndex (3,4,8),true,(827/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[42, 7, 330, 335, 337, 26],⟨areaIndex (0,4,7),true,(103/625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(103/625)⟩, ⟨areaIndex (3,4,8),true,(827/8000)⟩, ⟨areaIndex (2,5,8),false,(246839/500000)⟩,
   ⟨areaIndex (1,5,8),false,(555901/1000000)⟩, ⟨areaIndex (1,2,8),true,(25201/250000)⟩, ⟨areaIndex (0,1,8),false,(5157/10000)⟩,
   ⟨areaIndex (4,5,7),true,(120797/1000000)⟩, ⟨areaIndex (5,7,8),true,(5249/50000)⟩, ⟨areaIndex (3,7,8),true,(49037/500000)⟩,
   ⟨areaIndex (3,5,7),true,(156191/500000)⟩, ⟨areaIndex (0,5,7),false,(409211/1000000)⟩, ⟨areaIndex (2,3,4),false,(346603/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 7, 325, 26, 330, 37, 22],⟨areaIndex (2,3,7),true,(113331/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[12, 2, 321, 23, 308, 307],⟨areaIndex (0,2,8),false,(359221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 3, 322, 24, 13],⟨areaIndex (2,3,8),false,(496831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[285, 12, 322, 2, 32, 41],⟨areaIndex (1,5,7),true,(11191/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[286, 318, 18, 26, 345, 307],⟨areaIndex (0,3,8),false,(240891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 11, 324, 326, 16, 18],⟨areaIndex (3,4,7),false,(509633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 323, 325, 352, 350, 42],⟨areaIndex (0,1,7),true,(68083/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 318, 15, 8, 345, 7],⟨areaIndex (0,4,8),true,(20009/125000)⟩⟩,
   .regular ⟨.polynomial 18,[339, 15],⟨areaIndex (0,3,5),true,(70483/100000)⟩⟩, .regular ⟨.polynomial 29,[334, 17],⟨areaIndex (1,3,5),true,(174481/250000)⟩⟩,
   .regular ⟨.polynomial 30,[327, 18],⟨areaIndex (2,3,5),true,(174481/250000)⟩⟩, .regular ⟨.polynomial 19,[4, 342, 336],⟨areaIndex (0,1,8),true,(161083/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(161083/500000)⟩, ⟨areaIndex (2,3,5),true,(174481/250000)⟩, ⟨areaIndex (1,3,5),true,(174481/250000)⟩,
   ⟨areaIndex (0,3,5),true,(70483/100000)⟩, ⟨areaIndex (0,4,8),true,(20009/125000)⟩, ⟨areaIndex (0,1,7),true,(68083/500000)⟩,
   ⟨areaIndex (3,4,7),false,(509633/1000000)⟩, ⟨areaIndex (0,3,8),false,(240891/500000)⟩, ⟨areaIndex (1,5,7),true,(11191/100000)⟩,
   ⟨areaIndex (2,3,8),false,(496831/1000000)⟩, ⟨areaIndex (0,2,8),false,(359221/500000)⟩, ⟨areaIndex (2,3,7),true,(113331/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[32, 12, 333],⟨areaIndex (0,2,4),true,(388699/1000000)⟩⟩, .regular ⟨.polynomial 32,[349, 344, 21],⟨areaIndex (0,3,8),true,(142037/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 339, 21],⟨areaIndex (1,5,8),true,(30989/100000)⟩⟩, .regular ⟨.polynomial 21,[336, 334, 21],⟨areaIndex (2,4,5),true,(306797/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[335, 333, 23],⟨areaIndex (2,5,8),true,(14549/50000)⟩⟩, .regular ⟨.polynomial 1,[355, 348, 353, 9, 12],⟨areaIndex (0,4,7),true,(2576/15625)⟩⟩,
   .regular ⟨.polynomial 2,[364, 8, 362, 348, 328],⟨areaIndex (1,2,5),true,(14649/125000)⟩⟩, .regular ⟨.polynomial 5,[357, 333, 5, 335, 322],⟨areaIndex (3,4,8),true,(51691/500000)⟩⟩,
   .regular ⟨.polynomial 6,[358, 331, 2, 0, 14],⟨areaIndex (0,4,8),true,(160087/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 30, 11, 340, 303],⟨areaIndex (1,5,7),true,(27981/250000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 347, 353, 45, 27],⟨areaIndex (3,7,8),true,(98089/1000000)⟩⟩, .regular ⟨.polynomial 35,[42, 348, 354, 8, 28],⟨areaIndex (5,7,8),true,(104997/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(104997/1000000)⟩, ⟨areaIndex (3,7,8),true,(98089/1000000)⟩, ⟨areaIndex (1,5,7),true,(27981/250000)⟩,
   ⟨areaIndex (0,4,8),true,(160087/1000000)⟩, ⟨areaIndex (3,4,8),true,(51691/500000)⟩, ⟨areaIndex (1,2,5),true,(14649/125000)⟩,
   ⟨areaIndex (0,4,7),true,(2576/15625)⟩, ⟨areaIndex (2,5,8),true,(14549/50000)⟩, ⟨areaIndex (2,4,5),true,(306797/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(30989/100000)⟩, ⟨areaIndex (0,3,8),true,(142037/500000)⟩, ⟨areaIndex (0,2,4),true,(388699/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 24,[14, 355, 338, 17, 9, 360, 34],⟨areaIndex (1,3,8),true,(64997/250000)⟩⟩, .regular ⟨.polynomial 25,[14, 356, 339, 45, 8, 361, 35],⟨areaIndex (2,3,8),true,(254493/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 357, 340, 46, 9, 362, 23],⟨areaIndex (0,5,7),true,(209611/1000000)⟩⟩, .regular ⟨.polynomial 26,[366, 352, 346, 15, 0, 31, 30],⟨areaIndex (0,2,7),true,(130961/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 348, 342, 15, 14, 12, 39],⟨areaIndex (0,5,8),true,(272431/1000000)⟩⟩, .regular ⟨.polynomial 13,[332, 15, 343],⟨areaIndex (0,5,8),false,(251389/500000)⟩⟩,
   .regular ⟨.polynomial 36,[366, 361, 7],⟨areaIndex (0,3,8),true,(284089/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 356, 7],⟨areaIndex (1,5,8),true,(309921/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 352, 12],⟨areaIndex (2,3,4),true,(3607/8000)⟩⟩, .regular ⟨.polynomial 15,[352, 350, 9],⟨areaIndex (2,5,8),true,(290997/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23],⟨areaIndex (3,4,5),false,(75519/250000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(4393/8000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(4393/8000)⟩, ⟨areaIndex (3,4,5),false,(75519/250000)⟩, ⟨areaIndex (2,5,8),true,(290997/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(3607/8000)⟩, ⟨areaIndex (1,5,8),true,(309921/1000000)⟩, ⟨areaIndex (0,3,8),true,(284089/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(251389/500000)⟩, ⟨areaIndex (0,5,8),true,(272431/1000000)⟩, ⟨areaIndex (0,2,7),true,(130961/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(209611/1000000)⟩, ⟨areaIndex (2,3,8),true,(254493/1000000)⟩, ⟨areaIndex (1,3,8),true,(64997/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 17,[20],⟨areaIndex (2,3,4),false,(693203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[42, 362, 368, 30, 346, 7],⟨areaIndex (0,5,7),false,(102287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[43, 363, 369, 31, 29, 28, 352],⟨areaIndex (3,5,7),true,(156213/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[44, 364, 370, 32, 8, 14],⟨areaIndex (3,7,8),true,(98117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[45, 365, 371, 33, 11, 8],⟨areaIndex (5,7,8),true,(105019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 358, 372, 13, 375, 25, 353],⟨areaIndex (4,5,7),true,(60399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[345, 356, 13, 11, 352, 351],⟨areaIndex (0,1,8),false,(64461/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[346, 357, 14, 12, 389, 373, 24],⟨areaIndex (1,2,8),true,(100811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[347, 358, 15, 13, 388, 346],⟨areaIndex (1,5,8),false,(69477/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[348, 359, 16, 14, 384, 327],⟨areaIndex (2,5,8),false,(493601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[349, 360, 17, 15, 384, 362],⟨areaIndex (3,4,8),true,(103383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[42, 7, 378, 383, 385, 26],⟨areaIndex (0,4,7),true,(164867/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(164867/1000000)⟩, ⟨areaIndex (3,4,8),true,(103383/1000000)⟩, ⟨areaIndex (2,5,8),false,(493601/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(69477/125000)⟩, ⟨areaIndex (1,2,8),true,(100811/1000000)⟩, ⟨areaIndex (0,1,8),false,(64461/125000)⟩,
   ⟨areaIndex (4,5,7),true,(60399/500000)⟩, ⟨areaIndex (5,7,8),true,(105019/1000000)⟩, ⟨areaIndex (3,7,8),true,(98117/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(156213/500000)⟩, ⟨areaIndex (0,5,7),false,(102287/250000)⟩, ⟨areaIndex (2,3,4),false,(693203/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 7, 373, 26, 378, 37, 22],⟨areaIndex (2,3,7),true,(14171/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[12, 2, 369, 23, 356, 355],⟨areaIndex (0,2,8),false,(22451/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 3, 370, 24, 13],⟨areaIndex (2,3,8),false,(24841/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[333, 12, 370, 2, 32, 41],⟨areaIndex (1,5,7),true,(11193/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[334, 366, 18, 26, 393, 355],⟨areaIndex (0,3,8),false,(120429/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 11, 372, 374, 16, 18],⟨areaIndex (3,4,7),false,(509561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 371, 373, 400, 398, 42],⟨areaIndex (0,1,7),true,(136177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 366, 15, 8, 393, 7],⟨areaIndex (0,4,8),true,(160111/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[387, 15],⟨areaIndex (0,3,5),true,(704869/1000000)⟩⟩, .regular ⟨.polynomial 29,[382, 17],⟨areaIndex (1,3,5),true,(697967/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[375, 18],⟨areaIndex (2,3,5),true,(697967/1000000)⟩⟩, .regular ⟨.polynomial 19,[4, 390, 384],⟨areaIndex (0,1,8),true,(322177/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(322177/1000000)⟩, ⟨areaIndex (2,3,5),true,(697967/1000000)⟩, ⟨areaIndex (1,3,5),true,(697967/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(704869/1000000)⟩, ⟨areaIndex (0,4,8),true,(160111/1000000)⟩, ⟨areaIndex (0,1,7),true,(136177/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(509561/1000000)⟩, ⟨areaIndex (0,3,8),false,(120429/250000)⟩, ⟨areaIndex (1,5,7),true,(11193/100000)⟩,
   ⟨areaIndex (2,3,8),false,(24841/50000)⟩, ⟨areaIndex (0,2,8),false,(22451/31250)⟩, ⟨areaIndex (2,3,7),true,(14171/62500)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 31,[32, 12, 381],⟨areaIndex (0,2,4),true,(97207/250000)⟩⟩, .regular ⟨.polynomial 32,[397, 392, 21],⟨areaIndex (0,3,8),true,(284117/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 387, 21],⟨areaIndex (1,5,8),true,(309949/1000000)⟩⟩, .regular ⟨.polynomial 21,[384, 382, 21],⟨areaIndex (2,4,5),true,(153399/500000)⟩⟩,
   .regular ⟨.polynomial 33,[383, 381, 23],⟨areaIndex (2,5,8),true,(291019/1000000)⟩⟩, .regular ⟨.polynomial 1,[403, 396, 401, 9, 12],⟨areaIndex (0,4,7),true,(82447/500000)⟩⟩,
   .regular ⟨.polynomial 2,[412, 8, 410, 396, 376],⟨areaIndex (1,2,5),true,(58599/500000)⟩⟩, .regular ⟨.polynomial 5,[405, 381, 5, 383, 370],⟨areaIndex (3,4,8),true,(51693/500000)⟩⟩,
   .regular ⟨.polynomial 6,[406, 379, 2, 0, 14],⟨areaIndex (0,4,8),true,(160117/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 30, 11, 388, 351],⟨areaIndex (1,5,7),true,(1749/15625)⟩⟩,
   .regular ⟨.polynomial 34,[8, 395, 401, 45, 27],⟨areaIndex (3,7,8),true,(24531/250000)⟩⟩, .regular ⟨.polynomial 35,[42, 396, 402, 8, 28],⟨areaIndex (5,7,8),true,(105027/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(105027/1000000)⟩, ⟨areaIndex (3,7,8),true,(24531/250000)⟩, ⟨areaIndex (1,5,7),true,(1749/15625)⟩,
   ⟨areaIndex (0,4,8),true,(160117/1000000)⟩, ⟨areaIndex (3,4,8),true,(51693/500000)⟩, ⟨areaIndex (1,2,5),true,(58599/500000)⟩,
   ⟨areaIndex (0,4,7),true,(82447/500000)⟩, ⟨areaIndex (2,5,8),true,(291019/1000000)⟩, ⟨areaIndex (2,4,5),true,(153399/500000)⟩,
   ⟨areaIndex (1,5,8),true,(309949/1000000)⟩, ⟨areaIndex (0,3,8),true,(284117/1000000)⟩, ⟨areaIndex (0,2,4),true,(97207/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 24,[14, 403, 386, 17, 9, 408, 34],⟨areaIndex (1,3,8),true,(130027/500000)⟩⟩, .regular ⟨.polynomial 25,[14, 404, 387, 45, 8, 409, 35],⟨areaIndex (2,3,8),true,(50913/200000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 405, 388, 46, 9, 410, 23],⟨areaIndex (0,5,7),true,(209643/1000000)⟩⟩, .regular ⟨.polynomial 26,[414, 400, 394, 15, 0, 31, 30],⟨areaIndex (0,2,7),true,(8187/62500)⟩⟩,
   .regular ⟨.polynomial 27,[19, 396, 390, 15, 14, 12, 39],⟨areaIndex (0,5,8),true,(136237/500000)⟩⟩, .regular ⟨.polynomial 13,[380, 15, 391],⟨areaIndex (0,5,8),false,(100547/200000)⟩⟩,
   .regular ⟨.polynomial 36,[414, 409, 7],⟨areaIndex (0,3,8),true,(71031/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 404, 7],⟨areaIndex (1,5,8),true,(309963/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[16],⟨areaIndex (2,3,4),false,(346601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[38, 406, 412, 26, 390, 3],⟨areaIndex (0,5,7),false,(204559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[39, 407, 413, 27, 3, 9],⟨areaIndex (3,7,8),true,(98137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,5,8, true⟩,[40, 408, 414, 28, 6, 3],⟨areaIndex (5,7,8),true,(105037/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(105037/1000000)⟩, ⟨areaIndex (3,7,8),true,(98137/1000000)⟩, ⟨areaIndex (0,5,7),false,(204559/500000)⟩,
   ⟨areaIndex (2,3,4),false,(346601/500000)⟩, ⟨areaIndex (1,5,8),true,(309963/1000000)⟩, ⟨areaIndex (0,3,8),true,(71031/250000)⟩,
   ⟨areaIndex (0,5,8),false,(100547/200000)⟩, ⟨areaIndex (0,5,8),true,(136237/500000)⟩, ⟨areaIndex (0,2,7),true,(8187/62500)⟩,
   ⟨areaIndex (0,5,7),true,(209643/1000000)⟩, ⟨areaIndex (2,3,8),true,(50913/200000)⟩, ⟨areaIndex (1,3,8),true,(130027/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[34, 401, 415, 8, 418, 20, 396],⟨areaIndex (4,5,7),true,(120799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[388, 399, 8, 6, 395, 394],⟨areaIndex (0,1,8),false,(257841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[389, 400, 9, 7, 425, 368],⟨areaIndex (2,5,8),false,(98713/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,4, false⟩,[390, 401, 10, 8, 425, 403],⟨areaIndex (3,4,8),true,(103387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[35, 5, 419, 424, 426, 19],⟨areaIndex (0,4,7),true,(32979/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 1, 409, 15, 8],⟨areaIndex (2,3,8),false,(99363/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 6, 407, 409, 436, 434, 30],⟨areaIndex (0,1,7),true,(68091/500000)⟩⟩, .regular ⟨.polynomial 18,[422, 7],⟨areaIndex (0,3,5),true,(704887/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[417, 9],⟨areaIndex (1,3,5),true,(697987/1000000)⟩⟩, .regular ⟨.polynomial 30,[410, 10],⟨areaIndex (2,3,5),true,(697987/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 425, 419],⟨areaIndex (0,1,8),true,(161091/500000)⟩⟩, .regular ⟨.polynomial 31,[19, 6, 416],⟨areaIndex (0,2,4),true,(388887/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(388887/1000000)⟩, ⟨areaIndex (0,1,8),true,(161091/500000)⟩, ⟨areaIndex (2,3,5),true,(697987/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(697987/1000000)⟩, ⟨areaIndex (0,3,5),true,(704887/1000000)⟩, ⟨areaIndex (0,1,7),true,(68091/500000)⟩,
   ⟨areaIndex (2,3,8),false,(99363/200000)⟩, ⟨areaIndex (0,4,7),true,(32979/200000)⟩, ⟨areaIndex (3,4,8),true,(103387/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(98713/200000)⟩, ⟨areaIndex (0,1,8),false,(257841/500000)⟩, ⟨areaIndex (4,5,7),true,(120799/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 32,[432, 427, 13],⟨areaIndex (0,3,8),true,(284137/1000000)⟩⟩, .regular ⟨.polynomial 21,[418, 416, 12],⟨areaIndex (2,4,5),true,(306799/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[417, 415, 14],⟨areaIndex (2,5,8),true,(291037/1000000)⟩⟩, .regular ⟨.polynomial 5,[437, 413, 2, 415, 402],⟨areaIndex (3,4,8),true,(25847/250000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 425, 431, 27, 14],⟨areaIndex (3,7,8),true,(98141/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 432, 415, 25, 2, 437, 19],⟨areaIndex (2,3,8),true,(1273/5000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 433, 416, 26, 3, 438, 12],⟨areaIndex (0,5,7),true,(104829/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 423, 417, 7, 6, 5, 22],⟨areaIndex (0,5,8),true,(136247/500000)⟩⟩,
   .regular ⟨.polynomial 36,[440, 435, 3],⟨areaIndex (0,3,8),true,(284141/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 425, 5],⟨areaIndex (2,3,4),true,(112747/250000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (2,4,5),false,(137253/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[21, 432, 438, 16, 15, 14, 421],⟨areaIndex (3,5,7),true,(62491/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(62491/200000)⟩, ⟨areaIndex (2,4,5),false,(137253/250000)⟩, ⟨areaIndex (2,3,4),true,(112747/250000)⟩,
   ⟨areaIndex (0,3,8),true,(284141/1000000)⟩, ⟨areaIndex (0,5,8),true,(136247/500000)⟩, ⟨areaIndex (0,5,7),true,(104829/500000)⟩,
   ⟨areaIndex (2,3,8),true,(1273/5000)⟩, ⟨areaIndex (3,7,8),true,(98141/1000000)⟩, ⟨areaIndex (3,4,8),true,(25847/250000)⟩,
   ⟨areaIndex (2,5,8),true,(291037/1000000)⟩, ⟨areaIndex (2,4,5),true,(306799/1000000)⟩, ⟨areaIndex (0,3,8),true,(284137/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[411, 422, 4, 3, 452, 410],⟨areaIndex (1,5,8),false,(277879/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(277879/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(161091/500000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(704887/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(284141/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(104829/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(277879/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(306799/1000000)⟩, ⟨areaIndex (2,4,5),false,(137253/250000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(62491/200000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppStage1
