module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmmpLHLHLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((31657/250000),(140267/400000)), ((1331/12500),(568129/2000000)), ((130161/200000),(840919/1000000)), ((1127541/2000000),(711211/1000000)), ((130161/200000),(840919/1000000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((378751/1000000),(657503/1000000)), ((329347/1000000),(307967/500000)), ((845329/2000000),(39247/62500)), ((676197/1000000),(889407/1000000)), ((42187/50000),(1)), ((31657/250000),(840139/2000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(16119103759/40000000000)⟩, ⟨areaIndex (2,5,9),false,(249031332379/400000000000)⟩, ⟨areaIndex (2,5,8),false,(1166678611569/2000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(69839/200000)⟩, ⟨areaIndex (1,3,4),false,(46931649807/80000000000)⟩, ⟨areaIndex (1,2,4),false,(734439/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(218343/250000)⟩, ⟨areaIndex (0,4,5),false,(183608777217/250000000000)⟩, ⟨areaIndex (0,3,5),false,(218343/250000)⟩,
   ⟨areaIndex (0,3,4),false,(47110198023/80000000000)⟩, ⟨areaIndex (0,2,8),false,(720951659757/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(23880896241/40000000000)⟩,
   ⟨areaIndex (2,3,4),true,(159081/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(42170552843/80000000000)⟩, ⟨areaIndex (1,3,5),true,(57073513431/80000000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(22302315007/125000000000)⟩, ⟨areaIndex (0,4,9),true,(61188292889/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(26383/62500)⟩,
   ⟨areaIndex (0,3,4),true,(692289241047/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(130161/200000)⟩, ⟨areaIndex (0,2,3),true,(32889801977/80000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1754067861/10000000000)⟩, ⟨areaIndex (0,1,3),true,(865874667/5000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (16119103759/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (249031332379/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (1166678611569/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (69839/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (46931649807/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (734439/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (218343/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (183608777217/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (218343/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47110198023/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (720951659757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (23880896241/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (159081/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (42170552843/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (57073513431/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (22302315007/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (61188292889/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (26383/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (692289241047/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (130161/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (32889801977/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1754067861/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (865874667/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 0 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,5,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (4,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,3,5) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 1 4 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[32, 30, 13],⟨areaIndex (0,4,5),true,(182209/500000)⟩⟩, .regular ⟨.polynomial 1,[39, 34, 38, 35, 10],⟨areaIndex (0,2,7),true,(167707/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 20, 22, 21, 4],⟨areaIndex (2,4,7),true,(125469/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 18, 39, 25, 6],⟨areaIndex (0,3,9),true,(2521/12500)⟩⟩,
   .regular ⟨.polynomial 4,[27, 19, 26, 21, 7],⟨areaIndex (3,5,9),true,(58327/250000)⟩⟩, .regular ⟨.polynomial 5,[45, 2, 42, 31, 10],⟨areaIndex (0,4,7),true,(899/8000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 19, 5, 20, 6],⟨areaIndex (0,5,8),true,(2269/12500)⟩⟩, .regular ⟨.polynomial 7,[30, 20, 28, 21, 7],⟨areaIndex (2,5,8),true,(37243/125000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 19, 27, 3, 9],⟨areaIndex (3,5,7),true,(124033/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 35, 0, 49, 43, 36, 13],⟨areaIndex (0,5,7),true,(18757/100000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 35, 28, 37, 2, 36, 15],⟨areaIndex (5,7,8),true,(116253/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 24, 39, 43, 50, 27, 19],⟨areaIndex (1,4,8),true,(10431/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(10431/100000)⟩, ⟨areaIndex (5,7,8),true,(116253/1000000)⟩, ⟨areaIndex (0,5,7),true,(18757/100000)⟩,
   ⟨areaIndex (3,5,7),true,(124033/1000000)⟩, ⟨areaIndex (2,5,8),true,(37243/125000)⟩, ⟨areaIndex (0,5,8),true,(2269/12500)⟩,
   ⟨areaIndex (0,4,7),true,(899/8000)⟩, ⟨areaIndex (3,5,9),true,(58327/250000)⟩, ⟨areaIndex (0,3,9),true,(2521/12500)⟩,
   ⟨areaIndex (2,4,7),true,(125469/1000000)⟩, ⟨areaIndex (0,2,7),true,(167707/1000000)⟩, ⟨areaIndex (0,4,5),true,(182209/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 5, 25],⟨areaIndex (0,4,5),true,(2297/6250)⟩⟩, .regular ⟨.polynomial 13,[32, 31, 2],⟨areaIndex (2,5,8),true,(302253/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 26, 3],⟨areaIndex (4,5,7),true,(302253/1000000)⟩⟩, .support 15 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 15] ⟨areaIndex (3,5,7),true,(18319/100000)⟩,
   .regular ⟨.polynomial 16,[33],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[27, 35, 46, 15, 53, 41, 33],⟨areaIndex (3,4,7),true,(67089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,9, false⟩,[27, 0, 12, 52, 14, 49],⟨areaIndex (0,7,9),true,(7237/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[27, 3, 9, 53, 60, 47],⟨areaIndex (1,3,7),true,(112291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[28, 4, 10, 54, 58, 43],⟨areaIndex (2,3,7),true,(74903/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[27, 32, 2, 11, 57, 38, 36],⟨areaIndex (3,4,7),true,(28923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[26, 0, 48, 2, 61, 57, 9],⟨areaIndex (0,5,7),true,(98861/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 7, 42, 2, 65, 64, 62],⟨areaIndex (0,1,7),true,(103341/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(103341/1000000)⟩, ⟨areaIndex (0,5,7),true,(98861/500000)⟩, ⟨areaIndex (3,4,7),true,(28923/200000)⟩,
   ⟨areaIndex (2,3,7),true,(74903/500000)⟩, ⟨areaIndex (1,3,7),true,(112291/1000000)⟩, ⟨areaIndex (0,7,9),true,(7237/62500)⟩,
   ⟨areaIndex (3,4,7),true,(67089/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(18319/100000)⟩,
   ⟨areaIndex (4,5,7),true,(302253/1000000)⟩, ⟨areaIndex (2,5,8),true,(302253/1000000)⟩, ⟨areaIndex (0,4,5),true,(2297/6250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[24, 37, 38, 40, 59, 11],⟨areaIndex (0,5,8),true,(45559/250000)⟩⟩, .regular ⟨.polynomial 17,[59, 2, 9],⟨areaIndex (0,3,5),true,(59239/125000)⟩⟩,
   .regular ⟨.polynomial 0,[58, 1, 39],⟨areaIndex (0,4,5),true,(92059/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 40, 0, 41, 27],⟨areaIndex (0,5,8),true,(12147/62500)⟩⟩,
   .regular ⟨.polynomial 9,[2, 54, 12, 68, 62, 55, 32],⟨areaIndex (0,5,7),true,(213467/1000000)⟩⟩, .regular ⟨.polynomial 10,[48, 17, 47, 56, 15, 55, 34],⟨areaIndex (5,7,8),true,(118231/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 1, 14],⟨areaIndex (0,3,5),true,(489657/1000000)⟩⟩, .regular ⟨.polynomial 12,[63, 3, 44],⟨areaIndex (0,4,5),true,(5943/15625)⟩⟩,
   .regular ⟨.polynomial 13,[51, 50, 2],⟨areaIndex (2,5,8),true,(304231/1000000)⟩⟩, .regular ⟨.polynomial 14,[46, 45, 3],⟨areaIndex (4,5,7),true,(304231/1000000)⟩⟩,
   .support 15 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 34] ⟨areaIndex (3,5,7),true,(184389/1000000)⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[35, 48, 49, 51, 4, 3],⟨areaIndex (0,5,8),true,(100391/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(100391/500000)⟩, ⟨areaIndex (3,5,7),true,(184389/1000000)⟩, ⟨areaIndex (4,5,7),true,(304231/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(304231/1000000)⟩, ⟨areaIndex (0,4,5),true,(5943/15625)⟩, ⟨areaIndex (0,3,5),true,(489657/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(118231/1000000)⟩, ⟨areaIndex (0,5,7),true,(213467/1000000)⟩, ⟨areaIndex (0,5,8),true,(12147/62500)⟩,
   ⟨areaIndex (0,4,5),true,(92059/250000)⟩, ⟨areaIndex (0,3,5),true,(59239/125000)⟩, ⟨areaIndex (0,5,8),true,(45559/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 17,[70, 7, 1],⟨areaIndex (0,3,5),true,(61357/125000)⟩⟩, .regular ⟨.polynomial 0,[69, 1, 50],⟨areaIndex (0,4,5),true,(193391/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 51, 0, 52, 38],⟨areaIndex (0,5,8),true,(202543/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 65, 4, 79, 73, 66, 43],⟨areaIndex (0,5,7),true,(3383/15625)⟩⟩,
   .regular ⟨.polynomial 10,[59, 28, 58, 67, 7, 66, 45],⟨areaIndex (5,7,8),true,(118481/1000000)⟩⟩, .regular ⟨.polynomial 18,[75, 1, 6],⟨areaIndex (0,3,5),true,(493901/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[74, 3, 55],⟨areaIndex (0,4,5),true,(388543/1000000)⟩⟩, .regular ⟨.polynomial 13,[62, 61, 2],⟨areaIndex (2,5,8),true,(304481/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 56, 3],⟨areaIndex (4,5,7),true,(304481/1000000)⟩⟩, .support 15 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 45] ⟨areaIndex (3,5,7),true,(9227/50000)⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[46, 59, 60, 62, 4, 3],⟨areaIndex (0,5,8),true,(50913/250000)⟩⟩, .regular ⟨.polynomial 17,[81, 7, 1],⟨areaIndex (0,3,5),true,(123513/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(123513/250000)⟩, ⟨areaIndex (0,5,8),true,(50913/250000)⟩, ⟨areaIndex (3,5,7),true,(9227/50000)⟩,
   ⟨areaIndex (4,5,7),true,(304481/1000000)⟩, ⟨areaIndex (2,5,8),true,(304481/1000000)⟩, ⟨areaIndex (0,4,5),true,(388543/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(493901/1000000)⟩, ⟨areaIndex (5,7,8),true,(118481/1000000)⟩, ⟨areaIndex (0,5,7),true,(3383/15625)⟩,
   ⟨areaIndex (0,5,8),true,(202543/1000000)⟩, ⟨areaIndex (0,4,5),true,(193391/500000)⟩, ⟨areaIndex (0,3,5),true,(61357/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[80, 1, 61],⟨areaIndex (0,4,5),true,(97413/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 62, 0, 63, 49],⟨areaIndex (0,5,8),true,(203943/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 76, 4, 90, 84, 77, 54],⟨areaIndex (0,5,7),true,(27133/125000)⟩⟩, .regular ⟨.polynomial 10,[70, 39, 69, 78, 7, 77, 56],⟨areaIndex (5,7,8),true,(118513/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[86, 1, 6],⟨areaIndex (0,3,5),true,(123651/250000)⟩⟩, .regular ⟨.polynomial 12,[85, 3, 66],⟨areaIndex (0,4,5),true,(389943/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[73, 72, 2],⟨areaIndex (2,5,8),true,(304513/1000000)⟩⟩, .regular ⟨.polynomial 14,[68, 67, 3],⟨areaIndex (4,5,7),true,(304513/1000000)⟩⟩,
   .support 15 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 56] ⟨areaIndex (3,5,7),true,(2307/12500)⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[57, 70, 71, 73, 4, 3],⟨areaIndex (0,5,8),true,(204137/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[92, 7, 1],⟨areaIndex (0,3,5),true,(15457/31250)⟩⟩, .regular ⟨.polynomial 0,[91, 1, 72],⟨areaIndex (0,4,5),true,(390137/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(390137/1000000)⟩, ⟨areaIndex (0,3,5),true,(15457/31250)⟩, ⟨areaIndex (0,5,8),true,(204137/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(2307/12500)⟩, ⟨areaIndex (4,5,7),true,(304513/1000000)⟩, ⟨areaIndex (2,5,8),true,(304513/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(389943/1000000)⟩, ⟨areaIndex (0,3,5),true,(123651/250000)⟩, ⟨areaIndex (5,7,8),true,(118513/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(27133/125000)⟩, ⟨areaIndex (0,5,8),true,(203943/1000000)⟩, ⟨areaIndex (0,4,5),true,(97413/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[1, 73, 0, 74, 60],⟨areaIndex (0,5,8),true,(102093/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 87, 4, 101, 95, 88, 65],⟨areaIndex (0,5,7),true,(5429/25000)⟩⟩,
   .regular ⟨.polynomial 10,[81, 50, 80, 89, 7, 88, 67],⟨areaIndex (5,7,8),true,(118517/1000000)⟩⟩, .regular ⟨.polynomial 18,[97, 1, 6],⟨areaIndex (0,3,5),true,(1546/3125)⟩⟩,
   .regular ⟨.polynomial 12,[96, 3, 77],⟨areaIndex (0,4,5),true,(195093/500000)⟩⟩, .regular ⟨.polynomial 14,[78, 77, 2],⟨areaIndex (4,5,7),true,(304517/1000000)⟩⟩,
   .support 15 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [0, 66] ⟨areaIndex (3,5,7),true,(92281/500000)⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[67, 80, 81, 83, 3, 2],⟨areaIndex (0,5,8),true,(10211/50000)⟩⟩,
   .regular ⟨.polynomial 17,[102, 6, 1],⟨areaIndex (0,3,5),true,(247361/500000)⟩⟩, .regular ⟨.polynomial 0,[101, 1, 82],⟨areaIndex (0,4,5),true,(19511/50000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 83, 0, 84, 70],⟨areaIndex (0,5,8),true,(51057/250000)⟩⟩, .regular ⟨.polynomial 9,[2, 97, 4, 111, 105, 98, 75],⟨areaIndex (0,5,7),true,(27147/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(27147/125000)⟩, ⟨areaIndex (0,5,8),true,(51057/250000)⟩, ⟨areaIndex (0,4,5),true,(19511/50000)⟩,
   ⟨areaIndex (0,3,5),true,(247361/500000)⟩, ⟨areaIndex (0,5,8),true,(10211/50000)⟩, ⟨areaIndex (3,5,7),true,(92281/500000)⟩,
   ⟨areaIndex (4,5,7),true,(304517/1000000)⟩, ⟨areaIndex (0,4,5),true,(195093/500000)⟩, ⟨areaIndex (0,3,5),true,(1546/3125)⟩,
   ⟨areaIndex (5,7,8),true,(118517/1000000)⟩, ⟨areaIndex (0,5,7),true,(5429/25000)⟩, ⟨areaIndex (0,5,8),true,(102093/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[106, 0, 5],⟨areaIndex (0,3,5),true,(247369/500000)⟩⟩, .regular ⟨.polynomial 12,[105, 2, 86],⟨areaIndex (0,4,5),true,(97557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[74, 87, 88, 90, 1, 0],⟨areaIndex (0,5,8),true,(102117/500000)⟩⟩, .regular ⟨.polynomial 0,[107, 0, 88],⟨areaIndex (0,4,5),true,(195117/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 89, 0, 90, 76],⟨areaIndex (0,5,8),true,(40847/200000)⟩⟩, .regular ⟨.polynomial 19,[104, 111, 11, 118, 103, 4, 86],⟨areaIndex (1,5,7),true,(62733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[85, 91, 1, 110, 54, 104, 0],⟨areaIndex (1,7,8),true,(28577/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(28577/250000)⟩, ⟨areaIndex (1,5,7),true,(62733/250000)⟩, ⟨areaIndex (0,5,8),true,(40847/200000)⟩,
   ⟨areaIndex (0,4,5),true,(195117/500000)⟩, ⟨areaIndex (0,5,8),true,(102117/500000)⟩, ⟨areaIndex (0,4,5),true,(97557/250000)⟩,
   ⟨areaIndex (0,3,5),true,(247369/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(734439/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(28577/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhlhStage0
