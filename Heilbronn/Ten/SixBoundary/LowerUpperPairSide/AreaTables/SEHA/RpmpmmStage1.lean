module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(72207/125000)), ((25601/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((334783/1000000),(135963/200000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((131827/250000),(907/1000)), ((368999/1000000),(159251/200000)), ((30863/250000),(93697/200000)), ((59819/125000),(863199/1000000)), ((71/100),(1)), ((119863/1000000),(132033/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (4,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(550586913729/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(658257531/1000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(390503542067/500000000000)⟩, ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩, ⟨areaIndex (0,1,3),false,(81646407/125000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(334783/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(36058273/100000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(17086566721/50000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(57086237/200000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(8262740529/50000000000)⟩, ⟨areaIndex (0,2,4),true,(193358551/500000000)⟩,
   ⟨areaIndex (0,2,3),true,(7535972401/31250000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (550586913729/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (658257531/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (390503542067/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (835827777/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (81646407/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (334783/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (36058273/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (17086566721/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (57086237/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (8262740529/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (193358551/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7535972401/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 9 0 3 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,3,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,5,7) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (3,5,9) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,4,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((-1),[(0,2,4),(0,4,7)]), ((-1023/1000),[(0,2,4)]), ((1023/1000),[(0,2,7)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation31 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨0,3,5,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 36, 17],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 32, 17],⟨areaIndex (0,3,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 29, 45, 31, 10],⟨areaIndex (1,2,5),true,(56027/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 28, 31, 29, 6],⟨areaIndex (2,5,9),true,(21603/200000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 22, 42, 29, 6],⟨areaIndex (0,3,9),true,(142537/1000000)⟩⟩, .regular ⟨.polynomial 5,[47, 22, 41, 31, 10],⟨areaIndex (2,3,7),true,(98813/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 21, 42, 22, 4],⟨areaIndex (3,5,7),true,(105441/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 18, 39, 26, 8],⟨areaIndex (0,4,7),true,(52967/500000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 17, 39, 1, 7],⟨areaIndex (3,5,8),true,(26777/250000)⟩⟩, .regular ⟨.polynomial 9,[32, 42, 18, 50, 31, 1, 13],⟨areaIndex (2,7,8),true,(119939/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 21, 6, 29, 35, 23, 10],⟨areaIndex (2,4,7),true,(51121/500000)⟩⟩, .regular ⟨.polynomial 11,[47, 21, 26, 43, 46, 22, 12],⟨areaIndex (0,7,8),true,(30139/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(30139/250000)⟩, ⟨areaIndex (2,4,7),true,(51121/500000)⟩, ⟨areaIndex (2,7,8),true,(119939/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(26777/250000)⟩, ⟨areaIndex (0,4,7),true,(52967/500000)⟩, ⟨areaIndex (3,5,7),true,(105441/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98813/1000000)⟩, ⟨areaIndex (0,3,9),true,(142537/1000000)⟩, ⟨areaIndex (2,5,9),true,(21603/200000)⟩,
   ⟨areaIndex (1,2,5),true,(56027/500000)⟩, ⟨areaIndex (0,3,8),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 33, 36, 26, 38, 23, 14],⟨areaIndex (5,7,9),true,(158487/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 49, 6],⟨areaIndex (0,5,7),false,(21303/31250)⟩⟩,
   .regular ⟨.polynomial 14,[19, 45, 5],⟨areaIndex (0,3,8),false,(680029/1000000)⟩⟩, .regular ⟨.polynomial 15,[51, 3, 30],⟨areaIndex (0,3,8),true,(76639/250000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 4, 25],⟨areaIndex (0,5,7),true,(76639/250000)⟩⟩, .regular ⟨.polynomial 17,[11, 6, 36],⟨areaIndex (2,3,4),true,(58811/200000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 8, 27],⟨areaIndex (2,5,7),true,(305939/1000000)⟩⟩, .regular ⟨.polynomial 19,[39],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[54],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[27, 15, 5, 58, 64, 48],⟨areaIndex (2,3,7),true,(102221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[28, 16, 6, 59, 2, 1],⟨areaIndex (2,5,7),false,(334539/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(334539/500000)⟩, ⟨areaIndex (2,3,7),true,(102221/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,7),true,(305939/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(58811/200000)⟩, ⟨areaIndex (0,5,7),true,(76639/250000)⟩, ⟨areaIndex (0,3,8),true,(76639/250000)⟩,
   ⟨areaIndex (0,3,8),false,(680029/1000000)⟩, ⟨areaIndex (0,5,7),false,(21303/31250)⟩, ⟨areaIndex (5,7,9),true,(158487/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[29, 17, 7, 60, 63, 49, 20],⟨areaIndex (2,7,9),true,(47293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[30, 16, 56, 9, 20, 55],⟨areaIndex (0,8,9),true,(140653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[11, 41, 14, 62, 32, 59],⟨areaIndex (0,4,7),false,(55467/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[12, 42, 15, 63, 64, 18],⟨areaIndex (3,5,7),true,(54779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[32, 40, 59, 61, 70, 10, 54],⟨areaIndex (2,3,8),true,(319761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[33, 41, 60, 62, 69, 18, 10],⟨areaIndex (2,7,8),true,(143697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[16, 39, 18, 61, 67, 2],⟨areaIndex (3,5,8),true,(13703/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[9, 0, 53, 2, 73, 36],⟨areaIndex (0,3,8),false,(20449/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 1, 54, 3, 10],⟨areaIndex (2,3,8),false,(88047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 48, 3, 10, 57, 53, 45],⟨areaIndex (4,5,7),true,(124923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[10, 43, 4, 56, 60, 6],⟨areaIndex (3,5,8),true,(27923/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[36, 46, 49, 54, 72, 69, 65],⟨areaIndex (0,5,7),true,(181439/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(181439/500000)⟩, ⟨areaIndex (3,5,8),true,(27923/250000)⟩, ⟨areaIndex (4,5,7),true,(124923/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(88047/125000)⟩, ⟨areaIndex (0,3,8),false,(20449/31250)⟩, ⟨areaIndex (3,5,8),true,(13703/125000)⟩,
   ⟨areaIndex (2,7,8),true,(143697/1000000)⟩, ⟨areaIndex (2,3,8),true,(319761/1000000)⟩, ⟨areaIndex (3,5,7),true,(54779/500000)⟩,
   ⟨areaIndex (0,4,7),false,(55467/100000)⟩, ⟨areaIndex (0,8,9),true,(140653/1000000)⟩, ⟨areaIndex (2,7,9),true,(47293/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[37, 47, 50, 55, 20, 69, 10],⟨areaIndex (0,7,8),true,(857/6250)⟩⟩, .regular ⟨.polynomial 0,[42, 73, 9],⟨areaIndex (0,5,7),false,(677579/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[74, 1, 53],⟨areaIndex (0,3,8),true,(4039/12500)⟩⟩, .regular ⟨.polynomial 23,[61, 9, 48],⟨areaIndex (2,5,7),true,(329697/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 54, 27],⟨areaIndex (3,5,9),true,(72209/200000)⟩⟩, .regular ⟨.polynomial 25,[20, 66, 80, 67, 48],⟨areaIndex (2,5,9),true,(54131/500000)⟩⟩,
   .regular ⟨.polynomial 5,[84, 14, 78, 68, 47],⟨areaIndex (2,3,7),true,(103349/1000000)⟩⟩, .regular ⟨.polynomial 26,[85, 2, 80, 68, 21],⟨areaIndex (0,3,9),true,(167153/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[81, 59, 80, 9, 12],⟨areaIndex (3,5,7),true,(57253/500000)⟩⟩, .regular ⟨.polynomial 27,[24, 10, 82, 67, 23],⟨areaIndex (0,5,8),true,(105517/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[83, 55, 0, 1, 8],⟨areaIndex (3,5,8),true,(22617/200000)⟩⟩, .regular ⟨.polynomial 10,[73, 58, 5, 66, 72, 13, 27],⟨areaIndex (2,4,7),true,(54773/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(54773/500000)⟩, ⟨areaIndex (3,5,8),true,(22617/200000)⟩, ⟨areaIndex (0,5,8),true,(105517/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(57253/500000)⟩, ⟨areaIndex (0,3,9),true,(167153/1000000)⟩, ⟨areaIndex (2,3,7),true,(103349/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(54131/500000)⟩, ⟨areaIndex (3,5,9),true,(72209/200000)⟩, ⟨areaIndex (2,5,7),true,(329697/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(4039/12500)⟩, ⟨areaIndex (0,5,7),false,(677579/1000000)⟩, ⟨areaIndex (0,7,8),true,(857/6250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[68, 23, 72, 62, 74, 59, 50],⟨areaIndex (5,7,9),true,(158711/1000000)⟩⟩, .regular ⟨.polynomial 13,[54, 85, 4],⟨areaIndex (0,5,7),false,(672631/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[83, 4, 62],⟨areaIndex (0,4,5),true,(291517/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 21, 66],⟨areaIndex (2,3,8),true,(170023/500000)⟩⟩,
   .support 30 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [93, 25] ⟨areaIndex (0,2,7),true,(177039/1000000)⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (0,2,5),true,(291517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[59, 9, 18, 90, 96, 80],⟨areaIndex (2,3,7),true,(20941/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[60, 10, 19, 91, 1, 33],⟨areaIndex (2,5,7),false,(131047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[61, 11, 20, 92, 95, 81, 14],⟨areaIndex (2,7,9),true,(23653/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[62, 10, 11, 18, 13, 87],⟨areaIndex (0,8,9),true,(76209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[26, 73, 21, 94, 64, 91],⟨areaIndex (0,4,7),false,(272897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[27, 74, 22, 95, 96, 12],⟨areaIndex (3,5,7),true,(7169/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(7169/62500)⟩, ⟨areaIndex (0,4,7),false,(272897/500000)⟩, ⟨areaIndex (0,8,9),true,(76209/500000)⟩,
   ⟨areaIndex (2,7,9),true,(23653/250000)⟩, ⟨areaIndex (2,5,7),false,(131047/200000)⟩, ⟨areaIndex (2,3,7),true,(20941/200000)⟩,
   ⟨areaIndex (0,2,5),true,(291517/1000000)⟩, ⟨areaIndex (0,2,7),true,(177039/1000000)⟩, ⟨areaIndex (2,3,8),true,(170023/500000)⟩,
   ⟨areaIndex (0,4,5),true,(291517/1000000)⟩, ⟨areaIndex (0,5,7),false,(672631/1000000)⟩, ⟨areaIndex (5,7,9),true,(158711/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[64, 72, 14, 93, 7, 12, 20],⟨areaIndex (2,7,8),true,(30851/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[11, 70, 24, 15, 98, 1],⟨areaIndex (3,5,8),true,(28487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[40, 0, 84, 10, 104, 67],⟨areaIndex (0,3,8),false,(649023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[41, 1, 85, 11, 41],⟨areaIndex (2,3,8),false,(175013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 79, 3, 9, 88, 84, 76],⟨areaIndex (4,5,7),true,(391/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[9, 74, 4, 87, 91, 5],⟨areaIndex (3,5,8),true,(57391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[67, 77, 80, 85, 103, 15, 96],⟨areaIndex (0,5,7),true,(185583/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[68, 78, 81, 86, 28, 100, 9],⟨areaIndex (0,7,8),true,(70953/500000)⟩⟩,
   .regular ⟨.polynomial 22,[104, 0, 83],⟨areaIndex (0,3,8),true,(163953/500000)⟩⟩, .regular ⟨.polynomial 23,[91, 8, 78],⟨areaIndex (2,5,7),true,(68051/200000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 84, 21],⟨areaIndex (3,5,9),true,(73283/200000)⟩⟩, .regular ⟨.polynomial 25,[17, 96, 110, 97, 78],⟨areaIndex (2,5,9),true,(21931/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(21931/200000)⟩, ⟨areaIndex (3,5,9),true,(73283/200000)⟩, ⟨areaIndex (2,5,7),true,(68051/200000)⟩,
   ⟨areaIndex (0,3,8),true,(163953/500000)⟩, ⟨areaIndex (0,7,8),true,(70953/500000)⟩, ⟨areaIndex (0,5,7),true,(185583/500000)⟩,
   ⟨areaIndex (3,5,8),true,(57391/500000)⟩, ⟨areaIndex (4,5,7),true,(391/3125)⟩, ⟨areaIndex (2,3,8),false,(175013/250000)⟩,
   ⟨areaIndex (0,3,8),false,(649023/1000000)⟩, ⟨areaIndex (3,5,8),true,(28487/250000)⟩, ⟨areaIndex (2,7,8),true,(30851/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[114, 12, 108, 98, 77],⟨areaIndex (2,3,7),true,(104759/1000000)⟩⟩, .regular ⟨.polynomial 26,[115, 2, 110, 98, 51],⟨areaIndex (0,3,9),true,(168581/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[111, 89, 110, 8, 11],⟨areaIndex (3,5,7),true,(28973/250000)⟩⟩, .regular ⟨.polynomial 27,[21, 9, 112, 97, 53],⟨areaIndex (0,5,8),true,(108051/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[102, 85, 98, 1, 20],⟨areaIndex (3,5,8),true,(114951/1000000)⟩⟩, .regular ⟨.polynomial 10,[103, 88, 5, 96, 102, 12, 57],⟨areaIndex (2,4,7),true,(54867/500000)⟩⟩,
   .regular ⟨.polynomial 12,[98, 21, 102, 92, 104, 89, 80],⟨areaIndex (5,7,9),true,(31743/200000)⟩⟩, .regular ⟨.polynomial 28,[112, 3, 91],⟨areaIndex (0,4,5),true,(294051/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[58, 102, 3],⟨areaIndex (2,3,8),false,(699049/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 20, 96],⟨areaIndex (2,3,8),true,(176007/500000)⟩⟩,
   .support 30 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [123, 23] ⟨areaIndex (0,2,7),true,(90197/500000)⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(294051/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(294051/1000000)⟩, ⟨areaIndex (0,2,7),true,(90197/500000)⟩, ⟨areaIndex (2,3,8),true,(176007/500000)⟩,
   ⟨areaIndex (2,3,8),false,(699049/1000000)⟩, ⟨areaIndex (0,4,5),true,(294051/1000000)⟩, ⟨areaIndex (5,7,9),true,(31743/200000)⟩,
   ⟨areaIndex (2,4,7),true,(54867/500000)⟩, ⟨areaIndex (3,5,8),true,(114951/1000000)⟩, ⟨areaIndex (0,5,8),true,(108051/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(28973/250000)⟩, ⟨areaIndex (0,3,9),true,(168581/1000000)⟩, ⟨areaIndex (2,3,7),true,(104759/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[89, 9, 17, 120, 126, 110],⟨areaIndex (2,3,7),true,(21017/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[90, 10, 18, 121, 1, 63],⟨areaIndex (2,5,7),false,(326507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[91, 11, 19, 122, 125, 111, 14],⟨areaIndex (2,7,9),true,(94759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[92, 10, 11, 18, 13, 117],⟨areaIndex (0,8,9),true,(31007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[25, 103, 20, 124, 94, 121],⟨areaIndex (0,4,7),false,(543857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[26, 104, 21, 125, 126, 12],⟨areaIndex (3,5,7),true,(28979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[94, 102, 14, 123, 7, 12, 20],⟨areaIndex (2,7,8),true,(156547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[69, 14, 113, 9, 133, 96],⟨areaIndex (0,3,8),false,(647783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[11, 107, 1, 7, 116, 112, 104],⟨areaIndex (4,5,7),true,(62583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 102, 2, 115, 119, 3],⟨areaIndex (3,5,8),true,(23069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[95, 105, 108, 113, 131, 14, 124],⟨areaIndex (0,5,7),true,(93211/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[96, 106, 109, 114, 26, 128, 7],⟨areaIndex (0,7,8),true,(35789/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(35789/250000)⟩, ⟨areaIndex (0,5,7),true,(93211/250000)⟩, ⟨areaIndex (3,5,8),true,(23069/200000)⟩,
   ⟨areaIndex (4,5,7),true,(62583/500000)⟩, ⟨areaIndex (0,3,8),false,(647783/1000000)⟩, ⟨areaIndex (2,7,8),true,(156547/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(28979/250000)⟩, ⟨areaIndex (0,4,7),false,(543857/1000000)⟩, ⟨areaIndex (0,8,9),true,(31007/200000)⟩,
   ⟨areaIndex (2,7,9),true,(94759/1000000)⟩, ⟨areaIndex (2,5,7),false,(326507/500000)⟩, ⟨areaIndex (2,3,7),true,(21017/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[132, 0, 111],⟨areaIndex (0,3,8),true,(82289/250000)⟩⟩, .regular ⟨.polynomial 23,[119, 6, 106],⟨areaIndex (2,5,7),true,(342547/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 112, 19],⟨areaIndex (3,5,9),true,(367631/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 124, 138, 125, 106],⟨areaIndex (2,5,9),true,(109937/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[142, 10, 136, 126, 105],⟨areaIndex (2,3,7),true,(105091/1000000)⟩⟩, .regular ⟨.polynomial 26,[143, 2, 138, 126, 79],⟨areaIndex (0,3,9),true,(21113/125000)⟩⟩,
   .regular ⟨.polynomial 6,[139, 117, 138, 8, 10],⟨areaIndex (3,5,7),true,(58097/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 9, 140, 125, 81],⟨areaIndex (0,5,8),true,(54277/500000)⟩⟩,
   .regular ⟨.polynomial 31,[130, 113, 126, 1, 18],⟨areaIndex (3,5,8),true,(23077/200000)⟩⟩, .regular ⟨.polynomial 10,[131, 116, 5, 124, 130, 12, 85],⟨areaIndex (2,4,7),true,(109773/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[126, 19, 130, 120, 132, 117, 108],⟨areaIndex (5,7,9),true,(9921/62500)⟩⟩, .regular ⟨.polynomial 28,[140, 3, 119],⟨areaIndex (0,4,5),true,(147277/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(147277/500000)⟩, ⟨areaIndex (5,7,9),true,(9921/62500)⟩, ⟨areaIndex (2,4,7),true,(109773/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(23077/200000)⟩, ⟨areaIndex (0,5,8),true,(54277/500000)⟩, ⟨areaIndex (3,5,7),true,(58097/500000)⟩,
   ⟨areaIndex (0,3,9),true,(21113/125000)⟩, ⟨areaIndex (2,3,7),true,(105091/1000000)⟩, ⟨areaIndex (2,5,9),true,(109937/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(367631/1000000)⟩, ⟨areaIndex (2,5,7),true,(342547/1000000)⟩, ⟨areaIndex (0,3,8),true,(82289/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[86, 130, 3],⟨areaIndex (2,3,8),false,(139723/200000)⟩⟩, .regular ⟨.polynomial 29,[8, 18, 124],⟨areaIndex (2,3,8),true,(177319/500000)⟩⟩,
   .support 30 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [151, 21] ⟨areaIndex (0,2,7),true,(90563/500000)⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(147277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[117, 9, 17, 148, 154, 138],⟨areaIndex (2,3,7),true,(6573/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[118, 10, 18, 149, 1, 91],⟨areaIndex (2,5,7),false,(130507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[119, 11, 19, 150, 153, 139, 14],⟨areaIndex (2,7,9),true,(94789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[120, 10, 11, 18, 13, 145],⟨areaIndex (0,8,9),true,(155683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[24, 131, 20, 152, 122, 149],⟨areaIndex (0,4,7),false,(543403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[25, 132, 21, 153, 154, 12],⟨areaIndex (3,5,7),true,(581/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[122, 130, 14, 151, 7, 12, 20],⟨areaIndex (2,7,8),true,(39261/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[97, 14, 141, 9, 161, 124],⟨areaIndex (0,3,8),false,(323623/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(323623/500000)⟩, ⟨areaIndex (2,7,8),true,(39261/250000)⟩, ⟨areaIndex (3,5,7),true,(581/5000)⟩,
   ⟨areaIndex (0,4,7),false,(543403/1000000)⟩, ⟨areaIndex (0,8,9),true,(155683/1000000)⟩, ⟨areaIndex (2,7,9),true,(94789/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(130507/200000)⟩, ⟨areaIndex (2,3,7),true,(6573/62500)⟩, ⟨areaIndex (0,2,5),true,(147277/500000)⟩,
   ⟨areaIndex (0,2,7),true,(90563/500000)⟩, ⟨areaIndex (2,3,8),true,(177319/500000)⟩, ⟨areaIndex (2,3,8),false,(139723/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[11, 135, 1, 7, 144, 140, 132],⟨areaIndex (4,5,7),true,(62593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 130, 2, 143, 147, 3],⟨areaIndex (3,5,8),true,(11547/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[123, 133, 136, 141, 159, 14, 152],⟨areaIndex (0,5,7),true,(373177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[124, 134, 137, 142, 26, 156, 7],⟨areaIndex (0,7,8),true,(143477/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[160, 0, 139],⟨areaIndex (0,3,8),true,(329477/1000000)⟩⟩, .regular ⟨.polynomial 23,[147, 6, 134],⟨areaIndex (2,5,7),true,(85761/250000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 140, 19],⟨areaIndex (3,5,9),true,(5749/15625)⟩⟩, .regular ⟨.polynomial 25,[15, 152, 166, 153, 134],⟨areaIndex (2,5,9),true,(109993/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[170, 10, 164, 154, 133],⟨areaIndex (2,3,7),true,(105169/1000000)⟩⟩, .regular ⟨.polynomial 26,[171, 2, 166, 154, 107],⟨areaIndex (0,3,9),true,(33797/200000)⟩⟩,
   .regular ⟨.polynomial 6,[167, 145, 166, 8, 10],⟨areaIndex (3,5,7),true,(116309/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 9, 168, 153, 109],⟨areaIndex (0,5,8),true,(108659/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(108659/1000000)⟩, ⟨areaIndex (3,5,7),true,(116309/1000000)⟩, ⟨areaIndex (0,3,9),true,(33797/200000)⟩,
   ⟨areaIndex (2,3,7),true,(105169/1000000)⟩, ⟨areaIndex (2,5,9),true,(109993/1000000)⟩, ⟨areaIndex (3,5,9),true,(5749/15625)⟩,
   ⟨areaIndex (2,5,7),true,(85761/250000)⟩, ⟨areaIndex (0,3,8),true,(329477/1000000)⟩, ⟨areaIndex (0,7,8),true,(143477/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(373177/1000000)⟩, ⟨areaIndex (3,5,8),true,(11547/100000)⟩, ⟨areaIndex (4,5,7),true,(62593/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[158, 141, 154, 1, 18],⟨areaIndex (3,5,8),true,(57743/500000)⟩⟩, .regular ⟨.polynomial 10,[159, 144, 5, 152, 158, 12, 113],⟨areaIndex (2,4,7),true,(54891/500000)⟩⟩,
   .regular ⟨.polynomial 12,[154, 19, 158, 148, 160, 145, 136],⟨areaIndex (5,7,9),true,(7937/50000)⟩⟩, .regular ⟨.polynomial 28,[168, 3, 147],⟨areaIndex (0,4,5),true,(294659/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[114, 158, 3],⟨areaIndex (2,3,8),false,(349257/500000)⟩⟩, .regular ⟨.polynomial 29,[8, 18, 152],⟨areaIndex (2,3,8),true,(355213/1000000)⟩⟩,
   .support 30 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [179, 21] ⟨areaIndex (0,2,7),true,(90649/500000)⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(294659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[145, 9, 17, 176, 182, 166],⟨areaIndex (2,3,7),true,(105199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[146, 10, 18, 177, 1, 119],⟨areaIndex (2,5,7),false,(163091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[147, 11, 19, 178, 181, 167, 14],⟨areaIndex (2,7,9),true,(18959/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[148, 10, 11, 18, 13, 173],⟨areaIndex (0,8,9),true,(31169/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(31169/200000)⟩, ⟨areaIndex (2,7,9),true,(18959/200000)⟩, ⟨areaIndex (2,5,7),false,(163091/250000)⟩,
   ⟨areaIndex (2,3,7),true,(105199/1000000)⟩, ⟨areaIndex (0,2,5),true,(294659/1000000)⟩, ⟨areaIndex (0,2,7),true,(90649/500000)⟩,
   ⟨areaIndex (2,3,8),true,(355213/1000000)⟩, ⟨areaIndex (2,3,8),false,(349257/500000)⟩, ⟨areaIndex (0,4,5),true,(294659/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(7937/50000)⟩, ⟨areaIndex (2,4,7),true,(54891/500000)⟩, ⟨areaIndex (3,5,8),true,(57743/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[24, 159, 20, 180, 150, 177],⟨areaIndex (0,4,7),false,(271603/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[25, 160, 21, 181, 182, 12],⟨areaIndex (3,5,7),true,(116311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[150, 158, 14, 179, 7, 12, 20],⟨areaIndex (2,7,8),true,(78577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[125, 14, 169, 9, 189, 152],⟨areaIndex (0,3,8),false,(647121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[11, 163, 1, 7, 172, 168, 160],⟨areaIndex (4,5,7),true,(12519/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[7, 158, 2, 171, 175, 3],⟨areaIndex (3,5,8),true,(28879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[151, 161, 164, 169, 187, 14, 180],⟨areaIndex (0,5,7),true,(373247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[152, 162, 165, 170, 26, 184, 7],⟨areaIndex (0,7,8),true,(71779/500000)⟩⟩,
   .regular ⟨.polynomial 22,[188, 0, 167],⟨areaIndex (0,3,8),true,(164779/500000)⟩⟩, .regular ⟨.polynomial 23,[175, 6, 162],⟨areaIndex (2,5,7),true,(171577/500000)⟩⟩,
   .regular ⟨.polynomial 24,[8, 168, 19],⟨areaIndex (3,5,9),true,(368051/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 180, 194, 181, 162],⟨areaIndex (2,5,9),true,(22001/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(22001/200000)⟩, ⟨areaIndex (3,5,9),true,(368051/1000000)⟩, ⟨areaIndex (2,5,7),true,(171577/500000)⟩,
   ⟨areaIndex (0,3,8),true,(164779/500000)⟩, ⟨areaIndex (0,7,8),true,(71779/500000)⟩, ⟨areaIndex (0,5,7),true,(373247/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(28879/250000)⟩, ⟨areaIndex (4,5,7),true,(12519/100000)⟩, ⟨areaIndex (0,3,8),false,(647121/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(78577/500000)⟩, ⟨areaIndex (3,5,7),true,(116311/1000000)⟩, ⟨areaIndex (0,4,7),false,(271603/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 5,[198, 10, 192, 182, 161],⟨areaIndex (2,3,7),true,(263/2500)⟩⟩, .regular ⟨.polynomial 26,[199, 2, 194, 182, 135],⟨areaIndex (0,3,9),true,(21127/125000)⟩⟩,
   .regular ⟨.polynomial 6,[195, 173, 194, 8, 10],⟨areaIndex (3,5,7),true,(58169/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 9, 196, 181, 137],⟨areaIndex (0,5,8),true,(108687/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[186, 169, 182, 1, 18],⟨areaIndex (3,5,8),true,(361/3125)⟩⟩, .regular ⟨.polynomial 10,[187, 172, 5, 180, 186, 12, 141],⟨areaIndex (2,4,7),true,(13723/125000)⟩⟩,
   .regular ⟨.polynomial 12,[182, 19, 186, 176, 188, 173, 164],⟨areaIndex (5,7,9),true,(158741/1000000)⟩⟩, .regular ⟨.polynomial 28,[196, 3, 175],⟨areaIndex (0,4,5),true,(294687/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 17, 179],⟨areaIndex (2,3,8),true,(177677/500000)⟩⟩, .regular ⟨.polynomial 33,[6, 179, 2],⟨areaIndex (3,5,9),true,(368079/1000000)⟩⟩,
   .support 30 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [207, 21] ⟨areaIndex (0,2,7),true,(45343/250000)⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(294687/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(294687/1000000)⟩, ⟨areaIndex (0,2,7),true,(45343/250000)⟩, ⟨areaIndex (3,5,9),true,(368079/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(177677/500000)⟩, ⟨areaIndex (0,4,5),true,(294687/1000000)⟩, ⟨areaIndex (5,7,9),true,(158741/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(13723/125000)⟩, ⟨areaIndex (3,5,8),true,(361/3125)⟩, ⟨areaIndex (0,5,8),true,(108687/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(58169/500000)⟩, ⟨areaIndex (0,3,9),true,(21127/125000)⟩, ⟨areaIndex (2,3,7),true,(263/2500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[173, 9, 17, 204, 210, 194],⟨areaIndex (2,3,7),true,(105207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[174, 10, 18, 205, 1, 147],⟨areaIndex (2,5,7),false,(652321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[175, 9, 10, 17, 12, 200],⟨areaIndex (0,8,9),true,(155887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[23, 186, 19, 207, 177, 204],⟨areaIndex (0,4,7),false,(13579/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[176, 184, 12, 205, 5, 10, 18],⟨areaIndex (2,7,8),true,(2456/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[151, 12, 195, 8, 215, 178],⟨areaIndex (0,3,8),false,(647079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 183, 1, 196, 200, 15],⟨areaIndex (3,5,8),true,(14441/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[176, 186, 189, 194, 212, 11, 205],⟨areaIndex (0,5,7),true,(74653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[177, 187, 190, 195, 23, 209, 5],⟨areaIndex (0,7,8),true,(143579/1000000)⟩⟩, .regular ⟨.polynomial 22,[213, 0, 192],⟨areaIndex (0,3,8),true,(329579/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 5, 193],⟨areaIndex (2,3,8),true,(355391/1000000)⟩⟩, .regular ⟨.polynomial 23,[201, 6, 188],⟨areaIndex (2,5,7),true,(21449/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(21449/62500)⟩, ⟨areaIndex (2,3,8),true,(355391/1000000)⟩, ⟨areaIndex (0,3,8),true,(329579/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(143579/1000000)⟩, ⟨areaIndex (0,5,7),true,(74653/200000)⟩, ⟨areaIndex (3,5,8),true,(14441/125000)⟩,
   ⟨areaIndex (0,3,8),false,(647079/1000000)⟩, ⟨areaIndex (2,7,8),true,(2456/15625)⟩, ⟨areaIndex (0,4,7),false,(13579/25000)⟩,
   ⟨areaIndex (0,8,9),true,(155887/1000000)⟩, ⟨areaIndex (2,5,7),false,(652321/1000000)⟩, ⟨areaIndex (2,3,7),true,(105207/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[222, 14, 217, 205, 158],⟨areaIndex (0,3,9),true,(169023/1000000)⟩⟩, .regular ⟨.polynomial 6,[218, 196, 217, 6, 7],⟨areaIndex (3,5,7),true,(116347/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 7, 219, 204, 160],⟨areaIndex (0,5,8),true,(21739/200000)⟩⟩, .regular ⟨.polynomial 31,[209, 192, 205, 1, 13],⟨areaIndex (3,5,8),true,(115529/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[217, 1, 196],⟨areaIndex (0,4,5),true,(58939/200000)⟩⟩, .support 30 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [226, 13] ⟨areaIndex (0,2,7),true,(18139/100000)⟩,
   .regular ⟨.polynomial 20,[1],⟨areaIndex (0,2,5),true,(58939/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[192, 5, 11, 223, 0, 165],⟨areaIndex (2,5,7),false,(163077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[193, 4, 5, 10, 7, 218],⟨areaIndex (0,8,9),true,(77949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, false⟩,[15, 204, 12, 225, 195, 222],⟨areaIndex (0,4,7),false,(67893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[194, 202, 7, 223, 4, 28, 10],⟨areaIndex (2,7,8),true,(157191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[169, 7, 213, 12, 233, 196],⟨areaIndex (0,3,8),false,(161767/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(161767/250000)⟩, ⟨areaIndex (2,7,8),true,(157191/1000000)⟩, ⟨areaIndex (0,4,7),false,(67893/125000)⟩,
   ⟨areaIndex (0,8,9),true,(77949/500000)⟩, ⟨areaIndex (2,5,7),false,(163077/250000)⟩, ⟨areaIndex (0,2,5),true,(58939/200000)⟩,
   ⟨areaIndex (0,2,7),true,(18139/100000)⟩, ⟨areaIndex (0,4,5),true,(58939/200000)⟩, ⟨areaIndex (3,5,8),true,(115529/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(21739/200000)⟩, ⟨areaIndex (3,5,7),true,(116347/1000000)⟩, ⟨areaIndex (0,3,9),true,(169023/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[170, 8, 214, 13, 5, 229],⟨areaIndex (0,5,8),true,(13587/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 202, 2, 215, 219, 11],⟨areaIndex (3,5,8),true,(115531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,5, true⟩,[195, 205, 208, 213, 231, 9, 224],⟨areaIndex (0,5,7),true,(373271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[196, 206, 209, 214, 17, 228, 6],⟨areaIndex (0,7,8),true,(4487/31250)⟩⟩,
   .regular ⟨.polynomial 22,[232, 0, 211],⟨areaIndex (0,3,8),true,(20599/62500)⟩⟩, .regular ⟨.polynomial 23,[219, 6, 206],⟨areaIndex (2,5,7),true,(343191/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 228, 17, 5, 203],⟨areaIndex (0,8,9),true,(155901/1000000)⟩⟩, .regular ⟨.polynomial 6,[236, 214, 235, 5, 7],⟨areaIndex (3,5,7),true,(2327/20000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 6, 237, 222, 178],⟨areaIndex (0,5,8),true,(108697/1000000)⟩⟩, .regular ⟨.polynomial 28,[234, 0, 213],⟨areaIndex (0,4,5),true,(294697/1000000)⟩⟩,
   .support 30 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (1023/1000)⟩ [243, 12] ⟨areaIndex (0,2,7),true,(45349/250000)⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (0,2,5),true,(294697/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(294697/1000000)⟩, ⟨areaIndex (0,2,7),true,(45349/250000)⟩, ⟨areaIndex (0,4,5),true,(294697/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(108697/1000000)⟩, ⟨areaIndex (3,5,7),true,(2327/20000)⟩, ⟨areaIndex (0,8,9),true,(155901/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(343191/1000000)⟩, ⟨areaIndex (0,3,8),true,(20599/62500)⟩, ⟨areaIndex (0,7,8),true,(4487/31250)⟩,
   ⟨areaIndex (0,5,7),true,(373271/1000000)⟩, ⟨areaIndex (3,5,8),true,(115531/1000000)⟩, ⟨areaIndex (0,5,8),true,(13587/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[209, 4, 9, 240, 0, 182],⟨areaIndex (2,5,7),false,(652303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[209, 217, 4, 238, 2, 43, 7],⟨areaIndex (2,7,8),true,(157193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 215, 0, 228, 232, 6],⟨areaIndex (3,5,8),true,(115533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,8, true⟩,[208, 218, 221, 226, 10, 240, 8],⟨areaIndex (0,7,8),true,(71793/500000)⟩⟩,
   .regular ⟨.polynomial 22,[244, 0, 223],⟨areaIndex (0,3,8),true,(164793/500000)⟩⟩, .regular ⟨.polynomial 27,[5, 2, 246, 231, 187],⟨areaIndex (0,5,8),true,(54349/500000)⟩⟩,
   .regular ⟨.polynomial 28,[243, 0, 222],⟨areaIndex (0,4,5),true,(147349/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(147349/500000)⟩, ⟨areaIndex (0,5,8),true,(54349/500000)⟩, ⟨areaIndex (0,3,8),true,(164793/500000)⟩,
   ⟨areaIndex (0,7,8),true,(71793/500000)⟩, ⟨areaIndex (3,5,8),true,(115533/1000000)⟩, ⟨areaIndex (2,7,8),true,(157193/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(652303/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(164793/500000)⟩, ⟨areaIndex (0,4,5),true,(147349/500000)⟩,
   ⟨areaIndex (0,5,8),true,(54349/500000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmpmmStage1
