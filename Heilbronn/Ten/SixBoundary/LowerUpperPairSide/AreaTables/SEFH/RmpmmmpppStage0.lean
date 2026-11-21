module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmmmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(359091/500000)), ((21139/200000),(201211/500000)), ((496237/1000000),(881577/1000000)), ((147567/200000),(907/1000)), ((4481/31250),(198861/250000)), ((147567/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((422011/1000000),(866201/1000000)), ((43363/200000),(667311/1000000)), ((21133/200000),(318477/500000)), ((188061/500000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(47107944973/62500000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,5),false,(953849959/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(164758683/200000000)⟩, ⟨areaIndex (1,4,5),false,(198861/250000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(198541629299/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(147567/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(34397165227/125000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(147567/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(9258977527/50000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (47107944973/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (953849959/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (164758683/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (198861/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (198541629299/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (34397165227/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (9258977527/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 1 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 5 9 0 1 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 1 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 8 9 2 3 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (3,7,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 3 5 7 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 7 0 1 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (4,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 14, 11],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 18, 11],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 37, 44, 39, 10],⟨areaIndex (1,2,5),true,(4763/40000)⟩⟩, .regular ⟨.polynomial 3,[38, 33, 37, 34, 8],⟨areaIndex (1,5,7),true,(16729/125000)⟩⟩,
   .regular ⟨.polynomial 4,[32, 28, 31, 29, 7],⟨areaIndex (2,5,7),true,(14349/125000)⟩⟩, .regular ⟨.polynomial 5,[32, 21, 31, 23, 7],⟨areaIndex (3,7,9),true,(94867/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 22, 46, 37, 12],⟨areaIndex (0,5,9),true,(142719/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 19, 3, 24, 6],⟨areaIndex (1,5,8),true,(64531/500000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 20, 3, 25, 7],⟨areaIndex (2,5,8),true,(126243/1000000)⟩⟩, .regular ⟨.polynomial 9,[26, 20, 25, 21, 8],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 26, 41, 36, 15],⟨areaIndex (2,5,9),true,(128041/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 20, 5, 1, 9],⟨areaIndex (5,7,9),true,(30089/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(30089/250000)⟩, ⟨areaIndex (2,5,9),true,(128041/1000000)⟩, ⟨areaIndex (5,8,9),true,(58263/500000)⟩,
   ⟨areaIndex (2,5,8),true,(126243/1000000)⟩, ⟨areaIndex (1,5,8),true,(64531/500000)⟩, ⟨areaIndex (0,5,9),true,(142719/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94867/1000000)⟩, ⟨areaIndex (2,5,7),true,(14349/125000)⟩, ⟨areaIndex (1,5,7),true,(16729/125000)⟩,
   ⟨areaIndex (1,2,5),true,(4763/40000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 25, 40, 44, 9, 31, 18],⟨areaIndex (2,4,8),true,(1667/15625)⟩⟩, .regular ⟨.polynomial 13,[29, 45, 44, 32, 46, 26, 19],⟨areaIndex (4,8,9),true,(7327/62500)⟩⟩,
   .regular ⟨.polynomial 14,[57, 4, 46, 7, 53, 45, 14],⟨areaIndex (0,1,8),true,(11837/125000)⟩⟩, .regular ⟨.polynomial 15,[52, 3, 50, 38, 12, 9, 17],⟨areaIndex (1,7,9),true,(23797/200000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 25, 34, 38, 43, 6, 14],⟨areaIndex (2,5,7),true,(167809/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 56, 49],⟨areaIndex (0,1,4),true,(35087/125000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 10, 31],⟨areaIndex (1,4,5),true,(157531/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 10, 32],⟨areaIndex (2,4,5),true,(325931/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 14, 8],⟨areaIndex (3,5,7),false,(149721/250000)⟩⟩, .regular ⟨.polynomial 21,[36, 15, 30],⟨areaIndex (3,8,9),true,(280867/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[43],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 22,[39],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,8,9),true,(280867/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(149721/250000)⟩, ⟨areaIndex (2,4,5),true,(325931/1000000)⟩, ⟨areaIndex (1,4,5),true,(157531/500000)⟩,
   ⟨areaIndex (0,1,4),true,(35087/125000)⟩, ⟨areaIndex (2,5,7),true,(167809/1000000)⟩, ⟨areaIndex (1,7,9),true,(23797/200000)⟩,
   ⟨areaIndex (0,1,8),true,(11837/125000)⟩, ⟨areaIndex (4,8,9),true,(7327/62500)⟩, ⟨areaIndex (2,4,8),true,(1667/15625)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[61],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 24,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[55],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,4),false,(674069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[33, 22, 12, 62, 60, 47, 14],⟨areaIndex (4,7,8),true,(96201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[33, 42, 21, 61, 63, 49, 47],⟨areaIndex (3,7,8),true,(57373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[2, 50, 54, 57, 75, 74, 12],⟨areaIndex (0,1,7),true,(131613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 51, 55, 58, 6, 66, 12],⟨areaIndex (1,5,7),true,(347279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 52, 56, 59, 5, 8],⟨areaIndex (4,5,7),false,(136933/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[7, 51, 16, 60, 62, 54],⟨areaIndex (3,4,7),true,(47679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[8, 52, 17, 61, 60, 50],⟨areaIndex (3,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 47, 5, 52, 63, 18],⟨areaIndex (2,5,8),true,(35159/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(35159/250000)⟩, ⟨areaIndex (3,7,9),true,(99767/1000000)⟩, ⟨areaIndex (3,4,7),true,(47679/500000)⟩,
   ⟨areaIndex (4,5,7),false,(136933/250000)⟩, ⟨areaIndex (1,5,7),true,(347279/1000000)⟩, ⟨areaIndex (0,1,7),true,(131613/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(57373/500000)⟩, ⟨areaIndex (4,7,8),true,(96201/1000000)⟩, ⟨areaIndex (2,3,4),false,(674069/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[15, 48, 6, 53, 52, 24],⟨areaIndex (5,8,9),true,(6323/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[14, 25, 2, 55, 74, 12, 73],⟨areaIndex (1,2,7),true,(72507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[15, 1, 16, 55, 12, 64],⟨areaIndex (2,3,8),false,(321567/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[16, 2, 17, 56, 16],⟨areaIndex (3,8,9),false,(567677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,5, true⟩,[0, 49, 5, 10, 80, 78, 33],⟨areaIndex (0,5,7),true,(133521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 50, 6, 11, 69, 5, 30],⟨areaIndex (2,5,7),true,(115077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[2, 51, 7, 12, 58, 5],⟨areaIndex (5,7,9),true,(135919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[10, 55, 14, 56, 25, 85, 12],⟨areaIndex (0,1,8),true,(5257/40000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 83, 76],⟨areaIndex (0,1,4),true,(12697/40000)⟩⟩, .regular ⟨.polynomial 27,[7, 79, 72],⟨areaIndex (1,2,3),true,(165507/500000)⟩⟩,
   .regular ⟨.polynomial 28,[73, 70, 12],⟨areaIndex (2,3,4),true,(140679/500000)⟩⟩, .regular ⟨.polynomial 29,[64, 17, 59],⟨areaIndex (3,5,7),true,(150373/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(150373/500000)⟩, ⟨areaIndex (2,3,4),true,(140679/500000)⟩, ⟨areaIndex (1,2,3),true,(165507/500000)⟩,
   ⟨areaIndex (0,1,4),true,(12697/40000)⟩, ⟨areaIndex (0,1,8),true,(5257/40000)⟩, ⟨areaIndex (5,7,9),true,(135919/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(115077/500000)⟩, ⟨areaIndex (0,5,7),true,(133521/1000000)⟩, ⟨areaIndex (3,8,9),false,(567677/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(321567/500000)⟩, ⟨areaIndex (1,2,7),true,(72507/500000)⟩, ⟨areaIndex (5,8,9),true,(6323/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[25, 13, 5],⟨areaIndex (3,5,7),false,(551451/1000000)⟩⟩, .regular ⟨.polynomial 30,[24, 75, 85, 77, 56],⟨areaIndex (2,5,9),true,(136261/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 2, 77, 71, 24],⟨areaIndex (3,4,7),true,(102829/1000000)⟩⟩, .regular ⟨.polynomial 5,[78, 67, 77, 3, 25],⟨areaIndex (3,7,9),true,(101997/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[94, 80, 92, 27, 58],⟨areaIndex (0,2,5),true,(147913/1000000)⟩⟩, .regular ⟨.polynomial 33,[0, 69, 93, 3, 27],⟨areaIndex (0,5,9),true,(155091/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[89, 66, 22, 71, 5],⟨areaIndex (1,5,8),true,(183/1000)⟩⟩, .regular ⟨.polynomial 8,[83, 67, 13, 72, 6],⟨areaIndex (2,5,8),true,(163247/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[73, 13, 72, 68, 7],⟨areaIndex (5,8,9),true,(69981/500000)⟩⟩, .regular ⟨.polynomial 34,[69, 83, 66, 85, 0, 84, 18],⟨areaIndex (5,7,9),true,(140381/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[12, 71, 86, 90, 33, 77, 64],⟨areaIndex (2,4,8),true,(63297/500000)⟩⟩, .regular ⟨.polynomial 35,[14, 71, 91, 18, 98, 27, 26],⟨areaIndex (0,1,8),true,(135531/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(135531/1000000)⟩, ⟨areaIndex (2,4,8),true,(63297/500000)⟩, ⟨areaIndex (5,7,9),true,(140381/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(69981/500000)⟩, ⟨areaIndex (2,5,8),true,(163247/1000000)⟩, ⟨areaIndex (1,5,8),true,(183/1000)⟩,
   ⟨areaIndex (0,5,9),true,(155091/1000000)⟩, ⟨areaIndex (0,2,5),true,(147913/1000000)⟩, ⟨areaIndex (3,7,9),true,(101997/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(102829/1000000)⟩, ⟨areaIndex (2,5,9),true,(136261/1000000)⟩, ⟨areaIndex (3,5,7),false,(551451/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[14, 2, 95, 83, 35, 8, 34],⟨areaIndex (1,7,9),true,(79131/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 100, 93],⟨areaIndex (0,1,4),true,(321531/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[94, 7, 75],⟨areaIndex (1,4,5),true,(369/1000)⟩⟩, .regular ⟨.polynomial 36,[90, 87, 12],⟨areaIndex (2,3,4),true,(288829/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 8, 77],⟨areaIndex (2,4,5),true,(382841/1000000)⟩⟩, .regular ⟨.polynomial 20,[42, 13, 7],⟨areaIndex (3,5,7),false,(544759/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[36, 14, 75],⟨areaIndex (3,8,9),true,(309743/1000000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(165507/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(711171/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(617159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[75, 18, 9, 104, 112, 110, 16],⟨areaIndex (0,5,7),true,(7151/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[75, 84, 16, 103, 105, 20, 23],⟨areaIndex (3,7,8),true,(2391/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(2391/20000)⟩, ⟨areaIndex (0,5,7),true,(7151/50000)⟩, ⟨areaIndex (2,3,4),false,(617159/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(711171/1000000)⟩, ⟨areaIndex (1,2,5),true,(165507/500000)⟩, ⟨areaIndex (3,8,9),true,(309743/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(544759/1000000)⟩, ⟨areaIndex (2,4,5),true,(382841/1000000)⟩, ⟨areaIndex (2,3,4),true,(288829/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(369/1000)⟩, ⟨areaIndex (0,1,4),true,(321531/1000000)⟩, ⟨areaIndex (1,7,9),true,(79131/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 21, 96, 99, 4, 107, 9],⟨areaIndex (1,5,7),true,(199021/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[47, 25, 31, 100, 9, 94],⟨areaIndex (3,4,7),true,(52653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[48, 26, 32, 101, 5, 50],⟨areaIndex (4,5,7),false,(252511/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 88, 19, 16, 120, 13, 117],⟨areaIndex (0,1,8),true,(72729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 88, 4, 93, 104, 34],⟨areaIndex (2,5,8),true,(41313/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 89, 5, 94, 93, 19],⟨areaIndex (5,8,9),true,(142443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[55, 20, 26, 30, 32, 10, 114],⟨areaIndex (1,2,7),true,(16629/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[56, 1, 12, 96, 53, 105],⟨areaIndex (2,3,8),false,(624717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[57, 2, 13, 97, 57],⟨areaIndex (3,8,9),false,(275847/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 90, 29, 9, 109, 4, 31],⟨areaIndex (2,5,7),true,(243029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[1, 91, 30, 10, 98, 4],⟨areaIndex (5,7,9),true,(143323/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 122, 115],⟨areaIndex (0,1,4),true,(165729/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(165729/500000)⟩, ⟨areaIndex (5,7,9),true,(143323/1000000)⟩, ⟨areaIndex (2,5,7),true,(243029/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(275847/500000)⟩, ⟨areaIndex (2,3,8),false,(624717/1000000)⟩, ⟨areaIndex (1,2,7),true,(16629/100000)⟩,
   ⟨areaIndex (5,8,9),true,(142443/1000000)⟩, ⟨areaIndex (2,5,8),true,(41313/250000)⟩, ⟨areaIndex (0,1,8),true,(72729/500000)⟩,
   ⟨areaIndex (4,5,7),false,(252511/500000)⟩, ⟨areaIndex (3,4,7),true,(52653/500000)⟩, ⟨areaIndex (1,5,7),true,(199021/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[5, 118, 111],⟨areaIndex (1,2,3),true,(35229/100000)⟩⟩, .regular ⟨.polynomial 28,[112, 109, 11],⟨areaIndex (2,3,4),true,(145653/500000)⟩⟩,
   .regular ⟨.polynomial 29,[103, 14, 98],⟨areaIndex (3,5,7),true,(6111/20000)⟩⟩, .regular ⟨.polynomial 0,[64, 35, 4],⟨areaIndex (3,5,7),false,(541817/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 114, 124, 116, 95],⟨areaIndex (2,5,9),true,(143231/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 2, 116, 110, 63],⟨areaIndex (3,4,7),true,(10767/100000)⟩⟩,
   .regular ⟨.polynomial 5,[117, 106, 116, 3, 64],⟨areaIndex (3,7,9),true,(102489/1000000)⟩⟩, .regular ⟨.polynomial 32,[133, 119, 131, 23, 97],⟨areaIndex (0,2,5),true,(162569/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 108, 132, 3, 66],⟨areaIndex (0,5,9),true,(3369/20000)⟩⟩, .regular ⟨.polynomial 7,[128, 105, 20, 110, 5],⟨areaIndex (1,5,8),true,(194967/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[122, 106, 12, 111, 6],⟨areaIndex (2,5,8),true,(4209/25000)⟩⟩, .regular ⟨.polynomial 9,[112, 12, 111, 107, 7],⟨areaIndex (5,8,9),true,(71861/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(71861/500000)⟩, ⟨areaIndex (2,5,8),true,(4209/25000)⟩, ⟨areaIndex (1,5,8),true,(194967/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(3369/20000)⟩, ⟨areaIndex (0,2,5),true,(162569/1000000)⟩, ⟨areaIndex (3,7,9),true,(102489/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(10767/100000)⟩, ⟨areaIndex (2,5,9),true,(143231/1000000)⟩, ⟨areaIndex (3,5,7),false,(541817/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(6111/20000)⟩, ⟨areaIndex (2,3,4),true,(145653/500000)⟩, ⟨areaIndex (1,2,3),true,(35229/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[108, 122, 105, 124, 0, 123, 16],⟨areaIndex (5,7,9),true,(145079/1000000)⟩⟩, .regular ⟨.polynomial 12,[12, 110, 125, 129, 29, 116, 103],⟨areaIndex (2,4,8),true,(133477/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 110, 130, 27, 137, 25, 23],⟨areaIndex (0,1,8),true,(80337/500000)⟩⟩, .regular ⟨.polynomial 15,[14, 2, 134, 122, 31, 8, 73],⟨areaIndex (1,7,9),true,(2647/15625)⟩⟩,
   .regular ⟨.polynomial 17,[1, 139, 132],⟨areaIndex (0,1,4),true,(173337/500000)⟩⟩, .regular ⟨.polynomial 18,[133, 7, 114],⟨areaIndex (1,4,5),true,(380967/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[129, 126, 12],⟨areaIndex (2,3,4),true,(29367/100000)⟩⟩, .regular ⟨.polynomial 19,[5, 8, 116],⟨areaIndex (2,4,5),true,(394837/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[81, 13, 7],⟨areaIndex (3,5,7),false,(539569/1000000)⟩⟩, .regular ⟨.polynomial 21,[33, 14, 114],⟨areaIndex (3,8,9),true,(315039/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(35229/100000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(70633/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(70633/100000)⟩, ⟨areaIndex (1,2,5),true,(35229/100000)⟩, ⟨areaIndex (3,8,9),true,(315039/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(539569/1000000)⟩, ⟨areaIndex (2,4,5),true,(394837/1000000)⟩, ⟨areaIndex (2,3,4),true,(29367/100000)⟩,
   ⟨areaIndex (1,4,5),true,(380967/1000000)⟩, ⟨areaIndex (0,1,4),true,(173337/500000)⟩, ⟨areaIndex (1,7,9),true,(2647/15625)⟩,
   ⟨areaIndex (0,1,8),true,(80337/500000)⟩, ⟨areaIndex (2,4,8),true,(133477/1000000)⟩, ⟨areaIndex (5,7,9),true,(145079/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(605163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[114, 18, 9, 143, 151, 149, 16],⟨areaIndex (0,5,7),true,(14773/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[114, 123, 16, 142, 144, 20, 23],⟨areaIndex (3,7,8),true,(60723/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 21, 135, 138, 4, 146, 9],⟨areaIndex (1,5,7),true,(207973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[86, 25, 30, 139, 9, 133],⟨areaIndex (3,4,7),true,(108467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[87, 26, 31, 140, 5, 89],⟨areaIndex (4,5,7),false,(247261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 126, 3, 131, 149, 2],⟨areaIndex (1,5,8),true,(39773/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 127, 4, 132, 143, 33],⟨areaIndex (2,5,8),true,(169061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 128, 5, 133, 132, 19],⟨areaIndex (5,8,9),true,(144623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[94, 20, 26, 30, 32, 10, 153],⟨areaIndex (1,2,7),true,(174551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[95, 1, 12, 135, 92, 144],⟨areaIndex (2,3,8),false,(124441/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[96, 2, 13, 136, 96],⟨areaIndex (3,8,9),false,(274757/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(274757/500000)⟩, ⟨areaIndex (2,3,8),false,(124441/200000)⟩, ⟨areaIndex (1,2,7),true,(174551/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(144623/1000000)⟩, ⟨areaIndex (2,5,8),true,(169061/1000000)⟩, ⟨areaIndex (1,5,8),true,(39773/200000)⟩,
   ⟨areaIndex (4,5,7),false,(247261/500000)⟩, ⟨areaIndex (3,4,7),true,(108467/1000000)⟩, ⟨areaIndex (1,5,7),true,(207973/500000)⟩,
   ⟨areaIndex (3,7,8),true,(60723/500000)⟩, ⟨areaIndex (0,5,7),true,(14773/100000)⟩, ⟨areaIndex (2,3,4),false,(605163/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 129, 29, 9, 148, 4, 31],⟨areaIndex (2,5,7),true,(248679/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 155, 148],⟨areaIndex (1,2,3),true,(360551/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[154, 7, 135],⟨areaIndex (1,4,5),true,(76973/200000)⟩⟩, .regular ⟨.polynomial 28,[150, 147, 10],⟨areaIndex (2,3,4),true,(294467/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[141, 13, 136],⟨areaIndex (3,5,7),true,(153723/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 151, 161, 153, 132],⟨areaIndex (2,5,9),true,(146083/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 1, 153, 147, 100],⟨areaIndex (3,4,7),true,(109351/1000000)⟩⟩, .regular ⟨.polynomial 5,[154, 143, 153, 2, 101],⟨areaIndex (3,7,9),true,(25671/250000)⟩⟩,
   .regular ⟨.polynomial 32,[170, 156, 168, 21, 134],⟨areaIndex (0,2,5),true,(42141/250000)⟩⟩, .regular ⟨.polynomial 8,[157, 141, 8, 146, 24],⟨areaIndex (2,5,8),true,(34007/200000)⟩⟩,
   .regular ⟨.polynomial 34,[142, 156, 139, 158, 13, 157, 11],⟨areaIndex (5,7,9),true,(729/5000)⟩⟩, .regular ⟨.polynomial 12,[9, 144, 159, 163, 24, 150, 137],⟨areaIndex (2,4,8),true,(34063/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(34063/250000)⟩, ⟨areaIndex (5,7,9),true,(729/5000)⟩, ⟨areaIndex (2,5,8),true,(34007/200000)⟩,
   ⟨areaIndex (0,2,5),true,(42141/250000)⟩, ⟨areaIndex (3,7,9),true,(25671/250000)⟩, ⟨areaIndex (3,4,7),true,(109351/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(146083/1000000)⟩, ⟨areaIndex (3,5,7),true,(153723/500000)⟩, ⟨areaIndex (2,3,4),true,(294467/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(76973/200000)⟩, ⟨areaIndex (1,2,3),true,(360551/1000000)⟩, ⟨areaIndex (2,5,7),true,(248679/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 35,[31, 144, 164, 22, 171, 20, 18],⟨areaIndex (0,1,8),true,(107/625)⟩⟩, .regular ⟨.polynomial 17,[0, 172, 165],⟨areaIndex (0,1,4),true,(893/2500)⟩⟩,
   .regular ⟨.polynomial 36,[161, 158, 7],⟨areaIndex (2,3,4),true,(295351/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 5, 148],⟨areaIndex (2,4,5),true,(399287/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[113, 8, 5],⟨areaIndex (3,5,7),false,(538653/1000000)⟩⟩, .regular ⟨.polynomial 21,[26, 9, 146],⟨areaIndex (3,8,9),true,(31713/100000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (1,2,5),true,(360551/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(704649/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(600713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[148, 168, 175, 23, 183, 12, 181],⟨areaIndex (0,5,7),true,(149907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[146, 155, 27, 174, 176, 15, 17],⟨areaIndex (3,7,8),true,(122159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 16, 167, 170, 4, 178, 20],⟨areaIndex (1,5,7),true,(105681/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(105681/250000)⟩, ⟨areaIndex (3,7,8),true,(122159/1000000)⟩, ⟨areaIndex (0,5,7),true,(149907/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(600713/1000000)⟩, ⟨areaIndex (2,4,5),false,(704649/1000000)⟩, ⟨areaIndex (1,2,5),true,(360551/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(31713/100000)⟩, ⟨areaIndex (3,5,7),false,(538653/1000000)⟩, ⟨areaIndex (2,4,5),true,(399287/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(295351/1000000)⟩, ⟨areaIndex (0,1,4),true,(893/2500)⟩, ⟨areaIndex (0,1,8),true,(107/625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[118, 19, 23, 171, 9, 165],⟨areaIndex (3,4,7),true,(109651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[119, 20, 24, 172, 5, 121],⟨areaIndex (4,5,7),false,(490233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 158, 3, 163, 181, 2],⟨areaIndex (1,5,8),true,(200373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 159, 4, 164, 175, 26],⟨areaIndex (2,5,8),true,(42581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 160, 5, 165, 164, 17],⟨areaIndex (5,8,9),true,(144993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[126, 18, 21, 24, 27, 10, 185],⟨areaIndex (1,2,7),true,(8873/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[127, 1, 12, 167, 124, 176],⟨areaIndex (2,3,8),false,(621779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[128, 2, 13, 168, 128],⟨areaIndex (3,8,9),false,(68643/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 161, 24, 9, 180, 4, 26],⟨areaIndex (2,5,7),true,(250831/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 187, 180],⟨areaIndex (1,2,3),true,(18173/50000)⟩⟩,
   .regular ⟨.polynomial 37,[186, 7, 167],⟨areaIndex (1,4,5),true,(386373/1000000)⟩⟩, .regular ⟨.polynomial 28,[182, 179, 10],⟨areaIndex (2,3,4),true,(295651/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(295651/1000000)⟩, ⟨areaIndex (1,4,5),true,(386373/1000000)⟩, ⟨areaIndex (1,2,3),true,(18173/50000)⟩,
   ⟨areaIndex (2,5,7),true,(250831/1000000)⟩, ⟨areaIndex (3,8,9),false,(68643/125000)⟩, ⟨areaIndex (2,3,8),false,(621779/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8873/50000)⟩, ⟨areaIndex (5,8,9),true,(144993/1000000)⟩, ⟨areaIndex (2,5,8),true,(42581/250000)⟩,
   ⟨areaIndex (1,5,8),true,(200373/1000000)⟩, ⟨areaIndex (4,5,7),false,(490233/1000000)⟩, ⟨areaIndex (3,4,7),true,(109651/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[173, 13, 168],⟨areaIndex (3,5,7),true,(308159/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 183, 193, 185, 164],⟨areaIndex (2,5,9),true,(14719/100000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 1, 185, 179, 132],⟨areaIndex (3,4,7),true,(21997/200000)⟩⟩, .regular ⟨.polynomial 5,[186, 175, 185, 2, 133],⟨areaIndex (3,7,9),true,(102757/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[202, 188, 200, 21, 166],⟨areaIndex (0,2,5),true,(42723/250000)⟩⟩, .regular ⟨.polynomial 8,[189, 173, 8, 178, 24],⟨areaIndex (2,5,8),true,(21337/125000)⟩⟩,
   .regular ⟨.polynomial 34,[174, 188, 171, 190, 13, 189, 11],⟨areaIndex (5,7,9),true,(29191/200000)⟩⟩, .regular ⟨.polynomial 12,[9, 176, 191, 195, 24, 182, 169],⟨areaIndex (2,4,8),true,(137301/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 176, 196, 22, 203, 20, 18],⟨areaIndex (0,1,8),true,(88197/500000)⟩⟩, .regular ⟨.polynomial 17,[0, 204, 197],⟨areaIndex (0,1,4),true,(181197/500000)⟩⟩,
   .regular ⟨.polynomial 36,[193, 190, 7],⟨areaIndex (2,3,4),true,(59197/200000)⟩⟩, .regular ⟨.polynomial 19,[3, 5, 180],⟨areaIndex (2,4,5),true,(400997/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(400997/1000000)⟩, ⟨areaIndex (2,3,4),true,(59197/200000)⟩, ⟨areaIndex (0,1,4),true,(181197/500000)⟩,
   ⟨areaIndex (0,1,8),true,(88197/500000)⟩, ⟨areaIndex (2,4,8),true,(137301/1000000)⟩, ⟨areaIndex (5,7,9),true,(29191/200000)⟩,
   ⟨areaIndex (2,5,8),true,(21337/125000)⟩, ⟨areaIndex (0,2,5),true,(42723/250000)⟩, ⟨areaIndex (3,7,9),true,(102757/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(21997/200000)⟩, ⟨areaIndex (2,5,9),true,(14719/100000)⟩, ⟨areaIndex (3,5,7),true,(308159/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[145, 8, 5],⟨areaIndex (3,5,7),false,(21537/40000)⟩⟩, .regular ⟨.polynomial 21,[26, 9, 178],⟨areaIndex (3,8,9),true,(79479/250000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (1,2,5),true,(18173/50000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(140803/200000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(599003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[180, 200, 207, 23, 215, 12, 213],⟨areaIndex (0,5,7),true,(150999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[178, 187, 27, 206, 208, 15, 17],⟨areaIndex (3,7,8),true,(61217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 16, 199, 202, 4, 210, 20],⟨areaIndex (1,5,7),true,(212571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[150, 19, 23, 203, 9, 197],⟨areaIndex (3,4,7),true,(55049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[151, 20, 24, 204, 5, 153],⟨areaIndex (4,5,7),false,(488609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 190, 3, 195, 213, 2],⟨areaIndex (1,5,8),true,(50219/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 191, 4, 196, 207, 26],⟨areaIndex (2,5,8),true,(10673/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(10673/62500)⟩, ⟨areaIndex (1,5,8),true,(50219/250000)⟩, ⟨areaIndex (4,5,7),false,(488609/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(55049/500000)⟩, ⟨areaIndex (1,5,7),true,(212571/500000)⟩, ⟨areaIndex (3,7,8),true,(61217/500000)⟩,
   ⟨areaIndex (0,5,7),true,(150999/1000000)⟩, ⟨areaIndex (2,3,4),false,(599003/1000000)⟩, ⟨areaIndex (2,4,5),false,(140803/200000)⟩,
   ⟨areaIndex (1,2,5),true,(18173/50000)⟩, ⟨areaIndex (3,8,9),true,(79479/250000)⟩, ⟨areaIndex (3,5,7),false,(21537/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 192, 5, 197, 196, 17],⟨areaIndex (5,8,9),true,(72541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[158, 18, 21, 24, 27, 10, 217],⟨areaIndex (1,2,7),true,(178457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[159, 1, 12, 199, 156, 208],⟨areaIndex (2,3,8),false,(155419/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[160, 2, 13, 200, 160],⟨areaIndex (3,8,9),false,(109811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 193, 24, 9, 212, 4, 26],⟨areaIndex (2,5,7),true,(251647/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 219, 212],⟨areaIndex (1,2,3),true,(364457/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[218, 7, 199],⟨areaIndex (1,4,5),true,(96719/250000)⟩⟩, .regular ⟨.polynomial 28,[214, 211, 10],⟨areaIndex (2,3,4),true,(148049/500000)⟩⟩,
   .regular ⟨.polynomial 29,[205, 13, 200],⟨areaIndex (3,5,7),true,(154217/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 215, 225, 217, 196],⟨areaIndex (2,5,9),true,(147579/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 1, 217, 211, 164],⟨areaIndex (3,4,7),true,(55113/500000)⟩⟩, .regular ⟨.polynomial 5,[218, 207, 217, 2, 165],⟨areaIndex (3,7,9),true,(20557/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(20557/200000)⟩, ⟨areaIndex (3,4,7),true,(55113/500000)⟩, ⟨areaIndex (2,5,9),true,(147579/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(154217/500000)⟩, ⟨areaIndex (2,3,4),true,(148049/500000)⟩, ⟨areaIndex (1,4,5),true,(96719/250000)⟩,
   ⟨areaIndex (1,2,3),true,(364457/1000000)⟩, ⟨areaIndex (2,5,7),true,(251647/1000000)⟩, ⟨areaIndex (3,8,9),false,(109811/200000)⟩,
   ⟨areaIndex (2,3,8),false,(155419/250000)⟩, ⟨areaIndex (1,2,7),true,(178457/1000000)⟩, ⟨areaIndex (5,8,9),true,(72541/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[234, 220, 232, 21, 198],⟨areaIndex (0,2,5),true,(171711/1000000)⟩⟩, .regular ⟨.polynomial 8,[221, 205, 8, 210, 24],⟨areaIndex (2,5,8),true,(170909/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[206, 220, 203, 222, 13, 221, 11],⟨areaIndex (5,7,9),true,(18249/125000)⟩⟩, .regular ⟨.polynomial 12,[9, 208, 223, 227, 24, 214, 201],⟨areaIndex (2,4,8),true,(34417/250000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 208, 228, 22, 235, 20, 18],⟨areaIndex (0,1,8),true,(178637/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 236, 229],⟨areaIndex (0,1,4),true,(364637/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[225, 222, 7],⟨areaIndex (2,3,4),true,(148113/500000)⟩⟩, .regular ⟨.polynomial 19,[3, 5, 212],⟨areaIndex (2,4,5),true,(401577/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[177, 8, 5],⟨areaIndex (3,5,7),false,(13459/25000)⟩⟩, .regular ⟨.polynomial 21,[26, 9, 210],⟨areaIndex (3,8,9),true,(318219/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (1,2,5),true,(364457/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(351887/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(351887/500000)⟩, ⟨areaIndex (1,2,5),true,(364457/1000000)⟩, ⟨areaIndex (3,8,9),true,(318219/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(13459/25000)⟩, ⟨areaIndex (2,4,5),true,(401577/1000000)⟩, ⟨areaIndex (2,3,4),true,(148113/500000)⟩,
   ⟨areaIndex (0,1,4),true,(364637/1000000)⟩, ⟨areaIndex (0,1,8),true,(178637/1000000)⟩, ⟨areaIndex (2,4,8),true,(34417/250000)⟩,
   ⟨areaIndex (5,7,9),true,(18249/125000)⟩, ⟨areaIndex (2,5,8),true,(170909/1000000)⟩, ⟨areaIndex (0,2,5),true,(171711/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(598423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[212, 232, 239, 23, 247, 12, 245],⟨areaIndex (0,5,7),true,(9461/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[210, 219, 27, 238, 240, 15, 17],⟨areaIndex (3,7,8),true,(122537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 16, 231, 234, 4, 242, 20],⟨areaIndex (1,5,7),true,(425967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[182, 19, 23, 235, 9, 229],⟨areaIndex (3,4,7),true,(11027/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[183, 20, 24, 236, 5, 185],⟨areaIndex (4,5,7),false,(243997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 222, 3, 227, 245, 2],⟨areaIndex (1,5,8),true,(201043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 223, 4, 228, 239, 26],⟨areaIndex (2,5,8),true,(170929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 224, 5, 229, 228, 17],⟨areaIndex (5,8,9),true,(29021/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[190, 18, 21, 24, 27, 10, 249],⟨areaIndex (1,2,7),true,(89397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[191, 1, 12, 231, 188, 240],⟨areaIndex (2,3,8),false,(12433/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[192, 2, 13, 232, 192],⟨areaIndex (3,8,9),false,(68629/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(68629/125000)⟩, ⟨areaIndex (2,3,8),false,(12433/20000)⟩, ⟨areaIndex (1,2,7),true,(89397/500000)⟩,
   ⟨areaIndex (5,8,9),true,(29021/200000)⟩, ⟨areaIndex (2,5,8),true,(170929/1000000)⟩, ⟨areaIndex (1,5,8),true,(201043/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(243997/500000)⟩, ⟨areaIndex (3,4,7),true,(11027/100000)⟩, ⟨areaIndex (1,5,7),true,(425967/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(122537/1000000)⟩, ⟨areaIndex (0,5,7),true,(9461/62500)⟩, ⟨areaIndex (2,3,4),false,(598423/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 225, 24, 9, 244, 4, 26],⟨areaIndex (2,5,7),true,(251933/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 251, 244],⟨areaIndex (1,2,3),true,(182397/500000)⟩⟩,
   .regular ⟨.polynomial 37,[250, 7, 231],⟨areaIndex (1,4,5),true,(387043/1000000)⟩⟩, .regular ⟨.polynomial 28,[246, 243, 10],⟨areaIndex (2,3,4),true,(29627/100000)⟩⟩,
   .regular ⟨.polynomial 29,[237, 13, 232],⟨areaIndex (3,5,7),true,(308537/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 247, 257, 249, 228],⟨areaIndex (2,5,9),true,(147713/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 1, 249, 243, 196],⟨areaIndex (3,4,7),true,(55159/500000)⟩⟩, .regular ⟨.polynomial 5,[250, 239, 249, 2, 197],⟨areaIndex (3,7,9),true,(20559/200000)⟩⟩,
   .regular ⟨.polynomial 32,[266, 252, 264, 21, 230],⟨areaIndex (0,2,5),true,(21499/125000)⟩⟩, .regular ⟨.polynomial 8,[253, 237, 8, 242, 24],⟨areaIndex (2,5,8),true,(170979/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[238, 252, 235, 254, 13, 253, 11],⟨areaIndex (5,7,9),true,(73001/500000)⟩⟩, .regular ⟨.polynomial 12,[9, 240, 255, 259, 24, 246, 233],⟨areaIndex (2,4,8),true,(137793/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(137793/1000000)⟩, ⟨areaIndex (5,7,9),true,(73001/500000)⟩, ⟨areaIndex (2,5,8),true,(170979/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(21499/125000)⟩, ⟨areaIndex (3,7,9),true,(20559/200000)⟩, ⟨areaIndex (3,4,7),true,(55159/500000)⟩,
   ⟨areaIndex (2,5,9),true,(147713/1000000)⟩, ⟨areaIndex (3,5,7),true,(308537/1000000)⟩, ⟨areaIndex (2,3,4),true,(29627/100000)⟩,
   ⟨areaIndex (1,4,5),true,(387043/1000000)⟩, ⟨areaIndex (1,2,3),true,(182397/500000)⟩, ⟨areaIndex (2,5,7),true,(251933/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[30, 240, 260, 22, 267, 20, 18],⟨areaIndex (0,1,8),true,(89759/500000)⟩⟩, .regular ⟨.polynomial 17,[0, 268, 261],⟨areaIndex (0,1,4),true,(182759/500000)⟩⟩,
   .regular ⟨.polynomial 36,[257, 254, 7],⟨areaIndex (2,3,4),true,(148159/500000)⟩⟩, .regular ⟨.polynomial 19,[3, 5, 244],⟨areaIndex (2,4,5),true,(100443/250000)⟩⟩,
   .regular ⟨.polynomial 20,[209, 8, 5],⟨areaIndex (3,5,7),false,(26917/50000)⟩⟩, .regular ⟨.polynomial 21,[26, 9, 242],⟨areaIndex (3,8,9),true,(79583/250000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (1,2,5),true,(182397/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(351841/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(149557/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[244, 264, 271, 23, 279, 12, 277],⟨areaIndex (0,5,7),true,(9469/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[242, 251, 27, 270, 272, 15, 17],⟨areaIndex (3,7,8),true,(7661/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 16, 263, 266, 4, 274, 20],⟨areaIndex (1,5,7),true,(85249/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(85249/200000)⟩, ⟨areaIndex (3,7,8),true,(7661/62500)⟩, ⟨areaIndex (0,5,7),true,(9469/62500)⟩,
   ⟨areaIndex (2,3,4),false,(149557/250000)⟩, ⟨areaIndex (2,4,5),false,(351841/500000)⟩, ⟨areaIndex (1,2,5),true,(182397/500000)⟩,
   ⟨areaIndex (3,8,9),true,(79583/250000)⟩, ⟨areaIndex (3,5,7),false,(26917/50000)⟩, ⟨areaIndex (2,4,5),true,(100443/250000)⟩,
   ⟨areaIndex (2,3,4),true,(148159/500000)⟩, ⟨areaIndex (0,1,4),true,(182759/500000)⟩, ⟨areaIndex (0,1,8),true,(89759/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[214, 19, 23, 267, 9, 261],⟨areaIndex (3,4,7),true,(22067/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[215, 20, 24, 268, 5, 217],⟨areaIndex (4,5,7),false,(243887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 254, 3, 259, 277, 2],⟨areaIndex (1,5,8),true,(100549/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 255, 4, 260, 271, 26],⟨areaIndex (2,5,8),true,(34197/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 256, 5, 261, 260, 17],⟨areaIndex (5,8,9),true,(145113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[222, 18, 21, 24, 27, 10, 281],⟨areaIndex (1,2,7),true,(44727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[223, 1, 12, 263, 220, 272],⟨areaIndex (2,3,8),false,(15541/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[224, 2, 13, 264, 224],⟨areaIndex (3,8,9),false,(17157/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 257, 24, 9, 276, 4, 26],⟨areaIndex (2,5,7),true,(252031/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 283, 276],⟨areaIndex (1,2,3),true,(91227/250000)⟩⟩,
   .regular ⟨.polynomial 37,[282, 7, 263],⟨areaIndex (1,4,5),true,(193549/500000)⟩⟩, .regular ⟨.polynomial 28,[278, 275, 10],⟨areaIndex (2,3,4),true,(59267/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(59267/200000)⟩, ⟨areaIndex (1,4,5),true,(193549/500000)⟩, ⟨areaIndex (1,2,3),true,(91227/250000)⟩,
   ⟨areaIndex (2,5,7),true,(252031/1000000)⟩, ⟨areaIndex (3,8,9),false,(17157/31250)⟩, ⟨areaIndex (2,3,8),false,(15541/25000)⟩,
   ⟨areaIndex (1,2,7),true,(44727/250000)⟩, ⟨areaIndex (5,8,9),true,(145113/1000000)⟩, ⟨areaIndex (2,5,8),true,(34197/200000)⟩,
   ⟨areaIndex (1,5,8),true,(100549/500000)⟩, ⟨areaIndex (4,5,7),false,(243887/500000)⟩, ⟨areaIndex (3,4,7),true,(22067/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[269, 13, 264],⟨areaIndex (3,5,7),true,(9643/31250)⟩⟩, .regular ⟨.polynomial 30,[18, 279, 289, 281, 260],⟨areaIndex (2,5,9),true,(73879/500000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 1, 281, 275, 228],⟨areaIndex (3,4,7),true,(110353/1000000)⟩⟩, .regular ⟨.polynomial 5,[282, 271, 281, 2, 229],⟨areaIndex (3,7,9),true,(102799/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[298, 284, 296, 21, 262],⟨areaIndex (0,2,5),true,(172087/1000000)⟩⟩, .regular ⟨.polynomial 8,[285, 269, 8, 274, 24],⟨areaIndex (2,5,8),true,(85501/500000)⟩⟩,
   .regular ⟨.polynomial 34,[270, 284, 267, 286, 13, 285, 11],⟨areaIndex (5,7,9),true,(29201/200000)⟩⟩, .regular ⟨.polynomial 12,[9, 272, 287, 291, 24, 278, 265],⟨areaIndex (2,4,8),true,(27567/200000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 272, 292, 22, 299, 20, 18],⟨areaIndex (0,1,8),true,(35969/200000)⟩⟩, .regular ⟨.polynomial 17,[0, 300, 293],⟨areaIndex (0,1,4),true,(73169/200000)⟩⟩,
   .regular ⟨.polynomial 36,[289, 286, 7],⟨areaIndex (2,3,4),true,(296353/1000000)⟩⟩, .regular ⟨.polynomial 19,[3, 5, 276],⟨areaIndex (2,4,5),true,(401837/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(401837/1000000)⟩, ⟨areaIndex (2,3,4),true,(296353/1000000)⟩, ⟨areaIndex (0,1,4),true,(73169/200000)⟩,
   ⟨areaIndex (0,1,8),true,(35969/200000)⟩, ⟨areaIndex (2,4,8),true,(27567/200000)⟩, ⟨areaIndex (5,7,9),true,(29201/200000)⟩,
   ⟨areaIndex (2,5,8),true,(85501/500000)⟩, ⟨areaIndex (0,2,5),true,(172087/1000000)⟩, ⟨areaIndex (3,7,9),true,(102799/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(110353/1000000)⟩, ⟨areaIndex (2,5,9),true,(73879/500000)⟩, ⟨areaIndex (3,5,7),true,(9643/31250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[241, 8, 5],⟨areaIndex (3,5,7),false,(538333/1000000)⟩⟩, .regular ⟨.polynomial 21,[26, 9, 274],⟨areaIndex (3,8,9),true,(2547/8000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (1,2,5),true,(91227/250000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(703647/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(598163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[276, 296, 303, 23, 311, 12, 309],⟨areaIndex (0,5,7),true,(151547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[274, 283, 27, 302, 304, 15, 17],⟨areaIndex (3,7,8),true,(122591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[2, 16, 295, 298, 4, 306, 20],⟨areaIndex (1,5,7),true,(426339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[246, 19, 23, 299, 9, 293],⟨areaIndex (3,4,7),true,(110359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[247, 20, 24, 300, 5, 249],⟨areaIndex (4,5,7),false,(30481/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[9, 286, 3, 291, 309, 2],⟨areaIndex (1,5,8),true,(201117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 287, 4, 292, 303, 26],⟨areaIndex (2,5,8),true,(42751/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(42751/250000)⟩, ⟨areaIndex (1,5,8),true,(201117/1000000)⟩, ⟨areaIndex (4,5,7),false,(30481/62500)⟩,
   ⟨areaIndex (3,4,7),true,(110359/1000000)⟩, ⟨areaIndex (1,5,7),true,(426339/1000000)⟩, ⟨areaIndex (3,7,8),true,(122591/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(151547/1000000)⟩, ⟨areaIndex (2,3,4),false,(598163/1000000)⟩, ⟨areaIndex (2,4,5),false,(703647/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(91227/250000)⟩, ⟨areaIndex (3,8,9),true,(2547/8000)⟩, ⟨areaIndex (3,5,7),false,(538333/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 288, 5, 293, 292, 17],⟨areaIndex (5,8,9),true,(29023/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[254, 18, 21, 24, 27, 10, 313],⟨areaIndex (1,2,7),true,(89473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[255, 1, 12, 295, 252, 304],⟨areaIndex (2,3,8),false,(310819/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[256, 2, 13, 296, 256],⟨areaIndex (3,8,9),false,(274511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 289, 24, 9, 308, 4, 26],⟨areaIndex (2,5,7),true,(7877/31250)⟩⟩, .regular ⟨.polynomial 27,[3, 315, 308],⟨areaIndex (1,2,3),true,(182473/500000)⟩⟩,
   .regular ⟨.polynomial 37,[314, 7, 295],⟨areaIndex (1,4,5),true,(387117/1000000)⟩⟩, .regular ⟨.polynomial 28,[310, 307, 10],⟨areaIndex (2,3,4),true,(296359/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[301, 13, 296],⟨areaIndex (3,5,7),true,(308591/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 311, 321, 313, 292],⟨areaIndex (2,5,9),true,(147773/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 1, 313, 307, 260],⟨areaIndex (3,4,7),true,(55183/500000)⟩⟩, .regular ⟨.polynomial 5,[314, 303, 313, 2, 261],⟨areaIndex (3,7,9),true,(102801/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(102801/1000000)⟩, ⟨areaIndex (3,4,7),true,(55183/500000)⟩, ⟨areaIndex (2,5,9),true,(147773/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(308591/1000000)⟩, ⟨areaIndex (2,3,4),true,(296359/1000000)⟩, ⟨areaIndex (1,4,5),true,(387117/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(182473/500000)⟩, ⟨areaIndex (2,5,7),true,(7877/31250)⟩, ⟨areaIndex (3,8,9),false,(274511/500000)⟩,
   ⟨areaIndex (2,3,8),false,(310819/500000)⟩, ⟨areaIndex (1,2,7),true,(89473/500000)⟩, ⟨areaIndex (5,8,9),true,(29023/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[330, 316, 328, 21, 294],⟨areaIndex (0,2,5),true,(172119/1000000)⟩⟩, .regular ⟨.polynomial 8,[317, 301, 8, 306, 24],⟨areaIndex (2,5,8),true,(17101/100000)⟩⟩,
   .regular ⟨.polynomial 34,[302, 316, 299, 318, 13, 317, 11],⟨areaIndex (5,7,9),true,(73003/500000)⟩⟩, .regular ⟨.polynomial 12,[9, 304, 319, 323, 24, 310, 297],⟨areaIndex (2,4,8),true,(2757/20000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 304, 324, 22, 331, 20, 18],⟨areaIndex (0,1,8),true,(89981/500000)⟩⟩, .regular ⟨.polynomial 17,[0, 332, 325],⟨areaIndex (0,1,4),true,(182981/500000)⟩⟩,
   .regular ⟨.polynomial 36,[321, 318, 7],⟨areaIndex (2,3,4),true,(148183/500000)⟩⟩, .regular ⟨.polynomial 19,[3, 5, 308],⟨areaIndex (2,4,5),true,(20093/50000)⟩⟩,
   .regular ⟨.polynomial 20,[273, 8, 5],⟨areaIndex (3,5,7),false,(53833/100000)⟩⟩, .regular ⟨.polynomial 21,[26, 9, 306],⟨areaIndex (3,8,9),true,(39799/125000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (1,2,5),true,(182473/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(351817/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(351817/500000)⟩, ⟨areaIndex (1,2,5),true,(182473/500000)⟩, ⟨areaIndex (3,8,9),true,(39799/125000)⟩,
   ⟨areaIndex (3,5,7),false,(53833/100000)⟩, ⟨areaIndex (2,4,5),true,(20093/50000)⟩, ⟨areaIndex (2,3,4),true,(148183/500000)⟩,
   ⟨areaIndex (0,1,4),true,(182981/500000)⟩, ⟨areaIndex (0,1,8),true,(89981/500000)⟩, ⟨areaIndex (2,4,8),true,(2757/20000)⟩,
   ⟨areaIndex (5,7,9),true,(73003/500000)⟩, ⟨areaIndex (2,5,8),true,(17101/100000)⟩, ⟨areaIndex (0,2,5),true,(172119/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(29907/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[308, 328, 335, 23, 343, 12, 341],⟨areaIndex (0,5,7),true,(151561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[309, 329, 336, 24, 334, 10, 321],⟨areaIndex (4,7,8),true,(9901/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[307, 316, 28, 335, 337, 16, 18],⟨areaIndex (3,7,8),true,(30649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[3, 17, 328, 331, 5, 339, 21],⟨areaIndex (1,5,7),true,(42637/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[279, 20, 24, 332, 10, 326],⟨areaIndex (3,4,7),true,(110369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[280, 21, 25, 333, 6, 282],⟨areaIndex (4,5,7),false,(487669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[10, 319, 3, 324, 342, 2],⟨areaIndex (1,5,8),true,(201123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[11, 320, 4, 325, 336, 27],⟨areaIndex (2,5,8),true,(171011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[12, 321, 5, 326, 325, 18],⟨areaIndex (5,8,9),true,(36279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[287, 19, 22, 25, 28, 11, 346],⟨areaIndex (1,2,7),true,(178959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[288, 1, 13, 328, 285, 337],⟨areaIndex (2,3,8),false,(621637/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(621637/1000000)⟩, ⟨areaIndex (1,2,7),true,(178959/1000000)⟩, ⟨areaIndex (5,8,9),true,(36279/250000)⟩,
   ⟨areaIndex (2,5,8),true,(171011/1000000)⟩, ⟨areaIndex (1,5,8),true,(201123/1000000)⟩, ⟨areaIndex (4,5,7),false,(487669/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(110369/1000000)⟩, ⟨areaIndex (1,5,7),true,(42637/100000)⟩, ⟨areaIndex (3,7,8),true,(30649/250000)⟩,
   ⟨areaIndex (4,7,8),true,(9901/100000)⟩, ⟨areaIndex (0,5,7),true,(151561/1000000)⟩, ⟨areaIndex (2,3,4),false,(29907/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[289, 2, 14, 329, 289],⟨areaIndex (3,8,9),false,(549021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 322, 25, 9, 341, 4, 27],⟨areaIndex (2,5,7),true,(63019/250000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 348, 341],⟨areaIndex (1,2,3),true,(364959/1000000)⟩⟩, .regular ⟨.polynomial 37,[347, 7, 328],⟨areaIndex (1,4,5),true,(387123/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[343, 340, 10],⟨areaIndex (2,3,4),true,(296369/1000000)⟩⟩, .regular ⟨.polynomial 29,[334, 13, 329],⟨areaIndex (3,5,7),true,(77149/250000)⟩⟩,
   .regular ⟨.polynomial 38,[331, 15, 330],⟨areaIndex (4,5,7),true,(28501/100000)⟩⟩, .regular ⟨.polynomial 31,[2, 1, 346, 340, 293],⟨areaIndex (3,4,7),true,(110371/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[347, 336, 346, 2, 294],⟨areaIndex (3,7,9),true,(51401/500000)⟩⟩, .regular ⟨.polynomial 8,[349, 333, 7, 338, 24],⟨areaIndex (2,5,8),true,(171013/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[334, 348, 331, 350, 12, 349, 10],⟨areaIndex (5,7,9),true,(146007/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 336, 351, 355, 24, 342, 329],⟨areaIndex (2,4,8),true,(68927/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(68927/500000)⟩, ⟨areaIndex (5,7,9),true,(146007/1000000)⟩, ⟨areaIndex (2,5,8),true,(171013/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(51401/500000)⟩, ⟨areaIndex (3,4,7),true,(110371/1000000)⟩, ⟨areaIndex (4,5,7),true,(28501/100000)⟩,
   ⟨areaIndex (3,5,7),true,(77149/250000)⟩, ⟨areaIndex (2,3,4),true,(296369/1000000)⟩, ⟨areaIndex (1,4,5),true,(387123/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(364959/1000000)⟩, ⟨areaIndex (2,5,7),true,(63019/250000)⟩, ⟨areaIndex (3,8,9),false,(549021/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 35,[30, 336, 356, 22, 363, 19, 17],⟨areaIndex (0,1,8),true,(180003/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 2, 360, 348, 26, 4, 299],⟨areaIndex (1,7,9),true,(21971/125000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 365, 358],⟨areaIndex (0,1,4),true,(366003/1000000)⟩⟩, .regular ⟨.polynomial 36,[354, 351, 7],⟨areaIndex (2,3,4),true,(296371/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 6, 341],⟨areaIndex (2,4,5),true,(401867/1000000)⟩⟩, .regular ⟨.polynomial 20,[306, 8, 6],⟨areaIndex (3,5,7),false,(67291/125000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 9, 339],⟨areaIndex (3,8,9),true,(159199/500000)⟩⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (1,3,4),false,(633997/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17],⟨areaIndex (1,2,5),true,(364959/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(703629/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(598133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[339, 348, 27, 367, 369, 15, 17],⟨areaIndex (3,7,8),true,(61299/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(61299/500000)⟩, ⟨areaIndex (2,3,4),false,(598133/1000000)⟩, ⟨areaIndex (2,4,5),false,(703629/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(364959/1000000)⟩, ⟨areaIndex (1,3,4),false,(633997/1000000)⟩, ⟨areaIndex (3,8,9),true,(159199/500000)⟩,
   ⟨areaIndex (3,5,7),false,(67291/125000)⟩, ⟨areaIndex (2,4,5),true,(401867/1000000)⟩, ⟨areaIndex (2,3,4),true,(296371/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(366003/1000000)⟩, ⟨areaIndex (1,7,9),true,(21971/125000)⟩, ⟨areaIndex (0,1,8),true,(180003/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[1, 16, 360, 363, 3, 371, 20],⟨areaIndex (1,5,7),true,(426381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[311, 19, 23, 364, 3, 313],⟨areaIndex (4,5,7),false,(487659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[8, 350, 2, 355, 373, 1],⟨areaIndex (1,5,8),true,(100563/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[9, 351, 3, 356, 355, 16],⟨areaIndex (5,8,9),true,(145117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[317, 17, 19, 22, 25, 7, 376],⟨areaIndex (1,2,7),true,(44741/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[3, 353, 38, 354, 362, 11],⟨areaIndex (3,5,8),false,(38579/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(38579/125000)⟩, ⟨areaIndex (1,2,7),true,(44741/250000)⟩, ⟨areaIndex (5,8,9),true,(145117/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(100563/500000)⟩, ⟨areaIndex (4,5,7),false,(487659/1000000)⟩, ⟨areaIndex (1,5,7),true,(426381/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(364959/1000000)⟩, ⟨areaIndex (1,2,7),true,(44741/250000)⟩,
   ⟨areaIndex (1,3,4),false,(633997/1000000)⟩, ⟨areaIndex (1,4,5),true,(387123/1000000)⟩, ⟨areaIndex (1,5,7),true,(426381/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(100563/500000)⟩, ⟨areaIndex (1,7,9),true,(21971/125000)⟩, ⟨areaIndex (2,3,4),true,(296371/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(77149/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(38579/125000)⟩, ⟨areaIndex (3,8,9),true,(159199/500000)⟩,
   ⟨areaIndex (4,5,7),true,(28501/100000)⟩, ⟨areaIndex (5,8,9),true,(145117/1000000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpppStage0
