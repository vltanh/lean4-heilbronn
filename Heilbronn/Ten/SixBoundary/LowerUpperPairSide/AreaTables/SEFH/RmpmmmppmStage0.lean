module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rmpmmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppmStage0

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
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,5),false,(953849959/1000000000)⟩, ⟨areaIndex (2,3,4),false,(164758683/200000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,4),false,(173298166801/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(12367574359/15625000000)⟩,
   ⟨areaIndex (0,1,3),false,(198541629299/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(147567/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(34397165227/125000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(147567/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(106630892841/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(9258977527/50000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (173298166801/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12367574359/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (34397165227/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (147567/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (106630892841/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 1 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 9 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 8 9 2 3 5 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,7,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (3,7,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,3,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,2,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (3,8,9) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 3 5 7 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 8 1 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 18, 12],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 22, 12],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 40, 49, 43, 11],⟨areaIndex (1,2,5),true,(4763/40000)⟩⟩, .regular ⟨.polynomial 3,[35, 31, 34, 32, 5],⟨areaIndex (2,5,7),true,(14349/125000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 21, 48, 40, 11],⟨areaIndex (1,3,8),true,(493/5000)⟩⟩, .regular ⟨.polynomial 5,[36, 25, 35, 27, 6],⟨areaIndex (3,7,9),true,(94867/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 19, 2, 27, 5],⟨areaIndex (2,5,8),true,(126243/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 19, 27, 20, 6],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 28, 42, 38, 11],⟨areaIndex (2,5,9),true,(128041/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 19, 3, 1, 7],⟨areaIndex (5,7,9),true,(30089/250000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 54, 37, 58, 45, 56, 18],⟨areaIndex (1,2,8),true,(26163/250000)⟩⟩, .regular ⟨.polynomial 11,[52, 1, 49, 37, 8, 5, 12],⟨areaIndex (1,7,9),true,(23797/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(23797/200000)⟩, ⟨areaIndex (1,2,8),true,(26163/250000)⟩, ⟨areaIndex (5,7,9),true,(30089/250000)⟩,
   ⟨areaIndex (2,5,9),true,(128041/1000000)⟩, ⟨areaIndex (5,8,9),true,(58263/500000)⟩, ⟨areaIndex (2,5,8),true,(126243/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94867/1000000)⟩, ⟨areaIndex (1,3,8),true,(493/5000)⟩, ⟨areaIndex (2,5,7),true,(14349/125000)⟩,
   ⟨areaIndex (1,2,5),true,(4763/40000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 22, 34, 37, 43, 4, 10],⟨areaIndex (2,5,7),true,(167809/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 48, 40],⟨areaIndex (1,2,4),true,(72663/250000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 7, 29],⟨areaIndex (2,4,5),true,(312243/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 9, 5],⟨areaIndex (3,5,7),false,(149721/250000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 10, 26],⟨areaIndex (3,8,9),true,(280867/1000000)⟩⟩, .regular ⟨.polynomial 17,[41],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[38],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 18,[60],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 19,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 20,[54],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (2,3,4),false,(687757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[31, 46, 65, 67, 72, 64, 9],⟨areaIndex (1,2,8),true,(138077/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(138077/1000000)⟩, ⟨areaIndex (2,3,4),false,(687757/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,8,9),true,(280867/1000000)⟩, ⟨areaIndex (3,5,7),false,(149721/250000)⟩,
   ⟨areaIndex (2,4,5),true,(312243/1000000)⟩, ⟨areaIndex (1,2,4),true,(72663/250000)⟩, ⟨areaIndex (2,5,7),true,(167809/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[29, 51, 59, 0, 30, 1],⟨areaIndex (2,3,8),false,(76213/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[29, 48, 60, 20, 72, 70, 68],⟨areaIndex (0,5,8),true,(112963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[5, 48, 13, 57, 5],⟨areaIndex (2,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[6, 49, 14, 58, 57, 47],⟨areaIndex (3,7,9),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[7, 50, 15, 59, 6, 9],⟨areaIndex (4,5,7),false,(274057/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 42, 48, 50, 61, 16],⟨areaIndex (2,5,8),true,(35159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[14, 43, 49, 51, 50, 20],⟨areaIndex (5,8,9),true,(6323/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[13, 21, 3, 53, 72, 11, 70],⟨areaIndex (1,2,7),true,(72507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[14, 1, 15, 53, 14],⟨areaIndex (3,8,9),false,(567677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 43, 5, 52, 65, 3, 24],⟨areaIndex (2,5,7),true,(115077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[1, 44, 6, 53, 54, 3],⟨areaIndex (5,7,9),true,(135919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[6, 48, 49, 50, 21, 15, 3],⟨areaIndex (1,2,8),true,(96229/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(96229/500000)⟩, ⟨areaIndex (5,7,9),true,(135919/1000000)⟩, ⟨areaIndex (2,5,7),true,(115077/500000)⟩,
   ⟨areaIndex (3,8,9),false,(567677/1000000)⟩, ⟨areaIndex (1,2,7),true,(72507/500000)⟩, ⟨areaIndex (5,8,9),true,(6323/50000)⟩,
   ⟨areaIndex (2,5,8),true,(35159/250000)⟩, ⟨areaIndex (4,5,7),false,(274057/500000)⟩, ⟨areaIndex (3,7,9),true,(99767/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(107/200)⟩, ⟨areaIndex (0,5,8),true,(112963/1000000)⟩, ⟨areaIndex (2,3,8),false,(76213/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[80, 10, 57],⟨areaIndex (0,3,5),true,(298963/1000000)⟩⟩, .regular ⟨.polynomial 22,[5, 74, 68],⟨areaIndex (1,2,3),true,(165507/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 73, 65],⟨areaIndex (1,2,4),true,(189229/500000)⟩⟩, .regular ⟨.polynomial 24,[76, 27, 11],⟨areaIndex (1,3,9),true,(38969/125000)⟩⟩,
   .regular ⟨.polynomial 0,[22, 12, 5],⟨areaIndex (3,5,7),false,(551451/1000000)⟩⟩, .regular ⟨.polynomial 25,[60, 13, 51],⟨areaIndex (3,8,9),true,(285767/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 72, 81, 74, 48],⟨areaIndex (2,5,9),true,(136261/1000000)⟩⟩, .regular ⟨.polynomial 4,[91, 1, 87, 3, 50],⟨areaIndex (1,3,8),true,(52031/500000)⟩⟩,
   .regular ⟨.polynomial 6,[76, 57, 10, 65, 3],⟨areaIndex (2,5,8),true,(163247/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 10, 65, 58, 4],⟨areaIndex (5,8,9),true,(69981/500000)⟩⟩,
   .regular ⟨.polynomial 27,[77, 62, 74, 68, 19],⟨areaIndex (3,4,7),true,(48499/500000)⟩⟩, .regular ⟨.polynomial 28,[60, 77, 57, 79, 1, 78, 22],⟨areaIndex (5,7,9),true,(74039/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(74039/500000)⟩, ⟨areaIndex (3,4,7),true,(48499/500000)⟩, ⟨areaIndex (5,8,9),true,(69981/500000)⟩,
   ⟨areaIndex (2,5,8),true,(163247/1000000)⟩, ⟨areaIndex (1,3,8),true,(52031/500000)⟩, ⟨areaIndex (2,5,9),true,(136261/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(285767/1000000)⟩, ⟨areaIndex (3,5,7),false,(551451/1000000)⟩, ⟨areaIndex (1,3,9),true,(38969/125000)⟩,
   ⟨areaIndex (1,2,4),true,(189229/500000)⟩, ⟨areaIndex (1,2,3),true,(165507/500000)⟩, ⟨areaIndex (0,3,5),true,(298963/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[10, 0, 86, 74, 28, 20, 27],⟨areaIndex (1,7,9),true,(32077/200000)⟩⟩, .regular ⟨.polynomial 29,[86, 0, 21],⟨areaIndex (1,3,9),true,(5518/15625)⟩⟩,
   .regular ⟨.polynomial 30,[81, 78, 3],⟨areaIndex (2,3,4),true,(141499/500000)⟩⟩, .regular ⟨.polynomial 14,[78, 6, 66],⟨areaIndex (2,4,5),true,(349247/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[34, 24, 4],⟨areaIndex (3,5,7),false,(134823/250000)⟩⟩, .regular ⟨.polynomial 18,[15],⟨areaIndex (1,2,5),true,(165507/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(358501/500000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(650753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[61, 83, 91, 20, 62, 0],⟨areaIndex (2,3,8),false,(75011/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[61, 80, 92, 13, 104, 20, 100],⟨areaIndex (0,5,8),true,(23021/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[37, 80, 24, 89, 3, 39],⟨areaIndex (4,5,7),false,(20351/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 72, 78, 80, 91, 25],⟨areaIndex (2,5,8),true,(10433/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(10433/62500)⟩, ⟨areaIndex (4,5,7),false,(20351/40000)⟩, ⟨areaIndex (0,5,8),true,(23021/200000)⟩,
   ⟨areaIndex (2,3,8),false,(75011/125000)⟩, ⟨areaIndex (2,3,4),false,(650753/1000000)⟩, ⟨areaIndex (2,4,5),false,(358501/500000)⟩,
   ⟨areaIndex (1,2,5),true,(165507/500000)⟩, ⟨areaIndex (3,5,7),false,(134823/250000)⟩, ⟨areaIndex (2,4,5),true,(349247/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(141499/500000)⟩, ⟨areaIndex (1,3,9),true,(5518/15625)⟩, ⟨areaIndex (1,7,9),true,(32077/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[7, 73, 79, 81, 80, 12],⟨areaIndex (5,8,9),true,(72607/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[43, 13, 33, 83, 23, 7, 100],⟨areaIndex (1,2,7),true,(167943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[44, 1, 20, 83, 44],⟨areaIndex (3,8,9),false,(548923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 73, 35, 82, 95, 3, 20],⟨areaIndex (2,5,7),true,(48751/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 77, 78, 79, 25, 10, 2],⟨areaIndex (1,2,8),true,(236231/1000000)⟩⟩, .regular ⟨.polynomial 21,[109, 7, 86],⟨areaIndex (0,3,5),true,(60221/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 103, 97],⟨areaIndex (1,2,3),true,(353943/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 102, 94],⟨areaIndex (1,2,4),true,(422231/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 98, 107, 100, 74],⟨areaIndex (2,5,9),true,(143231/1000000)⟩⟩, .regular ⟨.polynomial 4,[117, 27, 113, 19, 76],⟨areaIndex (1,3,8),true,(108953/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[102, 83, 6, 91, 17],⟨areaIndex (2,5,8),true,(169273/1000000)⟩⟩, .regular ⟨.polynomial 28,[84, 101, 81, 103, 10, 102, 14],⟨areaIndex (5,7,9),true,(30253/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(30253/200000)⟩, ⟨areaIndex (2,5,8),true,(169273/1000000)⟩, ⟨areaIndex (1,3,8),true,(108953/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(143231/1000000)⟩, ⟨areaIndex (1,2,4),true,(422231/1000000)⟩, ⟨areaIndex (1,2,3),true,(353943/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(60221/200000)⟩, ⟨areaIndex (1,2,8),true,(236231/1000000)⟩, ⟨areaIndex (2,5,7),true,(48751/200000)⟩,
   ⟨areaIndex (3,8,9),false,(548923/1000000)⟩, ⟨areaIndex (1,2,7),true,(167943/1000000)⟩, ⟨areaIndex (5,8,9),true,(72607/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[5, 0, 110, 98, 18, 44, 51],⟨areaIndex (1,7,9),true,(171093/1000000)⟩⟩, .regular ⟨.polynomial 29,[110, 0, 45],⟨areaIndex (1,3,9),true,(18193/50000)⟩⟩,
   .regular ⟨.polynomial 14,[101, 3, 89],⟨areaIndex (2,4,5),true,(355273/1000000)⟩⟩, .regular ⟨.polynomial 15,[57, 47, 3],⟨areaIndex (3,5,7),false,(107221/200000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (1,2,5),true,(353943/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(644727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[83, 105, 113, 13, 84, 0],⟨areaIndex (2,3,8),false,(595813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[83, 102, 114, 9, 126, 13, 122],⟨areaIndex (0,5,8),true,(23067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[59, 102, 16, 111, 25, 61],⟨areaIndex (4,5,7),false,(100163/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 94, 100, 102, 113, 17],⟨areaIndex (2,5,8),true,(170279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 95, 101, 103, 102, 10],⟨areaIndex (5,8,9),true,(146631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[65, 11, 55, 105, 16, 6, 122],⟨areaIndex (1,2,7),true,(176219/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(176219/1000000)⟩, ⟨areaIndex (5,8,9),true,(146631/1000000)⟩, ⟨areaIndex (2,5,8),true,(170279/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(100163/200000)⟩, ⟨areaIndex (0,5,8),true,(23067/200000)⟩, ⟨areaIndex (2,3,8),false,(595813/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(644727/1000000)⟩, ⟨areaIndex (1,2,5),true,(353943/1000000)⟩, ⟨areaIndex (3,5,7),false,(107221/200000)⟩,
   ⟨areaIndex (2,4,5),true,(355273/1000000)⟩, ⟨areaIndex (1,3,9),true,(18193/50000)⟩, ⟨areaIndex (1,7,9),true,(171093/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[66, 1, 42, 105, 66],⟨areaIndex (3,8,9),false,(273753/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 95, 57, 104, 117, 3, 16],⟨areaIndex (2,5,7),true,(249159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 99, 100, 101, 18, 9, 2],⟨areaIndex (1,2,8),true,(50981/200000)⟩⟩, .regular ⟨.polynomial 21,[131, 7, 108],⟨areaIndex (0,3,5),true,(60267/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 125, 119],⟨areaIndex (1,2,3),true,(362219/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 124, 116],⟨areaIndex (1,2,4),true,(88181/200000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 120, 129, 122, 96],⟨areaIndex (2,5,9),true,(2286/15625)⟩⟩, .regular ⟨.polynomial 4,[139, 49, 135, 17, 98],⟨areaIndex (1,3,8),true,(55109/500000)⟩⟩,
   .regular ⟨.polynomial 6,[124, 105, 6, 113, 16],⟨areaIndex (2,5,8),true,(171217/1000000)⟩⟩, .regular ⟨.polynomial 28,[106, 123, 103, 125, 10, 124, 14],⟨areaIndex (5,7,9),true,(152571/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 0, 132, 120, 17, 66, 73],⟨areaIndex (1,7,9),true,(175517/1000000)⟩⟩, .regular ⟨.polynomial 29,[132, 0, 67],⟨areaIndex (1,3,9),true,(92071/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(92071/250000)⟩, ⟨areaIndex (1,7,9),true,(175517/1000000)⟩, ⟨areaIndex (5,7,9),true,(152571/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(171217/1000000)⟩, ⟨areaIndex (1,3,8),true,(55109/500000)⟩, ⟨areaIndex (2,5,9),true,(2286/15625)⟩,
   ⟨areaIndex (1,2,4),true,(88181/200000)⟩, ⟨areaIndex (1,2,3),true,(362219/1000000)⟩, ⟨areaIndex (0,3,5),true,(60267/200000)⟩,
   ⟨areaIndex (1,2,8),true,(50981/200000)⟩, ⟨areaIndex (2,5,7),true,(249159/1000000)⟩, ⟨areaIndex (3,8,9),false,(273753/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 14,[123, 3, 111],⟨areaIndex (2,4,5),true,(357217/1000000)⟩⟩, .regular ⟨.polynomial 15,[79, 69, 3],⟨areaIndex (3,5,7),false,(534799/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (1,2,5),true,(362219/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(642783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[105, 127, 135, 13, 106, 0],⟨areaIndex (2,3,8),false,(593989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[105, 124, 136, 9, 148, 13, 144],⟨areaIndex (0,5,8),true,(721/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[81, 124, 16, 133, 47, 83],⟨areaIndex (4,5,7),false,(124413/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 116, 122, 124, 135, 17],⟨areaIndex (2,5,8),true,(34327/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 117, 123, 125, 124, 10],⟨areaIndex (5,8,9),true,(9201/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[87, 11, 77, 127, 16, 6, 144],⟨areaIndex (1,2,7),true,(35861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[88, 1, 64, 127, 88],⟨areaIndex (3,8,9),false,(546921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 117, 79, 126, 139, 3, 16],⟨areaIndex (2,5,7),true,(25151/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(25151/100000)⟩, ⟨areaIndex (3,8,9),false,(546921/1000000)⟩, ⟨areaIndex (1,2,7),true,(35861/200000)⟩,
   ⟨areaIndex (5,8,9),true,(9201/62500)⟩, ⟨areaIndex (2,5,8),true,(34327/200000)⟩, ⟨areaIndex (4,5,7),false,(124413/250000)⟩,
   ⟨areaIndex (0,5,8),true,(721/6250)⟩, ⟨areaIndex (2,3,8),false,(593989/1000000)⟩, ⟨areaIndex (2,3,4),false,(642783/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(362219/1000000)⟩, ⟨areaIndex (3,5,7),false,(534799/1000000)⟩, ⟨areaIndex (2,4,5),true,(357217/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 121, 122, 123, 18, 9, 2],⟨areaIndex (1,2,8),true,(131187/500000)⟩⟩, .regular ⟨.polynomial 21,[153, 7, 130],⟨areaIndex (0,3,5),true,(3767/12500)⟩⟩,
   .regular ⟨.polynomial 22,[4, 147, 141],⟨areaIndex (1,2,3),true,(73061/200000)⟩⟩, .regular ⟨.polynomial 23,[2, 146, 138],⟨areaIndex (1,2,4),true,(224187/500000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 142, 151, 144, 118],⟨areaIndex (2,5,9),true,(147413/1000000)⟩⟩, .regular ⟨.polynomial 4,[161, 71, 157, 17, 120],⟨areaIndex (1,3,8),true,(110741/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[146, 127, 6, 135, 16],⟨areaIndex (2,5,8),true,(43011/250000)⟩⟩, .regular ⟨.polynomial 28,[128, 145, 125, 147, 10, 146, 14],⟨areaIndex (5,7,9),true,(38283/250000)⟩⟩,
   .regular ⟨.polynomial 14,[143, 1, 131],⟨areaIndex (2,4,5),true,(89511/250000)⟩⟩, .regular ⟨.polynomial 15,[99, 89, 1],⟨areaIndex (3,5,7),false,(267119/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (1,2,5),true,(73061/200000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(160489/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(160489/250000)⟩, ⟨areaIndex (1,2,5),true,(73061/200000)⟩, ⟨areaIndex (3,5,7),false,(267119/500000)⟩,
   ⟨areaIndex (2,4,5),true,(89511/250000)⟩, ⟨areaIndex (5,7,9),true,(38283/250000)⟩, ⟨areaIndex (2,5,8),true,(43011/250000)⟩,
   ⟨areaIndex (1,3,8),true,(110741/1000000)⟩, ⟨areaIndex (2,5,9),true,(147413/1000000)⟩, ⟨areaIndex (1,2,4),true,(224187/500000)⟩,
   ⟨areaIndex (1,2,3),true,(73061/200000)⟩, ⟨areaIndex (0,3,5),true,(3767/12500)⟩, ⟨areaIndex (1,2,8),true,(131187/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[125, 147, 155, 11, 126, 0],⟨areaIndex (2,3,8),false,(9269/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[125, 144, 156, 7, 168, 11, 164],⟨areaIndex (0,5,8),true,(115363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[101, 144, 14, 153, 67, 103],⟨areaIndex (4,5,7),false,(124069/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 136, 142, 144, 155, 15],⟨areaIndex (2,5,8),true,(2691/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[6, 137, 143, 145, 144, 8],⟨areaIndex (5,8,9),true,(36867/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[107, 9, 97, 147, 14, 6, 164],⟨areaIndex (1,2,7),true,(22561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[108, 1, 84, 147, 108],⟨areaIndex (3,8,9),false,(546669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 137, 99, 146, 159, 3, 14],⟨areaIndex (2,5,7),true,(7887/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 141, 142, 143, 16, 9, 2],⟨areaIndex (1,2,8),true,(132661/500000)⟩⟩, .regular ⟨.polynomial 21,[173, 7, 150],⟨areaIndex (0,3,5),true,(301363/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 167, 161],⟨areaIndex (1,2,3),true,(45811/125000)⟩⟩, .regular ⟨.polynomial 23,[2, 166, 158],⟨areaIndex (1,2,4),true,(225661/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(225661/500000)⟩, ⟨areaIndex (1,2,3),true,(45811/125000)⟩, ⟨areaIndex (0,3,5),true,(301363/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(132661/500000)⟩, ⟨areaIndex (2,5,7),true,(7887/31250)⟩, ⟨areaIndex (3,8,9),false,(546669/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(22561/125000)⟩, ⟨areaIndex (5,8,9),true,(36867/250000)⟩, ⟨areaIndex (2,5,8),true,(2691/15625)⟩,
   ⟨areaIndex (4,5,7),false,(124069/250000)⟩, ⟨areaIndex (0,5,8),true,(115363/1000000)⟩, ⟨areaIndex (2,3,8),false,(9269/15625)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[13, 162, 171, 164, 138],⟨areaIndex (2,5,9),true,(147827/1000000)⟩⟩, .regular ⟨.polynomial 6,[165, 146, 5, 154, 15],⟨areaIndex (2,5,8),true,(172377/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[147, 164, 144, 166, 9, 165, 13],⟨areaIndex (5,7,9),true,(153371/1000000)⟩⟩, .regular ⟨.polynomial 14,[162, 1, 150],⟨areaIndex (2,4,5),true,(358377/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[118, 108, 1],⟨areaIndex (3,5,7),false,(533999/1000000)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (1,2,5),true,(45811/125000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(641623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[144, 166, 174, 10, 145, 0],⟨areaIndex (2,3,8),false,(74113/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[119, 162, 12, 171, 85, 121],⟨areaIndex (4,5,7),false,(123941/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 154, 160, 162, 173, 13],⟨areaIndex (2,5,8),true,(86227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 155, 161, 163, 162, 7],⟨areaIndex (5,8,9),true,(18447/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[125, 8, 115, 165, 12, 5, 182],⟨areaIndex (1,2,7),true,(180951/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(180951/1000000)⟩, ⟨areaIndex (5,8,9),true,(18447/125000)⟩, ⟨areaIndex (2,5,8),true,(86227/500000)⟩,
   ⟨areaIndex (4,5,7),false,(123941/250000)⟩, ⟨areaIndex (2,3,8),false,(74113/125000)⟩, ⟨areaIndex (2,3,4),false,(641623/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(45811/125000)⟩, ⟨areaIndex (3,5,7),false,(533999/1000000)⟩, ⟨areaIndex (2,4,5),true,(358377/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(153371/1000000)⟩, ⟨areaIndex (2,5,8),true,(172377/1000000)⟩, ⟨areaIndex (2,5,9),true,(147827/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[126, 1, 102, 165, 126],⟨areaIndex (3,8,9),false,(546561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 155, 117, 164, 177, 3, 12],⟨areaIndex (2,5,7),true,(50543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 159, 160, 161, 14, 8, 2],⟨areaIndex (1,2,8),true,(133237/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 184, 178],⟨areaIndex (1,2,3),true,(366951/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 183, 175],⟨areaIndex (1,2,4),true,(226237/500000)⟩⟩, .regular ⟨.polynomial 26,[11, 179, 188, 181, 155],⟨areaIndex (2,5,9),true,(29597/200000)⟩⟩,
   .regular ⟨.polynomial 6,[182, 163, 4, 171, 13],⟨areaIndex (2,5,8),true,(172511/1000000)⟩⟩, .regular ⟨.polynomial 28,[164, 181, 161, 183, 8, 182, 11],⟨areaIndex (5,7,9),true,(38367/250000)⟩⟩,
   .regular ⟨.polynomial 14,[179, 1, 167],⟨areaIndex (2,4,5),true,(358511/1000000)⟩⟩, .regular ⟨.polynomial 15,[135, 125, 1],⟨areaIndex (3,5,7),false,(266951/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6],⟨areaIndex (1,2,5),true,(366951/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(641489/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(641489/1000000)⟩, ⟨areaIndex (1,2,5),true,(366951/1000000)⟩, ⟨areaIndex (3,5,7),false,(266951/500000)⟩,
   ⟨areaIndex (2,4,5),true,(358511/1000000)⟩, ⟨areaIndex (5,7,9),true,(38367/250000)⟩, ⟨areaIndex (2,5,8),true,(172511/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(29597/200000)⟩, ⟨areaIndex (1,2,4),true,(226237/500000)⟩, ⟨areaIndex (1,2,3),true,(366951/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(133237/500000)⟩, ⟨areaIndex (2,5,7),true,(50543/200000)⟩, ⟨areaIndex (3,8,9),false,(546561/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[161, 183, 191, 9, 162, 0],⟨areaIndex (2,3,8),false,(29639/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[136, 179, 11, 188, 102, 138],⟨areaIndex (4,5,7),false,(495571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 171, 177, 179, 190, 12],⟨areaIndex (2,5,8),true,(172543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 172, 178, 180, 179, 7],⟨areaIndex (5,8,9),true,(147619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[142, 8, 132, 182, 12, 5, 199],⟨areaIndex (1,2,7),true,(90567/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[143, 1, 119, 182, 143],⟨areaIndex (3,8,9),false,(273259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 172, 134, 181, 194, 3, 12],⟨areaIndex (2,5,7),true,(252841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 176, 177, 178, 14, 8, 2],⟨areaIndex (1,2,8),true,(10677/40000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 201, 195],⟨areaIndex (1,2,3),true,(183567/500000)⟩⟩, .regular ⟨.polynomial 23,[1, 200, 192],⟨areaIndex (1,2,4),true,(18117/40000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 196, 205, 198, 172],⟨areaIndex (2,5,9),true,(148047/1000000)⟩⟩, .regular ⟨.polynomial 6,[199, 180, 4, 188, 13],⟨areaIndex (2,5,8),true,(34513/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(34513/200000)⟩, ⟨areaIndex (2,5,9),true,(148047/1000000)⟩, ⟨areaIndex (1,2,4),true,(18117/40000)⟩,
   ⟨areaIndex (1,2,3),true,(183567/500000)⟩, ⟨areaIndex (1,2,8),true,(10677/40000)⟩, ⟨areaIndex (2,5,7),true,(252841/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(273259/500000)⟩, ⟨areaIndex (1,2,7),true,(90567/500000)⟩, ⟨areaIndex (5,8,9),true,(147619/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(172543/1000000)⟩, ⟨areaIndex (4,5,7),false,(495571/1000000)⟩, ⟨areaIndex (2,3,8),false,(29639/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[181, 198, 178, 200, 8, 199, 11],⟨areaIndex (5,7,9),true,(153507/1000000)⟩⟩, .regular ⟨.polynomial 14,[196, 1, 184],⟨areaIndex (2,4,5),true,(71713/200000)⟩⟩,
   .regular ⟨.polynomial 15,[152, 142, 1],⟨areaIndex (3,5,7),false,(533863/1000000)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (1,2,5),true,(183567/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(128287/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[178, 200, 208, 9, 179, 0],⟨areaIndex (2,3,8),false,(592731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[153, 196, 11, 205, 119, 155],⟨areaIndex (4,5,7),false,(495497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 188, 194, 196, 207, 12],⟨areaIndex (2,5,8),true,(172577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 189, 195, 197, 196, 7],⟨areaIndex (5,8,9),true,(147637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[159, 8, 149, 199, 12, 5, 216],⟨areaIndex (1,2,7),true,(181207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[160, 1, 136, 199, 160],⟨areaIndex (3,8,9),false,(1093/2000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 189, 151, 198, 211, 3, 12],⟨areaIndex (2,5,7),true,(252891/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(252891/1000000)⟩, ⟨areaIndex (3,8,9),false,(1093/2000)⟩, ⟨areaIndex (1,2,7),true,(181207/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(147637/1000000)⟩, ⟨areaIndex (2,5,8),true,(172577/1000000)⟩, ⟨areaIndex (4,5,7),false,(495497/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(592731/1000000)⟩, ⟨areaIndex (2,3,4),false,(128287/200000)⟩, ⟨areaIndex (1,2,5),true,(183567/500000)⟩,
   ⟨areaIndex (3,5,7),false,(533863/1000000)⟩, ⟨areaIndex (2,4,5),true,(71713/200000)⟩, ⟨areaIndex (5,7,9),true,(153507/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 193, 194, 195, 14, 8, 2],⟨areaIndex (1,2,8),true,(133551/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 218, 212],⟨areaIndex (1,2,3),true,(367207/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 217, 209],⟨areaIndex (1,2,4),true,(226551/500000)⟩⟩, .regular ⟨.polynomial 26,[11, 213, 222, 215, 189],⟨areaIndex (2,5,9),true,(18509/125000)⟩⟩,
   .regular ⟨.polynomial 6,[216, 197, 4, 205, 13],⟨areaIndex (2,5,8),true,(86293/500000)⟩⟩, .regular ⟨.polynomial 28,[198, 215, 195, 217, 8, 216, 11],⟨areaIndex (5,7,9),true,(153523/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 0, 224, 212, 14, 158, 165],⟨areaIndex (1,7,9),true,(178193/1000000)⟩⟩, .regular ⟨.polynomial 29,[224, 0, 159],⟨areaIndex (1,3,9),true,(4637/12500)⟩⟩,
   .regular ⟨.polynomial 14,[215, 3, 203],⟨areaIndex (2,4,5),true,(179293/500000)⟩⟩, .regular ⟨.polynomial 15,[171, 161, 3],⟨areaIndex (3,5,7),false,(533847/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8],⟨areaIndex (1,2,5),true,(367207/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(320707/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(320707/500000)⟩, ⟨areaIndex (1,2,5),true,(367207/1000000)⟩, ⟨areaIndex (3,5,7),false,(533847/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(179293/500000)⟩, ⟨areaIndex (1,3,9),true,(4637/12500)⟩, ⟨areaIndex (1,7,9),true,(178193/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(153523/1000000)⟩, ⟨areaIndex (2,5,8),true,(86293/500000)⟩, ⟨areaIndex (2,5,9),true,(18509/125000)⟩,
   ⟨areaIndex (1,2,4),true,(226551/500000)⟩, ⟨areaIndex (1,2,3),true,(367207/1000000)⟩, ⟨areaIndex (1,2,8),true,(133551/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[197, 219, 227, 11, 198, 0],⟨areaIndex (2,3,8),false,(74089/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[172, 215, 13, 224, 138, 174],⟨areaIndex (4,5,7),false,(123867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 207, 213, 215, 226, 14],⟨areaIndex (2,5,8),true,(172591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[5, 208, 214, 216, 215, 9],⟨areaIndex (5,8,9),true,(36911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[178, 10, 168, 218, 14, 5, 235],⟨areaIndex (1,2,7),true,(45309/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[179, 1, 155, 218, 179],⟨areaIndex (3,8,9),false,(546493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[0, 208, 170, 217, 230, 3, 14],⟨areaIndex (2,5,7),true,(252911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 212, 213, 214, 16, 8, 2],⟨areaIndex (1,2,8),true,(66793/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 237, 231],⟨areaIndex (1,2,3),true,(91809/250000)⟩⟩, .regular ⟨.polynomial 23,[1, 236, 228],⟨areaIndex (1,2,4),true,(113293/250000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 232, 241, 234, 208],⟨areaIndex (2,5,9),true,(148081/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 223, 241, 0, 182],⟨areaIndex (1,5,9),true,(200717/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(200717/500000)⟩, ⟨areaIndex (2,5,9),true,(148081/1000000)⟩, ⟨areaIndex (1,2,4),true,(113293/250000)⟩,
   ⟨areaIndex (1,2,3),true,(91809/250000)⟩, ⟨areaIndex (1,2,8),true,(66793/250000)⟩, ⟨areaIndex (2,5,7),true,(252911/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(546493/1000000)⟩, ⟨areaIndex (1,2,7),true,(45309/250000)⟩, ⟨areaIndex (5,8,9),true,(36911/250000)⟩,
   ⟨areaIndex (2,5,8),true,(172591/1000000)⟩, ⟨areaIndex (4,5,7),false,(123867/250000)⟩, ⟨areaIndex (2,3,8),false,(74089/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 6,[236, 217, 5, 225, 14],⟨areaIndex (2,5,8),true,(34519/200000)⟩⟩, .regular ⟨.polynomial 28,[218, 235, 215, 237, 9, 236, 12],⟨areaIndex (5,7,9),true,(153529/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[244, 216, 2, 225, 18, 219, 188],⟨areaIndex (1,7,8),true,(178433/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 1, 245, 233, 16, 179, 186],⟨areaIndex (1,7,9),true,(5569/31250)⟩⟩,
   .regular ⟨.polynomial 33,[243, 1, 222],⟨areaIndex (1,4,7),true,(364433/1000000)⟩⟩, .regular ⟨.polynomial 14,[236, 4, 224],⟨areaIndex (2,4,5),true,(71719/200000)⟩⟩,
   .regular ⟨.polynomial 15,[192, 182, 4],⟨areaIndex (3,5,7),false,(533841/1000000)⟩⟩, .regular ⟨.polynomial 18,[10],⟨areaIndex (1,2,5),true,(91809/250000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(128281/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[192, 235, 14, 244, 158, 194],⟨areaIndex (4,5,7),false,(15483/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[3, 227, 233, 235, 234, 8],⟨areaIndex (5,8,9),true,(147647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[197, 9, 187, 237, 14, 3, 254],⟨areaIndex (1,2,7),true,(181247/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(181247/1000000)⟩, ⟨areaIndex (5,8,9),true,(147647/1000000)⟩, ⟨areaIndex (4,5,7),false,(15483/31250)⟩,
   ⟨areaIndex (2,3,4),false,(128281/200000)⟩, ⟨areaIndex (1,2,5),true,(91809/250000)⟩, ⟨areaIndex (3,5,7),false,(533841/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(71719/200000)⟩, ⟨areaIndex (1,4,7),true,(364433/1000000)⟩, ⟨areaIndex (1,7,9),true,(5569/31250)⟩,
   ⟨areaIndex (1,7,8),true,(178433/1000000)⟩, ⟨areaIndex (5,7,9),true,(153529/1000000)⟩, ⟨areaIndex (2,5,8),true,(34519/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[198, 1, 174, 237, 254, 12],⟨areaIndex (1,5,8),true,(46457/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[3, 230, 231, 232, 241, 6],⟨areaIndex (3,5,8),false,(12639/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(12639/40000)⟩, ⟨areaIndex (1,5,8),true,(46457/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(301363/1000000)⟩, ⟨areaIndex (0,5,8),true,(115363/1000000)⟩, ⟨areaIndex (1,2,3),true,(91809/250000)⟩,
   ⟨areaIndex (1,2,4),true,(113293/250000)⟩, ⟨areaIndex (1,2,7),true,(181247/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(364433/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(46457/250000)⟩,
   ⟨areaIndex (1,7,9),true,(5569/31250)⟩, ⟨areaIndex (2,3,4),true,(141499/500000)⟩, ⟨areaIndex (2,3,4),false,(128281/200000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),false,(12639/40000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (5,8,9),true,(147647/1000000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmppmStage0
