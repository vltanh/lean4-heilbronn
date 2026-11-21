module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26099/200000),(699413/1000000)), ((106957/1000000),(201211/500000)), ((246103/500000),(204899/250000)), ((60691/100000),(907/1000)), ((21391/200000),(14927/20000)), ((60691/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((431971/1000000),(204899/250000)), ((26099/200000),(586519/1000000)), ((49987/250000),(703249/1000000)), ((318753/1000000),(177681/200000)), ((813923/1000000),(1)), ((391493/1000000),(144771/200000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(86407977413/100000000000)⟩, ⟨areaIndex (2,3,5),false,(477112421/500000000)⟩, ⟨areaIndex (2,3,4),false,(857216657/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(893043/1000000)⟩, ⟨areaIndex (1,2,9),false,(103169460669/200000000000)⟩, ⟨areaIndex (1,2,4),false,(712639/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩, ⟨areaIndex (0,3,4),false,(32742001347/40000000000)⟩, ⟨areaIndex (0,2,4),false,(81003776323/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(391475287857/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(60691/100000)⟩, ⟨areaIndex (1,3,4),true,(35704413/125000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(36498932149/100000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(36290183831/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (86407977413/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (477112421/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (857216657/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,3,4) true (893043/1000000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.1
        have hb := (hbox 1).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (103169460669/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (712639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (646363573/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (32742001347/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (81003776323/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (391475287857/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60691/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (35704413/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (36498932149/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (36290183831/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 0 3 1 2 4 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 5 1 3 7 9

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 3 4 1 2 7 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .affine (1,2,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (1,2,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,3,4,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,3,5) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (1,2,4) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,3,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,3,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 0 1 3 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 1 2 3 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hbox hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 28, 22],⟨areaIndex (3,5,7),false,(30729/40000)⟩⟩, .regular ⟨.polynomial 1,[48, 35, 46, 40, 10],⟨areaIndex (1,2,5),true,(105229/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 26, 30, 27, 4],⟨areaIndex (2,5,7),true,(105561/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 13, 0, 19, 2],⟨areaIndex (2,5,8),true,(96793/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 46, 27, 50, 36, 48, 11],⟨areaIndex (1,2,8),true,(46891/500000)⟩⟩, .regular ⟨.polynomial 5,[19, 3, 36, 34, 38, 2, 5],⟨areaIndex (1,3,7),true,(97381/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 23, 26, 41, 37, 36, 10],⟨areaIndex (3,4,7),true,(59281/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 1, 35],⟨areaIndex (1,2,3),true,(283381/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 40, 31],⟨areaIndex (1,2,4),true,(139891/500000)⟩⟩, .regular ⟨.polynomial 9,[37, 33, 2],⟨areaIndex (2,3,4),true,(152281/500000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 6, 22],⟨areaIndex (2,4,5),true,(282793/1000000)⟩⟩, .regular ⟨.polynomial 11,[57],⟨areaIndex (0,3,4),false,(16371/20000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(16371/20000)⟩, ⟨areaIndex (2,4,5),true,(282793/1000000)⟩, ⟨areaIndex (2,3,4),true,(152281/500000)⟩,
   ⟨areaIndex (1,2,4),true,(139891/500000)⟩, ⟨areaIndex (1,2,3),true,(283381/1000000)⟩, ⟨areaIndex (3,4,7),true,(59281/500000)⟩,
   ⟨areaIndex (1,3,7),true,(97381/1000000)⟩, ⟨areaIndex (1,2,8),true,(46891/500000)⟩, ⟨areaIndex (2,5,8),true,(96793/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(105561/1000000)⟩, ⟨areaIndex (1,2,5),true,(105229/1000000)⟩, ⟨areaIndex (3,5,7),false,(30729/40000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.support 12 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [39, 18] ⟨areaIndex (1,3,8),true,(102719/1000000)⟩, .regular ⟨.polynomial 13,[5],⟨areaIndex (1,2,5),true,(283381/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 14,[44],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (2,3,4),false,(717207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[5, 35, 57, 59, 64, 9, 8],⟨areaIndex (1,2,8),true,(135851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[23, 41, 50, 0, 24, 1],⟨areaIndex (2,3,8),false,(307183/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[23, 39, 50, 56, 54, 9, 36],⟨areaIndex (3,4,7),true,(165871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[24, 40, 51, 57, 7, 47, 33],⟨areaIndex (3,7,8),true,(25657/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[24, 39, 53, 8, 66, 64, 62],⟨areaIndex (0,5,8),true,(112369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 2, 46, 50, 51, 11],⟨areaIndex (2,5,7),true,(6333/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 3, 47, 51, 8, 42],⟨areaIndex (3,5,7),false,(16493/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(16493/25000)⟩, ⟨areaIndex (2,5,7),true,(6333/50000)⟩, ⟨areaIndex (0,5,8),true,(112369/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25657/200000)⟩, ⟨areaIndex (3,4,7),true,(165871/1000000)⟩, ⟨areaIndex (2,3,8),false,(307183/500000)⟩,
   ⟨areaIndex (1,2,8),true,(135851/1000000)⟩, ⟨areaIndex (2,3,4),false,(717207/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(283381/1000000)⟩, ⟨areaIndex (1,3,8),true,(102719/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 40, 20, 51, 71, 70, 69],⟨areaIndex (0,1,8),true,(102439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 4, 46, 53, 72, 71, 0],⟨areaIndex (0,1,7),true,(53909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 36, 5, 42, 72, 71, 0],⟨areaIndex (0,1,8),true,(107557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 37, 6, 43, 19, 13, 64],⟨areaIndex (1,2,8),true,(78429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 38, 7, 44, 57, 5],⟨areaIndex (2,5,8),true,(115687/1000000)⟩⟩, .regular ⟨.polynomial 16,[71, 7, 45],⟨areaIndex (0,3,5),true,(298369/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 62, 53],⟨areaIndex (1,2,4),true,(171429/500000)⟩⟩, .regular ⟨.polynomial 18,[59, 55, 11],⟨areaIndex (2,3,4),true,(351871/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 53, 11],⟨areaIndex (2,3,8),true,(62857/200000)⟩⟩, .regular ⟨.polynomial 20,[56, 4, 45],⟨areaIndex (2,4,5),true,(301687/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 58, 62, 0, 17],⟨areaIndex (2,5,7),true,(12911/100000)⟩⟩, .regular ⟨.polynomial 21,[69, 49, 29, 50, 11],⟨areaIndex (1,3,9),true,(99283/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(99283/1000000)⟩, ⟨areaIndex (2,5,7),true,(12911/100000)⟩, ⟨areaIndex (2,4,5),true,(301687/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(62857/200000)⟩, ⟨areaIndex (2,3,4),true,(351871/1000000)⟩, ⟨areaIndex (1,2,4),true,(171429/500000)⟩,
   ⟨areaIndex (0,3,5),true,(298369/1000000)⟩, ⟨areaIndex (2,5,8),true,(115687/1000000)⟩, ⟨areaIndex (1,2,8),true,(78429/500000)⟩,
   ⟨areaIndex (0,1,8),true,(107557/1000000)⟩, ⟨areaIndex (0,1,7),true,(53909/500000)⟩, ⟨areaIndex (0,1,8),true,(102439/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[65, 53, 62, 55, 19],⟨areaIndex (3,5,9),true,(2041/20000)⟩⟩, .regular ⟨.polynomial 3,[66, 47, 2, 53, 13],⟨areaIndex (2,5,8),true,(1813/15625)⟩⟩,
   .regular ⟨.polynomial 23,[84, 61, 80, 7, 11, 6, 46],⟨areaIndex (1,3,8),true,(106917/1000000)⟩⟩, .regular ⟨.polynomial 5,[53, 25, 70, 68, 3, 4, 39],⟨areaIndex (1,3,7),true,(120029/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[77, 0, 68],⟨areaIndex (1,2,3),true,(306029/1000000)⟩⟩, .regular ⟨.polynomial 24,[2, 73, 59],⟨areaIndex (1,3,4),true,(292917/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 4, 54],⟨areaIndex (2,4,5),true,(18877/62500)⟩⟩, .support 12 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [10, 49] ⟨areaIndex (1,3,8),true,(115709/1000000)⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (1,2,5),true,(306029/1000000)⟩⟩, .regular ⟨.polynomial 15,[13],⟨areaIndex (2,4,5),false,(648129/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(43623/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,9, true⟩,[52, 70, 79, 19, 11, 73, 64],⟨areaIndex (3,8,9),true,(93819/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(93819/1000000)⟩, ⟨areaIndex (2,3,4),false,(43623/62500)⟩, ⟨areaIndex (2,4,5),false,(648129/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(306029/1000000)⟩, ⟨areaIndex (1,3,8),true,(115709/1000000)⟩, ⟨areaIndex (2,4,5),true,(18877/62500)⟩,
   ⟨areaIndex (1,3,4),true,(292917/1000000)⟩, ⟨areaIndex (1,2,3),true,(306029/1000000)⟩, ⟨areaIndex (1,3,7),true,(120029/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(106917/1000000)⟩, ⟨areaIndex (2,5,8),true,(1813/15625)⟩, ⟨areaIndex (3,5,9),true,(2041/20000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[52, 68, 79, 85, 6, 16, 65],⟨areaIndex (3,4,7),true,(175713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[53, 69, 80, 86, 5, 16, 1],⟨areaIndex (3,7,8),true,(17189/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[53, 68, 82, 6, 95, 20, 91],⟨areaIndex (0,5,8),true,(57193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 2, 75, 79, 80, 8],⟨areaIndex (2,5,7),true,(26543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 3, 76, 80, 37, 71],⟨areaIndex (3,5,7),false,(81613/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 4, 77, 81, 7, 37],⟨areaIndex (4,5,7),false,(64523/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 64, 4, 70, 83, 2],⟨areaIndex (2,5,8),true,(117757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 65, 66, 67, 72, 18, 69],⟨areaIndex (3,8,9),true,(9463/100000)⟩⟩,
   .regular ⟨.polynomial 16,[98, 5, 72],⟨areaIndex (0,3,5),true,(150193/500000)⟩⟩, .regular ⟨.polynomial 25,[13, 89, 75],⟨areaIndex (1,3,4),true,(301709/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[86, 82, 9],⟨areaIndex (2,3,4),true,(361713/1000000)⟩⟩, .regular ⟨.polynomial 19,[87, 80, 9],⟨areaIndex (2,3,8),true,(40439/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(40439/125000)⟩, ⟨areaIndex (2,3,4),true,(361713/1000000)⟩, ⟨areaIndex (1,3,4),true,(301709/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(150193/500000)⟩, ⟨areaIndex (3,8,9),true,(9463/100000)⟩, ⟨areaIndex (2,5,8),true,(117757/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(64523/125000)⟩, ⟨areaIndex (3,5,7),false,(81613/125000)⟩, ⟨areaIndex (2,5,7),true,(26543/200000)⟩,
   ⟨areaIndex (0,5,8),true,(57193/500000)⟩, ⟨areaIndex (3,7,8),true,(17189/125000)⟩, ⟨areaIndex (3,4,7),true,(175713/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[83, 5, 72],⟨areaIndex (2,4,5),true,(303757/1000000)⟩⟩, .regular ⟨.polynomial 2,[90, 85, 89, 0, 14],⟨areaIndex (2,5,7),true,(26589/200000)⟩⟩,
   .regular ⟨.polynomial 21,[96, 76, 22, 25, 9],⟨areaIndex (1,3,9),true,(105209/1000000)⟩⟩, .regular ⟨.polynomial 22,[92, 80, 89, 82, 16],⟨areaIndex (3,5,9),true,(52431/500000)⟩⟩,
   .regular ⟨.polynomial 3,[93, 74, 2, 80, 11],⟨areaIndex (2,5,8),true,(11779/100000)⟩⟩, .regular ⟨.polynomial 5,[79, 20, 96, 94, 2, 3, 65],⟨areaIndex (1,3,7),true,(123819/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[103, 0, 94],⟨areaIndex (1,2,3),true,(309819/1000000)⟩⟩, .regular ⟨.polynomial 10,[90, 2, 79],⟨areaIndex (2,4,5),true,(30379/100000)⟩⟩,
   .support 12 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [8, 74] ⟨areaIndex (1,3,8),true,(59553/500000)⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (1,2,5),true,(309819/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11],⟨areaIndex (2,4,5),false,(638287/1000000)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(69621/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(69621/100000)⟩, ⟨areaIndex (2,4,5),false,(638287/1000000)⟩, ⟨areaIndex (1,2,5),true,(309819/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(59553/500000)⟩, ⟨areaIndex (2,4,5),true,(30379/100000)⟩, ⟨areaIndex (1,2,3),true,(309819/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(123819/1000000)⟩, ⟨areaIndex (2,5,8),true,(11779/100000)⟩, ⟨areaIndex (3,5,9),true,(52431/500000)⟩,
   ⟨areaIndex (1,3,9),true,(105209/1000000)⟩, ⟨areaIndex (2,5,7),true,(26589/200000)⟩, ⟨areaIndex (2,4,5),true,(303757/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[76, 92, 103, 109, 14, 13, 89],⟨areaIndex (3,4,7),true,(2798/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[77, 93, 104, 110, 4, 13, 17],⟨areaIndex (3,7,8),true,(70153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[77, 92, 106, 5, 119, 17, 115],⟨areaIndex (0,5,8),true,(28649/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 99, 103, 104, 7],⟨areaIndex (2,5,7),true,(26657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 100, 104, 61, 95],⟨areaIndex (3,5,7),false,(652263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 101, 105, 6, 61],⟨areaIndex (4,5,7),false,(254319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 88, 4, 94, 107, 2],⟨areaIndex (2,5,8),true,(58977/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 89, 90, 91, 96, 15, 93],⟨areaIndex (3,8,9),true,(1487/15625)⟩⟩,
   .regular ⟨.polynomial 16,[122, 5, 96],⟨areaIndex (0,3,5),true,(75149/250000)⟩⟩, .regular ⟨.polynomial 25,[12, 113, 99],⟨areaIndex (1,3,4),true,(152553/500000)⟩⟩,
   .regular ⟨.polynomial 18,[110, 106, 9],⟨areaIndex (2,3,4),true,(22817/62500)⟩⟩, .regular ⟨.polynomial 19,[111, 104, 9],⟨areaIndex (2,3,8),true,(163153/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(163153/500000)⟩, ⟨areaIndex (2,3,4),true,(22817/62500)⟩, ⟨areaIndex (1,3,4),true,(152553/500000)⟩,
   ⟨areaIndex (0,3,5),true,(75149/250000)⟩, ⟨areaIndex (3,8,9),true,(1487/15625)⟩, ⟨areaIndex (2,5,8),true,(58977/500000)⟩,
   ⟨areaIndex (4,5,7),false,(254319/500000)⟩, ⟨areaIndex (3,5,7),false,(652263/1000000)⟩, ⟨areaIndex (2,5,7),true,(26657/200000)⟩,
   ⟨areaIndex (0,5,8),true,(28649/250000)⟩, ⟨areaIndex (3,7,8),true,(70153/500000)⟩, ⟨areaIndex (3,4,7),true,(2798/15625)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[107, 5, 96],⟨areaIndex (2,4,5),true,(151977/500000)⟩⟩, .regular ⟨.polynomial 2,[114, 109, 113, 0, 13],⟨areaIndex (2,5,7),true,(133307/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[120, 100, 20, 22, 9],⟨areaIndex (1,3,9),true,(106439/1000000)⟩⟩, .regular ⟨.polynomial 22,[116, 104, 113, 106, 15],⟨areaIndex (3,5,9),true,(105127/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[117, 98, 2, 104, 11],⟨areaIndex (2,5,8),true,(117957/1000000)⟩⟩, .regular ⟨.polynomial 5,[103, 19, 120, 118, 2, 3, 89],⟨areaIndex (1,3,7),true,(6223/50000)⟩⟩,
   .regular ⟨.polynomial 7,[127, 0, 118],⟨areaIndex (1,2,3),true,(15523/50000)⟩⟩, .regular ⟨.polynomial 10,[114, 2, 103],⟨areaIndex (2,4,5),true,(303957/1000000)⟩⟩,
   .support 12 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [8, 98] ⟨areaIndex (1,3,8),true,(24027/200000)⟩, .regular ⟨.polynomial 13,[2],⟨areaIndex (1,2,5),true,(15523/50000)⟩⟩,
   .regular ⟨.polynomial 15,[11],⟨areaIndex (2,4,5),false,(39683/62500)⟩⟩, .regular ⟨.polynomial 15,[3],⟨areaIndex (2,3,4),false,(696043/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(696043/1000000)⟩, ⟨areaIndex (2,4,5),false,(39683/62500)⟩, ⟨areaIndex (1,2,5),true,(15523/50000)⟩,
   ⟨areaIndex (1,3,8),true,(24027/200000)⟩, ⟨areaIndex (2,4,5),true,(303957/1000000)⟩, ⟨areaIndex (1,2,3),true,(15523/50000)⟩,
   ⟨areaIndex (1,3,7),true,(6223/50000)⟩, ⟨areaIndex (2,5,8),true,(117957/1000000)⟩, ⟨areaIndex (3,5,9),true,(105127/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(106439/1000000)⟩, ⟨areaIndex (2,5,7),true,(133307/1000000)⟩, ⟨areaIndex (2,4,5),true,(151977/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[100, 116, 127, 133, 14, 13, 113],⟨areaIndex (3,4,7),true,(18029/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[101, 117, 128, 134, 4, 13, 17],⟨areaIndex (3,7,8),true,(7067/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[101, 116, 130, 5, 143, 17, 139],⟨areaIndex (0,5,8),true,(57309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 123, 127, 128, 7],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 124, 128, 85, 119],⟨areaIndex (3,5,7),false,(326101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 125, 129, 6, 85],⟨areaIndex (4,5,7),false,(101229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 112, 4, 118, 131, 2],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 113, 114, 115, 120, 15, 117],⟨areaIndex (3,8,9),true,(23807/250000)⟩⟩,
   .regular ⟨.polynomial 16,[146, 5, 120],⟨areaIndex (0,3,5),true,(150309/500000)⟩⟩, .regular ⟨.polynomial 25,[12, 137, 123],⟨areaIndex (1,3,4),true,(61227/200000)⟩⟩,
   .regular ⟨.polynomial 18,[134, 130, 9],⟨areaIndex (2,3,4),true,(36629/100000)⟩⟩, .regular ⟨.polynomial 19,[135, 128, 9],⟨areaIndex (2,3,8),true,(16367/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(16367/50000)⟩, ⟨areaIndex (2,3,4),true,(36629/100000)⟩, ⟨areaIndex (1,3,4),true,(61227/200000)⟩,
   ⟨areaIndex (0,3,5),true,(150309/500000)⟩, ⟨areaIndex (3,8,9),true,(23807/250000)⟩, ⟨areaIndex (2,5,8),true,(117973/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(101229/200000)⟩, ⟨areaIndex (3,5,7),false,(326101/500000)⟩, ⟨areaIndex (2,5,7),true,(133339/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(57309/500000)⟩, ⟨areaIndex (3,7,8),true,(7067/50000)⟩, ⟨areaIndex (3,4,7),true,(18029/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[131, 5, 120],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩, .regular ⟨.polynomial 2,[138, 133, 137, 0, 13],⟨areaIndex (2,5,7),true,(133341/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[144, 124, 20, 22, 9],⟨areaIndex (1,3,9),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 22,[140, 128, 137, 130, 15],⟨areaIndex (3,5,9),true,(1643/15625)⟩⟩,
   .regular ⟨.polynomial 5,[126, 18, 143, 141, 1, 2, 112],⟨areaIndex (1,3,7),true,(124559/1000000)⟩⟩, .regular ⟨.polynomial 7,[150, 0, 141],⟨areaIndex (1,2,3),true,(310559/1000000)⟩⟩,
   .support 12 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [6, 120] ⟨areaIndex (1,3,8),true,(30129/250000)⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(310559/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9],⟨areaIndex (2,4,5),false,(63371/100000)⟩⟩, .regular ⟨.polynomial 15,[8],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[122, 138, 149, 155, 12, 11, 135],⟨areaIndex (3,4,7),true,(36139/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[123, 139, 150, 156, 4, 11, 15],⟨areaIndex (3,7,8),true,(141633/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(141633/1000000)⟩, ⟨areaIndex (3,4,7),true,(36139/200000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(63371/100000)⟩, ⟨areaIndex (1,2,5),true,(310559/1000000)⟩, ⟨areaIndex (1,3,8),true,(30129/250000)⟩,
   ⟨areaIndex (1,2,3),true,(310559/1000000)⟩, ⟨areaIndex (1,3,7),true,(124559/1000000)⟩, ⟨areaIndex (3,5,9),true,(1643/15625)⟩,
   ⟨areaIndex (1,3,9),true,(106603/1000000)⟩, ⟨areaIndex (2,5,7),true,(133341/1000000)⟩, ⟨areaIndex (2,4,5),true,(303973/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[123, 138, 152, 5, 165, 15, 161],⟨areaIndex (0,5,8),true,(5731/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 145, 149, 150, 12],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 146, 150, 107, 141],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 147, 151, 6, 107],⟨areaIndex (4,5,7),false,(2021/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 134, 4, 140, 153, 2],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 135, 136, 137, 142, 13, 139],⟨areaIndex (3,8,9),true,(23809/250000)⟩⟩,
   .regular ⟨.polynomial 16,[168, 5, 142],⟨areaIndex (0,3,5),true,(15031/50000)⟩⟩, .regular ⟨.polynomial 25,[12, 159, 145],⟨areaIndex (1,3,4),true,(76629/250000)⟩⟩,
   .regular ⟨.polynomial 18,[156, 152, 9],⟨areaIndex (2,3,4),true,(73339/200000)⟩⟩, .regular ⟨.polynomial 19,[157, 150, 9],⟨areaIndex (2,3,8),true,(327633/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[153, 5, 142],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩, .regular ⟨.polynomial 21,[165, 145, 18, 19, 8],⟨areaIndex (1,3,9),true,(1666/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(1666/15625)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩, ⟨areaIndex (2,3,8),true,(327633/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(73339/200000)⟩, ⟨areaIndex (1,3,4),true,(76629/250000)⟩, ⟨areaIndex (0,3,5),true,(15031/50000)⟩,
   ⟨areaIndex (3,8,9),true,(23809/250000)⟩, ⟨areaIndex (2,5,8),true,(4719/40000)⟩, ⟨areaIndex (4,5,7),false,(2021/4000)⟩,
   ⟨areaIndex (3,5,7),false,(163049/250000)⟩, ⟨areaIndex (2,5,7),true,(4167/31250)⟩, ⟨areaIndex (0,5,8),true,(5731/50000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[161, 149, 158, 151, 14],⟨areaIndex (3,5,9),true,(21031/200000)⟩⟩, .regular ⟨.polynomial 5,[147, 17, 164, 162, 1, 11, 133],⟨areaIndex (1,3,7),true,(124573/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[171, 0, 162],⟨areaIndex (1,2,3),true,(310573/1000000)⟩⟩, .support 12 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [5, 141] ⟨areaIndex (1,3,8),true,(7539/62500)⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(310573/1000000)⟩⟩, .regular ⟨.polynomial 15,[8],⟨areaIndex (2,4,5),false,(126661/200000)⟩⟩,
   .regular ⟨.polynomial 15,[7],⟨areaIndex (2,3,4),false,(27841/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[143, 159, 170, 176, 11, 10, 156],⟨areaIndex (3,4,7),true,(180837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[144, 160, 171, 177, 4, 10, 14],⟨areaIndex (3,7,8),true,(141711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[144, 159, 173, 5, 186, 14, 182],⟨areaIndex (0,5,8),true,(114621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[3, 2, 166, 170, 171, 11],⟨areaIndex (2,5,7),true,(26669/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[4, 3, 167, 171, 128, 162],⟨areaIndex (3,5,7),false,(130439/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(130439/200000)⟩, ⟨areaIndex (2,5,7),true,(26669/200000)⟩, ⟨areaIndex (0,5,8),true,(114621/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(141711/1000000)⟩, ⟨areaIndex (3,4,7),true,(180837/1000000)⟩, ⟨areaIndex (2,3,4),false,(27841/40000)⟩,
   ⟨areaIndex (2,4,5),false,(126661/200000)⟩, ⟨areaIndex (1,2,5),true,(310573/1000000)⟩, ⟨areaIndex (1,3,8),true,(7539/62500)⟩,
   ⟨areaIndex (1,2,3),true,(310573/1000000)⟩, ⟨areaIndex (1,3,7),true,(124573/1000000)⟩, ⟨areaIndex (3,5,9),true,(21031/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 4, 168, 172, 6, 128],⟨areaIndex (4,5,7),false,(504953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 155, 156, 157, 162, 12, 159],⟨areaIndex (3,8,9),true,(47619/500000)⟩⟩,
   .regular ⟨.polynomial 16,[188, 4, 162],⟨areaIndex (0,3,5),true,(300621/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 179, 165],⟨areaIndex (1,3,4),true,(4791/15625)⟩⟩,
   .regular ⟨.polynomial 18,[176, 172, 8],⟨areaIndex (2,3,4),true,(366837/1000000)⟩⟩, .regular ⟨.polynomial 19,[177, 170, 8],⟨areaIndex (2,3,8),true,(327711/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[184, 164, 16, 17, 6],⟨areaIndex (1,3,9),true,(106627/1000000)⟩⟩, .regular ⟨.polynomial 5,[165, 14, 182, 180, 0, 8, 151],⟨areaIndex (1,3,7),true,(4983/40000)⟩⟩,
   .regular ⟨.polynomial 7,[189, 0, 180],⟨areaIndex (1,2,3),true,(12423/40000)⟩⟩, .support 12 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [3, 159] ⟨areaIndex (1,3,8),true,(30163/250000)⟩,
   .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(12423/40000)⟩⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (2,4,5),false,(633163/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(633163/1000000)⟩, ⟨areaIndex (1,2,5),true,(12423/40000)⟩, ⟨areaIndex (1,3,8),true,(30163/250000)⟩,
   ⟨areaIndex (1,2,3),true,(12423/40000)⟩, ⟨areaIndex (1,3,7),true,(4983/40000)⟩, ⟨areaIndex (1,3,9),true,(106627/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(327711/1000000)⟩, ⟨areaIndex (2,3,4),true,(366837/1000000)⟩, ⟨areaIndex (1,3,4),true,(4791/15625)⟩,
   ⟨areaIndex (0,3,5),true,(300621/1000000)⟩, ⟨areaIndex (3,8,9),true,(47619/500000)⟩, ⟨areaIndex (4,5,7),false,(504953/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[160, 176, 187, 193, 8, 7, 173],⟨areaIndex (3,4,7),true,(90441/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[161, 177, 188, 194, 3, 7, 11],⟨areaIndex (3,7,8),true,(141731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 1, 182, 186, 2, 142],⟨areaIndex (4,5,7),false,(504849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 169, 170, 171, 176, 26, 173],⟨areaIndex (3,8,9),true,(95239/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 192, 178],⟨areaIndex (1,3,4),true,(76663/250000)⟩⟩, .regular ⟨.polynomial 18,[189, 185, 4],⟨areaIndex (2,3,4),true,(183441/500000)⟩⟩,
   .regular ⟨.polynomial 19,[190, 183, 4],⟨areaIndex (2,3,8),true,(327731/1000000)⟩⟩, .regular ⟨.polynomial 21,[197, 177, 11, 30, 19],⟨areaIndex (1,3,9),true,(26657/250000)⟩⟩,
   .regular ⟨.polynomial 5,[178, 9, 195, 193, 0, 21, 164],⟨areaIndex (1,3,7),true,(3893/31250)⟩⟩, .regular ⟨.polynomial 7,[202, 0, 193],⟨areaIndex (1,2,3),true,(19411/62500)⟩⟩,
   .support 12 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [3, 172] ⟨areaIndex (1,3,8),true,(6033/50000)⟩, .regular ⟨.polynomial 13,[1],⟨areaIndex (1,2,5),true,(19411/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(19411/62500)⟩, ⟨areaIndex (1,3,8),true,(6033/50000)⟩, ⟨areaIndex (1,2,3),true,(19411/62500)⟩,
   ⟨areaIndex (1,3,7),true,(3893/31250)⟩, ⟨areaIndex (1,3,9),true,(26657/250000)⟩, ⟨areaIndex (2,3,8),true,(327731/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(183441/500000)⟩, ⟨areaIndex (1,3,4),true,(76663/250000)⟩, ⟨areaIndex (3,8,9),true,(95239/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(504849/1000000)⟩, ⟨areaIndex (3,7,8),true,(141731/1000000)⟩, ⟨areaIndex (3,4,7),true,(90441/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[172, 188, 199, 205, 7, 6, 185],⟨areaIndex (3,4,7),true,(36179/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[173, 189, 200, 206, 2, 6, 9],⟨areaIndex (3,7,8),true,(141737/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 202, 188],⟨areaIndex (1,3,4),true,(15333/50000)⟩⟩, .regular ⟨.polynomial 18,[199, 195, 2],⟨areaIndex (2,3,4),true,(73379/200000)⟩⟩,
   .regular ⟨.polynomial 19,[200, 193, 2],⟨areaIndex (2,3,8),true,(327737/1000000)⟩⟩, .support 12 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [0, 179] ⟨areaIndex (1,3,8),true,(60331/500000)⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[178, 194, 205, 211, 3, 2, 191],⟨areaIndex (3,4,7),true,(180899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[179, 195, 206, 212, 1, 2, 15],⟨areaIndex (3,7,8),true,(70869/500000)⟩⟩,
   .regular ⟨.polynomial 18,[204, 200, 1],⟨areaIndex (2,3,4),true,(366899/1000000)⟩⟩, .regular ⟨.polynomial 19,[205, 198, 1],⟨areaIndex (2,3,8),true,(163869/500000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 188, 212, 199, 10, 2, 163],⟨areaIndex (1,7,8),true,(142609/1000000)⟩⟩, .regular ⟨.polynomial 27,[211, 0, 190],⟨areaIndex (1,4,7),true,(328609/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(328609/1000000)⟩, ⟨areaIndex (1,7,8),true,(142609/1000000)⟩, ⟨areaIndex (2,3,8),true,(163869/500000)⟩,
   ⟨areaIndex (2,3,4),true,(366899/1000000)⟩, ⟨areaIndex (3,7,8),true,(70869/500000)⟩, ⟨areaIndex (3,4,7),true,(180899/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(60331/500000)⟩, ⟨areaIndex (2,3,8),true,(327737/1000000)⟩, ⟨areaIndex (2,3,4),true,(73379/200000)⟩,
   ⟨areaIndex (1,3,4),true,(15333/50000)⟩, ⟨areaIndex (3,7,8),true,(141737/1000000)⟩, ⟨areaIndex (3,4,7),true,(36179/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(300621/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(3893/31250)⟩, ⟨areaIndex (1,4,7),true,(328609/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(366899/1000000)⟩, ⟨areaIndex (2,3,8),true,(163869/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩]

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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmpStage1
