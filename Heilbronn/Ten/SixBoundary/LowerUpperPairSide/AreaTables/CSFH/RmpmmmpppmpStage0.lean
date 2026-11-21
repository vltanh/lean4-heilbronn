module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(699413/1000000)), ((21139/200000),(201211/500000)), ((464403/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(792809/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((52501/125000),(881851/1000000)), ((119863/1000000),(652827/1000000)), ((39739/200000),(148247/200000)), ((77367/250000),(444261/500000)), ((71/100),(1)), ((119863/1000000),(366681/500000))]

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
  [⟨areaIndex (2,5,9),false,(438086256443/500000000000)⟩, ⟨areaIndex (2,3,5),false,(956810521/1000000000)⟩, ⟨areaIndex (2,3,4),false,(215236289/250000000)⟩,
   ⟨areaIndex (1,2,9),false,(142250593821/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,4),false,(3402097661/3906250000)⟩, ⟨areaIndex (0,1,3),false,(391475287857/500000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (438086256443/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956810521/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (215236289/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (142250593821/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (3402097661/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation4 : Relation := .six 1 9 2 3 4 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 3 1 4 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 2 5 1 3 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (1,2,3,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,3,4,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (1,2,4) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,3,4) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,3,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,4,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 1 3 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation24 : Relation := .fan (1,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 1 2 3 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hbox hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 27, 21],⟨areaIndex (3,5,7),false,(770811/1000000)⟩⟩, .regular ⟨.polynomial 1,[48, 37, 46, 42, 9],⟨areaIndex (1,2,5),true,(13141/125000)⟩⟩,
   .regular ⟨.polynomial 2,[30, 25, 29, 26, 4],⟨areaIndex (2,5,7),true,(6569/62500)⟩⟩, .regular ⟨.polynomial 3,[31, 12, 0, 18, 2],⟨areaIndex (2,5,8),true,(96413/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 34, 27, 38, 31, 35, 7],⟨areaIndex (3,4,7),true,(53201/500000)⟩⟩, .regular ⟨.polynomial 5,[38, 30, 35, 34, 36, 32, 10],⟨areaIndex (4,7,9),true,(56081/500000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 4, 36, 34, 40, 3, 6],⟨areaIndex (1,3,7),true,(47989/500000)⟩⟩, .regular ⟨.polynomial 7,[46, 0, 34],⟨areaIndex (1,2,3),true,(140989/500000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 31, 3],⟨areaIndex (2,3,4),true,(146201/500000)⟩⟩, .regular ⟨.polynomial 9,[31, 5, 20],⟨areaIndex (2,4,5),true,(282413/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 29, 4],⟨areaIndex (2,4,9),true,(149081/500000)⟩⟩, .regular ⟨.polynomial 11,[0],⟨areaIndex (2,4,5),false,(350919/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(350919/500000)⟩, ⟨areaIndex (2,4,9),true,(149081/500000)⟩, ⟨areaIndex (2,4,5),true,(282413/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(146201/500000)⟩, ⟨areaIndex (1,2,3),true,(140989/500000)⟩, ⟨areaIndex (1,3,7),true,(47989/500000)⟩,
   ⟨areaIndex (4,7,9),true,(56081/500000)⟩, ⟨areaIndex (3,4,7),true,(53201/500000)⟩, ⟨areaIndex (2,5,8),true,(96413/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6569/62500)⟩, ⟨areaIndex (1,2,5),true,(13141/125000)⟩, ⟨areaIndex (3,5,7),false,(770811/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[4],⟨areaIndex (1,2,5),true,(140989/500000)⟩⟩, .regular ⟨.polynomial 13,[31],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 13,[42],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 14,[5],⟨areaIndex (2,3,4),false,(717587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[22, 33, 58, 60, 63, 8, 56],⟨areaIndex (1,2,8),true,(135079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[21, 39, 49, 0, 22, 1],⟨areaIndex (2,3,8),false,(157187/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[21, 37, 48, 57, 55, 9, 34],⟨areaIndex (3,4,7),true,(155991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[22, 38, 49, 58, 54, 45, 31],⟨areaIndex (3,7,8),true,(617/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 1, 43, 47, 48, 10],⟨areaIndex (2,5,7),true,(7909/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 2, 44, 48, 7, 39],⟨areaIndex (3,5,7),false,(659851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 3, 45, 49, 10, 7],⟨areaIndex (4,5,7),false,(559579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 38, 19, 49, 70, 69, 68],⟨areaIndex (0,1,8),true,(50659/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(50659/500000)⟩, ⟨areaIndex (4,5,7),false,(559579/1000000)⟩, ⟨areaIndex (3,5,7),false,(659851/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7909/62500)⟩, ⟨areaIndex (3,7,8),true,(617/5000)⟩, ⟨areaIndex (3,4,7),true,(155991/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(157187/250000)⟩, ⟨areaIndex (1,2,8),true,(135079/1000000)⟩, ⟨areaIndex (2,3,4),false,(717587/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(140989/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 4, 44, 51, 71, 70, 0],⟨areaIndex (0,1,7),true,(26451/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 34, 5, 40, 71, 70, 0],⟨areaIndex (0,1,8),true,(105833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 35, 6, 41, 54, 5],⟨areaIndex (2,5,8),true,(1807/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 36, 37, 38, 67, 14, 66],⟨areaIndex (1,2,8),true,(155319/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 60, 50],⟨areaIndex (1,2,4),true,(341319/1000000)⟩⟩, .regular ⟨.polynomial 16,[56, 52, 10],⟨areaIndex (2,3,4),true,(341991/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[57, 50, 10],⟨areaIndex (2,3,8),true,(1547/5000)⟩⟩, .regular ⟨.polynomial 18,[53, 4, 42],⟨areaIndex (2,4,5),true,(18853/62500)⟩⟩,
   .regular ⟨.polynomial 2,[60, 55, 59, 0, 16],⟨areaIndex (2,5,7),true,(32259/250000)⟩⟩, .regular ⟨.polynomial 19,[69, 46, 26, 47, 11],⟨areaIndex (1,3,9),true,(49473/500000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 50, 59, 52, 18],⟨areaIndex (3,5,9),true,(20399/200000)⟩⟩, .regular ⟨.polynomial 3,[63, 44, 2, 50, 13],⟨areaIndex (2,5,8),true,(115999/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(115999/1000000)⟩, ⟨areaIndex (3,5,9),true,(20399/200000)⟩, ⟨areaIndex (1,3,9),true,(49473/500000)⟩,
   ⟨areaIndex (2,5,7),true,(32259/250000)⟩, ⟨areaIndex (2,4,5),true,(18853/62500)⟩, ⟨areaIndex (2,3,8),true,(1547/5000)⟩,
   ⟨areaIndex (2,3,4),true,(341991/1000000)⟩, ⟨areaIndex (1,2,4),true,(341319/1000000)⟩, ⟨areaIndex (1,2,8),true,(155319/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1807/15625)⟩, ⟨areaIndex (0,1,8),true,(105833/1000000)⟩, ⟨areaIndex (0,1,7),true,(26451/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[82, 58, 80, 7, 10, 6, 43],⟨areaIndex (1,3,8),true,(9629/100000)⟩⟩, .regular ⟨.polynomial 6,[50, 24, 67, 65, 3, 4, 37],⟨areaIndex (1,3,7),true,(23633/200000)⟩⟩,
   .regular ⟨.polynomial 7,[77, 0, 65],⟨areaIndex (1,2,3),true,(60833/200000)⟩⟩, .regular ⟨.polynomial 22,[2, 71, 56],⟨areaIndex (1,3,4),true,(28229/100000)⟩⟩,
   .regular ⟨.polynomial 9,[62, 4, 51],⟨areaIndex (2,4,5),true,(301999/1000000)⟩⟩, .support 23 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [10, 46] ⟨areaIndex (1,3,8),true,(6219/62500)⟩,
   .regular ⟨.polynomial 12,[3],⟨areaIndex (1,2,5),true,(60833/200000)⟩⟩, .regular ⟨.polynomial 14,[13],⟨areaIndex (2,4,5),false,(658009/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,3,4),false,(698001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[49, 67, 77, 17, 50, 0],⟨areaIndex (2,3,8),false,(613857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,9, true⟩,[50, 68, 78, 18, 12, 71, 62],⟨areaIndex (3,8,9),true,(5857/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[50, 66, 77, 86, 7, 17, 63],⟨areaIndex (3,4,7),true,(82317/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(82317/500000)⟩, ⟨areaIndex (3,8,9),true,(5857/62500)⟩, ⟨areaIndex (2,3,8),false,(613857/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(698001/1000000)⟩, ⟨areaIndex (2,4,5),false,(658009/1000000)⟩, ⟨areaIndex (1,2,5),true,(60833/200000)⟩,
   ⟨areaIndex (1,3,8),true,(6219/62500)⟩, ⟨areaIndex (2,4,5),true,(301999/1000000)⟩, ⟨areaIndex (1,3,4),true,(28229/100000)⟩,
   ⟨areaIndex (1,2,3),true,(60833/200000)⟩, ⟨areaIndex (1,3,7),true,(23633/200000)⟩, ⟨areaIndex (1,3,8),true,(9629/100000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[51, 67, 78, 87, 6, 17, 1],⟨areaIndex (3,7,8),true,(129911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 1, 72, 76, 77, 8],⟨areaIndex (2,5,7),true,(4147/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 2, 73, 77, 36, 68],⟨areaIndex (3,5,7),false,(163229/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[6, 3, 74, 78, 7, 36],⟨areaIndex (4,5,7),false,(523437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 3, 72, 79, 99, 98, 26],⟨areaIndex (0,1,7),true,(106799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 62, 4, 68, 99, 98, 0],⟨areaIndex (0,1,8),true,(106111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 63, 5, 69, 82, 4],⟨areaIndex (2,5,8),true,(58877/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 64, 65, 66, 26, 12, 94],⟨areaIndex (1,2,8),true,(174637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 65, 66, 67, 72, 21, 69],⟨areaIndex (3,8,9),true,(47299/500000)⟩⟩, .regular ⟨.polynomial 15,[1, 89, 79],⟨areaIndex (1,2,4),true,(360637/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[85, 81, 10],⟨areaIndex (2,3,4),true,(175317/500000)⟩⟩, .regular ⟨.polynomial 17,[86, 79, 10],⟨areaIndex (2,3,8),true,(315911/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(315911/1000000)⟩, ⟨areaIndex (2,3,4),true,(175317/500000)⟩, ⟨areaIndex (1,2,4),true,(360637/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47299/500000)⟩, ⟨areaIndex (1,2,8),true,(174637/1000000)⟩, ⟨areaIndex (2,5,8),true,(58877/500000)⟩,
   ⟨areaIndex (0,1,8),true,(106111/1000000)⟩, ⟨areaIndex (0,1,7),true,(106799/1000000)⟩, ⟨areaIndex (4,5,7),false,(523437/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(163229/250000)⟩, ⟨areaIndex (2,5,7),true,(4147/31250)⟩, ⟨areaIndex (3,7,8),true,(129911/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[82, 5, 71],⟨areaIndex (2,4,5),true,(151877/500000)⟩⟩, .regular ⟨.polynomial 2,[89, 84, 88, 0, 16],⟨areaIndex (2,5,7),true,(66469/500000)⟩⟩,
   .regular ⟨.polynomial 19,[98, 75, 24, 27, 11],⟨areaIndex (1,3,9),true,(20957/200000)⟩⟩, .regular ⟨.polynomial 20,[91, 79, 88, 81, 18],⟨areaIndex (3,5,9),true,(52429/500000)⟩⟩,
   .regular ⟨.polynomial 3,[92, 73, 2, 79, 13],⟨areaIndex (2,5,8),true,(117787/1000000)⟩⟩, .regular ⟨.polynomial 21,[111, 87, 109, 7, 11, 6, 72],⟨areaIndex (1,3,8),true,(19903/200000)⟩⟩,
   .regular ⟨.polynomial 6,[79, 23, 96, 94, 3, 4, 66],⟨areaIndex (1,3,7),true,(121847/1000000)⟩⟩, .regular ⟨.polynomial 7,[106, 0, 94],⟨areaIndex (1,2,3),true,(307847/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 100, 85],⟨areaIndex (1,3,4),true,(57103/200000)⟩⟩, .regular ⟨.polynomial 9,[91, 4, 80],⟨areaIndex (2,4,5),true,(303787/1000000)⟩⟩,
   .support 23 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [10, 75] ⟨areaIndex (1,3,8),true,(101597/1000000)⟩, .regular ⟨.polynomial 12,[3],⟨areaIndex (1,2,5),true,(307847/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(307847/1000000)⟩, ⟨areaIndex (1,3,8),true,(101597/1000000)⟩, ⟨areaIndex (2,4,5),true,(303787/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(57103/200000)⟩, ⟨areaIndex (1,2,3),true,(307847/1000000)⟩, ⟨areaIndex (1,3,7),true,(121847/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(19903/200000)⟩, ⟨areaIndex (2,5,8),true,(117787/1000000)⟩, ⟨areaIndex (3,5,9),true,(52429/500000)⟩,
   ⟨areaIndex (1,3,9),true,(20957/200000)⟩, ⟨areaIndex (2,5,7),true,(66469/500000)⟩, ⟨areaIndex (2,4,5),true,(151877/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[13],⟨areaIndex (2,4,5),false,(324683/500000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (2,3,4),false,(696213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[77, 93, 104, 113, 5, 15, 90],⟨areaIndex (3,4,7),true,(83287/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[78, 94, 105, 114, 4, 15, 18],⟨areaIndex (3,7,8),true,(65957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 1, 99, 103, 104, 6],⟨areaIndex (2,5,7),true,(33321/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 2, 100, 104, 63, 95],⟨areaIndex (3,5,7),false,(81533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 3, 101, 105, 5, 63],⟨areaIndex (4,5,7),false,(258379/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 88, 3, 94, 107, 2],⟨areaIndex (2,5,8),true,(58977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 89, 90, 91, 96, 16, 93],⟨areaIndex (3,8,9),true,(47567/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 113, 98],⟨areaIndex (1,3,4),true,(287597/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[109, 105, 7],⟨areaIndex (2,3,4),true,(176287/500000)⟩⟩, .regular ⟨.polynomial 17,[110, 103, 7],⟨areaIndex (2,3,8),true,(158957/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(158957/500000)⟩, ⟨areaIndex (2,3,4),true,(176287/500000)⟩, ⟨areaIndex (1,3,4),true,(287597/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47567/500000)⟩, ⟨areaIndex (2,5,8),true,(58977/500000)⟩, ⟨areaIndex (4,5,7),false,(258379/500000)⟩,
   ⟨areaIndex (3,5,7),false,(81533/125000)⟩, ⟨areaIndex (2,5,7),true,(33321/250000)⟩, ⟨areaIndex (3,7,8),true,(65957/500000)⟩,
   ⟨areaIndex (3,4,7),true,(83287/500000)⟩, ⟨areaIndex (2,3,4),false,(696213/1000000)⟩, ⟨areaIndex (2,4,5),false,(324683/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[106, 4, 95],⟨areaIndex (2,4,5),true,(151977/500000)⟩⟩, .regular ⟨.polynomial 2,[113, 108, 112, 0, 11],⟨areaIndex (2,5,7),true,(66653/500000)⟩⟩,
   .regular ⟨.polynomial 19,[122, 99, 19, 22, 8],⟨areaIndex (1,3,9),true,(53/500)⟩⟩, .regular ⟨.polynomial 20,[115, 103, 112, 105, 13],⟨areaIndex (3,5,9),true,(105127/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[116, 97, 2, 103, 10],⟨areaIndex (2,5,8),true,(117957/1000000)⟩⟩, .regular ⟨.polynomial 6,[102, 17, 119, 117, 2, 3, 89],⟨areaIndex (1,3,7),true,(61233/500000)⟩⟩,
   .regular ⟨.polynomial 7,[129, 0, 117],⟨areaIndex (1,2,3),true,(154233/500000)⟩⟩, .regular ⟨.polynomial 9,[113, 2, 102],⟨areaIndex (2,4,5),true,(303957/1000000)⟩⟩,
   .support 23 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [8, 97] ⟨areaIndex (1,3,8),true,(51121/500000)⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (1,2,5),true,(154233/500000)⟩⟩,
   .regular ⟨.polynomial 14,[11],⟨areaIndex (2,4,5),false,(323713/500000)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (2,3,4),false,(696043/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(696043/1000000)⟩, ⟨areaIndex (2,4,5),false,(323713/500000)⟩, ⟨areaIndex (1,2,5),true,(154233/500000)⟩,
   ⟨areaIndex (1,3,8),true,(51121/500000)⟩, ⟨areaIndex (2,4,5),true,(303957/1000000)⟩, ⟨areaIndex (1,2,3),true,(154233/500000)⟩,
   ⟨areaIndex (1,3,7),true,(61233/500000)⟩, ⟨areaIndex (2,5,8),true,(117957/1000000)⟩, ⟨areaIndex (3,5,9),true,(105127/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(53/500)⟩, ⟨areaIndex (2,5,7),true,(66653/500000)⟩, ⟨areaIndex (2,4,5),true,(151977/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[99, 115, 126, 135, 14, 13, 112],⟨areaIndex (3,4,7),true,(167231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[100, 116, 127, 136, 4, 13, 16],⟨areaIndex (3,7,8),true,(132707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 1, 121, 125, 126, 6],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 2, 122, 126, 85, 117],⟨areaIndex (3,5,7),false,(326101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 3, 123, 127, 5, 85],⟨areaIndex (4,5,7),false,(64413/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 110, 3, 116, 129, 2],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 111, 112, 113, 118, 14, 115],⟨areaIndex (3,8,9),true,(23797/250000)⟩⟩, .regular ⟨.polynomial 24,[10, 135, 120],⟨areaIndex (1,3,4),true,(144121/500000)⟩⟩,
   .regular ⟨.polynomial 16,[131, 127, 7],⟨areaIndex (2,3,4),true,(353231/1000000)⟩⟩, .regular ⟨.polynomial 17,[132, 125, 7],⟨areaIndex (2,3,8),true,(318707/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[128, 4, 117],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩, .regular ⟨.polynomial 2,[135, 130, 134, 0, 11],⟨areaIndex (2,5,7),true,(133341/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(133341/1000000)⟩, ⟨areaIndex (2,4,5),true,(303973/1000000)⟩, ⟨areaIndex (2,3,8),true,(318707/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(353231/1000000)⟩, ⟨areaIndex (1,3,4),true,(144121/500000)⟩, ⟨areaIndex (3,8,9),true,(23797/250000)⟩,
   ⟨areaIndex (2,5,8),true,(117973/1000000)⟩, ⟨areaIndex (4,5,7),false,(64413/125000)⟩, ⟨areaIndex (3,5,7),false,(326101/500000)⟩,
   ⟨areaIndex (2,5,7),true,(133339/1000000)⟩, ⟨areaIndex (3,7,8),true,(132707/1000000)⟩, ⟨areaIndex (3,4,7),true,(167231/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[144, 121, 18, 20, 8],⟨areaIndex (1,3,9),true,(1327/12500)⟩⟩, .regular ⟨.polynomial 20,[137, 125, 134, 127, 13],⟨areaIndex (3,5,9),true,(1643/15625)⟩⟩,
   .regular ⟨.polynomial 6,[123, 16, 140, 138, 1, 2, 110],⟨areaIndex (1,3,7),true,(122561/1000000)⟩⟩, .regular ⟨.polynomial 7,[150, 0, 138],⟨areaIndex (1,2,3),true,(308561/1000000)⟩⟩,
   .support 23 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [6, 117] ⟨areaIndex (1,3,8),true,(102497/1000000)⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(308561/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9],⟨areaIndex (2,4,5),false,(646769/1000000)⟩⟩, .regular ⟨.polynomial 14,[8],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[119, 135, 146, 155, 12, 11, 132],⟨areaIndex (3,4,7),true,(41861/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[120, 136, 147, 156, 4, 11, 14],⟨areaIndex (3,7,8),true,(26583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 1, 141, 145, 146, 11],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 2, 142, 146, 105, 137],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(163049/250000)⟩, ⟨areaIndex (2,5,7),true,(4167/31250)⟩, ⟨areaIndex (3,7,8),true,(26583/200000)⟩,
   ⟨areaIndex (3,4,7),true,(41861/250000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩, ⟨areaIndex (2,4,5),false,(646769/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(308561/1000000)⟩, ⟨areaIndex (1,3,8),true,(102497/1000000)⟩, ⟨areaIndex (1,2,3),true,(308561/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(122561/1000000)⟩, ⟨areaIndex (3,5,9),true,(1643/15625)⟩, ⟨areaIndex (1,3,9),true,(1327/12500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 3, 143, 147, 5, 105],⟨areaIndex (4,5,7),false,(514819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 130, 3, 136, 149, 2],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 131, 132, 133, 138, 12, 135],⟨areaIndex (3,8,9),true,(19039/200000)⟩⟩, .regular ⟨.polynomial 24,[10, 155, 140],⟨areaIndex (1,3,4),true,(288497/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[151, 147, 7],⟨areaIndex (2,3,4),true,(88361/250000)⟩⟩, .regular ⟨.polynomial 17,[152, 145, 7],⟨areaIndex (2,3,8),true,(63783/200000)⟩⟩,
   .regular ⟨.polynomial 18,[148, 4, 137],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩, .regular ⟨.polynomial 19,[163, 140, 16, 17, 7],⟨areaIndex (1,3,9),true,(106181/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[156, 144, 153, 146, 12],⟨areaIndex (3,5,9),true,(21031/200000)⟩⟩, .regular ⟨.polynomial 6,[142, 15, 159, 157, 1, 10, 129],⟨areaIndex (1,3,7),true,(61287/500000)⟩⟩,
   .regular ⟨.polynomial 7,[169, 0, 157],⟨areaIndex (1,2,3),true,(154287/500000)⟩⟩, .support 23 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [5, 136] ⟨areaIndex (1,3,8),true,(25641/250000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(25641/250000)⟩, ⟨areaIndex (1,2,3),true,(154287/500000)⟩, ⟨areaIndex (1,3,7),true,(61287/500000)⟩,
   ⟨areaIndex (3,5,9),true,(21031/200000)⟩, ⟨areaIndex (1,3,9),true,(106181/1000000)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩,
   ⟨areaIndex (2,3,8),true,(63783/200000)⟩, ⟨areaIndex (2,3,4),true,(88361/250000)⟩, ⟨areaIndex (1,3,4),true,(288497/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(19039/200000)⟩, ⟨areaIndex (2,5,8),true,(4719/40000)⟩, ⟨areaIndex (4,5,7),false,(514819/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(154287/500000)⟩⟩, .regular ⟨.polynomial 14,[8],⟨areaIndex (2,4,5),false,(161639/250000)⟩⟩,
   .regular ⟨.polynomial 14,[7],⟨areaIndex (2,3,4),false,(27841/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[138, 154, 165, 174, 11, 10, 151],⟨areaIndex (3,4,7),true,(1047/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[139, 155, 166, 175, 4, 10, 13],⟨areaIndex (3,7,8),true,(26593/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 1, 160, 164, 165, 10],⟨areaIndex (2,5,7),true,(26669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[3, 2, 161, 165, 124, 156],⟨areaIndex (3,5,7),false,(130439/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 3, 162, 166, 5, 124],⟨areaIndex (4,5,7),false,(514663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 149, 150, 151, 156, 11, 153],⟨areaIndex (3,8,9),true,(23799/250000)⟩⟩, .regular ⟨.polynomial 24,[9, 173, 158],⟨areaIndex (1,3,4),true,(72141/250000)⟩⟩,
   .regular ⟨.polynomial 16,[169, 165, 6],⟨areaIndex (2,3,4),true,(4419/12500)⟩⟩, .regular ⟨.polynomial 17,[170, 163, 6],⟨areaIndex (2,3,8),true,(63793/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(63793/200000)⟩, ⟨areaIndex (2,3,4),true,(4419/12500)⟩, ⟨areaIndex (1,3,4),true,(72141/250000)⟩,
   ⟨areaIndex (3,8,9),true,(23799/250000)⟩, ⟨areaIndex (4,5,7),false,(514663/1000000)⟩, ⟨areaIndex (3,5,7),false,(130439/200000)⟩,
   ⟨areaIndex (2,5,7),true,(26669/200000)⟩, ⟨areaIndex (3,7,8),true,(26593/200000)⟩, ⟨areaIndex (3,4,7),true,(1047/6250)⟩,
   ⟨areaIndex (2,3,4),false,(27841/40000)⟩, ⟨areaIndex (2,4,5),false,(161639/250000)⟩, ⟨areaIndex (1,2,5),true,(154287/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 19,[180, 157, 14, 15, 5],⟨areaIndex (1,3,9),true,(13273/125000)⟩⟩, .regular ⟨.polynomial 6,[158, 12, 175, 173, 0, 7, 145],⟨areaIndex (1,3,7),true,(7661/62500)⟩⟩,
   .regular ⟨.polynomial 7,[185, 0, 173],⟨areaIndex (1,2,3),true,(9643/31250)⟩⟩, .support 23 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [3, 152] ⟨areaIndex (1,3,8),true,(5129/50000)⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(9643/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[152, 168, 179, 188, 7, 6, 165],⟨areaIndex (3,4,7),true,(20943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[153, 169, 180, 189, 2, 6, 9],⟨areaIndex (3,7,8),true,(8311/62500)⟩⟩, .regular ⟨.polynomial 24,[3, 183, 168],⟨areaIndex (1,3,4),true,(14429/50000)⟩⟩,
   .regular ⟨.polynomial 16,[179, 175, 2],⟨areaIndex (2,3,4),true,(44193/125000)⟩⟩, .regular ⟨.polynomial 17,[180, 173, 2],⟨areaIndex (2,3,8),true,(4984/15625)⟩⟩,
   .regular ⟨.polynomial 6,[167, 5, 184, 182, 9, 16, 154],⟨areaIndex (1,3,7),true,(122577/1000000)⟩⟩, .regular ⟨.polynomial 7,[194, 0, 182],⟨areaIndex (1,2,3),true,(308577/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(308577/1000000)⟩, ⟨areaIndex (1,3,7),true,(122577/1000000)⟩, ⟨areaIndex (2,3,8),true,(4984/15625)⟩,
   ⟨areaIndex (2,3,4),true,(44193/125000)⟩, ⟨areaIndex (1,3,4),true,(14429/50000)⟩, ⟨areaIndex (3,7,8),true,(8311/62500)⟩,
   ⟨areaIndex (3,4,7),true,(20943/125000)⟩, ⟨areaIndex (1,2,5),true,(9643/31250)⟩, ⟨areaIndex (1,3,8),true,(5129/50000)⟩,
   ⟨areaIndex (1,2,3),true,(9643/31250)⟩, ⟨areaIndex (1,3,7),true,(7661/62500)⟩, ⟨areaIndex (1,3,9),true,(13273/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 23 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [2, 161] ⟨areaIndex (1,3,8),true,(102583/1000000)⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (1,2,5),true,(308577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[161, 177, 188, 197, 6, 5, 174],⟨areaIndex (3,4,7),true,(3351/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[162, 178, 189, 198, 2, 5, 18],⟨areaIndex (3,7,8),true,(66489/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 192, 177],⟨areaIndex (1,3,4),true,(288583/1000000)⟩⟩, .regular ⟨.polynomial 16,[188, 184, 2],⟨areaIndex (2,3,4),true,(7071/20000)⟩⟩,
   .regular ⟨.polynomial 17,[189, 182, 2],⟨areaIndex (2,3,8),true,(159489/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 172, 199, 183, 5, 3, 149],⟨areaIndex (1,7,8),true,(8689/62500)⟩⟩,
   .regular ⟨.polynomial 26,[196, 0, 174],⟨areaIndex (1,4,7),true,(10157/31250)⟩⟩, .support 23 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [2, 170] ⟨areaIndex (1,3,8),true,(12823/125000)⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[169, 185, 196, 205, 5, 4, 182],⟨areaIndex (3,4,7),true,(2618/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[170, 186, 197, 206, 1, 4, 26],⟨areaIndex (3,7,8),true,(132979/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(132979/1000000)⟩, ⟨areaIndex (3,4,7),true,(2618/15625)⟩, ⟨areaIndex (1,3,8),true,(12823/125000)⟩,
   ⟨areaIndex (1,4,7),true,(10157/31250)⟩, ⟨areaIndex (1,7,8),true,(8689/62500)⟩, ⟨areaIndex (2,3,8),true,(159489/500000)⟩,
   ⟨areaIndex (2,3,4),true,(7071/20000)⟩, ⟨areaIndex (1,3,4),true,(288583/1000000)⟩, ⟨areaIndex (3,7,8),true,(66489/500000)⟩,
   ⟨areaIndex (3,4,7),true,(3351/20000)⟩, ⟨areaIndex (1,2,5),true,(308577/1000000)⟩, ⟨areaIndex (1,3,8),true,(102583/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 16,[195, 191, 1],⟨areaIndex (2,3,4),true,(22097/62500)⟩⟩, .regular ⟨.polynomial 17,[196, 189, 1],⟨areaIndex (2,3,8),true,(318979/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(318979/1000000)⟩, ⟨areaIndex (2,3,4),true,(22097/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(122577/1000000)⟩, ⟨areaIndex (1,4,7),true,(10157/31250)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(22097/62500)⟩, ⟨areaIndex (2,3,8),true,(318979/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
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
  have hsub : exported.all (state14.contains) = true := by decide +kernel
  intro e he
  exact hb15 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpppmpStage0
