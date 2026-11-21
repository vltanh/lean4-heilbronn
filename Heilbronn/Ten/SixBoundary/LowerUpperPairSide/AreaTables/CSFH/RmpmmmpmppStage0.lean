module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((60449/500000),(721823/1000000)), ((105781/1000000),(74649/200000)), ((444143/1000000),(874983/1000000)), ((606119/1000000),(864777/1000000)), ((35553/250000),(795129/1000000)), ((606119/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((385311/1000000),(874983/1000000)), ((83163/500000),(5119/8000)), ((6229/31250),(67239/100000)), ((699119/1000000),(907/1000)), ((71/100),(1)), ((60449/500000),(171811/250000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393881/1000000)⟩, ⟨areaIndex (2,3,4),false,(816959984387/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(795129/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(985695975837/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(872137478711/1000000000000)⟩, ⟨areaIndex (1,2,3),false,(332594098977/500000000000)⟩,
   ⟨areaIndex (0,3,4),false,(202524437787/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(216332202777/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(423452659891/500000000000)⟩, ⟨areaIndex (0,1,4),false,(169442643633/250000000000)⟩, ⟨areaIndex (0,1,3),false,(77517986573/100000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606119/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606119/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(7750870057/62500000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(336405510603/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393881/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (816959984387/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (795129/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (985695975837/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (872137478711/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (332594098977/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (202524437787/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (216332202777/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (423452659891/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (169442643633/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (77517986573/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606119/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606119/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (7750870057/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (336405510603/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,3,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 7 1 3 4 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 1 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 0 2 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (4,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms26 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation27 : Relation := .fan (0,2,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 4 0 3 5 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 7 0 1 3 4

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 3 5 0 2 8 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 4 9 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 8 1 3 4 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 7 9 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,2,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,3,4,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,4,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,2,3,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .fan (0,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,4,9) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (3,4,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (4,5,9) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 4 2 3 5 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 0 8 1 2 3 4

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 4 0 3 7 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 8 1 2 3 4

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 7 9 0 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,2,3,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,5,7,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (3,4,5,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (2,3,8) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 4 8 2 3 5 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (4,5,8,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def terms77 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation78 : Relation := .fan (2,4,9) 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (2,5,9) 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 0 4 1 2 3 5

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 0 4 1 3 5 8

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 0 4 1 3 5 9

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 0 5 1 2 3 7

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 0 9 2 3 4 7

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 1 2 3 4 5 8

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 1 5 0 2 3 4

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 1 5 0 2 4 9

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 1 8 2 3 4 5

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 1 8 3 4 5 9

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .six 2 3 0 5 7 9

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 2 3 1 4 5 8

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 2 4 3 5 7 9

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 2 5 1 3 8 9

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 2 7 1 4 5 8

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .six 2 8 3 5 7 9

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .six 3 4 2 5 7 9

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 3 7 1 2 4 5

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .six 3 8 1 2 4 5

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .six 3 9 1 4 5 8

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 5 8 2 3 4 9

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .six 5 9 1 3 4 8

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .six 5 9 2 3 4 7

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 5 9 2 3 4 8

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 7 9 2 3 5 8

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .six 8 9 1 2 4 5

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .six 8 9 1 2 4 7

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .six 8 9 1 2 5 7

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .six 8 9 1 3 5 7

def clause129 : Clause := [(relation129.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   clause77_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[42, 39, 24],⟨areaIndex (0,2,4),true,(310013/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 32, 17],⟨areaIndex (1,5,8),false,(609129/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 36, 48, 38, 13],⟨areaIndex (1,2,5),true,(106189/1000000)⟩⟩, .regular ⟨.polynomial 3,[37, 31, 36, 32, 8],⟨areaIndex (3,5,7),true,(169483/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 24, 31, 26, 5],⟨areaIndex (3,5,9),true,(50379/500000)⟩⟩, .regular ⟨.polynomial 5,[51, 24, 43, 39, 3],⟨areaIndex (0,3,5),true,(106739/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 22, 38, 25, 6],⟨areaIndex (1,5,8),true,(208987/1000000)⟩⟩, .regular ⟨.polynomial 7,[36, 23, 33, 26, 7],⟨areaIndex (2,5,8),true,(208987/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 24, 27, 25, 8],⟨areaIndex (5,7,8),true,(26473/250000)⟩⟩, .regular ⟨.polynomial 9,[31, 44, 41, 37, 43, 34, 13],⟨areaIndex (2,5,7),true,(24827/200000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 29, 41, 4, 49, 44, 10],⟨areaIndex (0,1,8),true,(234189/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 30, 35, 5, 50, 40, 11],⟨areaIndex (0,2,8),true,(30189/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(30189/125000)⟩, ⟨areaIndex (0,1,8),true,(234189/1000000)⟩, ⟨areaIndex (2,5,7),true,(24827/200000)⟩,
   ⟨areaIndex (5,7,8),true,(26473/250000)⟩, ⟨areaIndex (2,5,8),true,(208987/1000000)⟩, ⟨areaIndex (1,5,8),true,(208987/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(106739/1000000)⟩, ⟨areaIndex (3,5,9),true,(50379/500000)⟩, ⟨areaIndex (3,5,7),true,(169483/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(106189/1000000)⟩, ⟨areaIndex (1,5,8),false,(609129/1000000)⟩, ⟨areaIndex (0,2,4),true,(310013/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 28, 41, 43, 9, 33, 15],⟨areaIndex (2,4,8),true,(93529/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 50, 54, 36, 12, 31, 22],⟨areaIndex (4,7,9),true,(95317/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 53, 45],⟨areaIndex (0,1,4),true,(420189/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 54, 2],⟨areaIndex (0,2,4),true,(428041/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 9, 32],⟨areaIndex (1,4,5),true,(394987/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 9, 33],⟨areaIndex (2,4,5),true,(98879/250000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 41, 4],⟨areaIndex (2,4,9),true,(281317/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 33, 10],⟨areaIndex (4,5,7),true,(72973/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,3,4),false,(579811/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,4,5),false,(718683/1000000)⟩⟩,
   .support 22 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [2, 22] ⟨areaIndex (3,5,7),true,(89753/500000)⟩, .regular ⟨.polynomial 23,[59],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(89753/500000)⟩, ⟨areaIndex (2,4,5),false,(718683/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(579811/1000000)⟩, ⟨areaIndex (4,5,7),true,(72973/250000)⟩, ⟨areaIndex (2,4,9),true,(281317/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(98879/250000)⟩, ⟨areaIndex (1,4,5),true,(394987/1000000)⟩, ⟨areaIndex (0,2,4),true,(428041/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(420189/1000000)⟩, ⟨areaIndex (4,7,9),true,(95317/1000000)⟩, ⟨areaIndex (2,4,8),true,(93529/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[46],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,4),false,(151121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[36, 57, 65, 15, 70, 2, 4],⟨areaIndex (2,5,8),false,(117603/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[34, 50, 64, 70, 68, 57, 47],⟨areaIndex (3,4,7),true,(2857/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[30, 44, 21, 59, 63, 53, 18],⟨areaIndex (2,7,8),true,(96641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[3, 1, 54, 57, 74, 13],⟨areaIndex (0,2,7),true,(11761/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[4, 2, 55, 58, 6, 64, 13],⟨areaIndex (1,5,7),true,(347171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 3, 56, 59, 60, 13],⟨areaIndex (2,5,7),true,(154101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 57, 60, 7, 54],⟨areaIndex (3,5,7),false,(14257/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[8, 10, 1, 61, 69, 9],⟨areaIndex (1,2,7),true,(47809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[34, 50, 53, 55, 68, 17],⟨areaIndex (1,5,8),true,(236373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[35, 51, 54, 56, 64, 17],⟨areaIndex (2,5,8),true,(236497/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(236497/1000000)⟩, ⟨areaIndex (1,5,8),true,(236373/1000000)⟩, ⟨areaIndex (1,2,7),true,(47809/500000)⟩,
   ⟨areaIndex (3,5,7),false,(14257/31250)⟩, ⟨areaIndex (2,5,7),true,(154101/1000000)⟩, ⟨areaIndex (1,5,7),true,(347171/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(11761/100000)⟩, ⟨areaIndex (2,7,8),true,(96641/1000000)⟩, ⟨areaIndex (3,4,7),true,(2857/20000)⟩,
   ⟨areaIndex (2,5,8),false,(117603/250000)⟩, ⟨areaIndex (2,3,4),false,(151121/250000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[36, 52, 55, 57, 54, 22, 48],⟨areaIndex (7,8,9),true,(93547/1000000)⟩⟩, .support 26 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [22, 43] ⟨areaIndex (0,1,3),true,(29519/125000)⟩,
   .regular ⟨.polynomial 27,[8, 75, 61],⟨areaIndex (0,2,9),true,(30361/100000)⟩⟩, .regular ⟨.polynomial 28,[5, 72, 67],⟨areaIndex (1,2,3),true,(140809/500000)⟩⟩,
   .regular ⟨.polynomial 1,[71, 5, 56],⟨areaIndex (1,4,5),true,(422373/1000000)⟩⟩, .regular ⟨.polynomial 29,[69, 66, 13],⟨areaIndex (2,3,4),true,(6577/20000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 6, 58],⟨areaIndex (2,4,5),true,(211513/500000)⟩⟩, .regular ⟨.polynomial 31,[14, 66, 6],⟨areaIndex (2,8,9),true,(70797/250000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 1, 20, 2, 19],⟨areaIndex (1,2,4),true,(292483/1000000)⟩⟩, .regular ⟨.polynomial 33,[74, 70, 73, 2, 19],⟨areaIndex (2,5,7),true,(79167/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 68, 80, 4, 21],⟨areaIndex (1,3,4),true,(96357/250000)⟩⟩, .regular ⟨.polynomial 35,[7, 42, 81, 74, 22],⟨areaIndex (1,3,9),true,(117537/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(117537/1000000)⟩, ⟨areaIndex (1,3,4),true,(96357/250000)⟩, ⟨areaIndex (2,5,7),true,(79167/500000)⟩,
   ⟨areaIndex (1,2,4),true,(292483/1000000)⟩, ⟨areaIndex (2,8,9),true,(70797/250000)⟩, ⟨areaIndex (2,4,5),true,(211513/500000)⟩,
   ⟨areaIndex (2,3,4),true,(6577/20000)⟩, ⟨areaIndex (1,4,5),true,(422373/1000000)⟩, ⟨areaIndex (1,2,3),true,(140809/500000)⟩,
   ⟨areaIndex (0,2,9),true,(30361/100000)⟩, ⟨areaIndex (0,1,3),true,(29519/125000)⟩, ⟨areaIndex (7,8,9),true,(93547/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 36,[82, 68, 0, 70, 27],⟨areaIndex (3,5,9),true,(153777/1000000)⟩⟩, .regular ⟨.polynomial 37,[83, 67, 82, 0, 16],⟨areaIndex (1,3,9),true,(77451/500000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 71, 81, 8, 29],⟨areaIndex (2,4,8),true,(4983/50000)⟩⟩, .regular ⟨.polynomial 39,[95, 70, 89, 80, 24],⟨areaIndex (0,3,5),true,(27643/200000)⟩⟩,
   .regular ⟨.polynomial 6,[86, 68, 11, 71, 52],⟨areaIndex (1,5,8),true,(242839/1000000)⟩⟩, .regular ⟨.polynomial 7,[82, 69, 10, 72, 53],⟨areaIndex (2,5,8),true,(242993/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[87, 8, 23, 82, 21],⟨areaIndex (1,2,7),true,(20609/200000)⟩⟩, .regular ⟨.polynomial 41,[3, 4, 74, 39, 93, 13, 33],⟨areaIndex (0,3,8),true,(11711/100000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 81, 97, 1, 41, 84, 35],⟨areaIndex (0,2,7),true,(154859/1000000)⟩⟩, .regular ⟨.polynomial 9,[79, 2, 16, 85, 91, 82, 36],⟨areaIndex (2,5,7),true,(214551/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 77, 89, 6, 97, 92, 58],⟨areaIndex (0,1,8),true,(274957/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 78, 8, 7, 98, 88, 59],⟨areaIndex (0,2,8),true,(69787/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(69787/250000)⟩, ⟨areaIndex (0,1,8),true,(274957/1000000)⟩, ⟨areaIndex (2,5,7),true,(214551/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(154859/1000000)⟩, ⟨areaIndex (0,3,8),true,(11711/100000)⟩, ⟨areaIndex (1,2,7),true,(20609/200000)⟩,
   ⟨areaIndex (2,5,8),true,(242993/1000000)⟩, ⟨areaIndex (1,5,8),true,(242839/1000000)⟩, ⟨areaIndex (0,3,5),true,(27643/200000)⟩,
   ⟨areaIndex (2,4,8),true,(4983/50000)⟩, ⟨areaIndex (1,3,9),true,(77451/500000)⟩, ⟨areaIndex (3,5,9),true,(153777/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[0, 11, 16, 8, 21, 79, 35],⟨areaIndex (0,8,9),true,(76493/500000)⟩⟩, .regular ⟨.polynomial 12,[21, 77, 90, 92, 37, 82, 64],⟨areaIndex (2,4,8),true,(110081/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 77, 96, 43, 38, 82, 37],⟨areaIndex (1,4,9),true,(23841/62500)⟩⟩, .regular ⟨.polynomial 45,[83, 10, 0, 82, 13, 79, 42],⟨areaIndex (5,8,9),true,(6249/50000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 76, 86, 87, 21, 82, 39],⟨areaIndex (4,7,9),true,(13297/100000)⟩⟩, .regular ⟨.polynomial 14,[6, 104, 96],⟨areaIndex (0,1,4),true,(460957/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 105, 4],⟨areaIndex (0,2,4),true,(482229/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 104, 90],⟨areaIndex (0,2,9),true,(340859/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 107, 89],⟨areaIndex (0,3,4),true,(30311/100000)⟩⟩, .regular ⟨.polynomial 49,[108, 8, 82],⟨areaIndex (0,4,9),true,(169493/500000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 103, 98],⟨areaIndex (1,2,3),true,(57809/200000)⟩⟩, .regular ⟨.polynomial 16,[102, 18, 87],⟨areaIndex (1,4,5),true,(428839/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(428839/1000000)⟩, ⟨areaIndex (1,2,3),true,(57809/200000)⟩, ⟨areaIndex (0,4,9),true,(169493/500000)⟩,
   ⟨areaIndex (0,3,4),true,(30311/100000)⟩, ⟨areaIndex (0,2,9),true,(340859/1000000)⟩, ⟨areaIndex (0,2,4),true,(482229/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(460957/1000000)⟩, ⟨areaIndex (4,7,9),true,(13297/100000)⟩, ⟨areaIndex (5,8,9),true,(6249/50000)⟩,
   ⟨areaIndex (1,4,9),true,(23841/62500)⟩, ⟨areaIndex (2,4,8),true,(110081/1000000)⟩, ⟨areaIndex (0,8,9),true,(76493/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[47, 100, 14],⟨areaIndex (3,5,7),false,(413449/1000000)⟩⟩, .regular ⟨.polynomial 17,[11, 19, 89],⟨areaIndex (2,4,5),true,(223037/500000)⟩⟩,
   .regular ⟨.polynomial 18,[99, 97, 9],⟨areaIndex (2,4,9),true,(31897/100000)⟩⟩, .regular ⟨.polynomial 52,[37],⟨areaIndex (0,3,4),false,(95481/125000)⟩⟩,
   .regular ⟨.polynomial 20,[29],⟨areaIndex (0,1,4),false,(153643/250000)⟩⟩, .regular ⟨.polynomial 20,[11],⟨areaIndex (1,3,4),false,(539043/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,9),false,(276963/500000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (1,2,5),true,(57809/200000)⟩⟩,
   .regular ⟨.polynomial 25,[38],⟨areaIndex (2,4,5),false,(13423/20000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,4),false,(276963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[5, 113, 121, 23, 15, 37],⟨areaIndex (2,4,8),true,(117233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[6, 114, 122, 24, 127, 3, 2],⟨areaIndex (2,5,8),false,(205107/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(205107/500000)⟩, ⟨areaIndex (2,4,8),true,(117233/1000000)⟩, ⟨areaIndex (2,3,4),false,(276963/500000)⟩,
   ⟨areaIndex (2,4,5),false,(13423/20000)⟩, ⟨areaIndex (1,2,5),true,(57809/200000)⟩, ⟨areaIndex (2,4,9),false,(276963/500000)⟩,
   ⟨areaIndex (1,3,4),false,(539043/1000000)⟩, ⟨areaIndex (0,1,4),false,(153643/250000)⟩, ⟨areaIndex (0,3,4),false,(95481/125000)⟩,
   ⟨areaIndex (2,4,9),true,(31897/100000)⟩, ⟨areaIndex (2,4,5),true,(223037/500000)⟩, ⟨areaIndex (3,5,7),false,(413449/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[7, 115, 123, 25, 15, 37],⟨areaIndex (3,4,8),true,(1628/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 116, 124, 26, 15, 22],⟨areaIndex (4,8,9),true,(5451/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[93, 109, 123, 29, 17, 44, 106],⟨areaIndex (3,4,7),true,(152761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[94, 110, 124, 30, 35, 116, 38],⟨areaIndex (3,5,7),true,(204389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[90, 104, 35, 119, 17, 46, 117],⟨areaIndex (2,3,8),true,(338287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[91, 105, 36, 120, 34, 114, 31],⟨areaIndex (2,7,8),true,(108391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 3, 115, 118, 10, 124, 18],⟨areaIndex (1,5,7),true,(365749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[66, 3, 33, 119, 20, 11],⟨areaIndex (1,2,7),true,(24659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[92, 108, 111, 7, 126, 20],⟨areaIndex (1,5,8),true,(48873/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[93, 109, 112, 8, 122, 19],⟨areaIndex (2,5,8),true,(49687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[94, 110, 113, 9, 112, 29, 106],⟨areaIndex (7,8,9),true,(102437/1000000)⟩⟩, .support 26 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [29, 19] ⟨areaIndex (0,1,3),true,(27059/100000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(27059/100000)⟩, ⟨areaIndex (7,8,9),true,(102437/1000000)⟩, ⟨areaIndex (2,5,8),true,(49687/200000)⟩,
   ⟨areaIndex (1,5,8),true,(48873/200000)⟩, ⟨areaIndex (1,2,7),true,(24659/200000)⟩, ⟨areaIndex (1,5,7),true,(365749/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(108391/1000000)⟩, ⟨areaIndex (2,3,8),true,(338287/1000000)⟩, ⟨areaIndex (3,5,7),true,(204389/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(152761/1000000)⟩, ⟨areaIndex (4,8,9),true,(5451/50000)⟩, ⟨areaIndex (3,4,8),true,(1628/15625)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[36, 135, 13],⟨areaIndex (0,2,4),true,(489381/1000000)⟩⟩, .regular ⟨.polynomial 53,[41, 136, 12],⟨areaIndex (0,3,4),true,(157151/500000)⟩⟩,
   .regular ⟨.polynomial 54,[137, 37, 12],⟨areaIndex (0,4,9),true,(177503/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 132, 127],⟨areaIndex (1,2,3),true,(61859/200000)⟩⟩,
   .regular ⟨.polynomial 1,[131, 7, 116],⟨areaIndex (1,4,5),true,(86073/200000)⟩⟩, .regular ⟨.polynomial 29,[129, 126, 14],⟨areaIndex (2,3,4),true,(338761/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 8, 118],⟨areaIndex (2,4,5),true,(114667/250000)⟩⟩, .regular ⟨.polynomial 31,[13, 126, 8],⟨areaIndex (2,8,9),true,(75957/250000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 123, 120],⟨areaIndex (3,4,5),true,(18137/62500)⟩⟩, .regular ⟨.polynomial 56,[121, 19, 41],⟨areaIndex (4,5,9),true,(327/1000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 3, 26, 4, 81],⟨areaIndex (1,2,4),true,(332567/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 127, 9, 57, 29],⟨areaIndex (0,3,9),true,(137003/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(137003/1000000)⟩, ⟨areaIndex (1,2,4),true,(332567/1000000)⟩, ⟨areaIndex (4,5,9),true,(327/1000)⟩,
   ⟨areaIndex (3,4,5),true,(18137/62500)⟩, ⟨areaIndex (2,8,9),true,(75957/250000)⟩, ⟨areaIndex (2,4,5),true,(114667/250000)⟩,
   ⟨areaIndex (2,3,4),true,(338761/1000000)⟩, ⟨areaIndex (1,4,5),true,(86073/200000)⟩, ⟨areaIndex (1,2,3),true,(61859/200000)⟩,
   ⟨areaIndex (0,4,9),true,(177503/500000)⟩, ⟨areaIndex (0,3,4),true,(157151/500000)⟩, ⟨areaIndex (0,2,4),true,(489381/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[8, 3, 142, 6, 83],⟨areaIndex (1,3,4),true,(409271/1000000)⟩⟩, .regular ⟨.polynomial 34,[31, 84, 9, 4, 7],⟨areaIndex (1,3,5),false,(882319/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[32, 85, 10, 5, 144],⟨areaIndex (2,3,4),false,(49313/100000)⟩⟩, .regular ⟨.polynomial 36,[145, 131, 61, 6, 33],⟨areaIndex (3,5,9),true,(187963/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[146, 130, 145, 0, 39],⟨areaIndex (1,3,9),true,(89309/500000)⟩⟩, .regular ⟨.polynomial 58,[15, 144, 152, 4, 36],⟨areaIndex (3,4,8),true,(54747/500000)⟩⟩,
   .regular ⟨.polynomial 59,[153, 51, 15, 145, 37],⟨areaIndex (4,8,9),true,(27861/250000)⟩⟩, .regular ⟨.polynomial 38,[8, 1, 146, 13, 37],⟨areaIndex (2,4,8),true,(62999/500000)⟩⟩,
   .regular ⟨.polynomial 60,[162, 145, 64, 36, 6],⟨areaIndex (0,2,5),true,(54583/500000)⟩⟩, .regular ⟨.polynomial 39,[0, 136, 155, 146, 33],⟨areaIndex (0,3,5),true,(81081/500000)⟩⟩,
   .regular ⟨.polynomial 6,[152, 134, 17, 137, 118],⟨areaIndex (1,5,8),true,(122363/500000)⟩⟩, .regular ⟨.polynomial 40,[152, 61, 28, 147, 46],⟨areaIndex (1,2,7),true,(13053/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(13053/100000)⟩, ⟨areaIndex (1,5,8),true,(122363/500000)⟩, ⟨areaIndex (0,3,5),true,(81081/500000)⟩,
   ⟨areaIndex (0,2,5),true,(54583/500000)⟩, ⟨areaIndex (2,4,8),true,(62999/500000)⟩, ⟨areaIndex (4,8,9),true,(27861/250000)⟩,
   ⟨areaIndex (3,4,8),true,(54747/500000)⟩, ⟨areaIndex (1,3,9),true,(89309/500000)⟩, ⟨areaIndex (3,5,9),true,(187963/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(49313/100000)⟩, ⟨areaIndex (1,3,5),false,(882319/1000000)⟩, ⟨areaIndex (1,3,4),true,(409271/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 61,[60, 139, 158, 31, 36],⟨areaIndex (0,3,8),true,(139979/1000000)⟩⟩, .regular ⟨.polynomial 62,[150, 160, 140, 24, 32, 161, 37],⟨areaIndex (0,3,4),true,(65011/200000)⟩⟩,
   .regular ⟨.polynomial 63,[22, 161, 20, 63, 15, 1, 44],⟨areaIndex (0,2,8),true,(312519/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 7, 142, 26, 161, 21, 42],⟨areaIndex (0,3,8),true,(145197/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[142, 27, 161, 22, 16, 149, 45],⟨areaIndex (0,3,7),true,(4051/25000)⟩⟩, .regular ⟨.polynomial 42,[29, 150, 3, 5, 59, 153, 47],⟨areaIndex (0,2,7),true,(51231/250000)⟩⟩,
   .regular ⟨.polynomial 9,[21, 6, 25, 154, 160, 151, 48],⟨areaIndex (2,5,7),true,(62273/250000)⟩⟩, .regular ⟨.polynomial 10,[61, 146, 158, 9, 166, 161, 127],⟨areaIndex (0,1,8),true,(290237/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 16, 24, 10, 60, 147, 103],⟨areaIndex (0,8,9),true,(96887/500000)⟩⟩, .regular ⟨.polynomial 12,[29, 145, 158, 160, 49, 15, 19],⟨areaIndex (2,4,8),true,(66179/500000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 24, 164, 55, 50, 150, 105],⟨areaIndex (1,4,9),true,(222853/500000)⟩⟩, .regular ⟨.polynomial 65,[31, 147, 29, 12, 24, 150, 53],⟨areaIndex (2,5,8),true,(33067/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(33067/125000)⟩, ⟨areaIndex (1,4,9),true,(222853/500000)⟩, ⟨areaIndex (2,4,8),true,(66179/500000)⟩,
   ⟨areaIndex (0,8,9),true,(96887/500000)⟩, ⟨areaIndex (0,1,8),true,(290237/1000000)⟩, ⟨areaIndex (2,5,7),true,(62273/250000)⟩,
   ⟨areaIndex (0,2,7),true,(51231/250000)⟩, ⟨areaIndex (0,3,7),true,(4051/25000)⟩, ⟨areaIndex (0,3,8),true,(145197/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(312519/1000000)⟩, ⟨areaIndex (0,3,4),true,(65011/200000)⟩, ⟨areaIndex (0,3,8),true,(139979/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[152, 13, 1, 151, 19, 148, 54],⟨areaIndex (5,8,9),true,(29987/200000)⟩⟩, .regular ⟨.polynomial 66,[162, 170, 15, 156, 16, 151, 142],⟨areaIndex (5,7,9),true,(96353/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[32, 0, 29, 157, 31, 152, 109],⟨areaIndex (4,7,9),true,(17733/125000)⟩⟩, .regular ⟨.polynomial 14,[7, 174, 166],⟨areaIndex (0,1,4),true,(476237/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 11, 164],⟨areaIndex (0,2,3),true,(114991/250000)⟩⟩, .regular ⟨.polynomial 15,[14, 176, 7],⟨areaIndex (0,2,4),true,(537877/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 177, 24],⟨areaIndex (0,3,4),true,(347691/1000000)⟩⟩, .regular ⟨.polynomial 49,[178, 10, 24],⟨areaIndex (0,4,9),true,(199109/500000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 173, 168],⟨areaIndex (1,2,3),true,(31653/100000)⟩⟩, .regular ⟨.polynomial 16,[172, 22, 157],⟨areaIndex (1,4,5),true,(215363/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 10, 158],⟨areaIndex (2,4,5),true,(244947/500000)⟩⟩, .regular ⟨.polynomial 18,[168, 166, 8],⟨areaIndex (2,4,9),true,(40983/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(40983/125000)⟩, ⟨areaIndex (2,4,5),true,(244947/500000)⟩, ⟨areaIndex (1,4,5),true,(215363/500000)⟩,
   ⟨areaIndex (1,2,3),true,(31653/100000)⟩, ⟨areaIndex (0,4,9),true,(199109/500000)⟩, ⟨areaIndex (0,3,4),true,(347691/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(537877/1000000)⟩, ⟨areaIndex (0,2,3),true,(114991/250000)⟩, ⟨areaIndex (0,1,4),true,(476237/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(17733/125000)⟩, ⟨areaIndex (5,7,9),true,(96353/1000000)⟩, ⟨areaIndex (5,8,9),true,(29987/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 68,[17, 167, 10],⟨areaIndex (2,5,9),true,(87689/200000)⟩⟩, .regular ⟨.polynomial 69,[31, 164, 161],⟨areaIndex (3,4,5),true,(147747/500000)⟩⟩,
   .regular ⟨.polynomial 20,[37],⟨areaIndex (0,1,4),false,(590729/1000000)⟩⟩, .regular ⟨.polynomial 20,[11],⟨areaIndex (1,3,4),false,(523763/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(255053/500000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (1,2,5),true,(31653/100000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,5),false,(352253/500000)⟩⟩, .regular ⟨.polynomial 25,[49],⟨areaIndex (2,4,5),false,(661239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[5, 183, 191, 24, 15, 11, 50],⟨areaIndex (2,3,8),true,(350033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[6, 184, 192, 25, 15, 46],⟨areaIndex (2,4,8),true,(34259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 185, 193, 26, 37, 4, 2],⟨areaIndex (2,5,8),false,(19301/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 186, 194, 27, 29, 35, 180],⟨areaIndex (2,7,8),true,(7283/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(7283/62500)⟩, ⟨areaIndex (2,5,8),false,(19301/50000)⟩, ⟨areaIndex (2,4,8),true,(34259/250000)⟩,
   ⟨areaIndex (2,3,8),true,(350033/1000000)⟩, ⟨areaIndex (2,4,5),false,(661239/1000000)⟩, ⟨areaIndex (2,3,5),false,(352253/500000)⟩,
   ⟨areaIndex (1,2,5),true,(31653/100000)⟩, ⟨areaIndex (2,4,9),false,(255053/500000)⟩, ⟨areaIndex (1,3,4),false,(523763/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(590729/1000000)⟩, ⟨areaIndex (3,4,5),true,(147747/500000)⟩, ⟨areaIndex (2,5,9),true,(87689/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[9, 187, 195, 28, 17, 47],⟨areaIndex (3,4,8),true,(11917/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[10, 188, 196, 29, 49, 44, 177],⟨areaIndex (3,8,9),true,(56703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 189, 197, 30, 18, 27],⟨areaIndex (4,8,9),true,(132861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[166, 182, 196, 33, 20, 57, 179],⟨areaIndex (3,4,7),true,(160063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[167, 183, 197, 34, 42, 189, 48],⟨areaIndex (3,5,7),true,(229273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[168, 184, 198, 35, 37, 8, 3],⟨areaIndex (3,7,8),true,(239/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[51, 2, 187, 190, 12, 196, 20],⟨areaIndex (1,5,7),true,(9817/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[12, 2, 36, 191, 22, 13],⟨areaIndex (1,2,7),true,(153699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[13, 3, 37, 192, 13],⟨areaIndex (3,5,7),false,(181207/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[165, 181, 184, 8, 199, 23],⟨areaIndex (1,5,8),true,(244811/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[42, 205, 9],⟨areaIndex (0,3,4),true,(357367/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 200, 195],⟨areaIndex (1,2,3),true,(339699/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(339699/1000000)⟩, ⟨areaIndex (0,3,4),true,(357367/1000000)⟩, ⟨areaIndex (1,5,8),true,(244811/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(181207/500000)⟩, ⟨areaIndex (1,2,7),true,(153699/1000000)⟩, ⟨areaIndex (1,5,7),true,(9817/25000)⟩,
   ⟨areaIndex (3,7,8),true,(239/1600)⟩, ⟨areaIndex (3,5,7),true,(229273/1000000)⟩, ⟨areaIndex (3,4,7),true,(160063/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(132861/1000000)⟩, ⟨areaIndex (3,8,9),true,(56703/500000)⟩, ⟨areaIndex (3,4,8),true,(11917/100000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[199, 2, 184],⟨areaIndex (1,4,5),true,(430811/1000000)⟩⟩, .regular ⟨.polynomial 29,[197, 194, 9],⟨areaIndex (2,3,4),true,(346063/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[198, 14, 8],⟨areaIndex (2,3,8),true,(358903/1000000)⟩⟩, .regular ⟨.polynomial 30,[17, 39, 187],⟨areaIndex (2,4,5),true,(123643/250000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 191, 188],⟨areaIndex (3,4,5),true,(30517/100000)⟩⟩, .regular ⟨.polynomial 56,[189, 14, 40],⟨areaIndex (4,5,9),true,(93949/250000)⟩⟩,
   .regular ⟨.polynomial 71,[222, 7, 38, 37, 182],⟨areaIndex (0,1,3),true,(5831/20000)⟩⟩, .regular ⟨.polynomial 32,[7, 3, 25, 5, 24],⟨areaIndex (1,2,4),true,(98489/250000)⟩⟩,
   .regular ⟨.polynomial 57,[1, 196, 9, 63, 28],⟨areaIndex (0,3,9),true,(4341/25000)⟩⟩, .regular ⟨.polynomial 34,[9, 4, 211, 7, 26],⟨areaIndex (1,3,4),true,(5561/12500)⟩⟩,
   .regular ⟨.polynomial 34,[30, 27, 212, 8, 5],⟨areaIndex (1,2,3),false,(130451/250000)⟩⟩, .regular ⟨.polynomial 34,[31, 28, 11, 6, 9],⟨areaIndex (1,3,5),false,(153341/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(153341/200000)⟩, ⟨areaIndex (1,2,3),false,(130451/250000)⟩, ⟨areaIndex (1,3,4),true,(5561/12500)⟩,
   ⟨areaIndex (0,3,9),true,(4341/25000)⟩, ⟨areaIndex (1,2,4),true,(98489/250000)⟩, ⟨areaIndex (0,1,3),true,(5831/20000)⟩,
   ⟨areaIndex (4,5,9),true,(93949/250000)⟩, ⟨areaIndex (3,4,5),true,(30517/100000)⟩, ⟨areaIndex (2,4,5),true,(123643/250000)⟩,
   ⟨areaIndex (2,3,8),true,(358903/1000000)⟩, ⟨areaIndex (2,3,4),true,(346063/1000000)⟩, ⟨areaIndex (1,4,5),true,(430811/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[32, 29, 12, 7, 214],⟨areaIndex (2,3,4),false,(1751/4000)⟩⟩, .regular ⟨.polynomial 72,[215, 21, 214, 8, 33],⟨areaIndex (3,5,7),true,(239417/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[216, 202, 69, 9, 34],⟨areaIndex (3,5,9),true,(105847/500000)⟩⟩, .regular ⟨.polynomial 37,[217, 201, 216, 0, 18],⟨areaIndex (1,3,9),true,(209861/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[48, 14, 17, 8, 36],⟨areaIndex (0,2,4),true,(29173/50000)⟩⟩, .regular ⟨.polynomial 58,[18, 216, 224, 7, 38],⟨areaIndex (3,4,8),true,(126299/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[10, 13, 17, 16, 38],⟨areaIndex (2,4,5),true,(102837/200000)⟩⟩, .regular ⟨.polynomial 74,[39, 35, 18, 17, 14],⟨areaIndex (1,2,4),false,(80793/125000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 2, 219, 18, 40],⟨areaIndex (2,4,8),true,(31289/200000)⟩⟩, .regular ⟨.polynomial 60,[235, 218, 71, 39, 9],⟨areaIndex (0,2,5),true,(35117/250000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 209, 228, 219, 35],⟨areaIndex (0,3,5),true,(179867/1000000)⟩⟩, .regular ⟨.polynomial 6,[225, 207, 22, 210, 191],⟨areaIndex (1,5,8),true,(244831/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(244831/1000000)⟩, ⟨areaIndex (0,3,5),true,(179867/1000000)⟩, ⟨areaIndex (0,2,5),true,(35117/250000)⟩,
   ⟨areaIndex (2,4,8),true,(31289/200000)⟩, ⟨areaIndex (1,2,4),false,(80793/125000)⟩, ⟨areaIndex (2,4,5),true,(102837/200000)⟩,
   ⟨areaIndex (3,4,8),true,(126299/1000000)⟩, ⟨areaIndex (0,2,4),true,(29173/50000)⟩, ⟨areaIndex (1,3,9),true,(209861/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(105847/500000)⟩, ⟨areaIndex (3,5,7),true,(239417/1000000)⟩, ⟨areaIndex (2,3,4),false,(1751/4000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[225, 65, 29, 220, 27],⟨areaIndex (1,2,7),true,(82343/500000)⟩⟩, .regular ⟨.polynomial 61,[70, 212, 231, 22, 38],⟨areaIndex (0,3,8),true,(161759/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[223, 233, 213, 9, 23, 234, 39],⟨areaIndex (0,3,4),true,(18653/50000)⟩⟩, .regular ⟨.polynomial 63,[27, 234, 25, 67, 19, 1, 47],⟨areaIndex (0,2,8),true,(373753/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 7, 215, 11, 234, 26, 44],⟨areaIndex (0,3,8),true,(21661/125000)⟩⟩, .regular ⟨.polynomial 64,[215, 12, 234, 27, 20, 222, 48],⟨areaIndex (0,3,7),true,(201123/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 223, 3, 5, 62, 226, 50],⟨areaIndex (0,2,7),true,(253629/1000000)⟩⟩, .regular ⟨.polynomial 9,[26, 6, 30, 227, 233, 224, 51],⟨areaIndex (2,5,7),true,(35009/125000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 219, 231, 9, 239, 234, 200],⟨areaIndex (0,1,8),true,(11921/40000)⟩⟩, .regular ⟨.polynomial 12,[33, 217, 230, 232, 51, 15, 21],⟨areaIndex (2,4,8),true,(166867/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[19, 0, 57, 16, 229, 218, 51],⟨areaIndex (4,8,9),true,(141019/1000000)⟩⟩, .regular ⟨.polynomial 44,[35, 29, 237, 59, 53, 223, 52],⟨areaIndex (1,4,9),true,(252531/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(252531/500000)⟩, ⟨areaIndex (4,8,9),true,(141019/1000000)⟩, ⟨areaIndex (2,4,8),true,(166867/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(11921/40000)⟩, ⟨areaIndex (2,5,7),true,(35009/125000)⟩, ⟨areaIndex (0,2,7),true,(253629/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(201123/1000000)⟩, ⟨areaIndex (0,3,8),true,(21661/125000)⟩, ⟨areaIndex (0,2,8),true,(373753/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(18653/50000)⟩, ⟨areaIndex (0,3,8),true,(161759/1000000)⟩, ⟨areaIndex (1,2,7),true,(82343/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 65,[36, 220, 34, 12, 28, 223, 56],⟨areaIndex (2,5,8),true,(146017/500000)⟩⟩, .regular ⟨.polynomial 45,[225, 13, 1, 224, 21, 221, 57],⟨areaIndex (5,8,9),true,(34083/200000)⟩⟩,
   .regular ⟨.polynomial 66,[235, 243, 15, 229, 16, 224, 215],⟨areaIndex (5,7,9),true,(20347/200000)⟩⟩, .regular ⟨.polynomial 46,[37, 0, 34, 230, 20, 225, 56],⟨areaIndex (4,7,9),true,(79067/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 247, 239],⟨areaIndex (0,1,4),true,(19361/40000)⟩⟩, .regular ⟨.polynomial 67,[10, 11, 237],⟨areaIndex (0,2,3),true,(68469/125000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 249, 8],⟨areaIndex (0,2,4),true,(31681/50000)⟩⟩, .regular ⟨.polynomial 48,[14, 250, 25],⟨areaIndex (0,3,4),true,(392587/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 245, 240],⟨areaIndex (1,2,3),true,(175343/500000)⟩⟩, .regular ⟨.polynomial 16,[244, 21, 229],⟨areaIndex (1,4,5),true,(430831/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[242, 14, 32],⟨areaIndex (2,3,5),true,(612489/1000000)⟩⟩, .regular ⟨.polynomial 68,[15, 238, 8],⟨areaIndex (2,5,9),true,(474807/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(474807/1000000)⟩, ⟨areaIndex (2,3,5),true,(612489/1000000)⟩, ⟨areaIndex (1,4,5),true,(430831/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(175343/500000)⟩, ⟨areaIndex (0,3,4),true,(392587/1000000)⟩, ⟨areaIndex (0,2,4),true,(31681/50000)⟩,
   ⟨areaIndex (0,2,3),true,(68469/125000)⟩, ⟨areaIndex (0,1,4),true,(19361/40000)⟩, ⟨areaIndex (4,7,9),true,(79067/500000)⟩,
   ⟨areaIndex (5,7,9),true,(20347/200000)⟩, ⟨areaIndex (5,8,9),true,(34083/200000)⟩, ⟨areaIndex (2,5,8),true,(146017/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 69,[30, 235, 232],⟨areaIndex (3,4,5),true,(312299/1000000)⟩⟩, .regular ⟨.polynomial 76,[233, 14, 11],⟨areaIndex (4,5,9),true,(202217/500000)⟩⟩,
   .regular ⟨.polynomial 52,[6],⟨areaIndex (0,1,3),false,(607413/1000000)⟩⟩, .regular ⟨.polynomial 20,[41],⟨areaIndex (0,1,4),false,(6939/12500)⟩⟩,
   .regular ⟨.polynomial 20,[11],⟨areaIndex (1,3,4),false,(20639/40000)⟩⟩, .regular ⟨.polynomial 77,[3],⟨areaIndex (2,5,9),false,(297783/500000)⟩⟩,
   .regular ⟨.polynomial 77,[6],⟨areaIndex (4,5,9),false,(525193/1000000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (1,2,5),true,(175343/500000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,3,5),false,(687701/1000000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (3,4,5),false,(387511/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[56],⟨areaIndex (2,4,5),false,(653937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[7, 258, 266, 26, 8, 6],⟨areaIndex (1,3,8),false,(456563/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(456563/1000000)⟩, ⟨areaIndex (2,4,5),false,(653937/1000000)⟩, ⟨areaIndex (3,4,5),false,(387511/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(687701/1000000)⟩, ⟨areaIndex (1,2,5),true,(175343/500000)⟩, ⟨areaIndex (4,5,9),false,(525193/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(297783/500000)⟩, ⟨areaIndex (1,3,4),false,(20639/40000)⟩, ⟨areaIndex (0,1,4),false,(6939/12500)⟩,
   ⟨areaIndex (0,1,3),false,(607413/1000000)⟩, ⟨areaIndex (4,5,9),true,(202217/500000)⟩, ⟨areaIndex (3,4,5),true,(312299/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[8, 259, 267, 27, 18, 15, 58],⟨areaIndex (2,3,8),true,(190313/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[9, 260, 268, 28, 18, 53],⟨areaIndex (2,4,8),true,(172151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[10, 261, 269, 29, 40, 6, 3],⟨areaIndex (2,5,8),false,(11017/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[11, 262, 270, 30, 32, 38, 256],⟨areaIndex (2,7,8),true,(1649/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[12, 263, 271, 31, 20, 54],⟨areaIndex (3,4,8),true,(140301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[13, 264, 272, 32, 56, 49, 253],⟨areaIndex (3,8,9),true,(126087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[241, 257, 271, 35, 22, 64, 254],⟨areaIndex (3,4,7),true,(83529/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[242, 258, 272, 36, 44, 20, 52],⟨areaIndex (3,5,7),true,(3898/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[243, 259, 273, 37, 39, 7, 2],⟨areaIndex (3,7,8),true,(166521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[58, 265, 270, 44, 45, 32, 256],⟨areaIndex (5,7,8),true,(155533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[57, 3, 263, 266, 14, 272, 24],⟨areaIndex (1,5,7),true,(421979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[14, 3, 39, 267, 248, 48],⟨areaIndex (0,3,7),false,(363143/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(363143/1000000)⟩, ⟨areaIndex (1,5,7),true,(421979/1000000)⟩, ⟨areaIndex (5,7,8),true,(155533/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(166521/1000000)⟩, ⟨areaIndex (3,5,7),true,(3898/15625)⟩, ⟨areaIndex (3,4,7),true,(83529/500000)⟩,
   ⟨areaIndex (3,8,9),true,(126087/1000000)⟩, ⟨areaIndex (3,4,8),true,(140301/1000000)⟩, ⟨areaIndex (2,7,8),true,(1649/12500)⟩,
   ⟨areaIndex (2,5,8),false,(11017/31250)⟩, ⟨areaIndex (2,4,8),true,(172151/1000000)⟩, ⟨areaIndex (2,3,8),true,(190313/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[15, 4, 40, 268, 27, 16],⟨areaIndex (1,2,7),true,(47561/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[16, 5, 41, 269, 53, 20, 27],⟨areaIndex (1,4,7),false,(447581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[17, 6, 42, 270, 269, 26],⟨areaIndex (2,7,9),true,(25521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[18, 7, 43, 271, 18],⟨areaIndex (3,5,7),false,(314629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[22, 37, 1, 44, 74, 27, 264],⟨areaIndex (3,4,7),true,(173817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[19, 261, 264, 12, 32, 69, 21],⟨areaIndex (1,2,8),true,(36107/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[20, 262, 265, 13, 280, 32],⟨areaIndex (1,5,8),true,(12443/50000)⟩⟩, .regular ⟨.polynomial 53,[50, 286, 14],⟨areaIndex (0,3,4),true,(406589/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 281, 276],⟨areaIndex (1,2,3),true,(94061/250000)⟩⟩, .regular ⟨.polynomial 1,[280, 2, 265],⟨areaIndex (1,4,5),true,(21743/50000)⟩⟩,
   .regular ⟨.polynomial 29,[278, 275, 5],⟨areaIndex (2,3,4),true,(359817/1000000)⟩⟩, .regular ⟨.polynomial 70,[279, 19, 14],⟨areaIndex (2,3,8),true,(391441/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(391441/1000000)⟩, ⟨areaIndex (2,3,4),true,(359817/1000000)⟩, ⟨areaIndex (1,4,5),true,(21743/50000)⟩,
   ⟨areaIndex (1,2,3),true,(94061/250000)⟩, ⟨areaIndex (0,3,4),true,(406589/1000000)⟩, ⟨areaIndex (1,5,8),true,(12443/50000)⟩,
   ⟨areaIndex (1,2,8),true,(36107/100000)⟩, ⟨areaIndex (3,4,7),true,(173817/1000000)⟩, ⟨areaIndex (3,5,7),false,(314629/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25521/250000)⟩, ⟨areaIndex (1,4,7),false,(447581/1000000)⟩, ⟨areaIndex (1,2,7),true,(47561/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[22, 47, 268],⟨areaIndex (2,4,5),true,(111437/200000)⟩⟩, .regular ⟨.polynomial 78,[278, 10, 45],⟨areaIndex (2,4,9),true,(176609/500000)⟩⟩,
   .regular ⟨.polynomial 79,[54, 11, 47],⟨areaIndex (2,5,9),true,(483891/1000000)⟩⟩, .regular ⟨.polynomial 55,[22, 274, 271],⟨areaIndex (3,4,5),true,(326301/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 3, 32, 5, 31],⟨areaIndex (1,2,4),true,(488323/1000000)⟩⟩, .regular ⟨.polynomial 34,[8, 1, 291, 6, 32],⟨areaIndex (1,3,4),true,(123913/250000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 2, 292, 7, 37],⟨areaIndex (2,3,5),true,(330307/500000)⟩⟩, .regular ⟨.polynomial 34,[38, 34, 293, 8, 3],⟨areaIndex (1,2,3),false,(104769/250000)⟩⟩,
   .regular ⟨.polynomial 34,[39, 35, 294, 9, 11],⟨areaIndex (3,4,5),false,(363447/1000000)⟩⟩, .regular ⟨.polynomial 34,[40, 36, 12, 5, 10],⟨areaIndex (1,3,5),false,(644961/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[4, 290, 295, 11, 2],⟨areaIndex (3,4,7),true,(94921/500000)⟩⟩, .regular ⟨.polynomial 81,[14, 282, 297, 11, 38],⟨areaIndex (1,3,8),true,(79177/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(79177/200000)⟩, ⟨areaIndex (3,4,7),true,(94921/500000)⟩, ⟨areaIndex (1,3,5),false,(644961/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(363447/1000000)⟩, ⟨areaIndex (1,2,3),false,(104769/250000)⟩, ⟨areaIndex (2,3,5),true,(330307/500000)⟩,
   ⟨areaIndex (1,3,4),true,(123913/250000)⟩, ⟨areaIndex (1,2,4),true,(488323/1000000)⟩, ⟨areaIndex (3,4,5),true,(326301/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(483891/1000000)⟩, ⟨areaIndex (2,4,9),true,(176609/500000)⟩, ⟨areaIndex (2,4,5),true,(111437/200000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 72,[298, 1, 297, 8, 43],⟨areaIndex (3,5,7),true,(281821/1000000)⟩⟩, .regular ⟨.polynomial 72,[44, 21, 298, 9, 299],⟨areaIndex (3,4,7),false,(217771/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[8, 284, 299, 286, 0],⟨areaIndex (1,3,9),true,(125693/500000)⟩⟩, .regular ⟨.polynomial 83,[3, 287, 0, 34, 46],⟨areaIndex (3,8,9),true,(13971/100000)⟩⟩,
   .regular ⟨.polynomial 84,[12, 286, 288, 3, 2],⟨areaIndex (3,5,9),true,(2597/10000)⟩⟩, .regular ⟨.polynomial 73,[60, 18, 21, 12, 48],⟨areaIndex (0,2,4),true,(144467/200000)⟩⟩,
   .regular ⟨.polynomial 85,[0, 14, 310, 19, 43],⟨areaIndex (0,3,4),true,(411601/1000000)⟩⟩, .regular ⟨.polynomial 74,[50, 44, 21, 20, 15],⟨areaIndex (1,2,4),false,(110907/200000)⟩⟩,
   .regular ⟨.polynomial 60,[318, 13, 81, 48, 10],⟨areaIndex (0,2,5),true,(6033/31250)⟩⟩, .regular ⟨.polynomial 39,[0, 292, 311, 14, 42],⟨areaIndex (0,3,5),true,(45039/200000)⟩⟩,
   .regular ⟨.polynomial 86,[1, 5, 0, 19, 49],⟨areaIndex (0,5,9),true,(231359/1000000)⟩⟩, .regular ⟨.polynomial 87,[2, 37, 313, 75, 44],⟨areaIndex (0,5,7),true,(159053/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(159053/1000000)⟩, ⟨areaIndex (0,5,9),true,(231359/1000000)⟩, ⟨areaIndex (0,3,5),true,(45039/200000)⟩,
   ⟨areaIndex (0,2,5),true,(6033/31250)⟩, ⟨areaIndex (1,2,4),false,(110907/200000)⟩, ⟨areaIndex (0,3,4),true,(411601/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(144467/200000)⟩, ⟨areaIndex (3,5,9),true,(2597/10000)⟩, ⟨areaIndex (3,8,9),true,(13971/100000)⟩,
   ⟨areaIndex (1,3,9),true,(125693/500000)⟩, ⟨areaIndex (3,4,7),false,(217771/1000000)⟩, ⟨areaIndex (3,5,7),true,(281821/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 88,[52, 20, 26, 17, 49],⟨areaIndex (1,3,5),true,(122857/200000)⟩⟩, .regular ⟨.polynomial 88,[53, 21, 27, 18, 15],⟨areaIndex (2,4,5),true,(311417/500000)⟩⟩,
   .regular ⟨.polynomial 88,[16, 51, 54, 22, 19],⟨areaIndex (1,4,5),false,(232613/500000)⟩⟩, .regular ⟨.polynomial 89,[17, 48, 55, 298, 20],⟨areaIndex (1,5,8),false,(147411/500000)⟩⟩,
   .regular ⟨.polynomial 90,[56, 11, 3, 25, 55],⟨areaIndex (1,5,9),true,(70583/125000)⟩⟩, .regular ⟨.polynomial 91,[31, 16, 42, 25, 19],⟨areaIndex (4,5,7),true,(25219/62500)⟩⟩,
   .regular ⟨.polynomial 6,[5, 298, 32, 301, 21],⟨areaIndex (1,5,8),true,(134229/500000)⟩⟩, .regular ⟨.polynomial 7,[24, 299, 5, 302, 22],⟨areaIndex (2,5,8),true,(82103/250000)⟩⟩,
   .regular ⟨.polynomial 7,[25, 300, 6, 303, 53],⟨areaIndex (3,4,5),true,(338569/1000000)⟩⟩, .regular ⟨.polynomial 92,[60, 62, 7, 16, 0],⟨areaIndex (2,5,9),false,(294513/500000)⟩⟩,
   .regular ⟨.polynomial 93,[0, 42, 86, 17, 27],⟨areaIndex (5,7,9),false,(170433/1000000)⟩⟩, .regular ⟨.polynomial 94,[56, 64, 32, 303, 9],⟨areaIndex (5,8,9),false,(225023/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(225023/1000000)⟩, ⟨areaIndex (5,7,9),false,(170433/1000000)⟩, ⟨areaIndex (2,5,9),false,(294513/500000)⟩,
   ⟨areaIndex (3,4,5),true,(338569/1000000)⟩, ⟨areaIndex (2,5,8),true,(82103/250000)⟩, ⟨areaIndex (1,5,8),true,(134229/500000)⟩,
   ⟨areaIndex (4,5,7),true,(25219/62500)⟩, ⟨areaIndex (1,5,9),true,(70583/125000)⟩, ⟨areaIndex (1,5,8),false,(147411/500000)⟩,
   ⟨areaIndex (1,4,5),false,(232613/500000)⟩, ⟨areaIndex (2,4,5),true,(311417/500000)⟩, ⟨areaIndex (1,3,5),true,(122857/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 95,[12, 306, 325, 23, 48],⟨areaIndex (5,7,9),true,(56453/500000)⟩⟩, .regular ⟨.polynomial 40,[322, 89, 50, 317, 45],⟨areaIndex (1,2,7),true,(51879/250000)⟩⟩,
   .regular ⟨.polynomial 96,[318, 8, 315, 25, 24],⟨areaIndex (2,5,7),true,(29267/100000)⟩⟩, .regular ⟨.polynomial 97,[319, 2, 0, 309, 47],⟨areaIndex (2,7,9),true,(59941/500000)⟩⟩,
   .regular ⟨.polynomial 98,[46, 308, 323, 8, 12],⟨areaIndex (2,4,8),true,(217493/1000000)⟩⟩, .regular ⟨.polynomial 99,[41, 309, 0, 312, 62],⟨areaIndex (3,4,8),true,(80317/500000)⟩⟩,
   .regular ⟨.polynomial 100,[19, 312, 331, 25, 7],⟨areaIndex (0,3,9),true,(53591/200000)⟩⟩, .regular ⟨.polynomial 101,[46, 335, 36, 86, 71, 24, 33],⟨areaIndex (0,2,4),true,(30953/40000)⟩⟩,
   .regular ⟨.polynomial 102,[19, 335, 315, 87, 32, 336, 16],⟨areaIndex (0,3,4),true,(94267/200000)⟩⟩, .regular ⟨.polynomial 103,[28, 88, 16, 0, 30, 337, 35],⟨areaIndex (0,4,9),true,(3219/5000)⟩⟩,
   .regular ⟨.polynomial 62,[39, 337, 317, 2, 46, 338, 67],⟨areaIndex (0,3,4),true,(481661/1000000)⟩⟩, .regular ⟨.polynomial 104,[327, 345, 332, 26, 9, 25, 39],⟨areaIndex (0,5,7),true,(174991/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(174991/1000000)⟩, ⟨areaIndex (0,3,4),true,(481661/1000000)⟩, ⟨areaIndex (0,4,9),true,(3219/5000)⟩,
   ⟨areaIndex (0,3,4),true,(94267/200000)⟩, ⟨areaIndex (0,2,4),true,(30953/40000)⟩, ⟨areaIndex (0,3,9),true,(53591/200000)⟩,
   ⟨areaIndex (3,4,8),true,(80317/500000)⟩, ⟨areaIndex (2,4,8),true,(217493/1000000)⟩, ⟨areaIndex (2,7,9),true,(59941/500000)⟩,
   ⟨areaIndex (2,5,7),true,(29267/100000)⟩, ⟨areaIndex (1,2,7),true,(51879/250000)⟩, ⟨areaIndex (5,7,9),true,(56453/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 105,[49, 337, 325, 5, 328, 2, 34],⟨areaIndex (0,2,9),true,(54303/100000)⟩⟩, .regular ⟨.polynomial 106,[317, 52, 320, 44, 7, 77, 40],⟨areaIndex (1,2,8),true,(188111/500000)⟩⟩,
   .regular ⟨.polynomial 107,[310, 40, 51, 348, 3, 78, 52],⟨areaIndex (0,2,3),false,(818031/1000000)⟩⟩, .regular ⟨.polynomial 108,[49, 349, 5, 79, 2, 53, 311],⟨areaIndex (1,5,9),true,(285881/500000)⟩⟩,
   .regular ⟨.polynomial 109,[53, 21, 19, 2, 45, 335, 76],⟨areaIndex (2,4,5),true,(625127/1000000)⟩⟩, .regular ⟨.polynomial 109,[54, 22, 20, 3, 46, 336, 78],⟨areaIndex (1,3,8),true,(13639/31250)⟩⟩,
   .regular ⟨.polynomial 110,[83, 78, 37, 337, 326, 23, 21],⟨areaIndex (1,8,9),false,(11263/20000)⟩⟩, .regular ⟨.polynomial 111,[7, 334, 344, 48, 32, 335, 4],⟨areaIndex (5,7,9),true,(1213/10000)⟩⟩,
   .regular ⟨.polynomial 112,[324, 59, 25, 57, 339, 49, 29],⟨areaIndex (2,3,8),true,(207451/500000)⟩⟩, .regular ⟨.polynomial 113,[1, 58, 327, 4, 40, 334, 65],⟨areaIndex (2,4,9),true,(50033/125000)⟩⟩,
   .regular ⟨.polynomial 114,[3, 85, 42, 86, 43, 26, 4],⟨areaIndex (2,5,9),false,(585927/1000000)⟩⟩, .regular ⟨.polynomial 9,[26, 21, 61, 339, 34, 336, 90],⟨areaIndex (2,5,7),true,(65053/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(65053/200000)⟩, ⟨areaIndex (2,5,9),false,(585927/1000000)⟩, ⟨areaIndex (2,4,9),true,(50033/125000)⟩,
   ⟨areaIndex (2,3,8),true,(207451/500000)⟩, ⟨areaIndex (5,7,9),true,(1213/10000)⟩, ⟨areaIndex (1,8,9),false,(11263/20000)⟩,
   ⟨areaIndex (1,3,8),true,(13639/31250)⟩, ⟨areaIndex (2,4,5),true,(625127/1000000)⟩, ⟨areaIndex (1,5,9),true,(285881/500000)⟩,
   ⟨areaIndex (0,2,3),false,(818031/1000000)⟩, ⟨areaIndex (1,2,8),true,(188111/500000)⟩, ⟨areaIndex (0,2,9),true,(54303/100000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 115,[328, 22, 29, 337, 343, 0, 33],⟨areaIndex (2,7,8),true,(160169/1000000)⟩⟩, .regular ⟨.polynomial 116,[5, 4, 331, 29, 44, 0, 69],⟨areaIndex (2,8,9),true,(194619/500000)⟩⟩,
   .regular ⟨.polynomial 117,[2, 334, 6, 63, 22, 29, 48],⟨areaIndex (2,5,9),true,(525707/1000000)⟩⟩, .regular ⟨.polynomial 117,[3, 335, 7, 64, 23, 30, 4],⟨areaIndex (3,4,7),true,(195389/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[11, 349, 66, 344, 92, 0, 72],⟨areaIndex (1,2,4),true,(265549/500000)⟩⟩, .regular ⟨.polynomial 118,[45, 73, 12, 350, 67, 345, 93],⟨areaIndex (3,4,7),false,(6763/31250)⟩⟩,
   .regular ⟨.polynomial 119,[91, 90, 1, 337, 94, 24, 9],⟨areaIndex (1,4,5),false,(464783/1000000)⟩⟩, .regular ⟨.polynomial 120,[335, 52, 36, 339, 350, 50, 0],⟨areaIndex (3,8,9),true,(155981/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[71, 336, 61, 351, 96, 26, 58],⟨areaIndex (2,4,8),true,(236851/1000000)⟩⟩, .regular ⟨.polynomial 75,[52, 0, 6, 27, 348, 337, 96],⟨areaIndex (4,8,9),true,(44963/200000)⟩⟩,
   .regular ⟨.polynomial 65,[101, 91, 73, 338, 5, 341, 39],⟨areaIndex (2,3,4),false,(5676/15625)⟩⟩, .regular ⟨.polynomial 65,[74, 339, 72, 40, 6, 342, 92],⟨areaIndex (1,3,4),true,(10267/20000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(10267/20000)⟩, ⟨areaIndex (2,3,4),false,(5676/15625)⟩, ⟨areaIndex (4,8,9),true,(44963/200000)⟩,
   ⟨areaIndex (2,4,8),true,(236851/1000000)⟩, ⟨areaIndex (3,8,9),true,(155981/1000000)⟩, ⟨areaIndex (1,4,5),false,(464783/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(6763/31250)⟩, ⟨areaIndex (1,2,4),true,(265549/500000)⟩, ⟨areaIndex (3,4,7),true,(195389/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(525707/1000000)⟩, ⟨areaIndex (2,8,9),true,(194619/500000)⟩, ⟨areaIndex (2,7,8),true,(160169/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 65,[75, 340, 73, 41, 7, 343, 103],⟨areaIndex (2,5,8),true,(1403/4000)⟩⟩, .regular ⟨.polynomial 121,[345, 0, 15, 344, 352, 341, 2],⟨areaIndex (5,8,9),true,(216077/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[2, 0, 32, 22, 357, 57, 98],⟨areaIndex (4,5,9),true,(497017/1000000)⟩⟩, .regular ⟨.polynomial 123,[76, 19, 352, 58, 355, 0, 9],⟨areaIndex (2,5,9),true,(526857/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[77, 2, 34, 0, 7, 59, 105],⟨areaIndex (2,3,8),true,(426299/1000000)⟩⟩, .regular ⟨.polynomial 66,[70, 366, 55, 37, 56, 347, 26],⟨areaIndex (5,7,9),true,(130053/1000000)⟩⟩,
   .regular ⟨.polynomial 125,[349, 38, 5, 348, 1, 0, 105],⟨areaIndex (7,8,9),true,(144263/1000000)⟩⟩, .regular ⟨.polynomial 126,[14, 5, 81, 17, 107, 9, 104],⟨areaIndex (1,8,9),true,(554887/1000000)⟩⟩,
   .regular ⟨.polynomial 126,[105, 25, 15, 6, 108, 10, 82],⟨areaIndex (2,8,9),false,(401663/1000000)⟩⟩, .regular ⟨.polynomial 127,[91, 0, 16, 2, 358, 1, 11],⟨areaIndex (1,2,7),false,(5733/25000)⟩⟩,
   .regular ⟨.polynomial 128,[110, 3, 22, 2, 0, 46, 1],⟨areaIndex (1,5,7),true,(446827/1000000)⟩⟩, .regular ⟨.polynomial 129,[91, 28, 0, 15, 368, 9, 4],⟨areaIndex (1,3,5),false,(30289/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,5),false,(30289/50000)⟩, ⟨areaIndex (1,5,7),true,(446827/1000000)⟩, ⟨areaIndex (1,2,7),false,(5733/25000)⟩,
   ⟨areaIndex (2,8,9),false,(401663/1000000)⟩, ⟨areaIndex (1,8,9),true,(554887/1000000)⟩, ⟨areaIndex (7,8,9),true,(144263/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(130053/1000000)⟩, ⟨areaIndex (2,3,8),true,(426299/1000000)⟩, ⟨areaIndex (2,5,9),true,(526857/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(497017/1000000)⟩, ⟨areaIndex (5,8,9),true,(216077/1000000)⟩, ⟨areaIndex (2,5,8),true,(1403/4000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  exact false_of_endpoints (l := 59) (u := 0)
    (index := areaIndex (1,3,5)) (low := (122857/200000))
    (high := (30289/50000)) hb28
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmppStage0
