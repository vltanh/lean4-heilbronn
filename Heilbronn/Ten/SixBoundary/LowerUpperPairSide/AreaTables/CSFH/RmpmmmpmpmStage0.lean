module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmpmStage0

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393881/1000000)⟩, ⟨areaIndex (2,3,4),false,(816959984387/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(795129/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(985695975837/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(872137478711/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(384601/500000)⟩,
   ⟨areaIndex (1,2,3),false,(332594098977/500000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(423452659891/500000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606119/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(127862521289/1000000000000)⟩,
   ⟨areaIndex (1,3,8),true,(33793765467/250000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606119/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(7750870057/62500000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(336405510603/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (384601/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (423452659891/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606119/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (127862521289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (33793765467/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606119/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,3,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 0 4 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 1 2 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 1 4 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 2 3 4

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,4,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 4 0 3 5 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 4 0 3 7 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 3 5 1 2 8 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 9 2 3 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,2,3,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,3,4,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,3,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,4,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,4,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (3,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,3,4) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 7 9 0 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,2,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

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
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[48, 43, 22],⟨areaIndex (0,2,4),true,(310013/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 31, 23],⟨areaIndex (1,2,8),false,(291601/500000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 32, 20],⟨areaIndex (1,3,4),true,(12847/40000)⟩⟩, .regular ⟨.polynomial 3,[38, 30, 37, 31, 9],⟨areaIndex (3,5,7),true,(169483/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 20, 39, 22, 4],⟨areaIndex (1,3,8),true,(43789/200000)⟩⟩, .regular ⟨.polynomial 5,[33, 22, 30, 24, 6],⟨areaIndex (3,5,9),true,(50379/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 25, 50, 41, 8],⟨areaIndex (0,3,5),true,(4141/40000)⟩⟩, .regular ⟨.polynomial 7,[42, 19, 39, 23, 7],⟨areaIndex (1,5,8),true,(173301/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 20, 32, 24, 8],⟨areaIndex (2,5,8),true,(208987/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 21, 25, 22, 9],⟨areaIndex (5,7,8),true,(26473/250000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 26, 32, 3, 53, 38, 10],⟨areaIndex (0,2,8),true,(240753/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 5, 21, 4, 53, 27, 11],⟨areaIndex (0,8,9),true,(28527/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(28527/250000)⟩, ⟨areaIndex (0,2,8),true,(240753/1000000)⟩, ⟨areaIndex (5,7,8),true,(26473/250000)⟩,
   ⟨areaIndex (2,5,8),true,(208987/1000000)⟩, ⟨areaIndex (1,5,8),true,(173301/1000000)⟩, ⟨areaIndex (0,3,5),true,(4141/40000)⟩,
   ⟨areaIndex (3,5,9),true,(50379/500000)⟩, ⟨areaIndex (1,3,8),true,(43789/200000)⟩, ⟨areaIndex (3,5,7),true,(169483/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(12847/40000)⟩, ⟨areaIndex (1,2,8),false,(291601/500000)⟩, ⟨areaIndex (0,2,4),true,(310013/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 28, 34, 47, 42, 40, 12],⟨areaIndex (1,2,8),true,(352099/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 29, 24, 48, 43, 9, 13],⟨areaIndex (1,7,8),true,(62251/250000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 54, 61, 34, 13, 29, 22],⟨areaIndex (4,7,9),true,(95317/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 58, 37],⟨areaIndex (0,2,4),true,(426753/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 4, 26],⟨areaIndex (0,4,9),true,(75027/250000)⟩⟩, .regular ⟨.polynomial 17,[4, 47, 39],⟨areaIndex (1,2,4),true,(538099/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 4, 29],⟨areaIndex (1,4,7),true,(108751/250000)⟩⟩, .regular ⟨.polynomial 19,[41, 10, 31],⟨areaIndex (2,4,5),true,(394987/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 40, 5],⟨areaIndex (2,4,9),true,(281317/1000000)⟩⟩, .regular ⟨.polynomial 21,[33, 32, 11],⟨areaIndex (4,5,7),true,(72973/250000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,9),false,(605013/1000000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,5),false,(718683/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(718683/1000000)⟩, ⟨areaIndex (2,4,9),false,(605013/1000000)⟩, ⟨areaIndex (4,5,7),true,(72973/250000)⟩,
   ⟨areaIndex (2,4,9),true,(281317/1000000)⟩, ⟨areaIndex (2,4,5),true,(394987/1000000)⟩, ⟨areaIndex (1,4,7),true,(108751/250000)⟩,
   ⟨areaIndex (1,2,4),true,(538099/1000000)⟩, ⟨areaIndex (0,4,9),true,(75027/250000)⟩, ⟨areaIndex (0,2,4),true,(426753/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(95317/1000000)⟩, ⟨areaIndex (1,7,8),true,(62251/250000)⟩, ⟨areaIndex (1,2,8),true,(352099/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 23 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [2, 24] ⟨areaIndex (3,5,7),true,(89753/500000)⟩, .regular ⟨.polynomial 24,[64],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 25,[45],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,4),false,(605013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[35, 48, 68, 77, 75, 57, 45],⟨areaIndex (3,4,7),true,(2857/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[36, 49, 69, 78, 75, 55, 43],⟨areaIndex (3,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[36, 57, 64, 67, 22, 21, 46],⟨areaIndex (5,7,8),true,(120443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[36, 53, 61, 18, 5, 7],⟨areaIndex (2,5,8),false,(511167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[36, 50, 62, 27, 84, 25, 76],⟨areaIndex (0,5,8),true,(47061/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[5, 4, 56, 60, 84, 17],⟨areaIndex (0,2,7),true,(117309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[6, 5, 57, 61, 73, 16],⟨areaIndex (1,2,7),true,(157/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 6, 58, 62, 63, 15],⟨areaIndex (2,5,7),true,(30777/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(30777/200000)⟩, ⟨areaIndex (1,2,7),true,(157/1250)⟩, ⟨areaIndex (0,2,7),true,(117309/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(47061/500000)⟩, ⟨areaIndex (2,5,8),false,(511167/1000000)⟩, ⟨areaIndex (5,7,8),true,(120443/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4717/40000)⟩, ⟨areaIndex (3,4,7),true,(2857/20000)⟩, ⟨areaIndex (2,3,4),false,(605013/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(89753/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[9, 11, 0, 63, 12, 36],⟨areaIndex (4,5,7),false,(556659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[37, 49, 53, 55, 82, 20, 78],⟨areaIndex (0,8,9),true,(1419/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[38, 50, 54, 56, 66, 18],⟨areaIndex (2,5,8),true,(236373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[39, 51, 55, 57, 54, 24, 48],⟨areaIndex (7,8,9),true,(93547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 9, 51, 52, 57, 34, 55],⟨areaIndex (3,8,9),true,(11787/125000)⟩⟩, .regular ⟨.polynomial 27,[7, 81, 61],⟨areaIndex (0,2,9),true,(303309/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[85, 4, 52],⟨areaIndex (0,4,9),true,(3279/10000)⟩⟩, .regular ⟨.polynomial 29,[8, 77, 70],⟨areaIndex (1,2,3),true,(779/2500)⟩⟩,
   .regular ⟨.polynomial 30,[71, 67, 15],⟨areaIndex (2,3,4),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 31,[72, 66, 15],⟨areaIndex (2,3,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 32,[68, 7, 58],⟨areaIndex (2,4,5),true,(422373/1000000)⟩⟩, .regular ⟨.polynomial 33,[68, 67, 7],⟨areaIndex (2,8,9),true,(279547/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(279547/1000000)⟩, ⟨areaIndex (2,4,5),true,(422373/1000000)⟩, ⟨areaIndex (2,3,8),true,(12157/40000)⟩,
   ⟨areaIndex (2,3,4),true,(6577/20000)⟩, ⟨areaIndex (1,2,3),true,(779/2500)⟩, ⟨areaIndex (0,4,9),true,(3279/10000)⟩,
   ⟨areaIndex (0,2,9),true,(303309/1000000)⟩, ⟨areaIndex (3,8,9),true,(11787/125000)⟩, ⟨areaIndex (7,8,9),true,(93547/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(236373/1000000)⟩, ⟨areaIndex (0,8,9),true,(1419/10000)⟩, ⟨areaIndex (4,5,7),false,(556659/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[4, 71, 30, 75, 20],⟨areaIndex (1,2,7),true,(32653/250000)⟩⟩, .regular ⟨.polynomial 35,[5, 65, 84, 3, 22],⟨areaIndex (1,3,8),true,(295691/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[78, 67, 75, 69, 22],⟨areaIndex (3,5,9),true,(17007/125000)⟩⟩, .regular ⟨.polynomial 36,[101, 67, 18, 79, 19],⟨areaIndex (0,3,5),true,(5141/40000)⟩⟩,
   .regular ⟨.polynomial 8,[80, 64, 5, 68, 52],⟨areaIndex (2,5,8),true,(242839/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 75, 83, 7, 51],⟨areaIndex (3,4,8),true,(95617/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 71, 11, 79, 31],⟨areaIndex (0,3,9),true,(48513/500000)⟩⟩, .regular ⟨.polynomial 39,[3, 77, 71, 39, 22, 10, 31],⟨areaIndex (0,3,8),true,(57461/500000)⟩⟩,
   .regular ⟨.polynomial 40,[71, 40, 96, 11, 1, 79, 33],⟨areaIndex (0,3,7),true,(65531/500000)⟩⟩, .regular ⟨.polynomial 10,[41, 73, 79, 5, 100, 85, 57],⟨areaIndex (0,2,8),true,(274219/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 74, 80, 93, 88, 86, 58],⟨areaIndex (1,2,8),true,(16531/40000)⟩⟩, .regular ⟨.polynomial 12,[41, 75, 81, 94, 89, 87, 57],⟨areaIndex (3,4,5),true,(69779/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(69779/250000)⟩, ⟨areaIndex (1,2,8),true,(16531/40000)⟩, ⟨areaIndex (0,2,8),true,(274219/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(65531/500000)⟩, ⟨areaIndex (0,3,8),true,(57461/500000)⟩, ⟨areaIndex (0,3,9),true,(48513/500000)⟩,
   ⟨areaIndex (3,4,8),true,(95617/1000000)⟩, ⟨areaIndex (2,5,8),true,(242839/1000000)⟩, ⟨areaIndex (0,3,5),true,(5141/40000)⟩,
   ⟨areaIndex (3,5,9),true,(17007/125000)⟩, ⟨areaIndex (1,3,8),true,(295691/1000000)⟩, ⟨areaIndex (1,2,7),true,(32653/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[1, 9, 12, 95, 96, 76, 33],⟨areaIndex (1,8,9),true,(324987/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 77, 72, 96, 91, 36, 61],⟨areaIndex (1,7,8),true,(57641/200000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 71, 2, 82, 15, 77, 35],⟨areaIndex (4,7,9),true,(1329/10000)⟩⟩, .regular ⟨.polynomial 43,[29, 6, 90],⟨areaIndex (0,2,3),true,(341371/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 107, 86],⟨areaIndex (0,2,4),true,(460219/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 108, 11],⟨areaIndex (0,3,4),true,(303539/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 100, 93],⟨areaIndex (1,2,3),true,(79153/250000)⟩⟩, .regular ⟨.polynomial 17,[8, 97, 89],⟨areaIndex (1,2,4),true,(23971/40000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 98, 14],⟨areaIndex (1,3,4),true,(121077/250000)⟩⟩, .regular ⟨.polynomial 18,[99, 7, 80],⟨areaIndex (1,4,7),true,(94841/200000)⟩⟩,
   .regular ⟨.polynomial 47,[100, 9, 80],⟨areaIndex (1,4,9),true,(510987/1000000)⟩⟩, .regular ⟨.polynomial 19,[93, 18, 83],⟨areaIndex (2,4,5),true,(428839/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(428839/1000000)⟩, ⟨areaIndex (1,4,9),true,(510987/1000000)⟩, ⟨areaIndex (1,4,7),true,(94841/200000)⟩,
   ⟨areaIndex (1,3,4),true,(121077/250000)⟩, ⟨areaIndex (1,2,4),true,(23971/40000)⟩, ⟨areaIndex (1,2,3),true,(79153/250000)⟩,
   ⟨areaIndex (0,3,4),true,(303539/1000000)⟩, ⟨areaIndex (0,2,4),true,(460219/1000000)⟩, ⟨areaIndex (0,2,3),true,(341371/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(1329/10000)⟩, ⟨areaIndex (1,7,8),true,(57641/200000)⟩, ⟨areaIndex (1,8,9),true,(324987/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[95, 92, 9],⟨areaIndex (2,4,9),true,(3189/10000)⟩⟩, .regular ⟨.polynomial 48,[19, 89, 85],⟨areaIndex (3,4,5),true,(281617/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[5],⟨areaIndex (0,1,4),false,(128923/250000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,9),false,(571161/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9],⟨areaIndex (1,2,5),true,(79153/250000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,5),false,(718383/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[33],⟨areaIndex (2,4,5),false,(13423/20000)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,4),false,(571161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[87, 100, 120, 46, 14, 35, 97],⟨areaIndex (3,4,7),true,(76409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[88, 101, 121, 47, 29, 109, 30],⟨areaIndex (3,5,7),true,(96899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[89, 102, 122, 48, 26, 36, 41],⟨areaIndex (3,7,8),true,(125151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[89, 110, 117, 34, 75, 30, 99],⟨areaIndex (5,7,8),true,(5007/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(5007/40000)⟩, ⟨areaIndex (3,7,8),true,(125151/1000000)⟩, ⟨areaIndex (3,5,7),true,(96899/500000)⟩,
   ⟨areaIndex (3,4,7),true,(76409/500000)⟩, ⟨areaIndex (2,3,4),false,(571161/1000000)⟩, ⟨areaIndex (2,4,5),false,(13423/20000)⟩,
   ⟨areaIndex (2,3,5),false,(718383/1000000)⟩, ⟨areaIndex (1,2,5),true,(79153/250000)⟩, ⟨areaIndex (2,4,9),false,(571161/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(128923/250000)⟩, ⟨areaIndex (3,4,5),true,(281617/1000000)⟩, ⟨areaIndex (2,4,9),true,(3189/10000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[89, 106, 114, 25, 7, 5],⟨areaIndex (2,5,8),false,(470581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[90, 107, 115, 26, 16, 40],⟨areaIndex (3,4,8),true,(49157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[91, 108, 116, 27, 15, 13],⟨areaIndex (4,8,9),true,(100337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[91, 1, 117, 37, 139, 35, 131],⟨areaIndex (0,5,8),true,(24197/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 7, 111, 115, 24, 23],⟨areaIndex (0,2,7),true,(130519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 8, 112, 116, 22, 21],⟨areaIndex (1,2,7),true,(14913/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 9, 113, 117, 11, 90],⟨areaIndex (4,5,7),false,(516723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[11, 10, 114, 118, 15, 108],⟨areaIndex (4,7,9),false,(370019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[92, 104, 108, 6, 37, 49, 133],⟨areaIndex (0,8,9),true,(149413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[93, 105, 109, 7, 121, 21],⟨areaIndex (2,5,8),true,(48873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 10, 105, 106, 111, 43, 109],⟨areaIndex (3,8,9),true,(100749/1000000)⟩⟩, .regular ⟨.polynomial 50,[6, 38, 122],⟨areaIndex (0,2,3),true,(354581/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(354581/1000000)⟩, ⟨areaIndex (3,8,9),true,(100749/1000000)⟩, ⟨areaIndex (2,5,8),true,(48873/200000)⟩,
   ⟨areaIndex (0,8,9),true,(149413/1000000)⟩, ⟨areaIndex (4,7,9),false,(370019/1000000)⟩, ⟨areaIndex (4,5,7),false,(516723/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(14913/100000)⟩, ⟨areaIndex (0,2,7),true,(130519/1000000)⟩, ⟨areaIndex (0,5,8),true,(24197/250000)⟩,
   ⟨areaIndex (4,8,9),true,(100337/1000000)⟩, ⟨areaIndex (3,4,8),true,(49157/500000)⟩, ⟨areaIndex (2,5,8),false,(470581/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[139, 3, 9],⟨areaIndex (0,4,9),true,(1371/4000)⟩⟩, .regular ⟨.polynomial 29,[7, 131, 124],⟨areaIndex (1,2,3),true,(33513/100000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 128, 12],⟨areaIndex (1,3,4),true,(97401/200000)⟩⟩, .regular ⟨.polynomial 30,[126, 122, 18],⟨areaIndex (2,3,4),true,(169409/500000)⟩⟩,
   .regular ⟨.polynomial 31,[127, 121, 17],⟨areaIndex (2,3,8),true,(311151/1000000)⟩⟩, .regular ⟨.polynomial 32,[123, 7, 113],⟨areaIndex (2,4,5),true,(86073/200000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 118, 114],⟨areaIndex (3,4,5),true,(142157/500000)⟩⟩, .regular ⟨.polynomial 52,[156, 147, 155, 38, 28],⟨areaIndex (0,2,5),true,(99767/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 127, 39, 131, 24],⟨areaIndex (0,2,7),true,(13267/100000)⟩⟩, .regular ⟨.polynomial 34,[7, 128, 37, 132, 25],⟨areaIndex (1,2,7),true,(30429/200000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 122, 141, 5, 28],⟨areaIndex (1,3,8),true,(305911/1000000)⟩⟩, .regular ⟨.polynomial 5,[135, 124, 132, 4, 27],⟨areaIndex (3,5,9),true,(28997/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(28997/200000)⟩, ⟨areaIndex (1,3,8),true,(305911/1000000)⟩, ⟨areaIndex (1,2,7),true,(30429/200000)⟩,
   ⟨areaIndex (0,2,7),true,(13267/100000)⟩, ⟨areaIndex (0,2,5),true,(99767/1000000)⟩, ⟨areaIndex (3,4,5),true,(142157/500000)⟩,
   ⟨areaIndex (2,4,5),true,(86073/200000)⟩, ⟨areaIndex (2,3,8),true,(311151/1000000)⟩, ⟨areaIndex (2,3,4),true,(169409/500000)⟩,
   ⟨areaIndex (1,3,4),true,(97401/200000)⟩, ⟨areaIndex (1,2,3),true,(33513/100000)⟩, ⟨areaIndex (0,4,9),true,(1371/4000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 54,[9, 130, 138, 8, 113],⟨areaIndex (3,4,8),true,(19969/200000)⟩⟩, .regular ⟨.polynomial 36,[5, 125, 21, 137, 24],⟨areaIndex (0,3,5),true,(144381/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[138, 122, 8, 126, 110],⟨areaIndex (2,5,8),true,(122363/500000)⟩⟩, .regular ⟨.polynomial 55,[14, 126, 151, 128, 19],⟨areaIndex (0,3,9),true,(1369/12500)⟩⟩,
   .regular ⟨.polynomial 39,[2, 134, 128, 47, 24, 12, 33],⟨areaIndex (0,3,8),true,(132639/1000000)⟩⟩, .regular ⟨.polynomial 40,[128, 48, 153, 13, 1, 136, 37],⟨areaIndex (0,3,7),true,(4623/31250)⟩⟩,
   .regular ⟨.polynomial 10,[49, 130, 136, 4, 157, 142, 114],⟨areaIndex (0,2,8),true,(57173/200000)⟩⟩, .regular ⟨.polynomial 12,[47, 131, 137, 150, 145, 143, 115],⟨areaIndex (1,2,8),true,(427719/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[48, 132, 138, 151, 146, 144, 114],⟨areaIndex (3,4,5),true,(288871/1000000)⟩⟩, .regular ⟨.polynomial 13,[47, 133, 128, 152, 147, 35, 117],⟨areaIndex (1,7,8),true,(60167/200000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 4, 145],⟨areaIndex (0,2,3),true,(186803/500000)⟩⟩, .regular ⟨.polynomial 15,[4, 162, 141],⟨areaIndex (0,2,4),true,(94373/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(94373/200000)⟩, ⟨areaIndex (0,2,3),true,(186803/500000)⟩, ⟨areaIndex (1,7,8),true,(60167/200000)⟩,
   ⟨areaIndex (3,4,5),true,(288871/1000000)⟩, ⟨areaIndex (1,2,8),true,(427719/1000000)⟩, ⟨areaIndex (0,2,8),true,(57173/200000)⟩,
   ⟨areaIndex (0,3,7),true,(4623/31250)⟩, ⟨areaIndex (0,3,8),true,(132639/1000000)⟩, ⟨areaIndex (0,3,9),true,(1369/12500)⟩,
   ⟨areaIndex (2,5,8),true,(122363/500000)⟩, ⟨areaIndex (0,3,5),true,(144381/1000000)⟩, ⟨areaIndex (3,4,8),true,(19969/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[7, 163, 11],⟨areaIndex (0,3,4),true,(81371/250000)⟩⟩, .regular ⟨.polynomial 45,[15, 155, 148],⟨areaIndex (1,2,3),true,(67629/200000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 152, 144],⟨areaIndex (1,2,4),true,(613719/1000000)⟩⟩, .regular ⟨.polynomial 46,[16, 153, 14],⟨areaIndex (1,3,4),true,(124689/250000)⟩⟩,
   .regular ⟨.polynomial 18,[154, 6, 135],⟨areaIndex (1,4,7),true,(97367/200000)⟩⟩, .regular ⟨.polynomial 19,[147, 14, 137],⟨areaIndex (2,4,5),true,(215363/500000)⟩⟩,
   .regular ⟨.polynomial 22,[0],⟨areaIndex (2,4,9),false,(284637/500000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (1,2,5),true,(67629/200000)⟩⟩,
   .regular ⟨.polynomial 25,[11],⟨areaIndex (2,3,5),false,(711129/1000000)⟩⟩, .regular ⟨.polynomial 26,[29],⟨areaIndex (2,4,5),false,(330591/500000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(284637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[138, 151, 171, 26, 10, 31, 148],⟨areaIndex (3,4,7),true,(31419/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(31419/200000)⟩, ⟨areaIndex (2,3,4),false,(284637/500000)⟩, ⟨areaIndex (2,4,5),false,(330591/500000)⟩,
   ⟨areaIndex (2,3,5),false,(711129/1000000)⟩, ⟨areaIndex (1,2,5),true,(67629/200000)⟩, ⟨areaIndex (2,4,9),false,(284637/500000)⟩,
   ⟨areaIndex (2,4,5),true,(215363/500000)⟩, ⟨areaIndex (1,4,7),true,(97367/200000)⟩, ⟨areaIndex (1,3,4),true,(124689/250000)⟩,
   ⟨areaIndex (1,2,4),true,(613719/1000000)⟩, ⟨areaIndex (1,2,3),true,(67629/200000)⟩, ⟨areaIndex (0,3,4),true,(81371/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[139, 152, 172, 27, 22, 160, 24],⟨areaIndex (3,5,7),true,(51593/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[140, 153, 173, 28, 20, 32, 38],⟨areaIndex (3,7,8),true,(133217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[140, 161, 168, 28, 126, 23, 150],⟨areaIndex (5,7,8),true,(125439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[140, 157, 165, 19, 7, 5],⟨areaIndex (2,5,8),false,(460419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[141, 158, 166, 20, 12, 36],⟨areaIndex (3,4,8),true,(50633/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[141, 0, 167, 30, 189, 27, 181],⟨areaIndex (0,5,8),true,(49239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 6, 161, 165, 19, 18],⟨areaIndex (0,2,7),true,(138121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 7, 162, 166, 17, 16],⟨areaIndex (1,2,7),true,(77751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 8, 163, 167, 10, 140],⟨areaIndex (4,5,7),false,(1019/2000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[141, 153, 157, 4, 169, 15],⟨areaIndex (2,5,8),true,(244811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 7, 153, 154, 159, 34, 157],⟨areaIndex (3,8,9),true,(12811/125000)⟩⟩, .regular ⟨.polynomial 50,[4, 29, 170],⟨areaIndex (0,2,3),true,(379057/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(379057/1000000)⟩, ⟨areaIndex (3,8,9),true,(12811/125000)⟩, ⟨areaIndex (2,5,8),true,(244811/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(1019/2000)⟩, ⟨areaIndex (1,2,7),true,(77751/500000)⟩, ⟨areaIndex (0,2,7),true,(138121/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(49239/500000)⟩, ⟨areaIndex (3,4,8),true,(50633/500000)⟩, ⟨areaIndex (2,5,8),false,(460419/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125439/1000000)⟩, ⟨areaIndex (3,7,8),true,(133217/1000000)⟩, ⟨areaIndex (3,5,7),true,(51593/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 56,[31, 187, 7],⟨areaIndex (0,3,4),true,(65381/200000)⟩⟩, .regular ⟨.polynomial 29,[5, 179, 172],⟨areaIndex (1,2,3),true,(170751/500000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 176, 9],⟨areaIndex (1,3,4),true,(500177/1000000)⟩⟩, .regular ⟨.polynomial 30,[174, 170, 15],⟨areaIndex (2,3,4),true,(68619/200000)⟩⟩,
   .regular ⟨.polynomial 31,[175, 169, 14],⟨areaIndex (2,3,8),true,(319217/1000000)⟩⟩, .regular ⟨.polynomial 32,[171, 7, 161],⟨areaIndex (2,4,5),true,(430811/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 173, 30, 177, 19],⟨areaIndex (0,2,7),true,(139011/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 174, 28, 178, 20],⟨areaIndex (1,2,7),true,(3121/20000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 169, 7, 177, 21],⟨areaIndex (0,3,9),true,(11533/100000)⟩⟩, .regular ⟨.polynomial 35,[7, 169, 188, 4, 24],⟨areaIndex (1,3,8),true,(15837/50000)⟩⟩,
   .regular ⟨.polynomial 5,[182, 171, 179, 37, 23],⟨areaIndex (3,5,9),true,(14621/100000)⟩⟩, .regular ⟨.polynomial 54,[8, 177, 185, 7, 160],⟨areaIndex (3,4,8),true,(20391/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(20391/200000)⟩, ⟨areaIndex (3,5,9),true,(14621/100000)⟩, ⟨areaIndex (1,3,8),true,(15837/50000)⟩,
   ⟨areaIndex (0,3,9),true,(11533/100000)⟩, ⟨areaIndex (1,2,7),true,(3121/20000)⟩, ⟨areaIndex (0,2,7),true,(139011/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(430811/1000000)⟩, ⟨areaIndex (2,3,8),true,(319217/1000000)⟩, ⟨areaIndex (2,3,4),true,(68619/200000)⟩,
   ⟨areaIndex (1,3,4),true,(500177/1000000)⟩, ⟨areaIndex (1,2,3),true,(170751/500000)⟩, ⟨areaIndex (0,3,4),true,(65381/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 58,[208, 184, 46, 28, 159],⟨areaIndex (0,2,5),true,(106717/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 173, 19, 185, 21],⟨areaIndex (0,3,5),true,(151197/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[186, 170, 8, 174, 158],⟨areaIndex (2,5,8),true,(244831/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 181, 175, 39, 21, 11, 29],⟨areaIndex (0,3,8),true,(138739/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[175, 40, 200, 12, 7, 183, 33],⟨areaIndex (0,3,7),true,(151977/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 177, 183, 3, 204, 189, 161],⟨areaIndex (0,2,8),true,(18139/62500)⟩⟩,
   .regular ⟨.polynomial 12,[39, 178, 184, 197, 192, 190, 162],⟨areaIndex (1,2,8),true,(43113/100000)⟩⟩, .regular ⟨.polynomial 12,[40, 179, 185, 198, 193, 191, 161],⟨areaIndex (3,4,5),true,(11647/40000)⟩⟩,
   .regular ⟨.polynomial 13,[39, 180, 175, 199, 194, 31, 164],⟨areaIndex (1,7,8),true,(153393/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 4, 192],⟨areaIndex (0,2,3),true,(95997/250000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 209, 188],⟨areaIndex (0,2,4),true,(7441/15625)⟩⟩, .regular ⟨.polynomial 44,[7, 210, 11],⟨areaIndex (0,3,4),true,(166847/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(166847/500000)⟩, ⟨areaIndex (0,2,4),true,(7441/15625)⟩, ⟨areaIndex (0,2,3),true,(95997/250000)⟩,
   ⟨areaIndex (1,7,8),true,(153393/500000)⟩, ⟨areaIndex (3,4,5),true,(11647/40000)⟩, ⟨areaIndex (1,2,8),true,(43113/100000)⟩,
   ⟨areaIndex (0,2,8),true,(18139/62500)⟩, ⟨areaIndex (0,3,7),true,(151977/1000000)⟩, ⟨areaIndex (0,3,8),true,(138739/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(244831/1000000)⟩, ⟨areaIndex (0,3,5),true,(151197/1000000)⟩, ⟨areaIndex (0,2,5),true,(106717/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[16, 202, 195],⟨areaIndex (1,2,3),true,(6841/20000)⟩⟩, .regular ⟨.polynomial 17,[6, 199, 191],⟨areaIndex (1,2,4),true,(61713/100000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 200, 14],⟨areaIndex (1,3,4),true,(102339/200000)⟩⟩, .regular ⟨.polynomial 18,[201, 6, 182],⟨areaIndex (1,4,7),true,(246393/500000)⟩⟩,
   .regular ⟨.polynomial 19,[194, 13, 184],⟨areaIndex (2,4,5),true,(430831/1000000)⟩⟩, .regular ⟨.polynomial 22,[0],⟨areaIndex (2,4,9),false,(569169/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (1,2,5),true,(6841/20000)⟩⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (2,3,5),false,(28353/40000)⟩⟩,
   .regular ⟨.polynomial 26,[28],⟨areaIndex (2,4,5),false,(131381/200000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(569169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[185, 198, 218, 27, 10, 30, 195],⟨areaIndex (3,4,7),true,(9923/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[186, 199, 219, 28, 21, 207, 24],⟨areaIndex (3,5,7),true,(52127/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(52127/250000)⟩, ⟨areaIndex (3,4,7),true,(9923/62500)⟩, ⟨areaIndex (2,3,4),false,(569169/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(131381/200000)⟩, ⟨areaIndex (2,3,5),false,(28353/40000)⟩, ⟨areaIndex (1,2,5),true,(6841/20000)⟩,
   ⟨areaIndex (2,4,9),false,(569169/1000000)⟩, ⟨areaIndex (2,4,5),true,(430831/1000000)⟩, ⟨areaIndex (1,4,7),true,(246393/500000)⟩,
   ⟨areaIndex (1,3,4),true,(102339/200000)⟩, ⟨areaIndex (1,2,4),true,(61713/100000)⟩, ⟨areaIndex (1,2,3),true,(6841/20000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[187, 200, 220, 29, 20, 31, 37],⟨areaIndex (3,7,8),true,(34097/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[187, 208, 215, 29, 173, 22, 197],⟨areaIndex (5,7,8),true,(62727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[187, 204, 212, 19, 7, 5],⟨areaIndex (2,5,8),false,(91341/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[188, 205, 213, 20, 12, 35],⟨areaIndex (3,4,8),true,(103347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[188, 0, 214, 30, 236, 26, 228],⟨areaIndex (0,5,8),true,(19841/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 6, 208, 212, 19, 18],⟨areaIndex (0,2,7),true,(28111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 7, 209, 213, 17, 16],⟨areaIndex (1,2,7),true,(78363/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[9, 8, 210, 214, 9],⟨areaIndex (3,4,7),false,(383169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 9, 211, 215, 11, 188],⟨areaIndex (4,5,7),false,(506593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[189, 201, 205, 5, 217, 16],⟨areaIndex (2,5,8),true,(61209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 8, 201, 202, 207, 35, 205],⟨areaIndex (3,8,9),true,(6423/62500)⟩⟩, .regular ⟨.polynomial 50,[5, 30, 218],⟨areaIndex (0,2,3),true,(96383/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(96383/250000)⟩, ⟨areaIndex (3,8,9),true,(6423/62500)⟩, ⟨areaIndex (2,5,8),true,(61209/250000)⟩,
   ⟨areaIndex (4,5,7),false,(506593/1000000)⟩, ⟨areaIndex (3,4,7),false,(383169/1000000)⟩, ⟨areaIndex (1,2,7),true,(78363/500000)⟩,
   ⟨areaIndex (0,2,7),true,(28111/200000)⟩, ⟨areaIndex (0,5,8),true,(19841/200000)⟩, ⟨areaIndex (3,4,8),true,(103347/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(91341/200000)⟩, ⟨areaIndex (5,7,8),true,(62727/500000)⟩, ⟨areaIndex (3,7,8),true,(34097/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 56,[32, 235, 8],⟨areaIndex (0,3,4),true,(167543/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 227, 220],⟨areaIndex (1,2,3),true,(171363/500000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 224, 10],⟨areaIndex (1,3,4),true,(513087/1000000)⟩⟩, .regular ⟨.polynomial 30,[222, 218, 16],⟨areaIndex (2,3,4),true,(5387/15625)⟩⟩,
   .regular ⟨.polynomial 31,[223, 217, 15],⟨areaIndex (2,3,8),true,(80597/250000)⟩⟩, .regular ⟨.polynomial 32,[219, 7, 209],⟨areaIndex (2,4,5),true,(107709/250000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 221, 31, 225, 20],⟨areaIndex (0,2,7),true,(140807/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 222, 29, 226, 21],⟨areaIndex (1,2,7),true,(39209/250000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 215, 39, 217, 12],⟨areaIndex (0,3,9),true,(14777/125000)⟩⟩, .regular ⟨.polynomial 35,[7, 217, 236, 4, 25],⟨areaIndex (1,3,8),true,(320641/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[230, 219, 227, 38, 24],⟨areaIndex (3,5,9),true,(73307/500000)⟩⟩, .regular ⟨.polynomial 54,[8, 225, 233, 7, 208],⟨areaIndex (3,4,8),true,(51859/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(51859/500000)⟩, ⟨areaIndex (3,5,9),true,(73307/500000)⟩, ⟨areaIndex (1,3,8),true,(320641/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(14777/125000)⟩, ⟨areaIndex (1,2,7),true,(39209/250000)⟩, ⟨areaIndex (0,2,7),true,(140807/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(107709/250000)⟩, ⟨areaIndex (2,3,8),true,(80597/250000)⟩, ⟨areaIndex (2,3,4),true,(5387/15625)⟩,
   ⟨areaIndex (1,3,4),true,(513087/1000000)⟩, ⟨areaIndex (1,2,3),true,(171363/500000)⟩, ⟨areaIndex (0,3,4),true,(167543/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 58,[256, 232, 46, 29, 207],⟨areaIndex (0,2,5),true,(54827/500000)⟩⟩, .regular ⟨.polynomial 36,[0, 221, 20, 233, 22],⟨areaIndex (0,3,5),true,(153989/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[234, 218, 8, 222, 206],⟨areaIndex (2,5,8),true,(244837/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 229, 223, 40, 22, 11, 30],⟨areaIndex (0,3,8),true,(141287/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[223, 41, 248, 12, 7, 231, 34],⟨areaIndex (0,3,7),true,(76731/500000)⟩⟩, .regular ⟨.polynomial 10,[42, 225, 231, 3, 252, 237, 209],⟨areaIndex (0,2,8),true,(36489/125000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 226, 232, 245, 240, 238, 210],⟨areaIndex (1,2,8),true,(86387/200000)⟩⟩, .regular ⟨.polynomial 12,[41, 227, 233, 246, 241, 239, 209],⟨areaIndex (3,4,5),true,(291719/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[40, 228, 223, 247, 242, 32, 212],⟨areaIndex (1,7,8),true,(61739/200000)⟩⟩, .regular ⟨.polynomial 43,[14, 4, 240],⟨areaIndex (0,2,3),true,(387269/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 257, 236],⟨areaIndex (0,2,4),true,(59739/125000)⟩⟩, .regular ⟨.polynomial 44,[7, 258, 11],⟨areaIndex (0,3,4),true,(67601/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(67601/200000)⟩, ⟨areaIndex (0,2,4),true,(59739/125000)⟩, ⟨areaIndex (0,2,3),true,(387269/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(61739/200000)⟩, ⟨areaIndex (3,4,5),true,(291719/1000000)⟩, ⟨areaIndex (1,2,8),true,(86387/200000)⟩,
   ⟨areaIndex (0,2,8),true,(36489/125000)⟩, ⟨areaIndex (0,3,7),true,(76731/500000)⟩, ⟨areaIndex (0,3,8),true,(141287/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(244837/1000000)⟩, ⟨areaIndex (0,3,5),true,(153989/1000000)⟩, ⟨areaIndex (0,2,5),true,(54827/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[16, 250, 243],⟨areaIndex (1,2,3),true,(85709/250000)⟩⟩, .regular ⟨.polynomial 17,[6, 247, 239],⟨areaIndex (1,2,4),true,(123587/200000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 248, 14],⟨areaIndex (1,3,4),true,(517359/1000000)⟩⟩, .regular ⟨.polynomial 18,[249, 6, 230],⟨areaIndex (1,4,7),true,(98939/200000)⟩⟩,
   .regular ⟨.polynomial 19,[242, 13, 232],⟨areaIndex (2,4,5),true,(430837/1000000)⟩⟩, .regular ⟨.polynomial 22,[0],⟨areaIndex (2,4,9),false,(569163/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (1,2,5),true,(85709/250000)⟩⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (2,3,5),false,(708281/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[28],⟨areaIndex (2,4,5),false,(10238/15625)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(569163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[233, 246, 266, 27, 10, 30, 243],⟨areaIndex (3,4,7),true,(15957/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[234, 247, 267, 28, 21, 255, 24],⟨areaIndex (3,5,7),true,(104589/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(104589/500000)⟩, ⟨areaIndex (3,4,7),true,(15957/100000)⟩, ⟨areaIndex (2,3,4),false,(569163/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(10238/15625)⟩, ⟨areaIndex (2,3,5),false,(708281/1000000)⟩, ⟨areaIndex (1,2,5),true,(85709/250000)⟩,
   ⟨areaIndex (2,4,9),false,(569163/1000000)⟩, ⟨areaIndex (2,4,5),true,(430837/1000000)⟩, ⟨areaIndex (1,4,7),true,(98939/200000)⟩,
   ⟨areaIndex (1,3,4),true,(517359/1000000)⟩, ⟨areaIndex (1,2,4),true,(123587/200000)⟩, ⟨areaIndex (1,2,3),true,(85709/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[235, 248, 268, 29, 20, 31, 37],⟨areaIndex (3,7,8),true,(1717/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[235, 256, 263, 29, 221, 22, 245],⟨areaIndex (5,7,8),true,(25091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[235, 252, 260, 19, 7, 5],⟨areaIndex (2,5,8),false,(455341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[236, 253, 261, 20, 12, 35],⟨areaIndex (3,4,8),true,(20847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[236, 0, 262, 30, 284, 26, 276],⟨areaIndex (0,5,8),true,(99503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 6, 256, 260, 19, 18],⟨areaIndex (0,2,7),true,(17671/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 7, 257, 261, 17, 16],⟨areaIndex (1,2,7),true,(156987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 8, 258, 262, 263, 14],⟨areaIndex (2,5,7),true,(42359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[10, 9, 259, 263, 10],⟨areaIndex (3,4,7),false,(383163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[11, 10, 260, 264, 12, 237],⟨areaIndex (4,5,7),false,(101093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 8, 249, 250, 255, 35, 253],⟨areaIndex (3,8,9),true,(6429/62500)⟩⟩, .regular ⟨.polynomial 50,[5, 30, 266],⟨areaIndex (0,2,3),true,(38783/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(38783/100000)⟩, ⟨areaIndex (3,8,9),true,(6429/62500)⟩, ⟨areaIndex (4,5,7),false,(101093/200000)⟩,
   ⟨areaIndex (3,4,7),false,(383163/1000000)⟩, ⟨areaIndex (2,5,7),true,(42359/250000)⟩, ⟨areaIndex (1,2,7),true,(156987/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(17671/125000)⟩, ⟨areaIndex (0,5,8),true,(99503/1000000)⟩, ⟨areaIndex (3,4,8),true,(20847/200000)⟩,
   ⟨areaIndex (2,5,8),false,(455341/1000000)⟩, ⟨areaIndex (5,7,8),true,(25091/200000)⟩, ⟨areaIndex (3,7,8),true,(1717/12500)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 56,[32, 283, 8],⟨areaIndex (0,3,4),true,(169261/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 275, 268],⟨areaIndex (1,2,3),true,(342987/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 272, 10],⟨areaIndex (1,3,4),true,(129469/250000)⟩⟩, .regular ⟨.polynomial 30,[270, 266, 16],⟨areaIndex (2,3,4),true,(34557/100000)⟩⟩,
   .regular ⟨.polynomial 31,[271, 265, 15],⟨areaIndex (2,3,8),true,(2021/6250)⟩⟩, .regular ⟨.polynomial 53,[5, 268, 30, 272, 19],⟨areaIndex (0,2,7),true,(7073/50000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 269, 28, 273, 20],⟨areaIndex (1,2,7),true,(39253/250000)⟩⟩, .regular ⟨.polynomial 59,[6, 262, 38, 264, 10],⟨areaIndex (0,3,9),true,(29853/250000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 264, 283, 3, 24],⟨areaIndex (1,3,8),true,(160877/500000)⟩⟩, .regular ⟨.polynomial 5,[277, 266, 274, 37, 23],⟨areaIndex (3,5,9),true,(9169/62500)⟩⟩,
   .regular ⟨.polynomial 54,[7, 272, 280, 6, 255],⟨areaIndex (3,4,8),true,(52197/500000)⟩⟩, .regular ⟨.polynomial 58,[303, 279, 45, 28, 254],⟨areaIndex (0,2,5),true,(55373/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(55373/500000)⟩, ⟨areaIndex (3,4,8),true,(52197/500000)⟩, ⟨areaIndex (3,5,9),true,(9169/62500)⟩,
   ⟨areaIndex (1,3,8),true,(160877/500000)⟩, ⟨areaIndex (0,3,9),true,(29853/250000)⟩, ⟨areaIndex (1,2,7),true,(39253/250000)⟩,
   ⟨areaIndex (0,2,7),true,(7073/50000)⟩, ⟨areaIndex (2,3,8),true,(2021/6250)⟩, ⟨areaIndex (2,3,4),true,(34557/100000)⟩,
   ⟨areaIndex (1,3,4),true,(129469/250000)⟩, ⟨areaIndex (1,2,3),true,(342987/1000000)⟩, ⟨areaIndex (0,3,4),true,(169261/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[0, 268, 19, 280, 21],⟨areaIndex (0,3,5),true,(15507/100000)⟩⟩, .regular ⟨.polynomial 39,[0, 275, 269, 38, 20, 9, 28],⟨areaIndex (0,3,8),true,(142319/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[269, 39, 294, 10, 6, 277, 32],⟨areaIndex (0,3,7),true,(77033/500000)⟩⟩, .regular ⟨.polynomial 10,[40, 271, 277, 2, 298, 283, 255],⟨areaIndex (0,2,8),true,(146283/500000)⟩⟩,
   .regular ⟨.polynomial 12,[38, 272, 278, 291, 286, 284, 256],⟨areaIndex (1,2,8),true,(3457/8000)⟩⟩, .regular ⟨.polynomial 12,[39, 273, 279, 292, 287, 285, 255],⟨areaIndex (3,4,5),true,(291847/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[38, 274, 269, 293, 288, 30, 258],⟨areaIndex (1,7,8),true,(38663/125000)⟩⟩, .regular ⟨.polynomial 43,[13, 4, 286],⟨areaIndex (0,2,3),true,(194263/500000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 303, 282],⟨areaIndex (0,2,4),true,(239283/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 304, 10],⟨areaIndex (0,3,4),true,(339713/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 296, 289],⟨areaIndex (1,2,3),true,(85753/250000)⟩⟩, .regular ⟨.polynomial 17,[6, 293, 285],⟨areaIndex (1,2,4),true,(989/1600)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(989/1600)⟩, ⟨areaIndex (1,2,3),true,(85753/250000)⟩, ⟨areaIndex (0,3,4),true,(339713/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(239283/500000)⟩, ⟨areaIndex (0,2,3),true,(194263/500000)⟩, ⟨areaIndex (1,7,8),true,(38663/125000)⟩,
   ⟨areaIndex (3,4,5),true,(291847/1000000)⟩, ⟨areaIndex (1,2,8),true,(3457/8000)⟩, ⟨areaIndex (0,2,8),true,(146283/500000)⟩,
   ⟨areaIndex (0,3,7),true,(77033/500000)⟩, ⟨areaIndex (0,3,8),true,(142319/1000000)⟩, ⟨areaIndex (0,3,5),true,(15507/100000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 46,[15, 294, 13],⟨areaIndex (1,3,4),true,(129787/250000)⟩⟩, .regular ⟨.polynomial 18,[295, 6, 276],⟨areaIndex (1,4,7),true,(61913/125000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(85753/250000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,5),false,(708153/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[24],⟨areaIndex (2,4,5),false,(65443/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[276, 289, 309, 23, 7, 25, 286],⟨areaIndex (3,4,7),true,(79953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[277, 290, 310, 24, 17, 298, 20],⟨areaIndex (3,5,7),true,(209389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[278, 291, 311, 25, 17, 26, 32],⟨areaIndex (3,7,8),true,(68849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[277, 294, 302, 15, 5, 3],⟨areaIndex (2,5,8),false,(56839/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[278, 295, 303, 16, 8, 29],⟨areaIndex (3,4,8),true,(26137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[278, 0, 304, 25, 326, 21, 318],⟨areaIndex (0,5,8),true,(49809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[49, 5, 298, 302, 15, 14],⟨areaIndex (0,2,7),true,(1771/12500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(1771/12500)⟩, ⟨areaIndex (0,5,8),true,(49809/500000)⟩, ⟨areaIndex (3,4,8),true,(26137/250000)⟩,
   ⟨areaIndex (2,5,8),false,(56839/125000)⟩, ⟨areaIndex (3,7,8),true,(68849/500000)⟩, ⟨areaIndex (3,5,7),true,(209389/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(79953/500000)⟩, ⟨areaIndex (2,4,5),false,(65443/100000)⟩, ⟨areaIndex (2,3,5),false,(708153/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(85753/250000)⟩, ⟨areaIndex (1,4,7),true,(61913/125000)⟩, ⟨areaIndex (1,3,4),true,(129787/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[50, 6, 299, 303, 13, 12],⟨areaIndex (1,2,7),true,(157047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[51, 7, 300, 304, 8, 277],⟨areaIndex (4,5,7),false,(20197/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 48, 289, 290, 295, 28, 293],⟨areaIndex (3,8,9),true,(102891/1000000)⟩⟩, .regular ⟨.polynomial 50,[3, 24, 306],⟨areaIndex (0,2,3),true,(194373/500000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 323, 6],⟨areaIndex (0,3,4),true,(339867/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 315, 308],⟨areaIndex (1,2,3),true,(343047/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 312, 8],⟨areaIndex (1,3,4),true,(259651/500000)⟩⟩, .regular ⟨.polynomial 30,[310, 306, 13],⟨areaIndex (2,3,4),true,(172953/500000)⟩⟩,
   .regular ⟨.polynomial 31,[311, 305, 12],⟨areaIndex (2,3,8),true,(161849/500000)⟩⟩, .regular ⟨.polynomial 53,[5, 308, 24, 312, 59],⟨areaIndex (0,2,7),true,(35429/250000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 309, 22, 313, 60],⟨areaIndex (1,2,7),true,(157053/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 302, 32, 304, 50],⟨areaIndex (0,3,9),true,(23977/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(23977/200000)⟩, ⟨areaIndex (1,2,7),true,(157053/1000000)⟩, ⟨areaIndex (0,2,7),true,(35429/250000)⟩,
   ⟨areaIndex (2,3,8),true,(161849/500000)⟩, ⟨areaIndex (2,3,4),true,(172953/500000)⟩, ⟨areaIndex (1,3,4),true,(259651/500000)⟩,
   ⟨areaIndex (1,2,3),true,(343047/1000000)⟩, ⟨areaIndex (0,3,4),true,(339867/1000000)⟩, ⟨areaIndex (0,2,3),true,(194373/500000)⟩,
   ⟨areaIndex (3,8,9),true,(102891/1000000)⟩, ⟨areaIndex (4,5,7),false,(20197/40000)⟩, ⟨areaIndex (1,2,7),true,(157047/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 35,[6, 304, 323, 3, 20],⟨areaIndex (1,3,8),true,(322109/1000000)⟩⟩, .regular ⟨.polynomial 5,[317, 306, 314, 31, 63],⟨areaIndex (3,5,9),true,(5869/40000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 312, 320, 6, 295],⟨areaIndex (3,4,8),true,(104607/1000000)⟩⟩, .regular ⟨.polynomial 58,[343, 319, 38, 24, 294],⟨areaIndex (0,2,5),true,(111149/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 308, 17, 320, 19],⟨areaIndex (0,3,5),true,(486/3125)⟩⟩, .regular ⟨.polynomial 39,[0, 315, 309, 32, 18, 9, 24],⟨areaIndex (0,3,8),true,(142763/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[309, 33, 334, 10, 6, 317, 72],⟨areaIndex (0,3,7),true,(30861/200000)⟩⟩, .regular ⟨.polynomial 10,[34, 311, 317, 2, 338, 323, 295],⟨areaIndex (0,2,8),true,(292827/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[32, 312, 318, 331, 326, 324, 296],⟨areaIndex (1,2,8),true,(43217/100000)⟩⟩, .regular ⟨.polynomial 12,[33, 313, 319, 332, 327, 325, 295],⟨areaIndex (3,4,5),true,(291877/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[32, 314, 309, 333, 328, 27, 298],⟨areaIndex (1,7,8),true,(154749/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 4, 326],⟨areaIndex (0,2,3),true,(389021/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(389021/1000000)⟩, ⟨areaIndex (1,7,8),true,(154749/500000)⟩, ⟨areaIndex (3,4,5),true,(291877/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(43217/100000)⟩, ⟨areaIndex (0,2,8),true,(292827/1000000)⟩, ⟨areaIndex (0,3,7),true,(30861/200000)⟩,
   ⟨areaIndex (0,3,8),true,(142763/1000000)⟩, ⟨areaIndex (0,3,5),true,(486/3125)⟩, ⟨areaIndex (0,2,5),true,(111149/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(104607/1000000)⟩, ⟨areaIndex (3,5,9),true,(5869/40000)⟩, ⟨areaIndex (1,3,8),true,(322109/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[4, 343, 322],⟨areaIndex (0,2,4),true,(478827/1000000)⟩⟩, .regular ⟨.polynomial 44,[7, 344, 10],⟨areaIndex (0,3,4),true,(34037/100000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 336, 329],⟨areaIndex (1,2,3),true,(343053/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 333, 325],⟨areaIndex (1,2,4),true,(61817/100000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 334, 13],⟨areaIndex (1,3,4),true,(129929/250000)⟩⟩, .regular ⟨.polynomial 18,[335, 6, 316],⟨areaIndex (1,4,7),true,(247749/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(343053/1000000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,5),false,(708123/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[24],⟨areaIndex (2,4,5),false,(327047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[316, 329, 349, 23, 7, 25, 326],⟨areaIndex (3,4,7),true,(160039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[317, 330, 350, 24, 17, 338, 20],⟨areaIndex (3,5,7),true,(41893/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[318, 331, 351, 25, 17, 26, 32],⟨areaIndex (3,7,8),true,(137823/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(137823/1000000)⟩, ⟨areaIndex (3,5,7),true,(41893/200000)⟩, ⟨areaIndex (3,4,7),true,(160039/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(327047/500000)⟩, ⟨areaIndex (2,3,5),false,(708123/1000000)⟩, ⟨areaIndex (1,2,5),true,(343053/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(247749/500000)⟩, ⟨areaIndex (1,3,4),true,(129929/250000)⟩, ⟨areaIndex (1,2,4),true,(61817/100000)⟩,
   ⟨areaIndex (1,2,3),true,(343053/1000000)⟩, ⟨areaIndex (0,3,4),true,(34037/100000)⟩, ⟨areaIndex (0,2,4),true,(478827/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[317, 334, 342, 15, 5, 3],⟨areaIndex (2,5,8),false,(113613/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[318, 335, 343, 16, 8, 29],⟨areaIndex (3,4,8),true,(104657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[318, 0, 344, 25, 366, 21, 358],⟨areaIndex (0,5,8),true,(49833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[89, 5, 338, 342, 15, 14],⟨areaIndex (0,2,7),true,(35451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[90, 6, 339, 343, 13, 12],⟨areaIndex (1,2,7),true,(157061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[91, 7, 340, 344, 8, 317],⟨areaIndex (4,5,7),false,(504699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 88, 329, 330, 335, 28, 333],⟨areaIndex (3,8,9),true,(102899/1000000)⟩⟩, .regular ⟨.polynomial 50,[3, 24, 346],⟨areaIndex (0,2,3),true,(389109/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[26, 363, 6],⟨areaIndex (0,3,4),true,(17021/50000)⟩⟩, .regular ⟨.polynomial 29,[4, 355, 348],⟨areaIndex (1,2,3),true,(343061/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 352, 8],⟨areaIndex (1,3,4),true,(259883/500000)⟩⟩, .regular ⟨.polynomial 30,[350, 346, 13],⟨areaIndex (2,3,4),true,(346039/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(346039/1000000)⟩, ⟨areaIndex (1,3,4),true,(259883/500000)⟩, ⟨areaIndex (1,2,3),true,(343061/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(17021/50000)⟩, ⟨areaIndex (0,2,3),true,(389109/1000000)⟩, ⟨areaIndex (3,8,9),true,(102899/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(504699/1000000)⟩, ⟨areaIndex (1,2,7),true,(157061/1000000)⟩, ⟨areaIndex (0,2,7),true,(35451/250000)⟩,
   ⟨areaIndex (0,5,8),true,(49833/500000)⟩, ⟨areaIndex (3,4,8),true,(104657/1000000)⟩, ⟨areaIndex (2,5,8),false,(113613/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[351, 345, 12],⟨areaIndex (2,3,8),true,(323823/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 348, 24, 352, 99],⟨areaIndex (0,2,7),true,(70909/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 349, 22, 353, 100],⟨areaIndex (1,2,7),true,(157063/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 342, 32, 344, 90],⟨areaIndex (0,3,9),true,(120077/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 344, 363, 3, 20],⟨areaIndex (1,3,8),true,(40279/125000)⟩⟩, .regular ⟨.polynomial 5,[357, 346, 354, 31, 103],⟨areaIndex (3,5,9),true,(14673/100000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 352, 360, 6, 335],⟨areaIndex (3,4,8),true,(104679/1000000)⟩⟩, .regular ⟨.polynomial 58,[383, 359, 38, 24, 334],⟨areaIndex (0,2,5),true,(6957/62500)⟩⟩,
   .regular ⟨.polynomial 36,[0, 348, 17, 360, 19],⟨areaIndex (0,3,5),true,(155707/1000000)⟩⟩, .regular ⟨.polynomial 39,[0, 355, 349, 32, 18, 9, 24],⟨areaIndex (0,3,8),true,(28589/200000)⟩⟩,
   .regular ⟨.polynomial 40,[349, 33, 374, 10, 6, 357, 112],⟨areaIndex (0,3,7),true,(154401/1000000)⟩⟩, .regular ⟨.polynomial 10,[34, 351, 357, 2, 378, 363, 335],⟨areaIndex (0,2,8),true,(73233/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(73233/250000)⟩, ⟨areaIndex (0,3,7),true,(154401/1000000)⟩, ⟨areaIndex (0,3,8),true,(28589/200000)⟩,
   ⟨areaIndex (0,3,5),true,(155707/1000000)⟩, ⟨areaIndex (0,2,5),true,(6957/62500)⟩, ⟨areaIndex (3,4,8),true,(104679/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(14673/100000)⟩, ⟨areaIndex (1,3,8),true,(40279/125000)⟩, ⟨areaIndex (0,3,9),true,(120077/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(157063/1000000)⟩, ⟨areaIndex (0,2,7),true,(70909/500000)⟩, ⟨areaIndex (2,3,8),true,(323823/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 12,[32, 352, 358, 371, 366, 364, 336],⟨areaIndex (1,2,8),true,(432181/1000000)⟩⟩, .regular ⟨.polynomial 12,[33, 353, 359, 372, 367, 365, 335],⟨areaIndex (3,4,5),true,(58377/200000)⟩⟩,
   .regular ⟨.polynomial 13,[32, 354, 349, 373, 368, 27, 338],⟨areaIndex (1,7,8),true,(154781/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 4, 366],⟨areaIndex (0,2,3),true,(389219/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 383, 362],⟨areaIndex (0,2,4),true,(119733/250000)⟩⟩, .regular ⟨.polynomial 44,[7, 384, 10],⟨areaIndex (0,3,4),true,(21289/62500)⟩⟩,
   .regular ⟨.polynomial 45,[15, 376, 369],⟨areaIndex (1,2,3),true,(343063/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 373, 365],⟨areaIndex (1,2,4),true,(618181/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 374, 13],⟨areaIndex (1,3,4),true,(519911/1000000)⟩⟩, .regular ⟨.polynomial 18,[375, 6, 356],⟨areaIndex (1,4,7),true,(247781/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(343063/1000000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,5),false,(141623/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(141623/200000)⟩, ⟨areaIndex (1,2,5),true,(343063/1000000)⟩, ⟨areaIndex (1,4,7),true,(247781/500000)⟩,
   ⟨areaIndex (1,3,4),true,(519911/1000000)⟩, ⟨areaIndex (1,2,4),true,(618181/1000000)⟩, ⟨areaIndex (1,2,3),true,(343063/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(21289/62500)⟩, ⟨areaIndex (0,2,4),true,(119733/250000)⟩, ⟨areaIndex (0,2,3),true,(389219/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(154781/500000)⟩, ⟨areaIndex (3,4,5),true,(58377/200000)⟩, ⟨areaIndex (1,2,8),true,(432181/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[24],⟨areaIndex (2,4,5),false,(653961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[356, 369, 389, 23, 7, 25, 366],⟨areaIndex (3,4,7),true,(160091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[357, 370, 390, 24, 17, 378, 20],⟨areaIndex (3,5,7),true,(209493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[358, 371, 391, 25, 17, 26, 32],⟨areaIndex (3,7,8),true,(13787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[357, 374, 382, 15, 5, 3],⟨areaIndex (2,5,8),false,(9087/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[358, 375, 383, 16, 8, 29],⟨areaIndex (3,4,8),true,(104697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[358, 0, 384, 25, 406, 21, 398],⟨areaIndex (0,5,8),true,(49843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[129, 5, 378, 382, 15, 14],⟨areaIndex (0,2,7),true,(141853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[130, 6, 379, 383, 13, 12],⟨areaIndex (1,2,7),true,(31413/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[131, 7, 380, 384, 9, 19],⟨areaIndex (3,5,7),false,(429013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[132, 8, 381, 385, 9, 358],⟨areaIndex (4,5,7),false,(504609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 129, 370, 371, 376, 29, 374],⟨areaIndex (3,8,9),true,(51451/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(51451/500000)⟩, ⟨areaIndex (4,5,7),false,(504609/1000000)⟩, ⟨areaIndex (3,5,7),false,(429013/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(31413/200000)⟩, ⟨areaIndex (0,2,7),true,(141853/1000000)⟩, ⟨areaIndex (0,5,8),true,(49843/500000)⟩,
   ⟨areaIndex (3,4,8),true,(104697/1000000)⟩, ⟨areaIndex (2,5,8),false,(9087/20000)⟩, ⟨areaIndex (3,7,8),true,(13787/100000)⟩,
   ⟨areaIndex (3,5,7),true,(209493/1000000)⟩, ⟨areaIndex (3,4,7),true,(160091/1000000)⟩, ⟨areaIndex (2,4,5),false,(653961/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[4, 25, 387],⟨areaIndex (0,2,3),true,(194627/500000)⟩⟩, .regular ⟨.polynomial 56,[27, 404, 7],⟨areaIndex (0,3,4),true,(170321/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 396, 389],⟨areaIndex (1,2,3),true,(68613/200000)⟩⟩, .regular ⟨.polynomial 2,[34, 393, 9],⟨areaIndex (1,3,4),true,(519929/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[391, 387, 14],⟨areaIndex (2,3,4),true,(346091/1000000)⟩⟩, .regular ⟨.polynomial 31,[392, 386, 13],⟨areaIndex (2,3,8),true,(32387/100000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 389, 25, 393, 140],⟨areaIndex (0,2,7),true,(141859/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 382, 32, 384, 130],⟨areaIndex (0,3,9),true,(24031/200000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 384, 403, 2, 20],⟨areaIndex (1,3,8),true,(80569/250000)⟩⟩, .regular ⟨.polynomial 60,[404, 384, 403, 39, 11],⟨areaIndex (1,3,9),true,(102/625)⟩⟩,
   .regular ⟨.polynomial 5,[398, 387, 395, 32, 144],⟨areaIndex (3,5,9),true,(146731/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 393, 401, 6, 376],⟨areaIndex (3,4,8),true,(20941/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(20941/200000)⟩, ⟨areaIndex (3,5,9),true,(146731/1000000)⟩, ⟨areaIndex (1,3,9),true,(102/625)⟩,
   ⟨areaIndex (1,3,8),true,(80569/250000)⟩, ⟨areaIndex (0,3,9),true,(24031/200000)⟩, ⟨areaIndex (0,2,7),true,(141859/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(32387/100000)⟩, ⟨areaIndex (2,3,4),true,(346091/1000000)⟩, ⟨areaIndex (1,3,4),true,(519929/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(68613/200000)⟩, ⟨areaIndex (0,3,4),true,(170321/500000)⟩, ⟨areaIndex (0,2,3),true,(194627/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 58,[424, 400, 39, 25, 375],⟨areaIndex (0,2,5),true,(111379/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 389, 18, 401, 20],⟨areaIndex (0,3,5),true,(77891/500000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 396, 390, 33, 19, 9, 25],⟨areaIndex (0,3,8),true,(71509/500000)⟩⟩, .regular ⟨.polynomial 40,[390, 34, 415, 10, 7, 398, 153],⟨areaIndex (0,3,7),true,(3861/25000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 392, 398, 2, 419, 404, 376],⟨areaIndex (0,2,8),true,(11719/40000)⟩⟩, .regular ⟨.polynomial 12,[33, 393, 399, 412, 407, 405, 377],⟨areaIndex (1,2,8),true,(432183/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 394, 400, 413, 408, 406, 376],⟨areaIndex (3,4,5),true,(145943/500000)⟩⟩, .regular ⟨.polynomial 13,[33, 395, 390, 414, 409, 28, 379],⟨areaIndex (1,7,8),true,(309583/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[408, 420, 6, 400, 7, 395, 388],⟨areaIndex (5,7,9),true,(11987/125000)⟩⟩, .regular ⟨.polynomial 42,[16, 0, 2, 401, 160, 396, 33],⟨areaIndex (4,7,9),true,(141787/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 6, 409],⟨areaIndex (0,2,3),true,(389299/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 426, 405],⟨areaIndex (0,2,4),true,(19159/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(19159/40000)⟩, ⟨areaIndex (0,2,3),true,(389299/1000000)⟩, ⟨areaIndex (4,7,9),true,(141787/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(11987/125000)⟩, ⟨areaIndex (1,7,8),true,(309583/1000000)⟩, ⟨areaIndex (3,4,5),true,(145943/500000)⟩,
   ⟨areaIndex (1,2,8),true,(432183/1000000)⟩, ⟨areaIndex (0,2,8),true,(11719/40000)⟩, ⟨areaIndex (0,3,7),true,(3861/25000)⟩,
   ⟨areaIndex (0,3,8),true,(71509/500000)⟩, ⟨areaIndex (0,3,5),true,(77891/500000)⟩, ⟨areaIndex (0,2,5),true,(111379/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 44,[9, 427, 12],⟨areaIndex (0,3,4),true,(340723/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 415, 407],⟨areaIndex (1,2,4),true,(618183/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 416, 14],⟨areaIndex (1,3,4),true,(519981/1000000)⟩⟩, .regular ⟨.polynomial 18,[417, 7, 398],⟨areaIndex (1,4,7),true,(495583/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[25],⟨areaIndex (1,2,5),true,(68613/200000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (2,3,5),false,(354057/500000)⟩⟩,
   .regular ⟨.polynomial 26,[25],⟨areaIndex (2,4,5),false,(653909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[398, 411, 431, 24, 6, 26, 408],⟨areaIndex (3,4,7),true,(160111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[399, 412, 432, 25, 18, 420, 21],⟨areaIndex (3,5,7),true,(6547/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[400, 413, 433, 26, 18, 27, 33],⟨areaIndex (3,7,8),true,(4309/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[399, 416, 424, 16, 5, 3],⟨areaIndex (2,5,8),false,(45431/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[400, 417, 425, 17, 8, 30],⟨areaIndex (3,4,8),true,(13089/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(13089/125000)⟩, ⟨areaIndex (2,5,8),false,(45431/100000)⟩, ⟨areaIndex (3,7,8),true,(4309/31250)⟩,
   ⟨areaIndex (3,5,7),true,(6547/31250)⟩, ⟨areaIndex (3,4,7),true,(160111/1000000)⟩, ⟨areaIndex (2,4,5),false,(653909/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(354057/500000)⟩, ⟨areaIndex (1,2,5),true,(68613/200000)⟩, ⟨areaIndex (1,4,7),true,(495583/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(519981/1000000)⟩, ⟨areaIndex (1,2,4),true,(618183/1000000)⟩, ⟨areaIndex (0,3,4),true,(340723/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[400, 0, 426, 27, 448, 22, 440],⟨areaIndex (0,5,8),true,(49847/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[171, 5, 420, 424, 14, 13],⟨areaIndex (0,2,7),true,(70937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[398, 410, 414, 2, 413, 16, 17],⟨areaIndex (7,8,9),true,(105289/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 23, 426],⟨areaIndex (0,2,3),true,(194657/500000)⟩⟩,
   .regular ⟨.polynomial 56,[25, 443, 4],⟨areaIndex (0,3,4),true,(34073/100000)⟩⟩, .regular ⟨.polynomial 2,[32, 431, 5],⟨areaIndex (1,3,4),true,(129997/250000)⟩⟩,
   .regular ⟨.polynomial 30,[429, 425, 10],⟨areaIndex (2,3,4),true,(346111/1000000)⟩⟩, .regular ⟨.polynomial 31,[430, 424, 9],⟨areaIndex (2,3,8),true,(20243/62500)⟩⟩,
   .regular ⟨.polynomial 33,[425, 424, 5],⟨areaIndex (2,8,9),true,(291289/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 428, 21, 432, 179],⟨areaIndex (0,2,7),true,(35469/250000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 421, 30, 423, 169],⟨areaIndex (0,3,9),true,(24037/200000)⟩⟩, .regular ⟨.polynomial 35,[44, 423, 442, 3, 17],⟨areaIndex (1,3,8),true,(80573/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(80573/250000)⟩, ⟨areaIndex (0,3,9),true,(24037/200000)⟩, ⟨areaIndex (0,2,7),true,(35469/250000)⟩,
   ⟨areaIndex (2,8,9),true,(291289/1000000)⟩, ⟨areaIndex (2,3,8),true,(20243/62500)⟩, ⟨areaIndex (2,3,4),true,(346111/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(129997/250000)⟩, ⟨areaIndex (0,3,4),true,(34073/100000)⟩, ⟨areaIndex (0,2,3),true,(194657/500000)⟩,
   ⟨areaIndex (7,8,9),true,(105289/1000000)⟩, ⟨areaIndex (0,2,7),true,(70937/500000)⟩, ⟨areaIndex (0,5,8),true,(49847/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 54,[6, 430, 438, 5, 413],⟨areaIndex (3,4,8),true,(20943/200000)⟩⟩, .regular ⟨.polynomial 58,[461, 437, 35, 20, 412],⟨areaIndex (0,2,5),true,(22281/200000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 426, 13, 438, 15],⟨areaIndex (0,3,5),true,(38953/250000)⟩⟩, .regular ⟨.polynomial 39,[0, 433, 427, 27, 14, 8, 20],⟨areaIndex (0,3,8),true,(17881/125000)⟩⟩,
   .regular ⟨.polynomial 40,[427, 28, 452, 9, 5, 435, 190],⟨areaIndex (0,3,7),true,(30891/200000)⟩⟩, .regular ⟨.polynomial 12,[27, 429, 435, 448, 443, 441, 413],⟨areaIndex (1,2,8),true,(54023/125000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 430, 436, 449, 444, 442, 412],⟨areaIndex (3,4,5),true,(291887/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 431, 426, 450, 445, 22, 415],⟨areaIndex (1,7,8),true,(309591/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[444, 456, 5, 436, 6, 431, 424],⟨areaIndex (5,7,9),true,(47951/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 0, 2, 437, 196, 432, 27],⟨areaIndex (4,7,9),true,(141793/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[12, 458, 438],⟨areaIndex (0,2,9),true,(81969/250000)⟩⟩, .regular ⟨.polynomial 44,[7, 462, 10],⟨areaIndex (0,3,4),true,(340763/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(340763/1000000)⟩, ⟨areaIndex (0,2,9),true,(81969/250000)⟩, ⟨areaIndex (4,7,9),true,(141793/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(47951/500000)⟩, ⟨areaIndex (1,7,8),true,(309591/1000000)⟩, ⟨areaIndex (3,4,5),true,(291887/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(54023/125000)⟩, ⟨areaIndex (0,3,7),true,(30891/200000)⟩, ⟨areaIndex (0,3,8),true,(17881/125000)⟩,
   ⟨areaIndex (0,3,5),true,(38953/250000)⟩, ⟨areaIndex (0,2,5),true,(22281/200000)⟩, ⟨areaIndex (3,4,8),true,(20943/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 17,[6, 450, 442],⟨areaIndex (1,2,4),true,(77273/125000)⟩⟩, .regular ⟨.polynomial 46,[13, 451, 12],⟨areaIndex (1,3,4),true,(520007/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[452, 6, 433],⟨areaIndex (1,4,7),true,(495591/1000000)⟩⟩, .regular ⟨.polynomial 20,[446, 443, 5],⟨areaIndex (2,4,9),true,(327793/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[4],⟨areaIndex (0,1,3),false,(659237/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (2,3,5),false,(708113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[433, 446, 466, 20, 6, 23, 443],⟨areaIndex (3,4,7),true,(4003/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[201, 0, 450, 454, 64, 6],⟨areaIndex (1,2,7),true,(78533/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(78533/500000)⟩, ⟨areaIndex (3,4,7),true,(4003/25000)⟩, ⟨areaIndex (2,3,5),false,(708113/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(659237/1000000)⟩, ⟨areaIndex (2,4,9),true,(327793/1000000)⟩, ⟨areaIndex (1,4,7),true,(495591/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(520007/1000000)⟩, ⟨areaIndex (1,2,4),true,(77273/125000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(659237/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(81969/250000)⟩,
   ⟨areaIndex (0,3,7),true,(30891/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(68613/200000)⟩, ⟨areaIndex (1,2,4),true,(77273/125000)⟩, ⟨areaIndex (1,2,7),true,(78533/500000)⟩,
   ⟨areaIndex (1,3,4),true,(520007/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(102/625)⟩,
   ⟨areaIndex (1,4,7),true,(495591/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(309591/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(569163/1000000)⟩, ⟨areaIndex (2,3,5),false,(708113/1000000)⟩, ⟨areaIndex (2,3,8),true,(20243/62500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(327793/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(42359/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(291289/1000000)⟩, ⟨areaIndex (3,4,5),true,(291887/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmpmStage0
