module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(699413/1000000)), ((21139/200000),(201211/500000)), ((492549/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(32457/40000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((2609/6250),(881851/1000000)), ((176617/1000000),(682119/1000000)), ((39739/200000),(758473/1000000)), ((53647/125000),(444261/500000)), ((159939/200000),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(954192943/1000000000)⟩, ⟨areaIndex (2,3,4),false,(429163789/500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,9),false,(115417490733/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,3),false,(391475287857/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954192943/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (429163789/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (115417490733/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 2 0 4 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 9 0 1 3 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 9 0 1 3 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 1 2 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,4,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,4,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (0,5,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (0,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 4 3 5 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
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
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 48, 14],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 33, 27],⟨areaIndex (3,5,7),false,(768193/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 41, 55, 44, 12],⟨areaIndex (1,2,5),true,(13141/125000)⟩⟩, .regular ⟨.polynomial 3,[59, 39, 57, 43, 8],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 33, 36, 34, 5],⟨areaIndex (2,5,7),true,(6589/62500)⟩⟩, .regular ⟨.polynomial 5,[42, 32, 41, 33, 10],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 19, 1, 25, 4],⟨areaIndex (2,5,8),true,(4839/50000)⟩⟩, .regular ⟨.polynomial 7,[3, 34, 54, 47, 9],⟨areaIndex (0,2,9),true,(102073/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 19, 52, 2, 7],⟨areaIndex (4,7,9),true,(108607/1000000)⟩⟩, .regular ⟨.polynomial 9,[57, 49, 3, 65, 52, 50, 16],⟨areaIndex (1,2,8),true,(1728/15625)⟩⟩,
   .regular ⟨.polynomial 10,[22, 65, 54, 49, 56, 48, 13],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 11,[66, 2, 49, 58, 63, 32, 13],⟨areaIndex (0,3,7),true,(51319/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(51319/500000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (1,2,8),true,(1728/15625)⟩,
   ⟨areaIndex (4,7,9),true,(108607/1000000)⟩, ⟨areaIndex (0,2,9),true,(102073/1000000)⟩, ⟨areaIndex (2,5,8),true,(4839/50000)⟩,
   ⟨areaIndex (4,8,9),true,(116627/1000000)⟩, ⟨areaIndex (2,5,7),true,(6589/62500)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (1,2,5),true,(13141/125000)⟩, ⟨areaIndex (3,5,7),false,(768193/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 6, 62, 48, 63, 33, 19],⟨areaIndex (1,3,8),true,(105851/1000000)⟩⟩, .regular ⟨.polynomial 13,[55, 26, 52, 38, 10, 31, 13],⟨areaIndex (1,7,8),true,(24127/250000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 21, 8],⟨areaIndex (0,8,9),false,(67051/100000)⟩⟩, .regular ⟨.polynomial 15,[4, 59, 27],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 53, 44],⟨areaIndex (1,2,4),true,(18537/62500)⟩⟩, .regular ⟨.polynomial 17,[4, 54, 39],⟨areaIndex (1,3,4),true,(291851/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 4, 33],⟨areaIndex (1,4,7),true,(70627/250000)⟩⟩, .regular ⟨.polynomial 19,[47, 12, 35],⟨areaIndex (2,4,5),true,(14139/50000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 44, 11],⟨areaIndex (2,4,9),true,(294607/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,9),false,(35861/50000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,5),false,(705393/1000000)⟩⟩, .regular ⟨.polynomial 22,[65],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(705393/1000000)⟩, ⟨areaIndex (2,4,9),false,(35861/50000)⟩,
   ⟨areaIndex (2,4,9),true,(294607/1000000)⟩, ⟨areaIndex (2,4,5),true,(14139/50000)⟩, ⟨areaIndex (1,4,7),true,(70627/250000)⟩,
   ⟨areaIndex (1,3,4),true,(291851/1000000)⟩, ⟨areaIndex (1,2,4),true,(18537/62500)⟩, ⟨areaIndex (0,5,9),true,(325553/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(67051/100000)⟩, ⟨areaIndex (1,7,8),true,(24127/250000)⟩, ⟨areaIndex (1,3,8),true,(105851/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[58],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (2,3,4),false,(35861/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[36, 49, 75, 77, 79, 65, 8],⟨areaIndex (1,7,8),true,(57133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[36, 45, 72, 16, 84, 70, 68],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[36, 23, 72, 77, 85, 12, 69],⟨areaIndex (1,2,8),true,(157537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[15, 41, 74, 75, 77, 24],⟨areaIndex (4,7,9),true,(56217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[36, 59, 68, 1, 27, 23, 38],⟨areaIndex (0,8,9),false,(645421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[37, 60, 69, 2, 72, 34],⟨areaIndex (1,8,9),false,(668769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[38, 61, 70, 3, 39, 6],⟨areaIndex (2,3,8),false,(628469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[39, 62, 71, 4, 38, 12],⟨areaIndex (2,8,9),false,(600621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[40, 63, 72, 5, 71, 14],⟨areaIndex (4,8,9),true,(118497/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(118497/1000000)⟩, ⟨areaIndex (2,8,9),false,(600621/1000000)⟩, ⟨areaIndex (2,3,8),false,(628469/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(668769/1000000)⟩, ⟨areaIndex (0,8,9),false,(645421/1000000)⟩, ⟨areaIndex (4,7,9),true,(56217/500000)⟩,
   ⟨areaIndex (1,2,8),true,(157537/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,7,8),true,(57133/500000)⟩,
   ⟨areaIndex (2,3,4),false,(35861/50000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[39, 53, 71, 74, 87, 86, 79],⟨areaIndex (0,7,8),true,(117573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[39, 6, 72, 18, 90, 86, 21],⟨areaIndex (0,5,7),true,(83231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[5, 49, 73, 10, 20, 60, 59],⟨areaIndex (3,4,7),true,(30163/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[6, 50, 74, 11, 75, 3],⟨areaIndex (4,7,9),true,(112987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[13, 1, 69, 72, 73, 20],⟨areaIndex (2,5,7),true,(1979/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 2, 70, 73, 16, 64],⟨areaIndex (3,5,7),false,(26389/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 3, 71, 74, 19, 16],⟨areaIndex (4,5,7),false,(562139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 62, 36, 74, 99, 98, 96],⟨areaIndex (0,1,8),true,(101349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 62, 69, 76, 100, 99, 0],⟨areaIndex (0,1,7),true,(21163/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 56, 69, 70, 79, 67, 66],⟨areaIndex (3,4,7),true,(609/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 59, 64, 65, 101, 99, 1],⟨areaIndex (0,1,8),true,(105837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 60, 65, 66, 80, 6],⟨areaIndex (2,5,8),true,(57843/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(57843/500000)⟩, ⟨areaIndex (0,1,8),true,(105837/1000000)⟩, ⟨areaIndex (3,4,7),true,(609/5000)⟩,
   ⟨areaIndex (0,1,7),true,(21163/200000)⟩, ⟨areaIndex (0,1,8),true,(101349/1000000)⟩, ⟨areaIndex (4,5,7),false,(562139/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(26389/40000)⟩, ⟨areaIndex (2,5,7),true,(1979/15625)⟩, ⟨areaIndex (4,7,9),true,(112987/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(30163/250000)⟩, ⟨areaIndex (0,5,7),true,(83231/500000)⟩, ⟨areaIndex (0,7,8),true,(117573/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 61, 63, 64, 31, 24, 19],⟨areaIndex (1,2,8),true,(172157/1000000)⟩⟩, .regular ⟨.polynomial 25,[97, 12, 64],⟨areaIndex (0,4,7),true,(303573/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 94, 62],⟨areaIndex (0,5,9),true,(176231/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 95, 62],⟨areaIndex (0,8,9),true,(303573/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 90, 84],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 29,[4, 90, 81],⟨areaIndex (1,2,4),true,(358157/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[86, 83, 8],⟨areaIndex (2,3,4),true,(1539/5000)⟩⟩, .regular ⟨.polynomial 31,[83, 7, 71],⟨areaIndex (2,4,5),true,(150843/500000)⟩⟩,
   .regular ⟨.polynomial 32,[85, 80, 16],⟨areaIndex (2,4,9),true,(298987/1000000)⟩⟩, .regular ⟨.polynomial 4,[90, 86, 89, 1, 30],⟨areaIndex (2,5,7),true,(129107/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[95, 1, 94, 86, 63],⟨areaIndex (4,8,9),true,(59511/500000)⟩⟩, .regular ⟨.polynomial 6,[92, 72, 1, 78, 17],⟨areaIndex (2,5,8),true,(116031/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(116031/1000000)⟩, ⟨areaIndex (4,8,9),true,(59511/500000)⟩, ⟨areaIndex (2,5,7),true,(129107/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(298987/1000000)⟩, ⟨areaIndex (2,4,5),true,(150843/500000)⟩, ⟨areaIndex (2,3,4),true,(1539/5000)⟩,
   ⟨areaIndex (1,2,4),true,(358157/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(303573/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(176231/500000)⟩, ⟨areaIndex (0,4,7),true,(303573/1000000)⟩, ⟨areaIndex (1,2,8),true,(172157/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[56, 3, 107, 100, 62],⟨areaIndex (0,2,9),true,(13027/125000)⟩⟩, .regular ⟨.polynomial 8,[108, 72, 105, 2, 29],⟨areaIndex (4,7,9),true,(117149/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 75, 101, 87, 38, 80, 37],⟨areaIndex (1,7,8),true,(121611/1000000)⟩⟩, .regular ⟨.polynomial 18,[100, 0, 78],⟨areaIndex (1,4,7),true,(307611/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[92, 4, 80],⟨areaIndex (2,4,5),true,(302031/1000000)⟩⟩, .regular ⟨.polynomial 20,[94, 89, 3],⟨areaIndex (2,4,9),true,(303149/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,9),false,(697969/1000000)⟩⟩, .regular ⟨.polynomial 22,[14],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 24,[13],⟨areaIndex (2,4,5),false,(3461/5000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(697969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[77, 8, 114, 20, 126, 16, 110],⟨areaIndex (1,2,7),true,(121017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[78, 12, 19, 119, 127, 17, 111],⟨areaIndex (1,2,8),true,(23057/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(23057/125000)⟩, ⟨areaIndex (1,2,7),true,(121017/1000000)⟩, ⟨areaIndex (2,3,4),false,(697969/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(3461/5000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (2,4,9),false,(697969/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(303149/1000000)⟩, ⟨areaIndex (2,4,5),true,(302031/1000000)⟩, ⟨areaIndex (1,4,7),true,(307611/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(121611/1000000)⟩, ⟨areaIndex (4,7,9),true,(117149/1000000)⟩, ⟨areaIndex (0,2,9),true,(13027/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[77, 100, 109, 0, 68, 11, 79],⟨areaIndex (0,8,9),false,(161291/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[78, 101, 110, 1, 79, 3],⟨areaIndex (2,3,8),false,(613833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[79, 102, 111, 2, 78, 7],⟨areaIndex (2,8,9),false,(117197/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[80, 103, 112, 3, 111, 9],⟨areaIndex (4,8,9),true,(119521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[79, 93, 111, 114, 29, 126, 24],⟨areaIndex (0,7,8),true,(24503/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[79, 15, 112, 13, 130, 126, 26],⟨areaIndex (0,5,7),true,(91123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 32, 107, 110, 111, 13],⟨areaIndex (2,5,7),true,(66357/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 33, 108, 111, 54, 102],⟨areaIndex (3,5,7),false,(130581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 34, 109, 112, 11, 54],⟨areaIndex (4,5,7),false,(54851/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 99, 106, 113, 137, 136, 34],⟨areaIndex (0,1,7),true,(267/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 93, 106, 107, 27, 104, 103],⟨areaIndex (3,4,7),true,(12709/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 96, 101, 102, 138, 136, 1],⟨areaIndex (0,1,8),true,(106111/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(106111/1000000)⟩, ⟨areaIndex (3,4,7),true,(12709/100000)⟩, ⟨areaIndex (0,1,7),true,(267/2500)⟩,
   ⟨areaIndex (4,5,7),false,(54851/100000)⟩, ⟨areaIndex (3,5,7),false,(130581/200000)⟩, ⟨areaIndex (2,5,7),true,(66357/500000)⟩,
   ⟨areaIndex (0,5,7),true,(91123/500000)⟩, ⟨areaIndex (0,7,8),true,(24503/200000)⟩, ⟨areaIndex (4,8,9),true,(119521/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(117197/200000)⟩, ⟨areaIndex (2,3,8),false,(613833/1000000)⟩, ⟨areaIndex (0,8,9),false,(161291/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 97, 102, 103, 117, 5],⟨areaIndex (2,5,8),true,(117757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 98, 100, 101, 31, 17, 14],⟨areaIndex (1,2,8),true,(23967/125000)⟩⟩,
   .regular ⟨.polynomial 25,[134, 9, 101],⟨areaIndex (0,4,7),true,(61703/200000)⟩⟩, .regular ⟨.polynomial 26,[9, 131, 99],⟨areaIndex (0,5,9),true,(184123/500000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 132, 99],⟨areaIndex (0,8,9),true,(61703/200000)⟩⟩, .regular ⟨.polynomial 28,[18, 127, 121],⟨areaIndex (1,2,3),true,(307017/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 127, 118],⟨areaIndex (1,2,4),true,(47217/125000)⟩⟩, .regular ⟨.polynomial 30,[123, 120, 8],⟨areaIndex (2,3,4),true,(31309/100000)⟩⟩,
   .regular ⟨.polynomial 31,[120, 7, 108],⟨areaIndex (2,4,5),true,(303757/1000000)⟩⟩, .regular ⟨.polynomial 4,[126, 122, 125, 0, 23],⟨areaIndex (2,5,7),true,(8309/62500)⟩⟩,
   .regular ⟨.polynomial 6,[127, 107, 0, 113, 14],⟨areaIndex (2,5,8),true,(11779/100000)⟩⟩, .regular ⟨.polynomial 7,[91, 29, 142, 135, 97],⟨areaIndex (0,2,9),true,(52331/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(52331/500000)⟩, ⟨areaIndex (2,5,8),true,(11779/100000)⟩, ⟨areaIndex (2,5,7),true,(8309/62500)⟩,
   ⟨areaIndex (2,4,5),true,(303757/1000000)⟩, ⟨areaIndex (2,3,4),true,(31309/100000)⟩, ⟨areaIndex (1,2,4),true,(47217/125000)⟩,
   ⟨areaIndex (1,2,3),true,(307017/1000000)⟩, ⟨areaIndex (0,8,9),true,(61703/200000)⟩, ⟨areaIndex (0,5,9),true,(184123/500000)⟩,
   ⟨areaIndex (0,4,7),true,(61703/200000)⟩, ⟨areaIndex (1,2,8),true,(23967/125000)⟩, ⟨areaIndex (2,5,8),true,(117757/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[143, 107, 140, 20, 23],⟨areaIndex (4,7,9),true,(29317/250000)⟩⟩, .regular ⟨.polynomial 13,[7, 110, 136, 122, 29, 115, 72],⟨areaIndex (1,7,8),true,(124483/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[135, 0, 113],⟨areaIndex (1,4,7),true,(310483/1000000)⟩⟩, .regular ⟨.polynomial 19,[127, 4, 115],⟨areaIndex (2,4,5),true,(30379/100000)⟩⟩,
   .regular ⟨.polynomial 20,[129, 124, 3],⟨areaIndex (2,4,9),true,(75817/250000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,9),false,(69621/100000)⟩⟩,
   .regular ⟨.polynomial 22,[12],⟨areaIndex (1,2,5),true,(307017/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (2,4,5),false,(68691/100000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(69621/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[112, 8, 149, 18, 161, 14, 145],⟨areaIndex (1,2,7),true,(61543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[113, 30, 17, 154, 162, 15, 146],⟨areaIndex (1,2,8),true,(24101/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[112, 135, 144, 0, 103, 11, 114],⟨areaIndex (0,8,9),false,(64511/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(64511/100000)⟩, ⟨areaIndex (1,2,8),true,(24101/125000)⟩, ⟨areaIndex (1,2,7),true,(61543/500000)⟩,
   ⟨areaIndex (2,3,4),false,(69621/100000)⟩, ⟨areaIndex (2,4,5),false,(68691/100000)⟩, ⟨areaIndex (1,2,5),true,(307017/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(69621/100000)⟩, ⟨areaIndex (2,4,9),true,(75817/250000)⟩, ⟨areaIndex (2,4,5),true,(30379/100000)⟩,
   ⟨areaIndex (1,4,7),true,(310483/1000000)⟩, ⟨areaIndex (1,7,8),true,(124483/1000000)⟩, ⟨areaIndex (4,7,9),true,(29317/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[113, 136, 145, 1, 114, 3],⟨areaIndex (2,3,8),false,(122499/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[114, 137, 146, 2, 113, 7],⟨areaIndex (2,8,9),false,(584647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[115, 138, 147, 3, 146, 9],⟨areaIndex (4,8,9),true,(7471/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[114, 128, 146, 149, 27, 161, 22],⟨areaIndex (0,7,8),true,(30801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[114, 15, 147, 13, 165, 161, 24],⟨areaIndex (0,5,7),true,(188559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 30, 142, 145, 146, 13],⟨areaIndex (2,5,7),true,(26657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 31, 143, 146, 89, 137],⟨areaIndex (3,5,7),false,(652263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 32, 144, 147, 11, 89],⟨areaIndex (4,5,7),false,(544271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 134, 141, 148, 172, 171, 32],⟨areaIndex (0,1,7),true,(13359/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 128, 141, 142, 25, 139, 138],⟨areaIndex (3,4,7),true,(128009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 131, 136, 137, 173, 171, 1],⟨areaIndex (0,1,8),true,(21227/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 132, 137, 138, 152, 5],⟨areaIndex (2,5,8),true,(58977/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(58977/500000)⟩, ⟨areaIndex (0,1,8),true,(21227/200000)⟩, ⟨areaIndex (3,4,7),true,(128009/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(13359/125000)⟩, ⟨areaIndex (4,5,7),false,(544271/1000000)⟩, ⟨areaIndex (3,5,7),false,(652263/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(26657/200000)⟩, ⟨areaIndex (0,5,7),true,(188559/1000000)⟩, ⟨areaIndex (0,7,8),true,(30801/250000)⟩,
   ⟨areaIndex (4,8,9),true,(7471/62500)⟩, ⟨areaIndex (2,8,9),false,(584647/1000000)⟩, ⟨areaIndex (2,3,8),false,(122499/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 133, 135, 136, 29, 17, 14],⟨areaIndex (1,2,8),true,(99013/500000)⟩⟩, .regular ⟨.polynomial 25,[169, 9, 136],⟨areaIndex (0,4,7),true,(77301/250000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 166, 134],⟨areaIndex (0,5,9),true,(374559/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 167, 134],⟨areaIndex (0,8,9),true,(77301/250000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 162, 156],⟨areaIndex (1,2,3),true,(154543/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 162, 153],⟨areaIndex (1,2,4),true,(192013/500000)⟩⟩,
   .regular ⟨.polynomial 30,[158, 155, 8],⟨areaIndex (2,3,4),true,(314009/1000000)⟩⟩, .regular ⟨.polynomial 31,[155, 7, 143],⟨areaIndex (2,4,5),true,(151977/500000)⟩⟩,
   .regular ⟨.polynomial 4,[161, 157, 160, 0, 23],⟨areaIndex (2,5,7),true,(133307/1000000)⟩⟩, .regular ⟨.polynomial 6,[162, 142, 0, 148, 14],⟨areaIndex (2,5,8),true,(117957/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[177, 141, 174, 19, 22],⟨areaIndex (4,7,9),true,(733/6250)⟩⟩, .regular ⟨.polynomial 13,[6, 144, 170, 156, 28, 149, 106],⟨areaIndex (1,7,8),true,(25063/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(25063/200000)⟩, ⟨areaIndex (4,7,9),true,(733/6250)⟩, ⟨areaIndex (2,5,8),true,(117957/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(133307/1000000)⟩, ⟨areaIndex (2,4,5),true,(151977/500000)⟩, ⟨areaIndex (2,3,4),true,(314009/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(192013/500000)⟩, ⟨areaIndex (1,2,3),true,(154543/500000)⟩, ⟨areaIndex (0,8,9),true,(77301/250000)⟩,
   ⟨areaIndex (0,5,9),true,(374559/1000000)⟩, ⟨areaIndex (0,4,7),true,(77301/250000)⟩, ⟨areaIndex (1,2,8),true,(99013/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[169, 0, 147],⟨areaIndex (1,4,7),true,(62263/200000)⟩⟩, .regular ⟨.polynomial 19,[161, 3, 149],⟨areaIndex (2,4,5),true,(303957/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[163, 158, 3],⟨areaIndex (2,4,9),true,(3791/12500)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,4,9),false,(696043/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11],⟨areaIndex (1,2,5),true,(154543/500000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (2,4,5),false,(685991/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(696043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[146, 8, 183, 17, 195, 13, 179],⟨areaIndex (1,2,7),true,(123751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[145, 168, 177, 19, 146, 1],⟨areaIndex (2,3,8),false,(38273/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[146, 169, 178, 20, 145, 5],⟨areaIndex (2,8,9),false,(14613/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[147, 170, 179, 21, 178, 7],⟨areaIndex (4,8,9),true,(119537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[146, 160, 178, 181, 24, 193, 19],⟨areaIndex (0,7,8),true,(61649/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(61649/500000)⟩, ⟨areaIndex (4,8,9),true,(119537/1000000)⟩, ⟨areaIndex (2,8,9),false,(14613/25000)⟩,
   ⟨areaIndex (2,3,8),false,(38273/62500)⟩, ⟨areaIndex (1,2,7),true,(123751/1000000)⟩, ⟨areaIndex (2,3,4),false,(696043/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(685991/1000000)⟩, ⟨areaIndex (1,2,5),true,(154543/500000)⟩, ⟨areaIndex (2,4,9),false,(696043/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(3791/12500)⟩, ⟨areaIndex (2,4,5),true,(303957/1000000)⟩, ⟨areaIndex (1,4,7),true,(62263/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[146, 13, 179, 11, 197, 193, 21],⟨areaIndex (0,5,7),true,(191013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 27, 174, 177, 178, 11],⟨areaIndex (2,5,7),true,(133339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 28, 175, 178, 121, 169],⟨areaIndex (3,5,7),false,(326101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 29, 176, 179, 9, 121],⟨areaIndex (4,5,7),false,(543563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[7, 166, 173, 180, 204, 203, 29],⟨areaIndex (0,1,7),true,(53439/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 160, 173, 174, 22, 171, 170],⟨areaIndex (3,4,7),true,(128163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 163, 168, 169, 205, 203, 1],⟨areaIndex (0,1,8),true,(106137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 164, 169, 170, 184, 5],⟨areaIndex (2,5,8),true,(117973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 165, 167, 168, 26, 15, 12],⟨areaIndex (1,2,8),true,(199991/1000000)⟩⟩, .regular ⟨.polynomial 25,[201, 9, 168],⟨areaIndex (0,4,7),true,(154649/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 198, 166],⟨areaIndex (0,5,9),true,(377013/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 199, 166],⟨areaIndex (0,8,9),true,(154649/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(154649/500000)⟩, ⟨areaIndex (0,5,9),true,(377013/1000000)⟩, ⟨areaIndex (0,4,7),true,(154649/500000)⟩,
   ⟨areaIndex (1,2,8),true,(199991/1000000)⟩, ⟨areaIndex (2,5,8),true,(117973/1000000)⟩, ⟨areaIndex (0,1,8),true,(106137/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(128163/1000000)⟩, ⟨areaIndex (0,1,7),true,(53439/500000)⟩, ⟨areaIndex (4,5,7),false,(543563/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(326101/500000)⟩, ⟨areaIndex (2,5,7),true,(133339/1000000)⟩, ⟨areaIndex (0,5,7),true,(191013/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[16, 194, 188],⟨areaIndex (1,2,3),true,(309751/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 194, 185],⟨areaIndex (1,2,4),true,(385991/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[190, 187, 8],⟨areaIndex (2,3,4),true,(314163/1000000)⟩⟩, .regular ⟨.polynomial 31,[187, 7, 175],⟨areaIndex (2,4,5),true,(303973/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[156, 25, 207, 200, 162],⟨areaIndex (0,2,9),true,(26169/250000)⟩⟩, .regular ⟨.polynomial 33,[181, 189, 174, 2, 180, 190, 23],⟨areaIndex (3,7,8),true,(93023/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 175, 201, 187, 25, 0, 137],⟨areaIndex (1,7,8),true,(125603/1000000)⟩⟩, .regular ⟨.polynomial 18,[200, 0, 178],⟨areaIndex (1,4,7),true,(311603/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[183, 2, 177],⟨areaIndex (3,5,7),true,(279023/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(696027/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9],⟨areaIndex (1,2,5),true,(309751/1000000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,4,5),false,(685837/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(685837/1000000)⟩, ⟨areaIndex (1,2,5),true,(309751/1000000)⟩, ⟨areaIndex (2,4,9),false,(696027/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(279023/1000000)⟩, ⟨areaIndex (1,4,7),true,(311603/1000000)⟩, ⟨areaIndex (1,7,8),true,(125603/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(93023/1000000)⟩, ⟨areaIndex (0,2,9),true,(26169/250000)⟩, ⟨areaIndex (2,4,5),true,(303973/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(314163/1000000)⟩, ⟨areaIndex (1,2,4),true,(385991/1000000)⟩, ⟨areaIndex (1,2,3),true,(309751/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,4),false,(696027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[176, 38, 213, 15, 225, 11, 209],⟨areaIndex (1,2,7),true,(123959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[175, 198, 207, 17, 166, 9, 177],⟨areaIndex (0,8,9),false,(161277/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[176, 199, 208, 18, 175, 5],⟨areaIndex (2,8,9),false,(146127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[175, 189, 207, 210, 21, 222, 16],⟨areaIndex (0,7,8),true,(123311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[175, 42, 208, 9, 226, 222, 18],⟨areaIndex (0,5,7),true,(95979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 24, 203, 206, 207, 14],⟨areaIndex (2,5,7),true,(4167/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 25, 204, 207, 150, 198],⟨areaIndex (3,5,7),false,(163049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 26, 205, 208, 8, 150],⟨areaIndex (4,5,7),false,(543447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[5, 188, 201, 202, 18, 199, 198],⟨areaIndex (3,4,7),true,(32047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 191, 16, 197, 211, 3],⟨areaIndex (2,5,8),true,(4719/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 192, 194, 195, 21, 12, 9],⟨areaIndex (1,2,8),true,(40119/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(40119/200000)⟩, ⟨areaIndex (2,5,8),true,(4719/40000)⟩, ⟨areaIndex (3,4,7),true,(32047/250000)⟩,
   ⟨areaIndex (4,5,7),false,(543447/1000000)⟩, ⟨areaIndex (3,5,7),false,(163049/250000)⟩, ⟨areaIndex (2,5,7),true,(4167/31250)⟩,
   ⟨areaIndex (0,5,7),true,(95979/500000)⟩, ⟨areaIndex (0,7,8),true,(123311/1000000)⟩, ⟨areaIndex (2,8,9),false,(146127/250000)⟩,
   ⟨areaIndex (0,8,9),false,(161277/250000)⟩, ⟨areaIndex (1,2,7),true,(123959/1000000)⟩, ⟨areaIndex (2,3,4),false,(696027/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[228, 7, 195],⟨areaIndex (0,4,7),true,(309311/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 225, 193],⟨areaIndex (0,5,9),true,(188979/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 226, 193],⟨areaIndex (0,8,9),true,(309311/1000000)⟩⟩, .regular ⟨.polynomial 28,[13, 221, 215],⟨areaIndex (1,2,3),true,(309959/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 221, 212],⟨areaIndex (1,2,4),true,(77319/200000)⟩⟩, .regular ⟨.polynomial 30,[217, 214, 7],⟨areaIndex (2,3,4),true,(78547/250000)⟩⟩,
   .regular ⟨.polynomial 31,[214, 7, 202],⟨areaIndex (2,4,5),true,(12159/40000)⟩⟩, .regular ⟨.polynomial 8,[234, 198, 231, 44, 16],⟨areaIndex (4,7,9),true,(117281/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[23, 216, 201, 2, 207, 217, 20],⟨areaIndex (3,7,8),true,(1861/20000)⟩⟩, .regular ⟨.polynomial 13,[5, 202, 228, 214, 22, 0, 164],⟨areaIndex (1,7,8),true,(62851/500000)⟩⟩,
   .regular ⟨.polynomial 18,[227, 0, 205],⟨areaIndex (1,4,7),true,(155851/500000)⟩⟩, .regular ⟨.polynomial 34,[210, 2, 204],⟨areaIndex (3,5,7),true,(5581/20000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(5581/20000)⟩, ⟨areaIndex (1,4,7),true,(155851/500000)⟩, ⟨areaIndex (1,7,8),true,(62851/500000)⟩,
   ⟨areaIndex (3,7,8),true,(1861/20000)⟩, ⟨areaIndex (4,7,9),true,(117281/1000000)⟩, ⟨areaIndex (2,4,5),true,(12159/40000)⟩,
   ⟨areaIndex (2,3,4),true,(78547/250000)⟩, ⟨areaIndex (1,2,4),true,(77319/200000)⟩, ⟨areaIndex (1,2,3),true,(309959/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(309311/1000000)⟩, ⟨areaIndex (0,5,9),true,(188979/500000)⟩, ⟨areaIndex (0,4,7),true,(309311/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,9),false,(27841/40000)⟩⟩, .regular ⟨.polynomial 22,[9],⟨areaIndex (1,2,5),true,(309959/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (2,4,5),false,(171453/250000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,4),false,(27841/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[203, 8, 240, 15, 252, 11, 236],⟨areaIndex (1,2,7),true,(62011/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[202, 225, 234, 17, 201, 4],⟨areaIndex (2,8,9),false,(584507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[201, 215, 233, 236, 47, 248, 15],⟨areaIndex (0,7,8),true,(123313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[201, 11, 234, 8, 252, 248, 17],⟨areaIndex (0,5,7),true,(192319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[4, 22, 229, 232, 5, 174],⟨areaIndex (4,5,7),false,(135857/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 212, 225, 226, 15, 223, 222],⟨areaIndex (3,4,7),true,(2003/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 215, 217, 218, 17, 8, 5],⟨areaIndex (1,2,8),true,(100389/500000)⟩⟩, .regular ⟨.polynomial 25,[251, 4, 218],⟨areaIndex (0,4,7),true,(309313/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(309313/1000000)⟩, ⟨areaIndex (1,2,8),true,(100389/500000)⟩, ⟨areaIndex (3,4,7),true,(2003/15625)⟩,
   ⟨areaIndex (4,5,7),false,(135857/250000)⟩, ⟨areaIndex (0,5,7),true,(192319/1000000)⟩, ⟨areaIndex (0,7,8),true,(123313/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(584507/1000000)⟩, ⟨areaIndex (1,2,7),true,(62011/500000)⟩, ⟨areaIndex (2,3,4),false,(27841/40000)⟩,
   ⟨areaIndex (2,4,5),false,(171453/250000)⟩, ⟨areaIndex (1,2,5),true,(309959/1000000)⟩, ⟨areaIndex (2,4,9),false,(27841/40000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[4, 248, 216],⟨areaIndex (0,5,9),true,(378319/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 243, 237],⟨areaIndex (1,2,3),true,(155011/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 243, 234],⟨areaIndex (1,2,4),true,(193389/500000)⟩⟩, .regular ⟨.polynomial 30,[239, 236, 5],⟨areaIndex (2,3,4),true,(19637/62500)⟩⟩,
   .regular ⟨.polynomial 33,[16, 236, 221, 0, 227, 237, 13],⟨areaIndex (3,7,8),true,(46529/500000)⟩⟩, .regular ⟨.polynomial 13,[3, 222, 248, 234, 15, 0, 184],⟨areaIndex (1,7,8),true,(125733/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[247, 0, 225],⟨areaIndex (1,4,7),true,(311733/1000000)⟩⟩, .regular ⟨.polynomial 34,[230, 2, 224],⟨areaIndex (3,5,7),true,(139529/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(155011/500000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(42863/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[221, 26, 258, 10, 270, 7, 254],⟨areaIndex (1,2,7),true,(62021/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[217, 27, 250, 4, 268, 264, 10],⟨areaIndex (0,5,7),true,(38491/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(38491/200000)⟩, ⟨areaIndex (1,2,7),true,(62021/500000)⟩, ⟨areaIndex (2,4,5),false,(42863/62500)⟩,
   ⟨areaIndex (1,2,5),true,(155011/500000)⟩, ⟨areaIndex (3,5,7),true,(139529/500000)⟩, ⟨areaIndex (1,4,7),true,(311733/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125733/1000000)⟩, ⟨areaIndex (3,7,8),true,(46529/500000)⟩, ⟨areaIndex (2,3,4),true,(19637/62500)⟩,
   ⟨areaIndex (1,2,4),true,(193389/500000)⟩, ⟨areaIndex (1,2,3),true,(155011/500000)⟩, ⟨areaIndex (0,5,9),true,(378319/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[20, 14, 245, 248, 2, 190],⟨areaIndex (4,5,7),false,(21737/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[19, 228, 241, 242, 9, 239, 238],⟨areaIndex (3,4,7),true,(128193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 231, 233, 234, 11, 5, 3],⟨areaIndex (1,2,8),true,(200833/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 263, 231],⟨areaIndex (0,5,9),true,(75691/200000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 258, 252],⟨areaIndex (1,2,3),true,(155021/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 258, 249],⟨areaIndex (1,2,4),true,(386833/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[254, 251, 4],⟨areaIndex (2,3,4),true,(314193/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 251, 236, 0, 242, 252, 9],⟨areaIndex (3,7,8),true,(4653/50000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 237, 263, 249, 11, 0, 199],⟨areaIndex (1,7,8),true,(62871/500000)⟩⟩, .regular ⟨.polynomial 18,[262, 0, 240],⟨areaIndex (1,4,7),true,(155871/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(155021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[234, 39, 271, 23, 283, 5, 267],⟨areaIndex (1,2,7),true,(124047/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(124047/1000000)⟩, ⟨areaIndex (1,2,5),true,(155021/500000)⟩, ⟨areaIndex (1,4,7),true,(155871/500000)⟩,
   ⟨areaIndex (1,7,8),true,(62871/500000)⟩, ⟨areaIndex (3,7,8),true,(4653/50000)⟩, ⟨areaIndex (2,3,4),true,(314193/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(386833/1000000)⟩, ⟨areaIndex (1,2,3),true,(155021/500000)⟩, ⟨areaIndex (0,5,9),true,(75691/200000)⟩,
   ⟨areaIndex (1,2,8),true,(200833/1000000)⟩, ⟨areaIndex (3,4,7),true,(128193/1000000)⟩, ⟨areaIndex (4,5,7),false,(21737/40000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[230, 40, 263, 2, 281, 277, 8],⟨areaIndex (0,5,7),true,(38501/200000)⟩⟩, .regular ⟨.polynomial 26,[0, 273, 241],⟨areaIndex (0,5,9),true,(75701/200000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 268, 262],⟨areaIndex (1,2,3),true,(310047/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 244, 270, 256, 4, 7, 206],⟨areaIndex (1,7,8),true,(7859/62500)⟩⟩,
   .regular ⟨.polynomial 18,[269, 0, 247],⟨areaIndex (1,4,7),true,(4871/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[235, 45, 268, 0, 286, 282, 3],⟨areaIndex (0,5,7),true,(192523/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 278, 246],⟨areaIndex (0,5,9),true,(378523/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(378523/1000000)⟩, ⟨areaIndex (0,5,7),true,(192523/1000000)⟩, ⟨areaIndex (1,4,7),true,(4871/15625)⟩,
   ⟨areaIndex (1,7,8),true,(7859/62500)⟩, ⟨areaIndex (1,2,3),true,(310047/1000000)⟩, ⟨areaIndex (0,5,9),true,(75701/200000)⟩,
   ⟨areaIndex (0,5,7),true,(38501/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(378523/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpStage0
