module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((61477/500000),(543813/1000000)), ((106037/1000000),(160467/500000)), ((299111/500000),(21557/25000)), ((606293/1000000),(9977/12500)), ((299111/500000),(21557/25000)), ((606273/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((367993/1000000),(11366/15625)), ((32463/250000),(112691/250000)), ((138691/500000),(162577/250000)), ((349579/500000),(2788/3125)), ((776503/1000000),(1)), ((122959/1000000),(565003/1000000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(10130987449/12500000000)⟩, ⟨areaIndex (3,4,5),false,(393707/1000000)⟩, ⟨areaIndex (2,5,8),false,(160194706111/250000000000)⟩,
   ⟨areaIndex (2,4,9),false,(200889/500000)⟩, ⟨areaIndex (2,4,5),false,(21557/25000)⟩, ⟨areaIndex (2,3,9),false,(135640453689/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(200889/500000)⟩, ⟨areaIndex (1,2,3),false,(7545036411/12500000000)⟩, ⟨areaIndex (0,4,5),false,(9453240311/12500000000)⟩,
   ⟨areaIndex (0,3,5),false,(438523/500000)⟩, ⟨areaIndex (0,2,9),false,(1405211783/2500000000)⟩, ⟨areaIndex (0,2,4),false,(21557/25000)⟩,
   ⟨areaIndex (0,2,3),false,(19078283279/25000000000)⟩, ⟨areaIndex (0,1,4),false,(307662496149/500000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(56201294889/250000000000)⟩,
   ⟨areaIndex (2,3,5),true,(15157124111/25000000000)⟩, ⟨areaIndex (2,3,4),true,(3443/25000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(80887095301/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(30313756037/50000000000)⟩,
   ⟨areaIndex (1,3,4),true,(1543657979/6250000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(5921716721/25000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(299111/500000)⟩, ⟨areaIndex (0,2,3),true,(206049011629/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(174205817543/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (10130987449/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,5) true (393707/1000000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (160194706111/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (200889/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (21557/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (135640453689/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (200889/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (7545036411/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (9453240311/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (438523/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (1405211783/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (21557/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (19078283279/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (307662496149/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (56201294889/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (15157124111/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (3443/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (80887095301/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (30313756037/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (1543657979/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (5921716721/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (299111/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (206049011629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (174205817543/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 0 2 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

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

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,4,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 4 7 2 3 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 4 8 2 3 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 8 2 3 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 9 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,5,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,5,8) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 0 3 7 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 8 3 5 7 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,2,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (4,5,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 8 2 3 4 5

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 0 3 7 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 5 7 2 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,2,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (2,4,5) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 5 0 3 4 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,4,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,4,5,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,2,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,2,9) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 9 2 3 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 5 0 4 7 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 8 0 2 3 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,4,5,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,3,5) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 7 2 3 4 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 7 2 3 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 4 0 5 7 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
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
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 19, 17],⟨areaIndex (4,5,8),false,(207707/1000000)⟩⟩, .regular ⟨.polynomial 1,[45, 38, 43, 41, 14],⟨areaIndex (0,2,5),true,(132583/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[29, 24, 28, 25, 4],⟨areaIndex (2,3,7),true,(120621/1000000)⟩⟩, .regular ⟨.polynomial 3,[44, 21, 41, 28, 9],⟨areaIndex (0,3,9),true,(150217/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 21, 36, 23, 5],⟨areaIndex (1,3,8),true,(201553/1000000)⟩⟩, .regular ⟨.polynomial 5,[32, 23, 30, 25, 11],⟨areaIndex (3,5,9),true,(204917/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 26, 43, 34, 10],⟨areaIndex (0,3,4),true,(238121/1000000)⟩⟩, .regular ⟨.polynomial 7,[47, 22, 43, 31, 15],⟨areaIndex (2,4,8),true,(158909/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 28, 45, 35, 12],⟨areaIndex (0,3,5),true,(59767/250000)⟩⟩, .regular ⟨.polynomial 9,[0, 24, 46, 26, 10],⟨areaIndex (0,5,8),true,(15297/125000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 25, 40, 27, 11],⟨areaIndex (1,5,8),true,(119373/500000)⟩⟩, .regular ⟨.polynomial 11,[38, 26, 35, 28, 12],⟨areaIndex (2,5,8),true,(76787/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(76787/250000)⟩, ⟨areaIndex (1,5,8),true,(119373/500000)⟩, ⟨areaIndex (0,5,8),true,(15297/125000)⟩,
   ⟨areaIndex (0,3,5),true,(59767/250000)⟩, ⟨areaIndex (2,4,8),true,(158909/1000000)⟩, ⟨areaIndex (0,3,4),true,(238121/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(204917/1000000)⟩, ⟨areaIndex (1,3,8),true,(201553/1000000)⟩, ⟨areaIndex (0,3,9),true,(150217/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(120621/1000000)⟩, ⟨areaIndex (0,2,5),true,(132583/1000000)⟩, ⟨areaIndex (4,5,8),false,(207707/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 7, 34, 44, 0, 43, 19],⟨areaIndex (5,7,8),true,(171789/1000000)⟩⟩, .regular ⟨.polynomial 13,[41, 48, 6, 34, 53, 29, 25],⟨areaIndex (4,7,9),true,(23741/200000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 49, 51, 35, 12, 0, 25],⟨areaIndex (5,7,9),true,(123193/1000000)⟩⟩, .regular ⟨.polynomial 15,[51, 5, 30],⟨areaIndex (0,4,5),true,(38547/125000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 5, 31],⟨areaIndex (1,4,5),true,(212373/500000)⟩⟩, .regular ⟨.polynomial 17,[21, 9, 32],⟨areaIndex (2,5,8),false,(610371/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[41, 40, 5],⟨areaIndex (2,5,8),true,(357789/1000000)⟩⟩, .regular ⟨.polynomial 19,[42, 40, 4],⟨areaIndex (2,5,9),true,(309193/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(38547/125000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 22,[46],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[33, 44, 58, 62, 59, 15, 37],⟨areaIndex (4,7,8),true,(20781/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(20781/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(38547/125000)⟩, ⟨areaIndex (2,5,9),true,(309193/1000000)⟩, ⟨areaIndex (2,5,8),true,(357789/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(610371/1000000)⟩, ⟨areaIndex (1,4,5),true,(212373/500000)⟩, ⟨areaIndex (0,4,5),true,(38547/125000)⟩,
   ⟨areaIndex (5,7,9),true,(123193/1000000)⟩, ⟨areaIndex (4,7,9),true,(23741/200000)⟩, ⟨areaIndex (5,7,8),true,(171789/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[32, 39, 14, 60, 67, 57, 56],⟨areaIndex (1,3,8),true,(47823/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[33, 40, 15, 61, 66, 53, 52],⟨areaIndex (2,3,8),true,(114541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[34, 41, 16, 62, 22, 44, 20],⟨areaIndex (3,8,9),true,(113799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[34, 24, 58, 61, 10, 51, 47],⟨areaIndex (4,5,7),true,(186033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[32, 43, 9, 20, 7, 12],⟨areaIndex (0,5,8),true,(32243/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 16, 51, 52, 53, 21],⟨areaIndex (2,4,7),true,(64977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[12, 17, 52, 53, 58, 50, 49],⟨areaIndex (3,4,7),true,(66963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 18, 53, 54, 56, 25, 4],⟨areaIndex (3,7,9),true,(113221/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[54, 8],⟨areaIndex (2,4,5),true,(140751/200000)⟩⟩, .regular ⟨.polynomial 24,[69, 4, 48],⟨areaIndex (0,4,5),true,(69443/200000)⟩⟩,
   .regular ⟨.polynomial 25,[74, 57, 13, 4, 38],⟨areaIndex (0,2,7),true,(22199/200000)⟩⟩, .regular ⟨.polynomial 26,[63, 15, 60, 2, 13],⟨areaIndex (2,4,9),true,(29967/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(29967/200000)⟩, ⟨areaIndex (0,2,7),true,(22199/200000)⟩, ⟨areaIndex (0,4,5),true,(69443/200000)⟩,
   ⟨areaIndex (2,4,5),true,(140751/200000)⟩, ⟨areaIndex (3,7,9),true,(113221/1000000)⟩, ⟨areaIndex (3,4,7),true,(66963/500000)⟩,
   ⟨areaIndex (2,4,7),true,(64977/500000)⟩, ⟨areaIndex (0,5,8),true,(32243/200000)⟩, ⟨areaIndex (4,5,7),true,(186033/500000)⟩,
   ⟨areaIndex (3,8,9),true,(113799/1000000)⟩, ⟨areaIndex (2,3,8),true,(114541/500000)⟩, ⟨areaIndex (1,3,8),true,(47823/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 27,[3, 58, 28, 59, 18],⟨areaIndex (2,4,7),true,(1643/12500)⟩⟩, .regular ⟨.polynomial 3,[78, 55, 30, 62, 14],⟨areaIndex (0,3,9),true,(39523/200000)⟩⟩,
   .regular ⟨.polynomial 5,[65, 56, 63, 58, 15],⟨areaIndex (3,5,9),true,(269057/1000000)⟩⟩, .regular ⟨.polynomial 6,[79, 59, 5, 67, 43],⟨areaIndex (0,3,4),true,(249017/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[80, 55, 76, 7, 48],⟨areaIndex (2,4,8),true,(40027/250000)⟩⟩, .regular ⟨.polynomial 28,[20, 56, 7, 22, 45],⟨areaIndex (0,5,8),true,(17733/100000)⟩⟩,
   .regular ⟨.polynomial 12,[65, 17, 64, 74, 23, 73, 49],⟨areaIndex (5,7,8),true,(185379/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 6, 23, 12, 68, 15, 21],⟨areaIndex (4,7,9),true,(77237/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 3, 24, 63, 69, 59, 22],⟨areaIndex (4,8,9),true,(893/8000)⟩⟩, .regular ⟨.polynomial 31,[63, 26, 9, 62, 70, 60, 22],⟨areaIndex (5,8,9),true,(91271/500000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 81, 12, 67, 25, 2, 57],⟨areaIndex (5,7,9),true,(33719/200000)⟩⟩, .regular ⟨.polynomial 32,[75, 0, 67, 68, 14, 15, 25],⟨areaIndex (4,7,9),true,(11169/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(11169/62500)⟩, ⟨areaIndex (5,7,9),true,(33719/200000)⟩, ⟨areaIndex (5,8,9),true,(91271/500000)⟩,
   ⟨areaIndex (4,8,9),true,(893/8000)⟩, ⟨areaIndex (4,7,9),true,(77237/500000)⟩, ⟨areaIndex (5,7,8),true,(185379/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(17733/100000)⟩, ⟨areaIndex (2,4,8),true,(40027/250000)⟩, ⟨areaIndex (0,3,4),true,(249017/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(269057/1000000)⟩, ⟨areaIndex (0,3,9),true,(39523/200000)⟩, ⟨areaIndex (2,4,7),true,(1643/12500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[84, 6, 63],⟨areaIndex (0,4,5),true,(36333/100000)⟩⟩, .regular ⟨.polynomial 33,[27, 54, 10],⟨areaIndex (2,5,9),false,(90403/125000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 72, 7],⟨areaIndex (2,5,8),true,(371379/1000000)⟩⟩, .regular ⟨.polynomial 19,[74, 72, 4],⟨areaIndex (2,5,9),true,(70919/200000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(36333/100000)⟩⟩, .regular ⟨.polynomial 22,[20],⟨areaIndex (2,3,4),false,(59249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[64, 75, 89, 19, 90, 13, 9],⟨areaIndex (4,7,8),true,(107781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[65, 76, 90, 20, 13, 4, 9],⟨areaIndex (5,7,8),true,(42093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[64, 71, 14, 92, 3, 60],⟨areaIndex (2,5,8),false,(24221/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[65, 72, 15, 93, 19, 75, 18],⟨areaIndex (3,8,9),true,(25503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[62, 73, 7, 17, 5, 9],⟨areaIndex (0,5,8),true,(19567/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 3, 81, 82, 86, 33],⟨areaIndex (2,3,7),true,(1283/10000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(1283/10000)⟩, ⟨areaIndex (0,5,8),true,(19567/100000)⟩, ⟨areaIndex (3,8,9),true,(25503/200000)⟩,
   ⟨areaIndex (2,5,8),false,(24221/40000)⟩, ⟨areaIndex (5,7,8),true,(42093/200000)⟩, ⟨areaIndex (4,7,8),true,(107781/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(59249/200000)⟩, ⟨areaIndex (0,2,5),true,(36333/100000)⟩, ⟨areaIndex (2,5,9),true,(70919/200000)⟩,
   ⟨areaIndex (2,5,8),true,(371379/1000000)⟩, ⟨areaIndex (2,5,9),false,(90403/125000)⟩, ⟨areaIndex (0,4,5),true,(36333/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[3, 4, 82, 83, 85, 21, 2],⟨areaIndex (3,7,9),true,(6267/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[62, 76, 78, 80, 102, 101, 8],⟨areaIndex (0,2,8),true,(86067/200000)⟩⟩,
   .regular ⟨.polynomial 23,[84, 7],⟨areaIndex (2,4,5),true,(707631/1000000)⟩⟩, .regular ⟨.polynomial 24,[99, 4, 78],⟨areaIndex (0,4,5),true,(38167/100000)⟩⟩,
   .regular ⟨.polynomial 34,[87, 86, 8],⟨areaIndex (2,5,8),true,(79293/200000)⟩⟩, .regular ⟨.polynomial 35,[12, 87, 3, 88, 8],⟨areaIndex (0,2,7),true,(24379/200000)⟩⟩,
   .regular ⟨.polynomial 26,[94, 14, 91, 3, 44],⟨areaIndex (2,4,9),true,(159007/1000000)⟩⟩, .regular ⟨.polynomial 3,[108, 85, 27, 92, 13],⟨areaIndex (0,3,9),true,(207543/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[95, 86, 93, 88, 14],⟨areaIndex (3,5,9),true,(69479/250000)⟩⟩, .regular ⟨.polynomial 6,[109, 89, 5, 97, 73],⟨areaIndex (0,3,4),true,(6363/25000)⟩⟩,
   .regular ⟨.polynomial 7,[110, 85, 106, 7, 78],⟨areaIndex (2,4,8),true,(32117/200000)⟩⟩, .regular ⟨.polynomial 28,[18, 86, 7, 6, 75],⟨areaIndex (0,5,8),true,(214673/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(214673/1000000)⟩, ⟨areaIndex (2,4,8),true,(32117/200000)⟩, ⟨areaIndex (0,3,4),true,(6363/25000)⟩,
   ⟨areaIndex (3,5,9),true,(69479/250000)⟩, ⟨areaIndex (0,3,9),true,(207543/1000000)⟩, ⟨areaIndex (2,4,9),true,(159007/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(24379/200000)⟩, ⟨areaIndex (2,5,8),true,(79293/200000)⟩, ⟨areaIndex (0,4,5),true,(38167/100000)⟩,
   ⟨areaIndex (2,4,5),true,(707631/1000000)⟩, ⟨areaIndex (0,2,8),true,(86067/200000)⟩, ⟨areaIndex (3,7,9),true,(6267/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 36,[11, 19, 107, 99, 4, 95, 22],⟨areaIndex (0,3,7),true,(83809/500000)⟩⟩, .regular ⟨.polynomial 30,[4, 2, 21, 92, 98, 88, 51],⟨areaIndex (4,8,9),true,(119633/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[92, 9, 7, 91, 99, 89, 20],⟨areaIndex (5,8,9),true,(101787/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 110, 11, 96, 22, 27, 86],⟨areaIndex (5,7,9),true,(192783/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[104, 0, 96, 97, 13, 15, 54],⟨areaIndex (4,7,9),true,(195827/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 4, 17],⟨areaIndex (0,2,3),true,(417813/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[114, 6, 93],⟨areaIndex (0,4,5),true,(400673/1000000)⟩⟩, .regular ⟨.polynomial 33,[57, 84, 10],⟨areaIndex (2,5,9),false,(142873/200000)⟩⟩,
   .regular ⟨.polynomial 19,[103, 101, 4],⟨areaIndex (2,5,9),true,(378783/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (0,2,5),true,(400673/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[19],⟨areaIndex (2,3,4),false,(292369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[93, 104, 118, 17, 119, 12, 9],⟨areaIndex (4,7,8),true,(54979/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(54979/500000)⟩, ⟨areaIndex (2,3,4),false,(292369/1000000)⟩, ⟨areaIndex (0,2,5),true,(400673/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(378783/1000000)⟩, ⟨areaIndex (2,5,9),false,(142873/200000)⟩, ⟨areaIndex (0,4,5),true,(400673/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(417813/1000000)⟩, ⟨areaIndex (4,7,9),true,(195827/1000000)⟩, ⟨areaIndex (5,7,9),true,(192783/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(101787/500000)⟩, ⟨areaIndex (4,8,9),true,(119633/1000000)⟩, ⟨areaIndex (0,3,7),true,(83809/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[94, 105, 119, 18, 12, 19, 9],⟨areaIndex (5,7,8),true,(9493/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[93, 100, 13, 121, 7, 113, 112],⟨areaIndex (2,3,8),true,(45957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[94, 101, 14, 122, 4, 90],⟨areaIndex (2,5,8),false,(600933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[95, 102, 15, 123, 19, 105, 18],⟨areaIndex (3,8,9),true,(5193/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[92, 103, 23, 17, 6, 9],⟨areaIndex (0,5,8),true,(113719/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[2, 4, 111, 112, 7, 27],⟨areaIndex (0,2,7),true,(64303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 5, 112, 113, 117, 4],⟨areaIndex (2,3,7),true,(129389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 6, 113, 114, 119, 111, 110],⟨areaIndex (3,4,7),true,(69723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[5, 7, 114, 115, 70, 109],⟨areaIndex (3,5,7),false,(96689/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 8, 115, 116, 118, 24, 5],⟨areaIndex (3,7,9),true,(31829/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[95, 109, 111, 113, 16, 134, 12],⟨areaIndex (0,2,8),true,(225693/500000)⟩⟩, .regular ⟨.polynomial 23,[117, 11],⟨areaIndex (2,4,5),true,(44363/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(44363/62500)⟩, ⟨areaIndex (0,2,8),true,(225693/500000)⟩, ⟨areaIndex (3,7,9),true,(31829/250000)⟩,
   ⟨areaIndex (3,5,7),false,(96689/200000)⟩, ⟨areaIndex (3,4,7),true,(69723/500000)⟩, ⟨areaIndex (2,3,7),true,(129389/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(64303/500000)⟩, ⟨areaIndex (0,5,8),true,(113719/500000)⟩, ⟨areaIndex (3,8,9),true,(5193/40000)⟩,
   ⟨areaIndex (2,5,8),false,(600933/1000000)⟩, ⟨areaIndex (2,3,8),true,(45957/200000)⟩, ⟨areaIndex (5,7,8),true,(9493/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[6, 23, 5],⟨areaIndex (0,2,3),true,(425613/1000000)⟩⟩, .regular ⟨.polynomial 24,[133, 8, 112],⟨areaIndex (0,4,5),true,(206719/500000)⟩⟩,
   .regular ⟨.polynomial 34,[121, 120, 13],⟨areaIndex (2,5,8),true,(16933/40000)⟩⟩, .regular ⟨.polynomial 35,[17, 121, 4, 122, 12],⟨areaIndex (0,2,7),true,(16483/125000)⟩⟩,
   .regular ⟨.polynomial 26,[128, 19, 125, 4, 78],⟨areaIndex (2,4,9),true,(40977/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 119, 31, 126, 18],⟨areaIndex (0,3,9),true,(27043/125000)⟩⟩,
   .regular ⟨.polynomial 5,[129, 120, 127, 122, 19],⟨areaIndex (3,5,9),true,(281601/1000000)⟩⟩, .regular ⟨.polynomial 7,[143, 118, 139, 7, 111],⟨areaIndex (2,4,8),true,(160853/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 122, 3, 124, 104],⟨areaIndex (2,3,4),true,(8617/62500)⟩⟩, .regular ⟨.polynomial 8,[23, 125, 7, 132, 109],⟨areaIndex (0,3,5),true,(420337/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 121, 8, 7, 110],⟨areaIndex (0,5,8),true,(49237/200000)⟩⟩, .regular ⟨.polynomial 36,[13, 25, 142, 134, 5, 130, 27],⟨areaIndex (0,3,7),true,(178503/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(178503/1000000)⟩, ⟨areaIndex (0,5,8),true,(49237/200000)⟩, ⟨areaIndex (0,3,5),true,(420337/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(8617/62500)⟩, ⟨areaIndex (2,4,8),true,(160853/1000000)⟩, ⟨areaIndex (3,5,9),true,(281601/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(27043/125000)⟩, ⟨areaIndex (2,4,9),true,(40977/250000)⟩, ⟨areaIndex (0,2,7),true,(16483/125000)⟩,
   ⟨areaIndex (2,5,8),true,(16933/40000)⟩, ⟨areaIndex (0,4,5),true,(206719/500000)⟩, ⟨areaIndex (0,2,3),true,(425613/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[32, 127, 14, 123, 5, 24, 15],⟨areaIndex (4,8,9),true,(62813/500000)⟩⟩, .regular ⟨.polynomial 31,[127, 10, 8, 126, 134, 124, 26],⟨areaIndex (5,8,9),true,(27047/125000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 145, 12, 131, 28, 33, 121],⟨areaIndex (5,7,9),true,(10607/50000)⟩⟩, .regular ⟨.polynomial 32,[6, 0, 131, 132, 15, 17, 89],⟨areaIndex (4,7,9),true,(201893/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 4, 21],⟨areaIndex (0,2,3),true,(109939/250000)⟩⟩, .regular ⟨.polynomial 41,[13, 148, 134],⟨areaIndex (0,2,9),true,(39733/125000)⟩⟩,
   .regular ⟨.polynomial 15,[150, 7, 129],⟨areaIndex (0,4,5),true,(86437/200000)⟩⟩, .regular ⟨.polynomial 33,[93, 120, 12],⟨areaIndex (2,5,9),false,(17767/25000)⟩⟩,
   .regular ⟨.polynomial 19,[139, 137, 5],⟨areaIndex (2,5,9),true,(19907/50000)⟩⟩, .regular ⟨.polynomial 42,[132, 8, 7],⟨areaIndex (4,5,9),true,(217501/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(86437/200000)⟩⟩, .regular ⟨.polynomial 22,[14],⟨areaIndex (2,4,5),false,(53883/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(53883/62500)⟩, ⟨areaIndex (0,2,5),true,(86437/200000)⟩, ⟨areaIndex (4,5,9),true,(217501/500000)⟩,
   ⟨areaIndex (2,5,9),true,(19907/50000)⟩, ⟨areaIndex (2,5,9),false,(17767/25000)⟩, ⟨areaIndex (0,4,5),true,(86437/200000)⟩,
   ⟨areaIndex (0,2,9),true,(39733/125000)⟩, ⟨areaIndex (0,2,3),true,(109939/250000)⟩, ⟨areaIndex (4,7,9),true,(201893/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(10607/50000)⟩, ⟨areaIndex (5,8,9),true,(27047/125000)⟩, ⟨areaIndex (4,8,9),true,(62813/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[24],⟨areaIndex (2,3,4),false,(18137/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[131, 142, 156, 21, 15, 148, 18],⟨areaIndex (3,5,7),true,(89569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[132, 143, 157, 22, 7, 26, 4],⟨areaIndex (4,5,7),true,(23939/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[133, 144, 158, 23, 159, 19, 14],⟨areaIndex (4,7,8),true,(2797/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[134, 145, 159, 24, 17, 25, 14],⟨areaIndex (5,7,8),true,(63887/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[133, 140, 18, 161, 12, 20, 152],⟨areaIndex (2,3,8),true,(116299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[134, 141, 19, 162, 7, 6],⟨areaIndex (2,5,8),false,(596943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[135, 142, 20, 163, 13, 26, 10],⟨areaIndex (2,8,9),true,(52911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[136, 143, 21, 164, 20, 36, 6],⟨areaIndex (3,7,8),true,(171159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[137, 144, 22, 165, 27, 147, 26],⟨areaIndex (3,8,9),true,(131361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 145, 31, 26, 11, 15],⟨areaIndex (0,5,8),true,(258833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[4, 6, 153, 154, 12, 36],⟨areaIndex (0,2,7),true,(68827/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(68827/500000)⟩, ⟨areaIndex (0,5,8),true,(258833/1000000)⟩, ⟨areaIndex (3,8,9),true,(131361/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(171159/1000000)⟩, ⟨areaIndex (2,8,9),true,(52911/250000)⟩, ⟨areaIndex (2,5,8),false,(596943/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(116299/500000)⟩, ⟨areaIndex (5,7,8),true,(63887/250000)⟩, ⟨areaIndex (4,7,8),true,(2797/25000)⟩,
   ⟨areaIndex (4,5,7),true,(23939/50000)⟩, ⟨areaIndex (3,5,7),true,(89569/250000)⟩, ⟨areaIndex (2,3,4),false,(18137/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 7, 154, 155, 159, 6],⟨areaIndex (2,3,7),true,(32673/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[6, 8, 155, 156, 16, 5],⟨areaIndex (2,7,9),true,(19/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[7, 9, 156, 157, 29, 154, 153],⟨areaIndex (3,4,7),true,(141187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[8, 10, 157, 158, 113, 152],⟨areaIndex (3,5,7),false,(481857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 11, 158, 159, 161, 33, 6],⟨areaIndex (3,7,9),true,(128359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[138, 152, 154, 156, 24, 177, 18],⟨areaIndex (0,2,8),true,(236597/500000)⟩⟩,
   .regular ⟨.polynomial 23,[160, 14],⟨areaIndex (2,4,5),true,(71173/100000)⟩⟩, .regular ⟨.polynomial 38,[7, 31, 6],⟨areaIndex (0,2,3),true,(446849/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[176, 9, 155],⟨areaIndex (0,4,5),true,(444833/1000000)⟩⟩, .regular ⟨.polynomial 34,[164, 163, 16],⟨areaIndex (2,5,8),true,(110387/250000)⟩⟩,
   .regular ⟨.polynomial 43,[165, 8, 31],⟨areaIndex (2,5,9),true,(20007/50000)⟩⟩, .regular ⟨.polynomial 35,[24, 165, 5, 166, 16],⟨areaIndex (0,2,7),true,(35263/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(35263/250000)⟩, ⟨areaIndex (2,5,9),true,(20007/50000)⟩, ⟨areaIndex (2,5,8),true,(110387/250000)⟩,
   ⟨areaIndex (0,4,5),true,(444833/1000000)⟩, ⟨areaIndex (0,2,3),true,(446849/1000000)⟩, ⟨areaIndex (2,4,5),true,(71173/100000)⟩,
   ⟨areaIndex (0,2,8),true,(236597/500000)⟩, ⟨areaIndex (3,7,9),true,(128359/1000000)⟩, ⟨areaIndex (3,5,7),false,(481857/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(141187/1000000)⟩, ⟨areaIndex (2,7,9),true,(19/200)⟩, ⟨areaIndex (2,3,7),true,(32673/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[39, 1, 169, 5, 122],⟨areaIndex (2,4,9),true,(526/3125)⟩⟩, .regular ⟨.polynomial 44,[168, 17, 2, 167, 18],⟨areaIndex (2,7,9),true,(5957/62500)⟩⟩,
   .regular ⟨.polynomial 45,[6, 43, 40, 171, 124],⟨areaIndex (0,3,9),true,(28593/125000)⟩⟩, .regular ⟨.polynomial 5,[174, 165, 172, 167, 26],⟨areaIndex (3,5,9),true,(283713/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[188, 163, 184, 9, 156],⟨areaIndex (2,4,8),true,(161089/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 167, 4, 169, 149],⟨areaIndex (2,3,4),true,(139611/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 170, 9, 177, 30],⟨areaIndex (0,3,5),true,(28293/62500)⟩⟩, .regular ⟨.polynomial 28,[32, 166, 10, 9, 31],⟨areaIndex (0,5,8),true,(137223/500000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 0, 172, 14, 179, 188, 32],⟨areaIndex (0,3,8),true,(131489/500000)⟩⟩, .regular ⟨.polynomial 47,[45, 11, 24, 34, 0, 176, 131],⟨areaIndex (0,7,8),true,(122917/500000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 35, 189, 181, 7, 177, 38],⟨areaIndex (0,3,7),true,(187331/1000000)⟩⟩, .regular ⟨.polynomial 40,[44, 174, 18, 170, 7, 31, 19],⟨areaIndex (4,8,9),true,(131591/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(131591/1000000)⟩, ⟨areaIndex (0,3,7),true,(187331/1000000)⟩, ⟨areaIndex (0,7,8),true,(122917/500000)⟩,
   ⟨areaIndex (0,3,8),true,(131489/500000)⟩, ⟨areaIndex (0,5,8),true,(137223/500000)⟩, ⟨areaIndex (0,3,5),true,(28293/62500)⟩,
   ⟨areaIndex (2,3,4),true,(139611/1000000)⟩, ⟨areaIndex (2,4,8),true,(161089/1000000)⟩, ⟨areaIndex (3,5,9),true,(283713/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(28593/125000)⟩, ⟨areaIndex (2,7,9),true,(5957/62500)⟩, ⟨areaIndex (2,4,9),true,(526/3125)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 48,[6, 45, 174, 179, 181, 33, 20],⟨areaIndex (2,4,9),true,(171819/1000000)⟩⟩, .regular ⟨.polynomial 31,[175, 15, 0, 174, 182, 172, 36],⟨areaIndex (5,8,9),true,(113187/500000)⟩⟩,
   .regular ⟨.polynomial 14,[19, 193, 17, 12, 39, 46, 169],⟨areaIndex (5,7,9),true,(227123/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 0, 179, 13, 20, 22, 137],⟨areaIndex (4,7,9),true,(207569/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 5, 27],⟨areaIndex (0,2,3),true,(18363/40000)⟩⟩, .regular ⟨.polynomial 49,[17, 7, 183],⟨areaIndex (0,2,8),true,(239943/500000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 197, 16],⟨areaIndex (0,2,9),true,(82341/250000)⟩⟩, .regular ⟨.polynomial 15,[199, 11, 178],⟨areaIndex (0,4,5),true,(230223/500000)⟩⟩,
   .regular ⟨.polynomial 33,[142, 169, 16],⟨areaIndex (2,5,9),false,(88571/125000)⟩⟩, .regular ⟨.polynomial 19,[188, 19, 6],⟨areaIndex (2,5,9),true,(83087/200000)⟩⟩,
   .regular ⟨.polynomial 42,[181, 10, 8],⟨areaIndex (4,5,9),true,(90193/200000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(230223/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(230223/500000)⟩, ⟨areaIndex (4,5,9),true,(90193/200000)⟩, ⟨areaIndex (2,5,9),true,(83087/200000)⟩,
   ⟨areaIndex (2,5,9),false,(88571/125000)⟩, ⟨areaIndex (0,4,5),true,(230223/500000)⟩, ⟨areaIndex (0,2,9),true,(82341/250000)⟩,
   ⟨areaIndex (0,2,8),true,(239943/500000)⟩, ⟨areaIndex (0,2,3),true,(18363/40000)⟩, ⟨areaIndex (4,7,9),true,(207569/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(227123/1000000)⟩, ⟨areaIndex (5,8,9),true,(113187/500000)⟩, ⟨areaIndex (2,4,9),true,(171819/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[18],⟨areaIndex (2,4,5),false,(860389/1000000)⟩⟩, .regular ⟨.polynomial 22,[30],⟨areaIndex (2,3,4),false,(28827/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[180, 24, 205, 26, 19, 197, 22],⟨areaIndex (3,5,7),true,(365737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[181, 25, 206, 27, 7, 32, 4],⟨areaIndex (4,5,7),true,(495717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[182, 26, 207, 28, 208, 23, 16],⟨areaIndex (4,7,8),true,(113949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[183, 27, 208, 29, 21, 31, 15],⟨areaIndex (5,7,8),true,(270127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[182, 189, 22, 210, 13, 24, 201],⟨areaIndex (2,3,8),true,(47257/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[183, 190, 23, 211, 7, 6],⟨areaIndex (2,5,8),false,(148039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[184, 191, 24, 212, 13, 19, 10],⟨areaIndex (2,8,9),true,(221151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[185, 192, 25, 213, 22, 42, 6],⟨areaIndex (3,7,8),true,(6979/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[186, 193, 26, 214, 31, 196, 30],⟨areaIndex (3,8,9),true,(26629/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 194, 37, 30, 11, 15],⟨areaIndex (0,5,8),true,(71517/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(71517/250000)⟩, ⟨areaIndex (3,8,9),true,(26629/200000)⟩, ⟨areaIndex (3,7,8),true,(6979/40000)⟩,
   ⟨areaIndex (2,8,9),true,(221151/1000000)⟩, ⟨areaIndex (2,5,8),false,(148039/250000)⟩, ⟨areaIndex (2,3,8),true,(47257/200000)⟩,
   ⟨areaIndex (5,7,8),true,(270127/1000000)⟩, ⟨areaIndex (4,7,8),true,(113949/1000000)⟩, ⟨areaIndex (4,5,7),true,(495717/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(365737/1000000)⟩, ⟨areaIndex (2,3,4),false,(28827/100000)⟩, ⟨areaIndex (2,4,5),false,(860389/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[4, 6, 202, 203, 12, 18],⟨areaIndex (0,2,7),true,(73841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[5, 7, 203, 204, 208, 6],⟨areaIndex (2,3,7),true,(16541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 8, 204, 205, 43, 33],⟨areaIndex (2,4,7),true,(137079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[7, 9, 205, 206, 17, 6],⟨areaIndex (2,7,9),true,(99977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 10, 206, 207, 34, 204, 203],⟨areaIndex (3,4,7),true,(71737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[9, 11, 207, 208, 163, 202],⟨areaIndex (3,5,7),false,(119981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 12, 208, 209, 211, 38, 7],⟨areaIndex (3,7,9),true,(16157/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[11, 13, 209, 210, 11],⟨areaIndex (5,7,8),false,(101539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[189, 203, 205, 207, 27, 228, 20],⟨areaIndex (0,2,8),true,(492267/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 34, 7],⟨areaIndex (0,2,3),true,(467341/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[226, 10, 205],⟨areaIndex (0,4,5),true,(118017/250000)⟩⟩, .regular ⟨.polynomial 50,[8, 214, 19],⟨areaIndex (2,4,5),true,(181449/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(181449/250000)⟩, ⟨areaIndex (0,4,5),true,(118017/250000)⟩, ⟨areaIndex (0,2,3),true,(467341/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(492267/1000000)⟩, ⟨areaIndex (5,7,8),false,(101539/250000)⟩, ⟨areaIndex (3,7,9),true,(16157/125000)⟩,
   ⟨areaIndex (3,5,7),false,(119981/250000)⟩, ⟨areaIndex (3,4,7),true,(71737/500000)⟩, ⟨areaIndex (2,7,9),true,(99977/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(137079/1000000)⟩, ⟨areaIndex (2,3,7),true,(16541/125000)⟩, ⟨areaIndex (0,2,7),true,(73841/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[215, 214, 18],⟨areaIndex (2,5,8),true,(456127/1000000)⟩⟩, .regular ⟨.polynomial 43,[216, 9, 34],⟨areaIndex (2,5,9),true,(4201/10000)⟩⟩,
   .regular ⟨.polynomial 35,[26, 216, 5, 217, 18],⟨areaIndex (0,2,7),true,(74813/500000)⟩⟩, .regular ⟨.polynomial 26,[45, 1, 220, 3, 173],⟨areaIndex (2,4,9),true,(43741/250000)⟩⟩,
   .regular ⟨.polynomial 44,[219, 19, 2, 218, 20],⟨areaIndex (2,7,9),true,(10071/100000)⟩⟩, .regular ⟨.polynomial 45,[7, 49, 46, 222, 175],⟨areaIndex (0,3,9),true,(242289/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[225, 216, 223, 218, 28],⟨areaIndex (3,5,9),true,(57121/200000)⟩⟩, .regular ⟨.polynomial 6,[239, 219, 8, 49, 30],⟨areaIndex (0,3,4),true,(135293/500000)⟩⟩,
   .regular ⟨.polynomial 7,[240, 215, 236, 8, 208],⟨areaIndex (2,4,8),true,(162819/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 219, 5, 221, 201],⟨areaIndex (2,3,4),true,(17939/125000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 222, 11, 229, 33],⟨areaIndex (0,3,5),true,(240979/500000)⟩⟩, .regular ⟨.polynomial 28,[35, 218, 12, 10, 34],⟨areaIndex (0,5,8),true,(4688/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4688/15625)⟩, ⟨areaIndex (0,3,5),true,(240979/500000)⟩, ⟨areaIndex (2,3,4),true,(17939/125000)⟩,
   ⟨areaIndex (2,4,8),true,(162819/1000000)⟩, ⟨areaIndex (0,3,4),true,(135293/500000)⟩, ⟨areaIndex (3,5,9),true,(57121/200000)⟩,
   ⟨areaIndex (0,3,9),true,(242289/1000000)⟩, ⟨areaIndex (2,7,9),true,(10071/100000)⟩, ⟨areaIndex (2,4,9),true,(43741/250000)⟩,
   ⟨areaIndex (0,2,7),true,(74813/500000)⟩, ⟨areaIndex (2,5,9),true,(4201/10000)⟩, ⟨areaIndex (2,5,8),true,(456127/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[227, 31, 226, 32, 16],⟨areaIndex (2,4,7),true,(69799/500000)⟩⟩, .regular ⟨.polynomial 46,[3, 1, 225, 16, 232, 241, 36],⟨areaIndex (0,3,8),true,(275207/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 229, 21, 38, 51, 14, 184],⟨areaIndex (0,4,7),true,(9847/31250)⟩⟩, .regular ⟨.polynomial 47,[52, 14, 29, 39, 1, 230, 185],⟨areaIndex (0,7,8),true,(265433/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 40, 243, 235, 10, 231, 43],⟨areaIndex (0,3,7),true,(195369/1000000)⟩⟩, .regular ⟨.polynomial 40,[50, 228, 22, 224, 10, 36, 23],⟨areaIndex (4,8,9),true,(13687/100000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 51, 228, 233, 235, 38, 24],⟨areaIndex (2,4,9),true,(90999/500000)⟩⟩, .regular ⟨.polynomial 31,[229, 18, 0, 228, 236, 226, 41],⟨areaIndex (5,8,9),true,(235871/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 247, 21, 15, 44, 52, 223],⟨areaIndex (5,7,9),true,(244253/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 0, 233, 16, 21, 26, 191],⟨areaIndex (4,7,9),true,(27213/125000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 5, 32],⟨areaIndex (0,2,3),true,(477323/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 8, 10],⟨areaIndex (0,2,4),true,(75541/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(75541/125000)⟩, ⟨areaIndex (0,2,3),true,(477323/1000000)⟩, ⟨areaIndex (4,7,9),true,(27213/125000)⟩,
   ⟨areaIndex (5,7,9),true,(244253/1000000)⟩, ⟨areaIndex (5,8,9),true,(235871/1000000)⟩, ⟨areaIndex (2,4,9),true,(90999/500000)⟩,
   ⟨areaIndex (4,8,9),true,(13687/100000)⟩, ⟨areaIndex (0,3,7),true,(195369/1000000)⟩, ⟨areaIndex (0,7,8),true,(265433/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(9847/31250)⟩, ⟨areaIndex (0,3,8),true,(275207/1000000)⟩, ⟨areaIndex (2,4,7),true,(69799/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 49,[21, 8, 238],⟨areaIndex (0,2,8),true,(508059/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 252, 20],⟨areaIndex (0,2,9),true,(42917/125000)⟩⟩,
   .regular ⟨.polynomial 15,[254, 14, 233],⟨areaIndex (0,4,5),true,(30377/62500)⟩⟩, .regular ⟨.polynomial 33,[197, 224, 20],⟨areaIndex (2,5,9),false,(176669/250000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 243, 48],⟨areaIndex (2,4,5),true,(145663/200000)⟩⟩, .regular ⟨.polynomial 19,[244, 24, 8],⟨areaIndex (2,5,9),true,(437963/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[237, 12, 10],⟨areaIndex (4,5,9),true,(465741/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(30377/62500)⟩⟩,
   .regular ⟨.polynomial 22,[22],⟨areaIndex (2,4,5),false,(107061/125000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,3,4),false,(54337/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[236, 29, 261, 31, 23, 253, 27],⟨areaIndex (3,5,7),true,(93461/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[237, 30, 262, 32, 8, 6, 4],⟨areaIndex (4,5,7),true,(25641/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(25641/50000)⟩, ⟨areaIndex (3,5,7),true,(93461/250000)⟩, ⟨areaIndex (2,3,4),false,(54337/200000)⟩,
   ⟨areaIndex (2,4,5),false,(107061/125000)⟩, ⟨areaIndex (0,2,5),true,(30377/62500)⟩, ⟨areaIndex (4,5,9),true,(465741/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(437963/1000000)⟩, ⟨areaIndex (2,4,5),true,(145663/200000)⟩, ⟨areaIndex (2,5,9),false,(176669/250000)⟩,
   ⟨areaIndex (0,4,5),true,(30377/62500)⟩, ⟨areaIndex (0,2,9),true,(42917/125000)⟩, ⟨areaIndex (0,2,8),true,(508059/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[238, 31, 263, 33, 264, 27, 18],⟨areaIndex (4,7,8),true,(11623/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[239, 32, 264, 34, 25, 36, 17],⟨areaIndex (5,7,8),true,(283809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[238, 245, 26, 266, 15, 28, 257],⟨areaIndex (2,3,8),true,(24147/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[239, 246, 27, 267, 15, 10],⟨areaIndex (2,4,8),true,(4097/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[240, 247, 28, 268, 8, 7],⟨areaIndex (2,5,8),false,(146517/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[241, 248, 29, 269, 15, 22, 11],⟨areaIndex (2,8,9),true,(46663/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[242, 249, 30, 270, 25, 49, 7],⟨areaIndex (3,7,8),true,(35637/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[243, 250, 31, 271, 37, 253, 36],⟨areaIndex (3,8,9),true,(135043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 251, 43, 4, 12, 17],⟨areaIndex (0,5,8),true,(311613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[4, 7, 259, 260, 13, 20],⟨areaIndex (0,2,7),true,(78873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[5, 8, 260, 261, 249, 19, 274],⟨areaIndex (0,4,7),false,(15523/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 9, 261, 262, 266, 8],⟨areaIndex (2,3,7),true,(5381/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(5381/40000)⟩, ⟨areaIndex (0,4,7),false,(15523/31250)⟩, ⟨areaIndex (0,2,7),true,(78873/500000)⟩,
   ⟨areaIndex (0,5,8),true,(311613/1000000)⟩, ⟨areaIndex (3,8,9),true,(135043/1000000)⟩, ⟨areaIndex (3,7,8),true,(35637/200000)⟩,
   ⟨areaIndex (2,8,9),true,(46663/200000)⟩, ⟨areaIndex (2,5,8),false,(146517/250000)⟩, ⟨areaIndex (2,4,8),true,(4097/25000)⟩,
   ⟨areaIndex (2,3,8),true,(24147/100000)⟩, ⟨areaIndex (5,7,8),true,(283809/1000000)⟩, ⟨areaIndex (4,7,8),true,(11623/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 10, 262, 263, 19, 8],⟨areaIndex (2,4,7),true,(141577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[8, 11, 263, 264, 19, 7],⟨areaIndex (2,7,9),true,(106521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[9, 12, 264, 265, 40, 262, 261],⟨areaIndex (3,4,7),true,(4593/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[10, 13, 265, 266, 221, 260],⟨areaIndex (3,5,7),false,(23871/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 14, 266, 267, 269, 45, 8],⟨areaIndex (3,7,9),true,(26047/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[12, 15, 267, 268, 12],⟨areaIndex (5,7,8),false,(100017/250000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 37, 6],⟨areaIndex (0,2,3),true,(12191/25000)⟩⟩, .regular ⟨.polynomial 55,[9, 39, 269],⟨areaIndex (0,2,8),true,(516179/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 283, 6],⟨areaIndex (0,2,9),true,(357267/1000000)⟩⟩, .regular ⟨.polynomial 24,[285, 12, 264],⟨areaIndex (0,4,5),true,(497613/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 273, 22],⟨areaIndex (2,4,5),true,(747397/1000000)⟩⟩, .regular ⟨.polynomial 34,[274, 273, 21],⟨areaIndex (2,5,8),true,(469809/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(469809/1000000)⟩, ⟨areaIndex (2,4,5),true,(747397/1000000)⟩, ⟨areaIndex (0,4,5),true,(497613/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(357267/1000000)⟩, ⟨areaIndex (0,2,8),true,(516179/1000000)⟩, ⟨areaIndex (0,2,3),true,(12191/25000)⟩,
   ⟨areaIndex (5,7,8),false,(100017/250000)⟩, ⟨areaIndex (3,7,9),true,(26047/200000)⟩, ⟨areaIndex (3,5,7),false,(23871/50000)⟩,
   ⟨areaIndex (3,4,7),true,(4593/31250)⟩, ⟨areaIndex (2,7,9),true,(106521/1000000)⟩, ⟨areaIndex (2,4,7),true,(141577/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[275, 10, 39],⟨areaIndex (2,5,9),true,(221887/500000)⟩⟩, .regular ⟨.polynomial 35,[29, 275, 5, 276, 20],⟨areaIndex (0,2,7),true,(31807/200000)⟩⟩,
   .regular ⟨.polynomial 26,[52, 1, 279, 3, 232],⟨areaIndex (2,4,9),true,(5773/31250)⟩⟩, .regular ⟨.polynomial 44,[278, 21, 2, 277, 22],⟨areaIndex (2,7,9),true,(107443/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 276, 53, 54, 234],⟨areaIndex (0,3,4),true,(28463/100000)⟩⟩, .regular ⟨.polynomial 3,[10, 275, 0, 282, 31],⟨areaIndex (0,3,9),true,(132177/500000)⟩⟩,
   .regular ⟨.polynomial 5,[285, 276, 283, 278, 32],⟨areaIndex (3,5,9),true,(947/3125)⟩⟩, .regular ⟨.polynomial 39,[8, 277, 4, 279, 259],⟨areaIndex (2,3,4),true,(29871/200000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 280, 10, 287, 35],⟨areaIndex (0,3,5),true,(510571/1000000)⟩⟩, .regular ⟨.polynomial 58,[37, 33, 11, 284, 36],⟨areaIndex (0,5,7),true,(172521/500000)⟩⟩,
   .regular ⟨.polynomial 28,[38, 277, 12, 10, 37],⟨areaIndex (0,5,8),true,(32573/100000)⟩⟩, .regular ⟨.polynomial 59,[39, 40, 13, 10, 38],⟨areaIndex (0,5,9),true,(522123/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(522123/1000000)⟩, ⟨areaIndex (0,5,8),true,(32573/100000)⟩, ⟨areaIndex (0,5,7),true,(172521/500000)⟩,
   ⟨areaIndex (0,3,5),true,(510571/1000000)⟩, ⟨areaIndex (2,3,4),true,(29871/200000)⟩, ⟨areaIndex (3,5,9),true,(947/3125)⟩,
   ⟨areaIndex (0,3,9),true,(132177/500000)⟩, ⟨areaIndex (0,3,4),true,(28463/100000)⟩, ⟨areaIndex (2,7,9),true,(107443/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(5773/31250)⟩, ⟨areaIndex (0,2,7),true,(31807/200000)⟩, ⟨areaIndex (2,5,9),true,(221887/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 60,[2, 50, 299, 36, 25],⟨areaIndex (5,7,9),true,(3863/15625)⟩⟩, .regular ⟨.polynomial 51,[288, 36, 287, 37, 19],⟨areaIndex (2,4,7),true,(146229/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 3, 286, 18, 293, 302, 41],⟨areaIndex (0,3,8),true,(290777/1000000)⟩⟩, .regular ⟨.polynomial 61,[7, 3, 287, 18, 16, 9, 245],⟨areaIndex (0,4,9),true,(520439/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 291, 25, 44, 59, 17, 246],⟨areaIndex (0,4,7),true,(338313/1000000)⟩⟩, .regular ⟨.polynomial 47,[60, 17, 34, 45, 2, 292, 247],⟨areaIndex (0,7,8),true,(142463/500000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 46, 305, 297, 12, 293, 50],⟨areaIndex (0,3,7),true,(204149/1000000)⟩⟩, .regular ⟨.polynomial 62,[57, 47, 306, 20, 3, 294, 32],⟨areaIndex (2,5,9),true,(450379/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 6, 0, 29, 297, 44, 250],⟨areaIndex (4,7,9),true,(109709/500000)⟩⟩, .regular ⟨.polynomial 63,[26, 288, 300, 309, 49, 292, 282],⟨areaIndex (2,4,8),true,(33507/200000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 293, 29, 289, 15, 45, 30],⟨areaIndex (4,8,9),true,(29461/200000)⟩⟩, .regular ⟨.polynomial 48,[15, 10, 293, 298, 300, 47, 31],⟨areaIndex (2,4,9),true,(39071/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(39071/200000)⟩, ⟨areaIndex (4,8,9),true,(29461/200000)⟩, ⟨areaIndex (2,4,8),true,(33507/200000)⟩,
   ⟨areaIndex (4,7,9),true,(109709/500000)⟩, ⟨areaIndex (2,5,9),true,(450379/1000000)⟩, ⟨areaIndex (0,3,7),true,(204149/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(142463/500000)⟩, ⟨areaIndex (0,4,7),true,(338313/1000000)⟩, ⟨areaIndex (0,4,9),true,(520439/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(290777/1000000)⟩, ⟨areaIndex (2,4,7),true,(146229/1000000)⟩, ⟨areaIndex (5,7,9),true,(3863/15625)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[294, 24, 0, 293, 301, 291, 50],⟨areaIndex (5,8,9),true,(10381/40000)⟩⟩, .regular ⟨.polynomial 14,[26, 312, 27, 21, 53, 4, 288],⟨areaIndex (5,7,9),true,(26629/100000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 7, 38],⟨areaIndex (0,2,3),true,(497709/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 10, 13],⟨areaIndex (0,2,4),true,(643577/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 10, 302],⟨areaIndex (0,2,8),true,(536961/1000000)⟩⟩, .regular ⟨.polynomial 41,[27, 316, 25],⟨areaIndex (0,2,9),true,(179739/500000)⟩⟩,
   .regular ⟨.polynomial 15,[318, 19, 297],⟨areaIndex (0,4,5),true,(51173/100000)⟩⟩, .regular ⟨.polynomial 33,[261, 288, 24],⟨areaIndex (2,5,9),false,(689241/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 307, 56],⟨areaIndex (2,4,5),true,(752049/1000000)⟩⟩, .regular ⟨.polynomial 64,[60, 288, 13],⟨areaIndex (4,5,9),false,(807887/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[309, 30, 8],⟨areaIndex (2,5,9),true,(466733/1000000)⟩⟩, .regular ⟨.polynomial 42,[302, 12, 10],⟨areaIndex (4,5,9),true,(49983/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(49983/100000)⟩, ⟨areaIndex (2,5,9),true,(466733/1000000)⟩, ⟨areaIndex (4,5,9),false,(807887/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(752049/1000000)⟩, ⟨areaIndex (2,5,9),false,(689241/1000000)⟩, ⟨areaIndex (0,4,5),true,(51173/100000)⟩,
   ⟨areaIndex (0,2,9),true,(179739/500000)⟩, ⟨areaIndex (0,2,8),true,(536961/1000000)⟩, ⟨areaIndex (0,2,4),true,(643577/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(497709/1000000)⟩, ⟨areaIndex (5,7,9),true,(26629/100000)⟩, ⟨areaIndex (5,8,9),true,(10381/40000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(51173/100000)⟩⟩, .regular ⟨.polynomial 22,[29],⟨areaIndex (2,4,5),false,(170129/200000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (2,3,4),false,(247951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[301, 35, 326, 37, 30, 318, 32],⟨areaIndex (3,5,7),true,(392883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[302, 36, 327, 38, 9, 7, 4],⟨areaIndex (4,5,7),true,(108767/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[303, 37, 328, 39, 329, 19, 18],⟨areaIndex (4,7,8),true,(120697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[304, 38, 329, 40, 31, 42, 17],⟨areaIndex (5,7,8),true,(76743/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[303, 310, 32, 331, 16, 35, 322],⟨areaIndex (2,3,8),true,(248383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[304, 311, 33, 332, 16, 11],⟨areaIndex (2,4,8),true,(1373/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[305, 312, 34, 333, 8, 7],⟨areaIndex (2,5,8),false,(289251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[306, 313, 35, 334, 16, 22, 11],⟨areaIndex (2,8,9),true,(24891/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[307, 314, 36, 335, 41, 317, 40],⟨areaIndex (3,8,9),true,(139901/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(139901/1000000)⟩, ⟨areaIndex (2,8,9),true,(24891/100000)⟩, ⟨areaIndex (2,5,8),false,(289251/500000)⟩,
   ⟨areaIndex (2,4,8),true,(1373/8000)⟩, ⟨areaIndex (2,3,8),true,(248383/1000000)⟩, ⟨areaIndex (5,7,8),true,(76743/250000)⟩,
   ⟨areaIndex (4,7,8),true,(120697/1000000)⟩, ⟨areaIndex (4,5,7),true,(108767/200000)⟩, ⟨areaIndex (3,5,7),true,(392883/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(247951/1000000)⟩, ⟨areaIndex (2,4,5),false,(170129/200000)⟩, ⟨areaIndex (0,2,5),true,(51173/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[10, 7, 323, 34, 10],⟨areaIndex (2,5,7),false,(160581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 316, 49, 4, 12, 18],⟨areaIndex (0,5,8),true,(338573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[4, 7, 324, 325, 13, 21],⟨areaIndex (0,2,7),true,(168587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[5, 8, 325, 326, 314, 20, 339],⟨areaIndex (0,4,7),false,(30489/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 9, 326, 327, 331, 8],⟨areaIndex (2,3,7),true,(34349/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 10, 327, 328, 20, 8],⟨areaIndex (2,4,7),true,(148489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[8, 11, 328, 329, 19, 7],⟨areaIndex (2,7,9),true,(57523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[9, 12, 329, 330, 285, 324],⟨areaIndex (3,5,7),false,(237117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 13, 330, 331, 333, 49, 8],⟨areaIndex (3,7,9),true,(26861/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[11, 14, 331, 332, 19, 308],⟨areaIndex (4,5,7),false,(610537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,9, false⟩,[12, 15, 332, 333, 26, 33],⟨areaIndex (5,7,9),false,(85183/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[1, 16, 17, 326, 21, 10],⟨areaIndex (2,5,8),false,(72171/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(72171/125000)⟩, ⟨areaIndex (5,7,9),false,(85183/200000)⟩, ⟨areaIndex (4,5,7),false,(610537/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(26861/200000)⟩, ⟨areaIndex (3,5,7),false,(237117/500000)⟩, ⟨areaIndex (2,7,9),true,(57523/500000)⟩,
   ⟨areaIndex (2,4,7),true,(148489/1000000)⟩, ⟨areaIndex (2,3,7),true,(34349/250000)⟩, ⟨areaIndex (0,4,7),false,(30489/62500)⟩,
   ⟨areaIndex (0,2,7),true,(168587/1000000)⟩, ⟨areaIndex (0,5,8),true,(338573/1000000)⟩, ⟨areaIndex (2,5,7),false,(160581/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 55,[9, 42, 334],⟨areaIndex (0,2,8),true,(546513/1000000)⟩⟩, .regular ⟨.polynomial 24,[349, 11, 328],⟨areaIndex (0,4,5),true,(524573/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 337, 22],⟨areaIndex (2,3,5),true,(623279/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 338, 22],⟨areaIndex (2,4,5),true,(196331/250000)⟩⟩,
   .regular ⟨.polynomial 34,[339, 338, 21],⟨areaIndex (2,5,8),true,(123243/250000)⟩⟩, .regular ⟨.polynomial 34,[5, 340, 339],⟨areaIndex (5,7,8),false,(48921/125000)⟩⟩,
   .regular ⟨.polynomial 43,[341, 11, 40],⟨areaIndex (2,5,9),true,(14823/31250)⟩⟩, .regular ⟨.polynomial 35,[30, 341, 6, 342, 7],⟨areaIndex (0,2,7),true,(170457/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 1, 345, 4, 298],⟨areaIndex (2,4,9),true,(39911/200000)⟩⟩, .regular ⟨.polynomial 44,[344, 22, 2, 343, 9],⟨areaIndex (2,7,9),true,(116497/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 340, 347, 342, 31],⟨areaIndex (3,5,9),true,(338421/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 341, 2, 343, 37],⟨areaIndex (2,3,4),true,(79659/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(79659/500000)⟩, ⟨areaIndex (3,5,9),true,(338421/1000000)⟩, ⟨areaIndex (2,7,9),true,(116497/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(39911/200000)⟩, ⟨areaIndex (0,2,7),true,(170457/1000000)⟩, ⟨areaIndex (2,5,9),true,(14823/31250)⟩,
   ⟨areaIndex (5,7,8),false,(48921/125000)⟩, ⟨areaIndex (2,5,8),true,(123243/250000)⟩, ⟨areaIndex (2,4,5),true,(196331/250000)⟩,
   ⟨areaIndex (2,3,5),true,(623279/1000000)⟩, ⟨areaIndex (0,4,5),true,(524573/1000000)⟩, ⟨areaIndex (0,2,8),true,(546513/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 39,[8, 342, 3, 344, 33],⟨areaIndex (4,5,9),true,(259549/500000)⟩⟩, .regular ⟨.polynomial 58,[36, 32, 11, 348, 35],⟨areaIndex (0,5,7),true,(38451/100000)⟩⟩,
   .regular ⟨.polynomial 28,[37, 341, 12, 9, 36],⟨areaIndex (0,5,8),true,(359951/1000000)⟩⟩, .regular ⟨.polynomial 59,[38, 2, 13, 8, 37],⟨areaIndex (0,5,9),true,(60479/100000)⟩⟩,
   .regular ⟨.polynomial 66,[2, 19, 363, 36, 17],⟨areaIndex (0,3,7),true,(41407/200000)⟩⟩, .regular ⟨.polynomial 51,[352, 35, 351, 36, 11],⟨areaIndex (2,4,7),true,(157911/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[308, 26, 6, 4, 350, 10, 14],⟨areaIndex (0,3,7),false,(61861/200000)⟩⟩, .regular ⟨.polynomial 67,[7, 5, 351, 11, 15, 2, 309],⟨areaIndex (0,4,7),true,(37643/100000)⟩⟩,
   .regular ⟨.polynomial 68,[8, 367, 350, 12, 357, 0, 1],⟨areaIndex (2,4,9),true,(212337/1000000)⟩⟩, .regular ⟨.polynomial 69,[7, 0, 368, 17, 5, 3, 344],⟨areaIndex (5,7,9),true,(145071/500000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 353, 25, 349, 11, 40, 26],⟨areaIndex (4,8,9),true,(169367/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 1, 353, 358, 360, 42, 27],⟨areaIndex (2,4,9),true,(222359/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(222359/1000000)⟩, ⟨areaIndex (4,8,9),true,(169367/1000000)⟩, ⟨areaIndex (5,7,9),true,(145071/500000)⟩,
   ⟨areaIndex (2,4,9),true,(212337/1000000)⟩, ⟨areaIndex (0,4,7),true,(37643/100000)⟩, ⟨areaIndex (0,3,7),false,(61861/200000)⟩,
   ⟨areaIndex (2,4,7),true,(157911/1000000)⟩, ⟨areaIndex (0,3,7),true,(41407/200000)⟩, ⟨areaIndex (0,5,9),true,(60479/100000)⟩,
   ⟨areaIndex (0,5,8),true,(359951/1000000)⟩, ⟨areaIndex (0,5,7),true,(38451/100000)⟩, ⟨areaIndex (4,5,9),true,(259549/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 31,[354, 19, 0, 353, 361, 351, 45],⟨areaIndex (5,8,9),true,(18949/62500)⟩⟩, .regular ⟨.polynomial 15,[373, 10, 352],⟨areaIndex (0,4,5),true,(545951/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 361, 45],⟨areaIndex (2,4,5),true,(397373/500000)⟩⟩, .regular ⟨.polynomial 42,[354, 4, 2],⟨areaIndex (4,5,9),true,(565551/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16],⟨areaIndex (2,4,5),false,(420341/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[351, 19, 376, 21, 3, 2, 1],⟨areaIndex (4,5,7),true,(593059/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(593059/1000000)⟩, ⟨areaIndex (2,4,5),false,(420341/500000)⟩, ⟨areaIndex (4,5,9),true,(565551/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(397373/500000)⟩, ⟨areaIndex (0,4,5),true,(545951/1000000)⟩, ⟨areaIndex (5,8,9),true,(18949/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have he0 := hb29 (⟨areaIndex (2,4,5),false,(420341/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at he0
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he0
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
  have he1 := hb29 (⟨areaIndex (4,5,7),true,(593059/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at he1
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he1
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
  have he2 := hb29 (⟨areaIndex (2,5,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at he2
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he2
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
  have he3 := hb29 (⟨areaIndex (2,4,7),true,(157911/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at he3
  rw [← signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)] at he3
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he3
  linarith only [he0, he1, he2, he3]


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmpStage0
