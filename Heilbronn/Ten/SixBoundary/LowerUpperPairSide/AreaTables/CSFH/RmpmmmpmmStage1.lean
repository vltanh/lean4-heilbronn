module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((3787/31250),(735649/1000000)), ((3307/31250),(363259/1000000)), ((468719/1000000),(872713/1000000)), ((606149/1000000),(170243/200000)), ((35911/250000),(821639/1000000)), ((606119/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((194887/500000),(2149/2500)), ((166313/1000000),(122711/200000)), ((100143/500000),(661889/1000000)), ((699119/1000000),(907/1000)), ((178209/250000),(1)), ((121191/1000000),(269901/500000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(773746833/976562500)⟩, ⟨areaIndex (3,4,5),false,(393851/1000000)⟩, ⟨areaIndex (1,4,9),false,(44479627819/50000000000)⟩,
   ⟨areaIndex (1,4,5),false,(821639/1000000)⟩, ⟨areaIndex (1,3,9),false,(2549882579/3906250000)⟩, ⟨areaIndex (1,3,5),false,(6151593601/6250000000)⟩,
   ⟨areaIndex (1,2,3),false,(130557484027/200000000000)⟩, ⟨areaIndex (0,4,9),false,(219703748623/250000000000)⟩, ⟨areaIndex (0,3,9),false,(91253/125000)⟩,
   ⟨areaIndex (0,3,4),false,(40457684377/50000000000)⟩, ⟨areaIndex (0,2,9),false,(643851790007/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(6769716003/7812500000)⟩,
   ⟨areaIndex (0,1,9),false,(22341365221/31250000000)⟩, ⟨areaIndex (0,1,4),false,(35023289431/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(60613306157/100000000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(6437371029/50000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(473532949/781250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(28864997431/250000000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(1078155851/6250000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (773746833/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,5) true (393851/1000000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (44479627819/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (821639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (2549882579/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (6151593601/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (130557484027/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (219703748623/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (91253/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (40457684377/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (643851790007/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (6769716003/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (22341365221/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (35023289431/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (60613306157/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (6437371029/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (473532949/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (28864997431/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (1078155851/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 0 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 9 0 1 3 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 9 0 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,2,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,4,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,7,9)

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

def relation26 : Relation := .fan (0,4,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (0,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 5 8 0 3 4 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 1 2 3 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (4,5,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,4,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 4 0 3 5 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hbox hs,
   clause38_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[47, 44, 27],⟨areaIndex (0,2,4),true,(301459/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 42, 17],⟨areaIndex (0,4,7),false,(138563/200000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 46, 17],⟨areaIndex (0,8,9),false,(138563/200000)⟩⟩, .regular ⟨.polynomial 3,[54, 46, 52, 49, 16],⟨areaIndex (0,5,9),true,(104489/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 35, 41, 36, 10],⟨areaIndex (3,5,7),true,(34541/200000)⟩⟩, .regular ⟨.polynomial 5,[49, 21, 48, 22, 3],⟨areaIndex (4,8,9),true,(52821/500000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 30, 52, 44, 9],⟨areaIndex (0,3,5),true,(20037/200000)⟩⟩, .regular ⟨.polynomial 7,[45, 25, 42, 28, 8],⟨areaIndex (1,5,8),true,(43381/250000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 26, 37, 29, 9],⟨areaIndex (2,5,8),true,(104503/500000)⟩⟩, .regular ⟨.polynomial 9,[52, 23, 50, 3, 6],⟨areaIndex (4,7,9),true,(107339/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 31, 37, 3, 54, 42, 11],⟨areaIndex (0,2,8),true,(118983/500000)⟩⟩, .regular ⟨.polynomial 11,[56, 32, 28, 4, 55, 6, 12],⟨areaIndex (0,7,8),true,(130317/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(130317/1000000)⟩, ⟨areaIndex (0,2,8),true,(118983/500000)⟩, ⟨areaIndex (4,7,9),true,(107339/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(104503/500000)⟩, ⟨areaIndex (1,5,8),true,(43381/250000)⟩, ⟨areaIndex (0,3,5),true,(20037/200000)⟩,
   ⟨areaIndex (4,8,9),true,(52821/500000)⟩, ⟨areaIndex (3,5,7),true,(34541/200000)⟩, ⟨areaIndex (0,5,9),true,(104489/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(138563/200000)⟩, ⟨areaIndex (0,4,7),false,(138563/200000)⟩, ⟨areaIndex (0,2,4),true,(301459/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 2, 49, 55, 62, 34, 14],⟨areaIndex (0,3,7),true,(103089/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 7, 34, 56, 55, 35, 13],⟨areaIndex (0,3,8),true,(105733/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 58, 41],⟨areaIndex (0,2,4),true,(211983/500000)⟩⟩, .regular ⟨.polynomial 15,[1, 59, 38],⟨areaIndex (0,3,4),true,(291733/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 57, 35],⟨areaIndex (0,3,9),true,(289089/1000000)⟩⟩, .regular ⟨.polynomial 17,[61, 5, 34],⟨areaIndex (0,4,7),true,(316317/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 59, 8],⟨areaIndex (0,4,7),false,(169619/250000)⟩⟩, .regular ⟨.polynomial 19,[7, 60, 33],⟨areaIndex (0,8,9),true,(316317/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 11, 38],⟨areaIndex (2,4,5),true,(197503/500000)⟩⟩, .regular ⟨.polynomial 21,[49, 46, 11],⟨areaIndex (2,4,9),true,(293339/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1],⟨areaIndex (2,4,9),false,(302497/500000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,4,5),false,(706661/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(706661/1000000)⟩, ⟨areaIndex (2,4,9),false,(302497/500000)⟩, ⟨areaIndex (2,4,9),true,(293339/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(197503/500000)⟩, ⟨areaIndex (0,8,9),true,(316317/1000000)⟩, ⟨areaIndex (0,4,7),false,(169619/250000)⟩,
   ⟨areaIndex (0,4,7),true,(316317/1000000)⟩, ⟨areaIndex (0,3,9),true,(289089/1000000)⟩, ⟨areaIndex (0,3,4),true,(291733/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(211983/500000)⟩, ⟨areaIndex (0,3,8),true,(105733/1000000)⟩, ⟨areaIndex (0,3,7),true,(103089/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[64],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 24,[49],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(302497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[38, 54, 71, 16, 39, 66, 29],⟨areaIndex (1,8,9),false,(76539/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[36, 47, 69, 15, 81, 68, 67],⟨areaIndex (1,2,7),true,(23339/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[10, 46, 17, 73, 72, 19],⟨areaIndex (4,8,9),true,(109841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[37, 0, 10, 74, 37],⟨areaIndex (0,8,9),false,(337987/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[38, 1, 11, 75, 41, 8],⟨areaIndex (2,8,9),false,(561731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 46, 73, 20, 16, 55, 54],⟨areaIndex (3,4,7),true,(120341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[2, 47, 74, 21, 76, 3],⟨areaIndex (4,7,9),true,(110591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[40, 65, 71, 5, 26, 25, 55],⟨areaIndex (5,7,8),true,(60499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[39, 54, 69, 72, 86, 28, 31],⟨areaIndex (0,5,7),true,(4783/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(4783/50000)⟩, ⟨areaIndex (5,7,8),true,(60499/500000)⟩, ⟨areaIndex (4,7,9),true,(110591/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120341/1000000)⟩, ⟨areaIndex (2,8,9),false,(561731/1000000)⟩, ⟨areaIndex (0,8,9),false,(337987/500000)⟩,
   ⟨areaIndex (4,8,9),true,(109841/1000000)⟩, ⟨areaIndex (1,2,7),true,(23339/200000)⟩, ⟨areaIndex (1,8,9),false,(76539/100000)⟩,
   ⟨areaIndex (2,3,4),false,(302497/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[9, 3, 64, 67, 68, 15],⟨areaIndex (2,5,7),true,(30779/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 32, 0, 68, 90, 89, 88],⟨areaIndex (0,1,7),true,(10997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 56, 29, 65, 14],⟨areaIndex (2,5,8),false,(520661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[7, 53, 64, 65, 72, 62, 61],⟨areaIndex (3,4,7),true,(61897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[41, 58, 61, 63, 27, 22, 4],⟨areaIndex (0,7,8),true,(149517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[42, 59, 62, 64, 73, 20],⟨areaIndex (2,5,8),true,(118199/500000)⟩⟩,
   .regular ⟨.polynomial 26,[86, 1, 59],⟨areaIndex (0,4,7),true,(335517/1000000)⟩⟩, .regular ⟨.polynomial 1,[50, 84, 9],⟨areaIndex (0,4,7),false,(84403/125000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 85, 58],⟨areaIndex (0,8,9),true,(335517/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 82, 76],⟨areaIndex (1,2,3),true,(60539/200000)⟩⟩,
   .regular ⟨.polynomial 29,[77, 74, 6],⟨areaIndex (2,3,4),true,(154897/500000)⟩⟩, .regular ⟨.polynomial 30,[74, 5, 65],⟨areaIndex (2,4,5),true,(211199/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(211199/500000)⟩, ⟨areaIndex (2,3,4),true,(154897/500000)⟩, ⟨areaIndex (1,2,3),true,(60539/200000)⟩,
   ⟨areaIndex (0,8,9),true,(335517/1000000)⟩, ⟨areaIndex (0,4,7),false,(84403/125000)⟩, ⟨areaIndex (0,4,7),true,(335517/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(118199/500000)⟩, ⟨areaIndex (0,7,8),true,(149517/1000000)⟩, ⟨areaIndex (3,4,7),true,(61897/500000)⟩,
   ⟨areaIndex (2,5,8),false,(520661/1000000)⟩, ⟨areaIndex (0,1,7),true,(10997/100000)⟩, ⟨areaIndex (2,5,7),true,(30779/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[2, 0, 23, 1, 22],⟨areaIndex (1,2,4),true,(74303/250000)⟩⟩, .regular ⟨.polynomial 32,[3, 73, 87, 2, 23],⟨areaIndex (1,3,4),true,(75513/200000)⟩⟩,
   .regular ⟨.polynomial 5,[94, 16, 93, 67, 6],⟨areaIndex (4,8,9),true,(110817/1000000)⟩⟩, .regular ⟨.polynomial 33,[99, 72, 93, 83, 12],⟨areaIndex (0,3,5),true,(62439/500000)⟩⟩,
   .regular ⟨.polynomial 8,[84, 70, 4, 73, 53],⟨areaIndex (2,5,8),true,(121433/500000)⟩⟩, .regular ⟨.polynomial 9,[96, 67, 94, 2, 22],⟨areaIndex (4,7,9),true,(55363/500000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 75, 81, 2, 98, 86, 55],⟨areaIndex (0,2,8),true,(68181/250000)⟩⟩, .regular ⟨.polynomial 12,[107, 1, 92, 98, 17, 77, 57],⟨areaIndex (0,3,7),true,(1319/12500)⟩⟩,
   .regular ⟨.polynomial 34,[78, 98, 99, 77, 39, 74, 65],⟨areaIndex (5,8,9),true,(773/6250)⟩⟩, .regular ⟨.polynomial 35,[11, 22, 95, 83, 32, 77, 31],⟨areaIndex (1,7,8),true,(164967/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 102, 85],⟨areaIndex (0,2,4),true,(114681/250000)⟩⟩, .regular ⟨.polynomial 16,[3, 100, 78],⟨areaIndex (0,3,9),true,(911/3125)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(911/3125)⟩, ⟨areaIndex (0,2,4),true,(114681/250000)⟩, ⟨areaIndex (1,7,8),true,(164967/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(773/6250)⟩, ⟨areaIndex (0,3,7),true,(1319/12500)⟩, ⟨areaIndex (0,2,8),true,(68181/250000)⟩,
   ⟨areaIndex (4,7,9),true,(55363/500000)⟩, ⟨areaIndex (2,5,8),true,(121433/500000)⟩, ⟨areaIndex (0,3,5),true,(62439/500000)⟩,
   ⟨areaIndex (4,8,9),true,(110817/1000000)⟩, ⟨areaIndex (1,3,4),true,(75513/200000)⟩, ⟨areaIndex (1,2,4),true,(74303/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[67, 101, 6],⟨areaIndex (0,4,7),false,(675089/1000000)⟩⟩, .regular ⟨.polynomial 20,[88, 8, 79],⟨areaIndex (2,4,5),true,(214433/500000)⟩⟩,
   .regular ⟨.polynomial 36,[80, 11, 5],⟨areaIndex (4,5,9),true,(327497/1000000)⟩⟩, .regular ⟨.polynomial 37,[13],⟨areaIndex (0,1,4),false,(124487/200000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,9),false,(285567/500000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(672503/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(60539/200000)⟩⟩, .regular ⟨.polynomial 25,[20],⟨areaIndex (2,4,5),false,(345103/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,4),false,(285567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[77, 88, 110, 13, 122, 23, 108],⟨areaIndex (1,2,7),true,(119713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[9, 87, 29, 114, 113, 16],⟨areaIndex (4,8,9),true,(55429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[78, 0, 26, 115, 78],⟨areaIndex (0,8,9),false,(674957/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(674957/1000000)⟩, ⟨areaIndex (4,8,9),true,(55429/500000)⟩, ⟨areaIndex (1,2,7),true,(119713/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(285567/500000)⟩, ⟨areaIndex (2,4,5),false,(345103/500000)⟩, ⟨areaIndex (1,2,5),true,(60539/200000)⟩,
   ⟨areaIndex (2,5,9),false,(672503/1000000)⟩, ⟨areaIndex (2,4,9),false,(285567/500000)⟩, ⟨areaIndex (0,1,4),false,(124487/200000)⟩,
   ⟨areaIndex (4,5,9),true,(327497/1000000)⟩, ⟨areaIndex (2,4,5),true,(214433/500000)⟩, ⟨areaIndex (0,4,7),false,(675089/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 86, 113, 31, 115, 1],⟨areaIndex (4,7,9),true,(55449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[77, 92, 107, 110, 124, 21, 69],⟨areaIndex (0,5,7),true,(49589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[46, 88, 108, 16, 24, 97, 96],⟨areaIndex (3,4,7),true,(15947/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 0, 103, 106, 107, 13],⟨areaIndex (2,5,7),true,(42133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 71, 0, 107, 129, 128, 127],⟨areaIndex (0,1,7),true,(3487/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 95, 24, 104, 9],⟨areaIndex (2,5,8),false,(252103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 96, 25, 105, 13, 12],⟨areaIndex (2,8,9),false,(27311/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 93, 104, 105, 32, 102, 101],⟨areaIndex (3,4,7),true,(129911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[81, 98, 101, 103, 24, 37, 6],⟨areaIndex (0,7,8),true,(78241/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[82, 99, 102, 104, 35, 32, 14],⟨areaIndex (1,2,8),true,(299801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[83, 100, 103, 105, 114, 20],⟨areaIndex (2,5,8),true,(122197/500000)⟩⟩, .regular ⟨.polynomial 26,[127, 2, 100],⟨areaIndex (0,4,7),true,(171241/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(171241/500000)⟩, ⟨areaIndex (2,5,8),true,(122197/500000)⟩, ⟨areaIndex (1,2,8),true,(299801/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(78241/500000)⟩, ⟨areaIndex (3,4,7),true,(129911/1000000)⟩, ⟨areaIndex (2,8,9),false,(27311/50000)⟩,
   ⟨areaIndex (2,5,8),false,(252103/500000)⟩, ⟨areaIndex (0,1,7),true,(3487/31250)⟩, ⟨areaIndex (2,5,7),true,(42133/250000)⟩,
   ⟨areaIndex (3,4,7),true,(15947/125000)⟩, ⟨areaIndex (0,5,7),true,(49589/500000)⟩, ⟨areaIndex (4,7,9),true,(55449/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 1,[91, 125, 11],⟨areaIndex (0,4,7),false,(674917/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 126, 99],⟨areaIndex (0,8,9),true,(171241/500000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 123, 117],⟨areaIndex (1,2,3),true,(305713/1000000)⟩⟩, .regular ⟨.polynomial 29,[118, 115, 7],⟨areaIndex (2,3,4),true,(315911/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[115, 5, 106],⟨areaIndex (2,4,5),true,(215197/500000)⟩⟩, .regular ⟨.polynomial 3,[140, 132, 138, 135, 25],⟨areaIndex (0,5,9),true,(29397/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 1, 23, 2, 64],⟨areaIndex (1,2,4),true,(3939/12500)⟩⟩, .regular ⟨.polynomial 32,[4, 115, 129, 3, 65],⟨areaIndex (1,3,4),true,(3071/8000)⟩⟩,
   .regular ⟨.polynomial 5,[136, 19, 135, 109, 7],⟨areaIndex (4,8,9),true,(11091/100000)⟩⟩, .regular ⟨.polynomial 39,[144, 125, 41, 26, 98],⟨areaIndex (0,2,5),true,(23919/250000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 115, 136, 126, 16],⟨areaIndex (0,3,5),true,(129447/1000000)⟩⟩, .regular ⟨.polynomial 8,[127, 113, 6, 116, 96],⟨areaIndex (2,5,8),true,(48951/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(48951/200000)⟩, ⟨areaIndex (0,3,5),true,(129447/1000000)⟩, ⟨areaIndex (0,2,5),true,(23919/250000)⟩,
   ⟨areaIndex (4,8,9),true,(11091/100000)⟩, ⟨areaIndex (1,3,4),true,(3071/8000)⟩, ⟨areaIndex (1,2,4),true,(3939/12500)⟩,
   ⟨areaIndex (0,5,9),true,(29397/250000)⟩, ⟨areaIndex (2,4,5),true,(215197/500000)⟩, ⟨areaIndex (2,3,4),true,(315911/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(305713/1000000)⟩, ⟨areaIndex (0,8,9),true,(171241/500000)⟩, ⟨areaIndex (0,4,7),false,(674917/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 9,[139, 110, 137, 3, 24],⟨areaIndex (4,7,9),true,(22181/200000)⟩⟩, .regular ⟨.polynomial 10,[38, 118, 124, 2, 141, 129, 98],⟨areaIndex (0,2,8),true,(28201/100000)⟩⟩,
   .regular ⟨.polynomial 12,[150, 1, 135, 141, 21, 120, 100],⟨areaIndex (0,3,7),true,(105723/1000000)⟩⟩, .regular ⟨.polynomial 34,[121, 141, 142, 120, 39, 117, 108],⟨areaIndex (5,8,9),true,(123959/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 144, 127],⟨areaIndex (0,2,4),true,(46801/100000)⟩⟩, .regular ⟨.polynomial 16,[2, 142, 120],⟨areaIndex (0,3,9),true,(291723/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[109, 143, 5],⟨areaIndex (0,4,7),false,(67491/100000)⟩⟩, .regular ⟨.polynomial 20,[130, 7, 121],⟨areaIndex (2,4,5),true,(86151/200000)⟩⟩,
   .regular ⟨.polynomial 36,[122, 11, 4],⟨areaIndex (4,5,9),true,(327869/1000000)⟩⟩, .regular ⟨.polynomial 37,[13],⟨areaIndex (0,1,4),false,(4929/8000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,9),false,(113849/200000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(672131/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(672131/1000000)⟩, ⟨areaIndex (2,4,9),false,(113849/200000)⟩, ⟨areaIndex (0,1,4),false,(4929/8000)⟩,
   ⟨areaIndex (4,5,9),true,(327869/1000000)⟩, ⟨areaIndex (2,4,5),true,(86151/200000)⟩, ⟨areaIndex (0,4,7),false,(67491/100000)⟩,
   ⟨areaIndex (0,3,9),true,(291723/1000000)⟩, ⟨areaIndex (0,2,4),true,(46801/100000)⟩, ⟨areaIndex (5,8,9),true,(123959/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(105723/1000000)⟩, ⟨areaIndex (0,2,8),true,(28201/100000)⟩, ⟨areaIndex (4,7,9),true,(22181/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(305713/1000000)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (2,4,5),false,(684089/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,4),false,(113849/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[8, 128, 30, 155, 154, 14],⟨areaIndex (4,8,9),true,(1733/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[119, 0, 26, 156, 119],⟨areaIndex (0,8,9),false,(674903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 127, 154, 32, 166, 31, 152],⟨areaIndex (1,2,7),true,(15187/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 128, 155, 33, 157, 2],⟨areaIndex (4,7,9),true,(55457/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[119, 134, 149, 152, 166, 20, 25],⟨areaIndex (0,5,7),true,(20339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 36, 144, 147, 148, 12],⟨areaIndex (2,5,7),true,(847/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[91, 112, 0, 148, 170, 169, 168],⟨areaIndex (0,1,7),true,(111679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 136, 22, 145, 8],⟨areaIndex (2,5,8),false,(498089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[9, 137, 23, 146, 12, 11],⟨areaIndex (2,8,9),false,(271973/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(271973/500000)⟩, ⟨areaIndex (2,5,8),false,(498089/1000000)⟩, ⟨areaIndex (0,1,7),true,(111679/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(847/5000)⟩, ⟨areaIndex (0,5,7),true,(20339/200000)⟩, ⟨areaIndex (4,7,9),true,(55457/500000)⟩,
   ⟨areaIndex (1,2,7),true,(15187/125000)⟩, ⟨areaIndex (0,8,9),false,(674903/1000000)⟩, ⟨areaIndex (4,8,9),true,(1733/15625)⟩,
   ⟨areaIndex (2,3,4),false,(113849/200000)⟩, ⟨areaIndex (2,4,5),false,(684089/1000000)⟩, ⟨areaIndex (1,2,5),true,(305713/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 134, 145, 146, 32, 143, 142],⟨areaIndex (3,4,7),true,(131111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[122, 139, 142, 144, 22, 37, 5],⟨areaIndex (0,7,8),true,(159503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[123, 140, 143, 145, 35, 31, 13],⟨areaIndex (1,2,8),true,(153967/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[124, 141, 144, 146, 155, 19],⟨areaIndex (2,5,8),true,(6121/25000)⟩⟩,
   .regular ⟨.polynomial 26,[168, 2, 141],⟨areaIndex (0,4,7),true,(345503/1000000)⟩⟩, .regular ⟨.polynomial 1,[132, 166, 10],⟨areaIndex (0,4,7),false,(674901/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 163, 157],⟨areaIndex (1,2,3),true,(38437/125000)⟩⟩, .regular ⟨.polynomial 29,[158, 155, 6],⟨areaIndex (2,3,4),true,(317111/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[155, 4, 146],⟨areaIndex (2,4,5),true,(10771/25000)⟩⟩, .regular ⟨.polynomial 3,[180, 172, 178, 175, 23],⟨areaIndex (0,5,9),true,(14849/125000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 1, 21, 2, 104],⟨areaIndex (1,2,4),true,(159103/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 155, 169, 3, 105],⟨areaIndex (1,3,4),true,(192787/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(192787/500000)⟩, ⟨areaIndex (1,2,4),true,(159103/500000)⟩, ⟨areaIndex (0,5,9),true,(14849/125000)⟩,
   ⟨areaIndex (2,4,5),true,(10771/25000)⟩, ⟨areaIndex (2,3,4),true,(317111/1000000)⟩, ⟨areaIndex (1,2,3),true,(38437/125000)⟩,
   ⟨areaIndex (0,4,7),false,(674901/1000000)⟩, ⟨areaIndex (0,4,7),true,(345503/1000000)⟩, ⟨areaIndex (2,5,8),true,(6121/25000)⟩,
   ⟨areaIndex (1,2,8),true,(153967/500000)⟩, ⟨areaIndex (0,7,8),true,(159503/1000000)⟩, ⟨areaIndex (3,4,7),true,(131111/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[176, 17, 175, 149, 6],⟨areaIndex (4,8,9),true,(22183/200000)⟩⟩, .regular ⟨.polynomial 39,[184, 165, 38, 24, 138],⟨areaIndex (0,2,5),true,(48739/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 155, 176, 166, 15],⟨areaIndex (0,3,5),true,(131373/1000000)⟩⟩, .regular ⟨.polynomial 8,[167, 153, 6, 156, 136],⟨areaIndex (2,5,8),true,(12243/50000)⟩⟩,
   .regular ⟨.polynomial 9,[179, 150, 177, 3, 23],⟨areaIndex (4,7,9),true,(22183/200000)⟩⟩, .regular ⟨.polynomial 10,[36, 158, 164, 2, 181, 169, 138],⟨areaIndex (0,2,8),true,(142329/500000)⟩⟩,
   .regular ⟨.polynomial 12,[190, 1, 175, 181, 20, 160, 140],⟨areaIndex (0,3,7),true,(21147/200000)⟩⟩, .regular ⟨.polynomial 34,[161, 181, 182, 160, 37, 157, 148],⟨areaIndex (5,8,9),true,(61991/500000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 184, 167],⟨areaIndex (0,2,4),true,(235329/500000)⟩⟩, .regular ⟨.polynomial 16,[2, 182, 160],⟨areaIndex (0,3,9),true,(58347/200000)⟩⟩,
   .regular ⟨.polynomial 40,[186, 149, 9],⟨areaIndex (0,8,9),false,(6749/10000)⟩⟩, .regular ⟨.polynomial 20,[170, 7, 161],⟨areaIndex (2,4,5),true,(21543/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(21543/50000)⟩, ⟨areaIndex (0,8,9),false,(6749/10000)⟩, ⟨areaIndex (0,3,9),true,(58347/200000)⟩,
   ⟨areaIndex (0,2,4),true,(235329/500000)⟩, ⟨areaIndex (5,8,9),true,(61991/500000)⟩, ⟨areaIndex (0,3,7),true,(21147/200000)⟩,
   ⟨areaIndex (0,2,8),true,(142329/500000)⟩, ⟨areaIndex (4,7,9),true,(22183/200000)⟩, ⟨areaIndex (2,5,8),true,(12243/50000)⟩,
   ⟨areaIndex (0,3,5),true,(131373/1000000)⟩, ⟨areaIndex (0,2,5),true,(48739/500000)⟩, ⟨areaIndex (4,8,9),true,(22183/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 36,[162, 11, 4],⟨areaIndex (4,5,9),true,(327897/1000000)⟩⟩, .regular ⟨.polynomial 37,[13],⟨areaIndex (0,1,4),false,(307213/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,9),false,(28457/50000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(672103/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21],⟨areaIndex (1,2,5),true,(38437/125000)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (2,4,5),false,(682889/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,4),false,(28457/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 165, 192, 29, 204, 28, 190],⟨areaIndex (1,2,7),true,(122617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[156, 171, 186, 189, 203, 17, 22],⟨areaIndex (0,5,7),true,(102141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 32, 181, 184, 185, 9],⟨areaIndex (2,5,7),true,(169449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[128, 149, 0, 185, 207, 206, 205],⟨areaIndex (0,1,7),true,(22337/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 173, 19, 182, 5],⟨areaIndex (2,5,8),false,(496889/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(496889/1000000)⟩, ⟨areaIndex (0,1,7),true,(22337/200000)⟩, ⟨areaIndex (2,5,7),true,(169449/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(102141/1000000)⟩, ⟨areaIndex (1,2,7),true,(122617/1000000)⟩, ⟨areaIndex (2,3,4),false,(28457/50000)⟩,
   ⟨areaIndex (2,4,5),false,(682889/1000000)⟩, ⟨areaIndex (1,2,5),true,(38437/125000)⟩, ⟨areaIndex (2,5,9),false,(672103/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(28457/50000)⟩, ⟨areaIndex (0,1,4),false,(307213/500000)⟩, ⟨areaIndex (4,5,9),true,(327897/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[6, 174, 20, 183, 9, 8],⟨areaIndex (2,8,9),false,(543653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 171, 182, 183, 29, 180, 179],⟨areaIndex (3,4,7),true,(131337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[159, 176, 179, 181, 19, 33, 5],⟨areaIndex (0,7,8),true,(80227/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[160, 177, 180, 182, 32, 28, 10],⟨areaIndex (1,2,8),true,(38753/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[161, 178, 181, 183, 192, 16],⟨areaIndex (2,5,8),true,(48973/200000)⟩⟩, .regular ⟨.polynomial 26,[205, 2, 178],⟨areaIndex (0,4,7),true,(173227/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 199, 193],⟨areaIndex (1,2,3),true,(308617/1000000)⟩⟩, .regular ⟨.polynomial 29,[194, 191, 5],⟨areaIndex (2,3,4),true,(317337/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[191, 3, 182],⟨areaIndex (2,4,5),true,(86173/200000)⟩⟩, .regular ⟨.polynomial 3,[216, 208, 214, 211, 19],⟨areaIndex (0,5,9),true,(1489/12500)⟩⟩,
   .regular ⟨.polynomial 31,[3, 1, 17, 2, 140],⟨areaIndex (1,2,4),true,(319767/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 191, 205, 3, 141],⟨areaIndex (1,3,4),true,(193099/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(193099/500000)⟩, ⟨areaIndex (1,2,4),true,(319767/1000000)⟩, ⟨areaIndex (0,5,9),true,(1489/12500)⟩,
   ⟨areaIndex (2,4,5),true,(86173/200000)⟩, ⟨areaIndex (2,3,4),true,(317337/1000000)⟩, ⟨areaIndex (1,2,3),true,(308617/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(173227/500000)⟩, ⟨areaIndex (2,5,8),true,(48973/200000)⟩, ⟨areaIndex (1,2,8),true,(38753/125000)⟩,
   ⟨areaIndex (0,7,8),true,(80227/500000)⟩, ⟨areaIndex (3,4,7),true,(131337/1000000)⟩, ⟨areaIndex (2,8,9),false,(543653/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[219, 200, 33, 19, 173],⟨areaIndex (0,2,5),true,(19663/200000)⟩⟩, .regular ⟨.polynomial 33,[0, 190, 211, 201, 13],⟨areaIndex (0,3,5),true,(131847/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[202, 188, 5, 191, 171],⟨areaIndex (2,5,8),true,(122433/500000)⟩⟩, .regular ⟨.polynomial 10,[30, 192, 198, 1, 215, 203, 172],⟨areaIndex (0,2,8),true,(57079/200000)⟩⟩,
   .regular ⟨.polynomial 12,[224, 35, 209, 215, 17, 194, 174],⟨areaIndex (0,3,7),true,(13217/125000)⟩⟩, .regular ⟨.polynomial 34,[195, 215, 216, 194, 31, 191, 182],⟨areaIndex (5,8,9),true,(7749/62500)⟩⟩,
   .regular ⟨.polynomial 14,[2, 218, 201],⟨areaIndex (0,2,4),true,(94279/200000)⟩⟩, .regular ⟨.polynomial 20,[202, 4, 193],⟨areaIndex (2,4,5),true,(215433/500000)⟩⟩,
   .regular ⟨.polynomial 36,[194, 43, 2],⟨areaIndex (4,5,9),true,(327899/1000000)⟩⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (0,1,4),false,(306901/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,4,9),false,(284567/500000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (2,5,9),false,(672101/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(672101/1000000)⟩, ⟨areaIndex (2,4,9),false,(284567/500000)⟩, ⟨areaIndex (0,1,4),false,(306901/500000)⟩,
   ⟨areaIndex (4,5,9),true,(327899/1000000)⟩, ⟨areaIndex (2,4,5),true,(215433/500000)⟩, ⟨areaIndex (0,2,4),true,(94279/200000)⟩,
   ⟨areaIndex (5,8,9),true,(7749/62500)⟩, ⟨areaIndex (0,3,7),true,(13217/125000)⟩, ⟨areaIndex (0,2,8),true,(57079/200000)⟩,
   ⟨areaIndex (2,5,8),true,(122433/500000)⟩, ⟨areaIndex (0,3,5),true,(131847/1000000)⟩, ⟨areaIndex (0,2,5),true,(19663/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[17],⟨areaIndex (1,2,5),true,(308617/1000000)⟩⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (2,4,5),false,(682663/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,4),false,(284567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[40, 197, 224, 24, 236, 23, 222],⟨areaIndex (1,2,7),true,(24581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[188, 203, 218, 221, 235, 14, 18],⟨areaIndex (0,5,7),true,(20451/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[2, 27, 213, 216, 159, 209],⟨areaIndex (3,5,7),false,(439779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 204, 15, 213, 4],⟨areaIndex (2,5,8),false,(496663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[5, 205, 16, 214, 8, 7],⟨areaIndex (2,8,9),false,(543607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 202, 213, 214, 24, 211, 210],⟨areaIndex (3,4,7),true,(131379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[190, 207, 210, 212, 16, 27, 4],⟨areaIndex (0,7,8),true,(160739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[191, 208, 211, 213, 27, 23, 9],⟨areaIndex (1,2,8),true,(311249/1000000)⟩⟩, .regular ⟨.polynomial 26,[235, 1, 208],⟨areaIndex (0,4,7),true,(346739/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(346739/1000000)⟩, ⟨areaIndex (1,2,8),true,(311249/1000000)⟩, ⟨areaIndex (0,7,8),true,(160739/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(131379/1000000)⟩, ⟨areaIndex (2,8,9),false,(543607/1000000)⟩, ⟨areaIndex (2,5,8),false,(496663/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(439779/1000000)⟩, ⟨areaIndex (0,5,7),true,(20451/200000)⟩, ⟨areaIndex (1,2,7),true,(24581/200000)⟩,
   ⟨areaIndex (2,3,4),false,(284567/500000)⟩, ⟨areaIndex (2,4,5),false,(682663/1000000)⟩, ⟨areaIndex (1,2,5),true,(308617/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[8, 229, 223],⟨areaIndex (1,2,3),true,(61781/200000)⟩⟩, .regular ⟨.polynomial 29,[224, 221, 4],⟨areaIndex (2,3,4),true,(317379/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[245, 237, 243, 240, 16],⟨areaIndex (0,5,9),true,(59621/500000)⟩⟩, .regular ⟨.polynomial 31,[2, 19, 14, 1, 169],⟨areaIndex (1,2,4),true,(320451/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 220, 234, 2, 170],⟨areaIndex (1,3,4),true,(77269/200000)⟩⟩, .regular ⟨.polynomial 39,[248, 229, 27, 16, 202],⟨areaIndex (0,2,5),true,(98613/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 219, 240, 230, 11],⟨areaIndex (0,3,5),true,(131963/1000000)⟩⟩, .regular ⟨.polynomial 10,[24, 220, 226, 0, 243, 231, 200],⟨areaIndex (0,2,8),true,(285597/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 244, 227],⟨areaIndex (0,2,4),true,(471597/1000000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (0,1,4),false,(122731/200000)⟩⟩,
   .regular ⟨.polynomial 23,[9],⟨areaIndex (1,2,5),true,(61781/200000)⟩⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (2,4,5),false,(682621/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(682621/1000000)⟩, ⟨areaIndex (1,2,5),true,(61781/200000)⟩, ⟨areaIndex (0,1,4),false,(122731/200000)⟩,
   ⟨areaIndex (0,2,4),true,(471597/1000000)⟩, ⟨areaIndex (0,2,8),true,(285597/1000000)⟩, ⟨areaIndex (0,3,5),true,(131963/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(98613/1000000)⟩, ⟨areaIndex (1,3,4),true,(77269/200000)⟩, ⟨areaIndex (1,2,4),true,(320451/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(59621/500000)⟩, ⟨areaIndex (2,3,4),true,(317379/1000000)⟩, ⟨areaIndex (1,2,3),true,(61781/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[61, 218, 245, 14, 257, 13, 243],⟨areaIndex (1,2,7),true,(61537/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[209, 224, 239, 242, 256, 6, 10],⟨areaIndex (0,5,7),true,(102289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[2, 224, 35, 233, 2],⟨areaIndex (2,5,8),false,(496621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[3, 225, 36, 234, 28, 27],⟨areaIndex (2,8,9),false,(543599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 222, 233, 234, 14, 231, 230],⟨areaIndex (3,4,7),true,(131387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[210, 227, 230, 232, 36, 17, 3],⟨areaIndex (0,7,8),true,(20103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[211, 228, 231, 233, 17, 14, 7],⟨areaIndex (1,2,8),true,(311631/1000000)⟩⟩, .regular ⟨.polynomial 26,[255, 1, 228],⟨areaIndex (0,4,7),true,(43353/125000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 249, 243],⟨areaIndex (1,2,3),true,(154537/500000)⟩⟩, .regular ⟨.polynomial 29,[244, 241, 4],⟨areaIndex (2,3,4),true,(317387/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[265, 257, 263, 260, 12],⟨areaIndex (0,5,9),true,(11927/100000)⟩⟩, .regular ⟨.polynomial 32,[2, 239, 253, 1, 189],⟨areaIndex (1,3,4),true,(386417/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(386417/1000000)⟩, ⟨areaIndex (0,5,9),true,(11927/100000)⟩, ⟨areaIndex (2,3,4),true,(317387/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(154537/500000)⟩, ⟨areaIndex (0,4,7),true,(43353/125000)⟩, ⟨areaIndex (1,2,8),true,(311631/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(20103/125000)⟩, ⟨areaIndex (3,4,7),true,(131387/1000000)⟩, ⟨areaIndex (2,8,9),false,(543599/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(496621/1000000)⟩, ⟨areaIndex (0,5,7),true,(102289/1000000)⟩, ⟨areaIndex (1,2,7),true,(61537/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[267, 248, 17, 13, 221],⟨areaIndex (0,2,5),true,(1542/15625)⟩⟩, .regular ⟨.polynomial 33,[0, 238, 259, 249, 10],⟨areaIndex (0,3,5),true,(32997/250000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 239, 245, 0, 262, 250, 219],⟨areaIndex (0,2,8),true,(5713/20000)⟩⟩, .regular ⟨.polynomial 14,[0, 263, 246],⟨areaIndex (0,2,4),true,(9433/20000)⟩⟩,
   .regular ⟨.polynomial 37,[4],⟨areaIndex (0,1,4),false,(613583/1000000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (1,2,5),true,(154537/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(682613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[80, 237, 264, 13, 276, 12, 262],⟨areaIndex (1,2,7),true,(61563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[228, 243, 258, 261, 275, 6, 9],⟨areaIndex (0,5,7),true,(102297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[2, 243, 54, 252, 2],⟨areaIndex (2,5,8),false,(496613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[3, 244, 55, 253, 47, 46],⟨areaIndex (2,8,9),false,(543597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 241, 252, 253, 13, 250, 249],⟨areaIndex (3,4,7),true,(32847/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(32847/250000)⟩, ⟨areaIndex (2,8,9),false,(543597/1000000)⟩, ⟨areaIndex (2,5,8),false,(496613/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(102297/1000000)⟩, ⟨areaIndex (1,2,7),true,(61563/500000)⟩, ⟨areaIndex (2,4,5),false,(682613/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(154537/500000)⟩, ⟨areaIndex (0,1,4),false,(613583/1000000)⟩, ⟨areaIndex (0,2,4),true,(9433/20000)⟩,
   ⟨areaIndex (0,2,8),true,(5713/20000)⟩, ⟨areaIndex (0,3,5),true,(32997/250000)⟩, ⟨areaIndex (0,2,5),true,(1542/15625)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[229, 246, 249, 251, 55, 16, 3],⟨areaIndex (0,7,8),true,(160849/1000000)⟩⟩, .regular ⟨.polynomial 26,[273, 0, 246],⟨areaIndex (0,4,7),true,(346849/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 267, 261],⟨areaIndex (1,2,3),true,(154563/500000)⟩⟩, .regular ⟨.polynomial 29,[262, 259, 3],⟨areaIndex (2,3,4),true,(79347/250000)⟩⟩,
   .regular ⟨.polynomial 3,[283, 275, 281, 278, 11],⟨areaIndex (0,5,9),true,(29821/250000)⟩⟩, .regular ⟨.polynomial 31,[2, 57, 11, 1, 207],⟨areaIndex (1,2,4),true,(80197/250000)⟩⟩,
   .regular ⟨.polynomial 39,[285, 266, 16, 12, 239],⟨areaIndex (0,2,5),true,(49359/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 256, 277, 267, 9],⟨areaIndex (0,3,5),true,(32999/250000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 257, 263, 0, 280, 268, 237],⟨areaIndex (0,2,8),true,(57133/200000)⟩⟩, .regular ⟨.polynomial 14,[0, 281, 264],⟨areaIndex (0,2,4),true,(94333/200000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (1,2,5),true,(154563/500000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(170653/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(170653/250000)⟩, ⟨areaIndex (1,2,5),true,(154563/500000)⟩, ⟨areaIndex (0,2,4),true,(94333/200000)⟩,
   ⟨areaIndex (0,2,8),true,(57133/200000)⟩, ⟨areaIndex (0,3,5),true,(32999/250000)⟩, ⟨areaIndex (0,2,5),true,(49359/500000)⟩,
   ⟨areaIndex (1,2,4),true,(80197/250000)⟩, ⟨areaIndex (0,5,9),true,(29821/250000)⟩, ⟨areaIndex (2,3,4),true,(79347/250000)⟩,
   ⟨areaIndex (1,2,3),true,(154563/500000)⟩, ⟨areaIndex (0,4,7),true,(346849/1000000)⟩, ⟨areaIndex (0,7,8),true,(160849/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[244, 259, 274, 277, 291, 4, 7],⟨areaIndex (0,5,7),true,(1023/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[1, 259, 70, 268, 1],⟨areaIndex (2,5,8),false,(124153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[243, 260, 263, 265, 69, 12, 1],⟨areaIndex (0,7,8),true,(20107/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[244, 261, 264, 266, 12, 9, 4],⟨areaIndex (1,2,8),true,(311879/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[295, 276, 8, 5, 249],⟨areaIndex (0,2,5),true,(12341/125000)⟩⟩, .regular ⟨.polynomial 33,[0, 266, 287, 277, 3],⟨areaIndex (0,3,5),true,(65999/500000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 273, 267, 8, 288, 14, 6],⟨areaIndex (0,3,8),true,(25097/200000)⟩⟩, .regular ⟨.polynomial 15,[0, 291, 270],⟨areaIndex (0,3,4),true,(62297/200000)⟩⟩,
   .regular ⟨.polynomial 42,[0],⟨areaIndex (0,1,3),false,(137703/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[106, 263, 290, 6, 302, 5, 288],⟨areaIndex (1,2,7),true,(123161/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 287, 281],⟨areaIndex (1,2,3),true,(309161/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(309161/1000000)⟩, ⟨areaIndex (1,2,7),true,(123161/1000000)⟩, ⟨areaIndex (0,1,3),false,(137703/200000)⟩,
   ⟨areaIndex (0,3,4),true,(62297/200000)⟩, ⟨areaIndex (0,3,8),true,(25097/200000)⟩, ⟨areaIndex (0,3,5),true,(65999/500000)⟩,
   ⟨areaIndex (0,2,5),true,(12341/125000)⟩, ⟨areaIndex (1,2,8),true,(311879/1000000)⟩, ⟨areaIndex (0,7,8),true,(20107/125000)⟩,
   ⟨areaIndex (2,5,8),false,(124153/250000)⟩, ⟨areaIndex (0,5,7),true,(1023/10000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(137703/200000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (1,2,3),true,(309161/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (2,3,4),true,(79347/250000)⟩, ⟨areaIndex (2,3,4),false,(284567/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),false,(439779/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmmStage1
