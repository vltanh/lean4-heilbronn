module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((12061/100000),(752021/1000000)), ((21151/200000),(373807/1000000)), ((442937/1000000),(875441/1000000)), ((303051/500000),(432777/500000)), ((141737/1000000),(53503/62500)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((192473/500000),(875157/1000000)), ((41559/250000),(640719/1000000)), ((12013/62500),(337661/500000)), ((699061/1000000),(907/1000)), ((71/100),(1)), ((6031/50000),(689753/1000000))]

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
  [⟨areaIndex (4,5,9),false,(50593737323/62500000000)⟩, ⟨areaIndex (3,4,5),false,(196949/500000)⟩, ⟨areaIndex (1,5,8),false,(133097357/200000000)⟩,
   ⟨areaIndex (1,4,9),false,(22247621279/25000000000)⟩, ⟨areaIndex (1,3,9),false,(66615350483/100000000000)⟩, ⟨areaIndex (1,3,5),false,(98578166327/100000000000)⟩,
   ⟨areaIndex (1,2,3),false,(166551199011/250000000000)⟩, ⟨areaIndex (0,4,9),false,(87938858263/100000000000)⟩, ⟨areaIndex (0,3,9),false,(372467/500000)⟩,
   ⟨areaIndex (0,3,4),false,(202644455099/250000000000)⟩, ⟨areaIndex (0,2,4),false,(87310201027/100000000000)⟩, ⟨areaIndex (0,1,9),false,(37271792383/50000000000)⟩,
   ⟨areaIndex (0,1,4),false,(736462359061/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606079160417/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(63781143451/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(121213067191/200000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(6136318563/62500000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(8597660323/50000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (50593737323/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,5) true (196949/500000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (133097357/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (22247621279/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (66615350483/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (98578166327/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (166551199011/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (87938858263/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (372467/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (202644455099/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (87310201027/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (37271792383/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (736462359061/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606079160417/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (63781143451/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121213067191/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (6136318563/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (8597660323/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation6 : Relation := .plucker ⟨5,0,1,3,8⟩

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

def relation14 : Relation := .six 5 8 0 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,7,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,4,7) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (0,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,3,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 8 1 2 3 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[47, 43, 26],⟨areaIndex (0,2,4),true,(284181/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 41, 16],⟨areaIndex (0,4,7),false,(693389/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 45, 16],⟨areaIndex (0,8,9),false,(693389/1000000)⟩⟩, .regular ⟨.polynomial 3,[54, 45, 52, 48, 15],⟨areaIndex (0,5,9),true,(99381/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 34, 40, 35, 10],⟨areaIndex (3,5,7),true,(169211/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 20, 47, 21, 3],⟨areaIndex (4,8,9),true,(21111/200000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 26, 47, 43, 8],⟨areaIndex (0,3,5),true,(24423/250000)⟩⟩, .regular ⟨.polynomial 7,[44, 24, 41, 27, 8],⟨areaIndex (1,5,8),true,(17321/100000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 25, 36, 28, 9],⟨areaIndex (2,5,8),true,(26121/125000)⟩⟩, .regular ⟨.polynomial 9,[51, 22, 49, 3, 6],⟨areaIndex (4,7,9),true,(107239/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 30, 36, 3, 53, 41, 11],⟨areaIndex (0,2,8),true,(233257/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 31, 27, 4, 54, 6, 12],⟨areaIndex (0,7,8),true,(16111/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(16111/125000)⟩, ⟨areaIndex (0,2,8),true,(233257/1000000)⟩, ⟨areaIndex (4,7,9),true,(107239/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(26121/125000)⟩, ⟨areaIndex (1,5,8),true,(17321/100000)⟩, ⟨areaIndex (0,3,5),true,(24423/250000)⟩,
   ⟨areaIndex (4,8,9),true,(21111/200000)⟩, ⟨areaIndex (3,5,7),true,(169211/1000000)⟩, ⟨areaIndex (0,5,9),true,(99381/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(693389/1000000)⟩, ⟨areaIndex (0,4,7),false,(693389/1000000)⟩, ⟨areaIndex (0,2,4),true,(284181/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 2, 48, 54, 62, 33, 15],⟨areaIndex (0,3,7),true,(102967/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 7, 33, 55, 54, 34, 13],⟨areaIndex (0,3,8),true,(103153/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 55, 56, 34, 60, 31, 23],⟨areaIndex (5,8,9),true,(24461/200000)⟩⟩, .regular ⟨.polynomial 15,[4, 58, 41],⟨areaIndex (0,2,4),true,(419257/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 59, 38],⟨areaIndex (0,3,4),true,(289153/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 57, 35],⟨areaIndex (0,3,9),true,(288967/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 6, 34],⟨areaIndex (0,4,7),true,(39361/125000)⟩⟩, .regular ⟨.polynomial 19,[26, 59, 9],⟨areaIndex (0,4,7),false,(13583/20000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 60, 33],⟨areaIndex (0,8,9),true,(39361/125000)⟩⟩, .regular ⟨.polynomial 21,[47, 12, 38],⟨areaIndex (2,4,5),true,(49371/125000)⟩⟩,
   .regular ⟨.polynomial 22,[49, 46, 12],⟨areaIndex (2,4,9),true,(293239/1000000)⟩⟩, .regular ⟨.polynomial 23,[40, 17, 8],⟨areaIndex (4,5,9),true,(16043/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(16043/50000)⟩, ⟨areaIndex (2,4,9),true,(293239/1000000)⟩, ⟨areaIndex (2,4,5),true,(49371/125000)⟩,
   ⟨areaIndex (0,8,9),true,(39361/125000)⟩, ⟨areaIndex (0,4,7),false,(13583/20000)⟩, ⟨areaIndex (0,4,7),true,(39361/125000)⟩,
   ⟨areaIndex (0,3,9),true,(288967/1000000)⟩, ⟨areaIndex (0,3,4),true,(289153/1000000)⟩, ⟨areaIndex (0,2,4),true,(419257/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(24461/200000)⟩, ⟨areaIndex (0,3,8),true,(103153/1000000)⟩, ⟨areaIndex (0,3,7),true,(102967/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,9),false,(75629/125000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,5),false,(706761/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,5,9),false,(33957/50000)⟩⟩, .regular ⟨.polynomial 26,[66],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 27,[51],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (2,3,4),false,(75629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[40, 56, 73, 19, 41, 68, 33],⟨areaIndex (1,8,9),false,(769821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[39, 49, 71, 18, 84, 70, 69],⟨areaIndex (1,2,7),true,(5811/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[12, 48, 20, 75, 74, 22],⟨areaIndex (4,8,9),true,(54859/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[40, 0, 12, 76, 40],⟨areaIndex (0,8,9),false,(676671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[0, 47, 74, 22, 17, 56, 55],⟨areaIndex (3,4,7),true,(59979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 48, 75, 23, 77, 2],⟨areaIndex (4,7,9),true,(110461/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(110461/1000000)⟩, ⟨areaIndex (3,4,7),true,(59979/500000)⟩, ⟨areaIndex (0,8,9),false,(676671/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(54859/500000)⟩, ⟨areaIndex (1,2,7),true,(5811/50000)⟩, ⟨areaIndex (1,8,9),false,(769821/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(75629/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),false,(33957/50000)⟩, ⟨areaIndex (2,4,5),false,(706761/1000000)⟩, ⟨areaIndex (2,4,9),false,(75629/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,5,8, true⟩,[42, 66, 72, 4, 28, 27, 56],⟨areaIndex (5,7,8),true,(24077/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[41, 55, 70, 73, 88, 30, 33],⟨areaIndex (0,5,7),true,(18909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 3, 65, 68, 69, 16],⟨areaIndex (2,5,7),true,(153871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 34, 0, 69, 92, 91, 90],⟨areaIndex (0,1,7),true,(109849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 57, 31, 66, 14],⟨areaIndex (2,5,8),false,(520761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[15, 58, 32, 67, 16, 14],⟨areaIndex (2,8,9),false,(70983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 55, 66, 67, 74, 64, 63],⟨areaIndex (3,4,7),true,(123461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[44, 60, 63, 65, 30, 24, 5],⟨areaIndex (0,7,8),true,(37139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[45, 61, 64, 66, 75, 22],⟨areaIndex (2,5,8),true,(59087/250000)⟩⟩, .regular ⟨.polynomial 29,[88, 1, 61],⟨areaIndex (0,4,7),true,(83639/250000)⟩⟩,
   .regular ⟨.polynomial 1,[53, 86, 10],⟨areaIndex (0,4,7),false,(84491/125000)⟩⟩, .regular ⟨.polynomial 30,[3, 87, 60],⟨areaIndex (0,8,9),true,(83639/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(83639/250000)⟩, ⟨areaIndex (0,4,7),false,(84491/125000)⟩, ⟨areaIndex (0,4,7),true,(83639/250000)⟩,
   ⟨areaIndex (2,5,8),true,(59087/250000)⟩, ⟨areaIndex (0,7,8),true,(37139/250000)⟩, ⟨areaIndex (3,4,7),true,(123461/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(70983/125000)⟩, ⟨areaIndex (2,5,8),false,(520761/1000000)⟩, ⟨areaIndex (0,1,7),true,(109849/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(153871/1000000)⟩, ⟨areaIndex (0,5,7),true,(18909/200000)⟩, ⟨areaIndex (5,7,8),true,(24077/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[16, 84, 78],⟨areaIndex (1,2,3),true,(15111/50000)⟩⟩, .regular ⟨.polynomial 32,[79, 76, 6],⟨areaIndex (2,3,4),true,(309461/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[76, 5, 67],⟨areaIndex (2,4,5),true,(105587/250000)⟩⟩, .regular ⟨.polynomial 34,[2, 0, 23, 1, 22],⟨areaIndex (1,2,4),true,(18549/62500)⟩⟩,
   .regular ⟨.polynomial 35,[3, 75, 89, 2, 23],⟨areaIndex (1,3,4),true,(377077/1000000)⟩⟩, .regular ⟨.polynomial 5,[96, 17, 95, 69, 6],⟨areaIndex (4,8,9),true,(27671/250000)⟩⟩,
   .regular ⟨.polynomial 36,[102, 74, 95, 85, 13],⟨areaIndex (0,3,5),true,(31211/250000)⟩⟩, .regular ⟨.polynomial 8,[86, 72, 4, 75, 56],⟨areaIndex (2,5,8),true,(242813/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[98, 69, 96, 2, 22],⟨areaIndex (4,7,9),true,(110593/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 77, 83, 2, 100, 88, 58],⟨areaIndex (0,2,8),true,(271559/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[110, 1, 94, 100, 18, 79, 61],⟨areaIndex (0,3,7),true,(3293/31250)⟩⟩, .regular ⟨.polynomial 14,[80, 100, 101, 79, 41, 76, 68],⟨areaIndex (5,8,9),true,(15431/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(15431/125000)⟩, ⟨areaIndex (0,3,7),true,(3293/31250)⟩, ⟨areaIndex (0,2,8),true,(271559/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(110593/1000000)⟩, ⟨areaIndex (2,5,8),true,(242813/1000000)⟩, ⟨areaIndex (0,3,5),true,(31211/250000)⟩,
   ⟨areaIndex (4,8,9),true,(27671/250000)⟩, ⟨areaIndex (1,3,4),true,(377077/1000000)⟩, ⟨areaIndex (1,2,4),true,(18549/62500)⟩,
   ⟨areaIndex (2,4,5),true,(105587/250000)⟩, ⟨areaIndex (2,3,4),true,(309461/1000000)⟩, ⟨areaIndex (1,2,3),true,(15111/50000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[11, 23, 97, 85, 32, 79, 31],⟨areaIndex (1,7,8),true,(164623/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 104, 87],⟨areaIndex (0,2,4),true,(457559/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 102, 80],⟨areaIndex (0,3,9),true,(18211/62500)⟩⟩, .regular ⟨.polynomial 19,[70, 103, 6],⟨areaIndex (0,4,7),false,(168949/250000)⟩⟩,
   .regular ⟨.polynomial 21,[90, 8, 81],⟨areaIndex (2,4,5),true,(428813/1000000)⟩⟩, .regular ⟨.polynomial 23,[82, 11, 5],⟨areaIndex (4,5,9),true,(81783/250000)⟩⟩,
   .regular ⟨.polynomial 38,[13],⟨areaIndex (0,1,4),false,(622923/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,9),false,(571187/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,5,9),false,(168217/250000)⟩⟩, .regular ⟨.polynomial 26,[20],⟨areaIndex (1,2,5),true,(15111/50000)⟩⟩,
   .regular ⟨.polynomial 28,[20],⟨areaIndex (2,4,5),false,(690539/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(571187/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(571187/1000000)⟩, ⟨areaIndex (2,4,5),false,(690539/1000000)⟩, ⟨areaIndex (1,2,5),true,(15111/50000)⟩,
   ⟨areaIndex (2,5,9),false,(168217/250000)⟩, ⟨areaIndex (2,4,9),false,(571187/1000000)⟩, ⟨areaIndex (0,1,4),false,(622923/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(81783/250000)⟩, ⟨areaIndex (2,4,5),true,(428813/1000000)⟩, ⟨areaIndex (0,4,7),false,(168949/250000)⟩,
   ⟨areaIndex (0,3,9),true,(18211/62500)⟩, ⟨areaIndex (0,2,4),true,(457559/1000000)⟩, ⟨areaIndex (1,7,8),true,(164623/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[80, 90, 112, 13, 125, 23, 110],⟨areaIndex (1,2,7),true,(119119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[9, 89, 29, 116, 115, 16],⟨areaIndex (4,8,9),true,(27681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[81, 0, 26, 117, 81],⟨areaIndex (0,8,9),false,(135133/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[0, 88, 115, 31, 117, 1],⟨areaIndex (4,7,9),true,(110763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[82, 106, 112, 3, 127, 124, 21],⟨areaIndex (0,5,7),true,(98693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[46, 90, 110, 16, 24, 99, 98],⟨areaIndex (3,4,7),true,(63659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 0, 105, 108, 109, 13],⟨areaIndex (2,5,7),true,(168499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[50, 74, 0, 109, 132, 131, 130],⟨areaIndex (0,1,7),true,(111451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[9, 97, 24, 106, 9],⟨areaIndex (2,5,8),false,(504539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 98, 25, 107, 13, 12],⟨areaIndex (2,8,9),false,(273247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 95, 106, 107, 32, 104, 103],⟨areaIndex (3,4,7),true,(32459/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[84, 100, 103, 105, 24, 37, 6],⟨areaIndex (0,7,8),true,(77979/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(77979/500000)⟩, ⟨areaIndex (3,4,7),true,(32459/250000)⟩, ⟨areaIndex (2,8,9),false,(273247/500000)⟩,
   ⟨areaIndex (2,5,8),false,(504539/1000000)⟩, ⟨areaIndex (0,1,7),true,(111451/1000000)⟩, ⟨areaIndex (2,5,7),true,(168499/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(63659/500000)⟩, ⟨areaIndex (0,5,7),true,(98693/1000000)⟩, ⟨areaIndex (4,7,9),true,(110763/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(135133/200000)⟩, ⟨areaIndex (4,8,9),true,(27681/250000)⟩, ⟨areaIndex (1,2,7),true,(119119/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[85, 101, 104, 106, 35, 32, 14],⟨areaIndex (1,2,8),true,(5987/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[86, 102, 105, 107, 116, 20],⟨areaIndex (2,5,8),true,(244339/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[129, 2, 102],⟨areaIndex (0,4,7),true,(170979/500000)⟩⟩, .regular ⟨.polynomial 1,[94, 127, 11],⟨areaIndex (0,4,7),false,(337813/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 128, 101],⟨areaIndex (0,8,9),true,(170979/500000)⟩⟩, .regular ⟨.polynomial 31,[16, 125, 119],⟨areaIndex (1,2,3),true,(305119/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[120, 117, 7],⟨areaIndex (2,3,4),true,(78959/250000)⟩⟩, .regular ⟨.polynomial 33,[117, 5, 108],⟨areaIndex (2,4,5),true,(430339/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[143, 134, 141, 137, 25],⟨areaIndex (0,5,9),true,(14687/125000)⟩⟩, .regular ⟨.polynomial 34,[3, 1, 23, 2, 64],⟨areaIndex (1,2,4),true,(157251/500000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 117, 131, 3, 65],⟨areaIndex (1,3,4),true,(191779/500000)⟩⟩, .regular ⟨.polynomial 5,[138, 19, 137, 111, 7],⟨areaIndex (4,8,9),true,(4431/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(4431/40000)⟩, ⟨areaIndex (1,3,4),true,(191779/500000)⟩, ⟨areaIndex (1,2,4),true,(157251/500000)⟩,
   ⟨areaIndex (0,5,9),true,(14687/125000)⟩, ⟨areaIndex (2,4,5),true,(430339/1000000)⟩, ⟨areaIndex (2,3,4),true,(78959/250000)⟩,
   ⟨areaIndex (1,2,3),true,(305119/1000000)⟩, ⟨areaIndex (0,8,9),true,(170979/500000)⟩, ⟨areaIndex (0,4,7),false,(337813/500000)⟩,
   ⟨areaIndex (0,4,7),true,(170979/500000)⟩, ⟨areaIndex (2,5,8),true,(244339/1000000)⟩, ⟨areaIndex (1,2,8),true,(5987/20000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[147, 127, 41, 26, 101],⟨areaIndex (0,2,5),true,(23863/250000)⟩⟩, .regular ⟨.polynomial 36,[0, 117, 138, 128, 16],⟨areaIndex (0,3,5),true,(12931/100000)⟩⟩,
   .regular ⟨.polynomial 8,[129, 115, 6, 118, 99],⟨areaIndex (2,5,8),true,(2447/10000)⟩⟩, .regular ⟨.polynomial 9,[141, 112, 139, 3, 24],⟨areaIndex (4,7,9),true,(11077/100000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 120, 126, 2, 143, 131, 101],⟨areaIndex (0,2,8),true,(281657/1000000)⟩⟩, .regular ⟨.polynomial 12,[153, 1, 137, 143, 21, 122, 104],⟨areaIndex (0,3,7),true,(105577/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[123, 143, 144, 122, 39, 119, 111],⟨areaIndex (5,8,9),true,(4949/40000)⟩⟩, .regular ⟨.polynomial 15,[2, 146, 129],⟨areaIndex (0,2,4),true,(467657/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 144, 122],⟨areaIndex (0,3,9),true,(291577/1000000)⟩⟩, .regular ⟨.polynomial 19,[112, 145, 5],⟨areaIndex (0,4,7),false,(675619/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[132, 7, 123],⟨areaIndex (2,4,5),true,(4307/10000)⟩⟩, .regular ⟨.polynomial 23,[124, 11, 4],⟨areaIndex (4,5,9),true,(131/400)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(131/400)⟩, ⟨areaIndex (2,4,5),true,(4307/10000)⟩, ⟨areaIndex (0,4,7),false,(675619/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(291577/1000000)⟩, ⟨areaIndex (0,2,4),true,(467657/1000000)⟩, ⟨areaIndex (5,8,9),true,(4949/40000)⟩,
   ⟨areaIndex (0,3,7),true,(105577/1000000)⟩, ⟨areaIndex (0,2,8),true,(281657/1000000)⟩, ⟨areaIndex (4,7,9),true,(11077/100000)⟩,
   ⟨areaIndex (2,5,8),true,(2447/10000)⟩, ⟨areaIndex (0,3,5),true,(12931/100000)⟩, ⟨areaIndex (0,2,5),true,(23863/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[13],⟨areaIndex (0,1,4),false,(308221/500000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,9),false,(5693/10000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,5,9),false,(269/400)⟩⟩, .regular ⟨.polynomial 26,[21],⟨areaIndex (1,2,5),true,(305119/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21],⟨areaIndex (2,4,5),false,(171041/250000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(5693/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[8, 130, 30, 157, 156, 14],⟨areaIndex (4,8,9),true,(110777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[122, 0, 26, 158, 122],⟨areaIndex (0,8,9),false,(168903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 129, 156, 32, 169, 31, 154],⟨areaIndex (1,2,7),true,(30351/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[1, 130, 157, 33, 159, 2],⟨areaIndex (4,7,9),true,(110779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[122, 136, 151, 154, 169, 20, 25],⟨areaIndex (0,5,7),true,(6343/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[5, 36, 146, 149, 150, 12],⟨areaIndex (2,5,7),true,(84683/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(84683/500000)⟩, ⟨areaIndex (0,5,7),true,(6343/62500)⟩, ⟨areaIndex (4,7,9),true,(110779/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(30351/250000)⟩, ⟨areaIndex (0,8,9),false,(168903/250000)⟩, ⟨areaIndex (4,8,9),true,(110777/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(5693/10000)⟩, ⟨areaIndex (2,4,5),false,(171041/250000)⟩, ⟨areaIndex (1,2,5),true,(305119/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(269/400)⟩, ⟨areaIndex (2,4,9),false,(5693/10000)⟩, ⟨areaIndex (0,1,4),false,(308221/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[91, 115, 0, 150, 173, 172, 171],⟨areaIndex (0,1,7),true,(55773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[8, 138, 22, 147, 8],⟨areaIndex (2,5,8),false,(124541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[9, 139, 23, 148, 12, 11],⟨areaIndex (2,8,9),false,(21767/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 136, 147, 148, 32, 145, 144],⟨areaIndex (3,4,7),true,(65541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[125, 141, 144, 146, 22, 37, 5],⟨areaIndex (0,7,8),true,(39807/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[126, 142, 145, 147, 35, 31, 13],⟨areaIndex (1,2,8),true,(153667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[127, 143, 146, 148, 157, 19],⟨areaIndex (2,5,8),true,(48957/200000)⟩⟩, .regular ⟨.polynomial 29,[170, 2, 143],⟨areaIndex (0,4,7),true,(86307/250000)⟩⟩,
   .regular ⟨.polynomial 1,[135, 168, 10],⟨areaIndex (0,4,7),false,(67561/100000)⟩⟩, .regular ⟨.polynomial 31,[12, 165, 159],⟨areaIndex (1,2,3),true,(76851/250000)⟩⟩,
   .regular ⟨.polynomial 32,[160, 157, 6],⟨areaIndex (2,3,4),true,(158541/500000)⟩⟩, .regular ⟨.polynomial 33,[157, 4, 148],⟨areaIndex (2,4,5),true,(86157/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(86157/200000)⟩, ⟨areaIndex (2,3,4),true,(158541/500000)⟩, ⟨areaIndex (1,2,3),true,(76851/250000)⟩,
   ⟨areaIndex (0,4,7),false,(67561/100000)⟩, ⟨areaIndex (0,4,7),true,(86307/250000)⟩, ⟨areaIndex (2,5,8),true,(48957/200000)⟩,
   ⟨areaIndex (1,2,8),true,(153667/500000)⟩, ⟨areaIndex (0,7,8),true,(39807/250000)⟩, ⟨areaIndex (3,4,7),true,(65541/500000)⟩,
   ⟨areaIndex (2,8,9),false,(21767/40000)⟩, ⟨areaIndex (2,5,8),false,(124541/250000)⟩, ⟨areaIndex (0,1,7),true,(55773/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[183, 174, 181, 177, 23],⟨areaIndex (0,5,9),true,(118731/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 1, 21, 2, 104],⟨areaIndex (1,2,4),true,(158927/500000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 157, 171, 3, 105],⟨areaIndex (1,3,4),true,(385489/1000000)⟩⟩, .regular ⟨.polynomial 5,[178, 17, 177, 151, 6],⟨areaIndex (4,8,9),true,(5539/50000)⟩⟩,
   .regular ⟨.polynomial 39,[187, 167, 38, 24, 141],⟨areaIndex (0,2,5),true,(48601/500000)⟩⟩, .regular ⟨.polynomial 36,[0, 157, 178, 168, 15],⟨areaIndex (0,3,5),true,(32823/250000)⟩⟩,
   .regular ⟨.polynomial 8,[169, 155, 6, 158, 139],⟨areaIndex (2,5,8),true,(48961/200000)⟩⟩, .regular ⟨.polynomial 9,[181, 152, 179, 3, 23],⟨areaIndex (4,7,9),true,(5539/50000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 160, 166, 2, 183, 171, 141],⟨areaIndex (0,2,8),true,(284509/1000000)⟩⟩, .regular ⟨.polynomial 12,[193, 1, 177, 183, 20, 162, 144],⟨areaIndex (0,3,7),true,(105589/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[163, 183, 184, 162, 37, 159, 151],⟨areaIndex (5,8,9),true,(30937/250000)⟩⟩, .regular ⟨.polynomial 15,[2, 186, 169],⟨areaIndex (0,2,4),true,(470509/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(470509/1000000)⟩, ⟨areaIndex (5,8,9),true,(30937/250000)⟩, ⟨areaIndex (0,3,7),true,(105589/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(284509/1000000)⟩, ⟨areaIndex (4,7,9),true,(5539/50000)⟩, ⟨areaIndex (2,5,8),true,(48961/200000)⟩,
   ⟨areaIndex (0,3,5),true,(32823/250000)⟩, ⟨areaIndex (0,2,5),true,(48601/500000)⟩, ⟨areaIndex (4,8,9),true,(5539/50000)⟩,
   ⟨areaIndex (1,3,4),true,(385489/1000000)⟩, ⟨areaIndex (1,2,4),true,(158927/500000)⟩, ⟨areaIndex (0,5,9),true,(118731/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[2, 184, 162],⟨areaIndex (0,3,9),true,(291589/1000000)⟩⟩, .regular ⟨.polynomial 40,[188, 152, 9],⟨areaIndex (0,8,9),false,(675609/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[172, 7, 163],⟨areaIndex (2,4,5),true,(86161/200000)⟩⟩, .regular ⟨.polynomial 23,[164, 11, 4],⟨areaIndex (4,5,9),true,(40941/125000)⟩⟩,
   .regular ⟨.polynomial 38,[13],⟨areaIndex (0,1,4),false,(614511/1000000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,9),false,(113839/200000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (2,5,9),false,(84059/125000)⟩⟩, .regular ⟨.polynomial 26,[21],⟨areaIndex (1,2,5),true,(76851/250000)⟩⟩,
   .regular ⟨.polynomial 28,[21],⟨areaIndex (2,4,5),false,(341459/500000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(113839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 167, 194, 29, 207, 28, 192],⟨areaIndex (1,2,7),true,(122503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[159, 173, 188, 191, 206, 17, 22],⟨areaIndex (0,5,7),true,(50969/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(50969/500000)⟩, ⟨areaIndex (1,2,7),true,(122503/1000000)⟩, ⟨areaIndex (2,3,4),false,(113839/200000)⟩,
   ⟨areaIndex (2,4,5),false,(341459/500000)⟩, ⟨areaIndex (1,2,5),true,(76851/250000)⟩, ⟨areaIndex (2,5,9),false,(84059/125000)⟩,
   ⟨areaIndex (2,4,9),false,(113839/200000)⟩, ⟨areaIndex (0,1,4),false,(614511/1000000)⟩, ⟨areaIndex (4,5,9),true,(40941/125000)⟩,
   ⟨areaIndex (2,4,5),true,(86161/200000)⟩, ⟨areaIndex (0,8,9),false,(675609/1000000)⟩, ⟨areaIndex (0,3,9),true,(291589/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 32, 183, 186, 187, 9],⟨areaIndex (2,5,7),true,(33883/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[128, 152, 0, 187, 210, 209, 208],⟨areaIndex (0,1,7),true,(111551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[5, 175, 19, 184, 5],⟨areaIndex (2,5,8),false,(248459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[6, 176, 20, 185, 9, 8],⟨areaIndex (2,8,9),false,(543873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 173, 184, 185, 29, 182, 181],⟨areaIndex (3,4,7),true,(131317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[162, 178, 181, 183, 19, 33, 5],⟨areaIndex (0,7,8),true,(160241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[163, 179, 182, 184, 32, 28, 10],⟨areaIndex (1,2,8),true,(309871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[164, 180, 183, 185, 194, 16],⟨areaIndex (2,5,8),true,(24481/100000)⟩⟩,
   .regular ⟨.polynomial 29,[207, 2, 180],⟨areaIndex (0,4,7),true,(346241/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 201, 195],⟨areaIndex (1,2,3),true,(308503/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[196, 193, 5],⟨areaIndex (2,3,4),true,(317317/1000000)⟩⟩, .regular ⟨.polynomial 33,[193, 3, 184],⟨areaIndex (2,4,5),true,(43081/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(43081/100000)⟩, ⟨areaIndex (2,3,4),true,(317317/1000000)⟩, ⟨areaIndex (1,2,3),true,(308503/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(346241/1000000)⟩, ⟨areaIndex (2,5,8),true,(24481/100000)⟩, ⟨areaIndex (1,2,8),true,(309871/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(160241/1000000)⟩, ⟨areaIndex (3,4,7),true,(131317/1000000)⟩, ⟨areaIndex (2,8,9),false,(543873/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(248459/500000)⟩, ⟨areaIndex (0,1,7),true,(111551/1000000)⟩, ⟨areaIndex (2,5,7),true,(33883/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 3,[219, 210, 217, 213, 19],⟨areaIndex (0,5,9),true,(1861/15625)⟩⟩, .regular ⟨.polynomial 34,[3, 1, 17, 2, 140],⟨areaIndex (1,2,4),true,(159813/500000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 193, 207, 3, 141],⟨areaIndex (1,3,4),true,(6033/15625)⟩⟩, .regular ⟨.polynomial 39,[222, 202, 33, 19, 176],⟨areaIndex (0,2,5),true,(2453/25000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 192, 213, 203, 13],⟨areaIndex (0,3,5),true,(131793/1000000)⟩⟩, .regular ⟨.polynomial 8,[204, 190, 5, 193, 174],⟨areaIndex (2,5,8),true,(244811/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 194, 200, 1, 217, 205, 175],⟨areaIndex (0,2,8),true,(2853/10000)⟩⟩, .regular ⟨.polynomial 12,[227, 35, 211, 217, 17, 196, 178],⟨areaIndex (0,3,7),true,(10559/100000)⟩⟩,
   .regular ⟨.polynomial 14,[197, 217, 218, 196, 31, 193, 185],⟨areaIndex (5,8,9),true,(123749/1000000)⟩⟩, .regular ⟨.polynomial 15,[2, 220, 203],⟨areaIndex (0,2,4),true,(4713/10000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 218, 196],⟨areaIndex (0,3,9),true,(29159/100000)⟩⟩, .regular ⟨.polynomial 21,[205, 5, 196],⟨areaIndex (2,4,5),true,(430811/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(430811/1000000)⟩, ⟨areaIndex (0,3,9),true,(29159/100000)⟩, ⟨areaIndex (0,2,4),true,(4713/10000)⟩,
   ⟨areaIndex (5,8,9),true,(123749/1000000)⟩, ⟨areaIndex (0,3,7),true,(10559/100000)⟩, ⟨areaIndex (0,2,8),true,(2853/10000)⟩,
   ⟨areaIndex (2,5,8),true,(244811/1000000)⟩, ⟨areaIndex (0,3,5),true,(131793/1000000)⟩, ⟨areaIndex (0,2,5),true,(2453/25000)⟩,
   ⟨areaIndex (1,3,4),true,(6033/15625)⟩, ⟨areaIndex (1,2,4),true,(159813/500000)⟩, ⟨areaIndex (0,5,9),true,(1861/15625)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[197, 44, 3],⟨areaIndex (4,5,9),true,(327529/1000000)⟩⟩, .regular ⟨.polynomial 38,[10],⟨areaIndex (0,1,4),false,(9592/15625)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (2,4,9),false,(569189/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (2,5,9),false,(672471/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18],⟨areaIndex (1,2,5),true,(308503/1000000)⟩⟩, .regular ⟨.polynomial 28,[18],⟨areaIndex (2,4,5),false,(682683/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,3,4),false,(569189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 200, 227, 25, 240, 24, 225],⟨areaIndex (1,2,7),true,(122853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[192, 206, 221, 224, 239, 15, 19],⟨areaIndex (0,5,7),true,(5103/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[2, 28, 216, 219, 160, 212],⟨areaIndex (3,5,7),false,(219903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 207, 16, 216, 4],⟨areaIndex (2,5,8),false,(496683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[5, 208, 17, 217, 8, 7],⟨areaIndex (2,8,9),false,(271913/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(271913/500000)⟩, ⟨areaIndex (2,5,8),false,(496683/1000000)⟩, ⟨areaIndex (3,5,7),false,(219903/500000)⟩,
   ⟨areaIndex (0,5,7),true,(5103/50000)⟩, ⟨areaIndex (1,2,7),true,(122853/1000000)⟩, ⟨areaIndex (2,3,4),false,(569189/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(682683/1000000)⟩, ⟨areaIndex (1,2,5),true,(308503/1000000)⟩, ⟨areaIndex (2,5,9),false,(672471/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(569189/1000000)⟩, ⟨areaIndex (0,1,4),false,(9592/15625)⟩, ⟨areaIndex (4,5,9),true,(327529/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 205, 216, 217, 25, 214, 213],⟨areaIndex (3,4,7),true,(821/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[194, 210, 213, 215, 17, 28, 4],⟨areaIndex (0,7,8),true,(5017/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[195, 211, 214, 216, 28, 24, 9],⟨areaIndex (1,2,8),true,(311129/1000000)⟩⟩, .regular ⟨.polynomial 29,[238, 1, 211],⟨areaIndex (0,4,7),true,(21659/62500)⟩⟩,
   .regular ⟨.polynomial 31,[8, 232, 226],⟨areaIndex (1,2,3),true,(308853/1000000)⟩⟩, .regular ⟨.polynomial 32,[227, 224, 4],⟨areaIndex (2,3,4),true,(3967/12500)⟩⟩,
   .regular ⟨.polynomial 3,[249, 240, 247, 243, 16],⟨areaIndex (0,5,9),true,(4769/40000)⟩⟩, .regular ⟨.polynomial 34,[2, 19, 14, 1, 170],⟨areaIndex (1,2,4),true,(160169/500000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 223, 237, 2, 171],⟨areaIndex (1,3,4),true,(96571/250000)⟩⟩, .regular ⟨.polynomial 39,[252, 232, 28, 16, 206],⟨areaIndex (0,2,5),true,(98423/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 222, 243, 233, 11],⟨areaIndex (0,3,5),true,(16489/125000)⟩⟩, .regular ⟨.polynomial 10,[25, 223, 229, 0, 246, 234, 204],⟨areaIndex (0,2,8),true,(57103/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(57103/200000)⟩, ⟨areaIndex (0,3,5),true,(16489/125000)⟩, ⟨areaIndex (0,2,5),true,(98423/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(96571/250000)⟩, ⟨areaIndex (1,2,4),true,(160169/500000)⟩, ⟨areaIndex (0,5,9),true,(4769/40000)⟩,
   ⟨areaIndex (2,3,4),true,(3967/12500)⟩, ⟨areaIndex (1,2,3),true,(308853/1000000)⟩, ⟨areaIndex (0,4,7),true,(21659/62500)⟩,
   ⟨areaIndex (1,2,8),true,(311129/1000000)⟩, ⟨areaIndex (0,7,8),true,(5017/31250)⟩, ⟨areaIndex (3,4,7),true,(821/6250)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[0, 247, 230],⟨areaIndex (0,2,4),true,(94303/200000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (0,1,4),false,(153429/250000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (1,2,5),true,(308853/1000000)⟩⟩, .regular ⟨.polynomial 28,[9],⟨areaIndex (2,4,5),false,(8533/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[62, 221, 248, 14, 261, 13, 246],⟨areaIndex (1,2,7),true,(61513/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[213, 227, 242, 245, 260, 6, 10],⟨areaIndex (0,5,7),true,(102093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[2, 227, 36, 236, 2],⟨areaIndex (2,5,8),false,(1552/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[3, 228, 37, 237, 28, 27],⟨areaIndex (2,8,9),false,(543817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 225, 236, 237, 14, 234, 233],⟨areaIndex (3,4,7),true,(16421/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[214, 230, 233, 235, 37, 17, 3],⟨areaIndex (0,7,8),true,(160633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[215, 231, 234, 236, 17, 14, 7],⟨areaIndex (1,2,8),true,(77891/250000)⟩⟩, .regular ⟨.polynomial 29,[258, 1, 231],⟨areaIndex (0,4,7),true,(346633/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(346633/1000000)⟩, ⟨areaIndex (1,2,8),true,(77891/250000)⟩, ⟨areaIndex (0,7,8),true,(160633/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(16421/125000)⟩, ⟨areaIndex (2,8,9),false,(543817/1000000)⟩, ⟨areaIndex (2,5,8),false,(1552/3125)⟩,
   ⟨areaIndex (0,5,7),true,(102093/1000000)⟩, ⟨areaIndex (1,2,7),true,(61513/500000)⟩, ⟨areaIndex (2,4,5),false,(8533/12500)⟩,
   ⟨areaIndex (1,2,5),true,(308853/1000000)⟩, ⟨areaIndex (0,1,4),false,(153429/250000)⟩, ⟨areaIndex (0,2,4),true,(94303/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[7, 252, 246],⟨areaIndex (1,2,3),true,(154513/500000)⟩⟩, .regular ⟨.polynomial 32,[247, 244, 4],⟨areaIndex (2,3,4),true,(39671/125000)⟩⟩,
   .regular ⟨.polynomial 3,[269, 260, 267, 263, 12],⟨areaIndex (0,5,9),true,(59629/500000)⟩⟩, .regular ⟨.polynomial 35,[2, 242, 256, 1, 190],⟨areaIndex (1,3,4),true,(386357/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[271, 251, 17, 13, 225],⟨areaIndex (0,2,5),true,(98507/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 241, 262, 252, 10],⟨areaIndex (0,3,5),true,(131939/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 242, 248, 0, 265, 253, 223],⟨areaIndex (0,2,8),true,(71393/250000)⟩⟩, .regular ⟨.polynomial 15,[0, 266, 249],⟨areaIndex (0,2,4),true,(117893/250000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (0,1,4),false,(613643/1000000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (1,2,5),true,(154513/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (2,4,5),false,(85329/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[81, 240, 267, 13, 280, 12, 265],⟨areaIndex (1,2,7),true,(61543/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(61543/500000)⟩, ⟨areaIndex (2,4,5),false,(85329/125000)⟩, ⟨areaIndex (1,2,5),true,(154513/500000)⟩,
   ⟨areaIndex (0,1,4),false,(613643/1000000)⟩, ⟨areaIndex (0,2,4),true,(117893/250000)⟩, ⟨areaIndex (0,2,8),true,(71393/250000)⟩,
   ⟨areaIndex (0,3,5),true,(131939/1000000)⟩, ⟨areaIndex (0,2,5),true,(98507/1000000)⟩, ⟨areaIndex (1,3,4),true,(386357/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(59629/500000)⟩, ⟨areaIndex (2,3,4),true,(39671/125000)⟩, ⟨areaIndex (1,2,3),true,(154513/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[232, 246, 261, 264, 279, 6, 9],⟨areaIndex (0,5,7),true,(102101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[2, 246, 55, 255, 2],⟨areaIndex (2,5,8),false,(62079/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[3, 247, 56, 256, 47, 46],⟨areaIndex (2,8,9),false,(67977/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 244, 255, 256, 13, 253, 252],⟨areaIndex (3,4,7),true,(13137/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[233, 249, 252, 254, 56, 16, 3],⟨areaIndex (0,7,8),true,(160659/1000000)⟩⟩, .regular ⟨.polynomial 29,[276, 0, 249],⟨areaIndex (0,4,7),true,(346659/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 270, 264],⟨areaIndex (1,2,3),true,(154543/500000)⟩⟩, .regular ⟨.polynomial 32,[265, 262, 3],⟨areaIndex (2,3,4),true,(31737/100000)⟩⟩,
   .regular ⟨.polynomial 3,[287, 278, 285, 281, 11],⟨areaIndex (0,5,9),true,(14909/125000)⟩⟩, .regular ⟨.polynomial 34,[2, 57, 11, 1, 208],⟨areaIndex (1,2,4),true,(320711/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[289, 269, 16, 12, 243],⟨areaIndex (0,2,5),true,(98539/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 259, 280, 270, 9],⟨areaIndex (0,3,5),true,(131947/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(131947/1000000)⟩, ⟨areaIndex (0,2,5),true,(98539/1000000)⟩, ⟨areaIndex (1,2,4),true,(320711/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(14909/125000)⟩, ⟨areaIndex (2,3,4),true,(31737/100000)⟩, ⟨areaIndex (1,2,3),true,(154543/500000)⟩,
   ⟨areaIndex (0,4,7),true,(346659/1000000)⟩, ⟨areaIndex (0,7,8),true,(160659/1000000)⟩, ⟨areaIndex (3,4,7),true,(13137/100000)⟩,
   ⟨areaIndex (2,8,9),false,(67977/125000)⟩, ⟨areaIndex (2,5,8),false,(62079/125000)⟩, ⟨areaIndex (0,5,7),true,(102101/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 10,[16, 260, 266, 0, 283, 271, 241],⟨areaIndex (0,2,8),true,(71397/250000)⟩⟩, .regular ⟨.polynomial 15,[0, 284, 267],⟨areaIndex (0,2,4),true,(117897/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(154543/500000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,5),false,(68263/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[248, 262, 277, 280, 295, 4, 7],⟨areaIndex (0,5,7),true,(20421/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[1, 262, 71, 271, 1],⟨areaIndex (2,5,8),false,(49663/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[247, 263, 266, 268, 70, 12, 1],⟨areaIndex (0,7,8),true,(160667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[248, 264, 267, 269, 12, 9, 4],⟨areaIndex (1,2,8),true,(31183/100000)⟩⟩,
   .regular ⟨.polynomial 39,[299, 279, 8, 5, 253],⟨areaIndex (0,2,5),true,(98549/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 269, 290, 280, 3],⟨areaIndex (0,3,5),true,(2639/20000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 270, 276, 0, 293, 281, 251],⟨areaIndex (0,2,8),true,(35699/125000)⟩⟩, .regular ⟨.polynomial 15,[0, 294, 277],⟨areaIndex (0,2,4),true,(58949/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(58949/125000)⟩, ⟨areaIndex (0,2,8),true,(35699/125000)⟩, ⟨areaIndex (0,3,5),true,(2639/20000)⟩,
   ⟨areaIndex (0,2,5),true,(98549/1000000)⟩, ⟨areaIndex (1,2,8),true,(31183/100000)⟩, ⟨areaIndex (0,7,8),true,(160667/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(49663/100000)⟩, ⟨areaIndex (0,5,7),true,(20421/200000)⟩, ⟨areaIndex (2,4,5),false,(68263/100000)⟩,
   ⟨areaIndex (1,2,5),true,(154543/500000)⟩, ⟨areaIndex (0,2,4),true,(117897/250000)⟩, ⟨areaIndex (0,2,8),true,(71397/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[106, 265, 292, 5, 305, 4, 290],⟨areaIndex (1,2,7),true,(61561/500000)⟩⟩, .regular ⟨.polynomial 31,[0, 289, 283],⟨areaIndex (1,2,3),true,(154561/500000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 280, 274, 2, 295, 18, 10],⟨areaIndex (0,3,8),true,(125463/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 298, 277],⟨areaIndex (0,3,4),true,(311463/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[0],⟨areaIndex (0,1,3),false,(688537/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(688537/1000000)⟩, ⟨areaIndex (0,3,4),true,(311463/1000000)⟩, ⟨areaIndex (0,3,8),true,(125463/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(154561/500000)⟩, ⟨areaIndex (1,2,7),true,(61561/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(688537/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(29159/100000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,2,3),true,(154561/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(31737/100000)⟩, ⟨areaIndex (2,3,4),false,(569189/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,5,7),false,(219903/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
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
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmpmmStage0
