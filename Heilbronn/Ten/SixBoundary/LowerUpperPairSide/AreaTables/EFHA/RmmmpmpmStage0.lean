module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((67003/500000),(135801/500000)), ((109373/500000),(53277/100000)), ((261713/500000),(878637/1000000)), ((476157/1000000),(907/1000)), ((109373/500000),(53277/100000)), ((465953/1000000),(981679/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((410293/1000000),(907/1000)), ((550683/1000000),(907/1000)), ((5649/40000),(43977/100000)), ((162371/500000),(149787/200000)), ((71/100),(1)), ((28141/200000),(355929/500000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(523843/1000000)⟩, ⟨areaIndex (2,3,9),false,(36519627333/100000000000)⟩, ⟨areaIndex (2,3,4),false,(18822969/25000000)⟩,
   ⟨areaIndex (1,5,9),false,(461328367767/500000000000)⟩, ⟨areaIndex (1,4,5),false,(53277/100000)⟩, ⟨areaIndex (1,2,5),false,(647801136989/1000000000000)⟩,
   ⟨areaIndex (1,2,4),false,(659891/1000000)⟩, ⟨areaIndex (0,5,9),false,(847673/1000000)⟩, ⟨areaIndex (0,5,8),false,(37278115521/100000000000)⟩,
   ⟨areaIndex (0,4,9),false,(432264310273/500000000000)⟩, ⟨areaIndex (0,4,5),false,(45161474421/100000000000)⟩, ⟨areaIndex (0,3,5),false,(847673/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(395574918677/500000000000)⟩, ⟨areaIndex (0,2,5),false,(744796861701/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(416144373399/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(45161474421/100000000000)⟩, ⟨areaIndex (0,1,4),false,(53277/100000)⟩, ⟨areaIndex (0,1,3),false,(30506149623/50000000000)⟩,
   ⟨areaIndex (0,1,2),false,(89613857691/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(58911754863/125000000000)⟩, ⟨areaIndex (2,3,4),true,(286049993119/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(58523135523/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(46723/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(156548364663/500000000000)⟩, ⟨areaIndex (0,1,9),true,(48304819727/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(104425081323/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,5) true (523843/1000000) (by decide) (by decide +kernel) (by
        have hc := S.contact_caps.2.2.2.2.1
        have hb := (hbox 3).1
        norm_num [Box.lower,Box.upper,box,physical,pointAt,cloud,Bracket.eval,sgArea] at hb hc ⊢
        linarith only [hb,hc]),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (36519627333/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (18822969/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (461328367767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (53277/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (647801136989/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (659891/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (847673/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (37278115521/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (432264310273/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (45161474421/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (847673/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (395574918677/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (744796861701/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (416144373399/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (45161474421/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (53277/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (30506149623/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (89613857691/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (58911754863/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (286049993119/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (58523135523/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (46723/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (156548364663/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (48304819727/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (104425081323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 8 3 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 0 1 2 3

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (3,4,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((171859/200000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,4) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,3,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 8 0 2 3 4

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-1),[(1,2,4),(1,4,7)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,7)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .fan (2,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨4,2,3,5,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,4,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,4,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-20164/15625),[(1,2,4)]), ((20164/15625),[(1,2,3)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 9) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation47 : Relation := .fan (3,4,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation52 : Relation := .fan (3,4,8) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 7 1 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 8 0 1 3 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,4,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 4 8 0 1 2 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,4,7,8,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((171859/200000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (1,4,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,5,7) 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 1 8 0 3 4 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 5 0 3 4 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 2 7 0 1 3 4

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 8 0 3 4 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 5 7 2 3 4 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 7 9 0 1 3 4

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,4,7,8)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,3,4,5)

def clause78 : Clause := [(relation78.index facts true).getD []]

def terms79 : SignedPoly := [((-1),[(2,4,5),(2,5,9)]), ((-1156/625),[(2,4,5)]), ((1156/625),[(4,5,9)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   clause79_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 23],⟨areaIndex (0,7,8),false,(1913/10000)⟩⟩, .regular ⟨.polynomial 0,[13, 43],⟨areaIndex (3,7,8),false,(1913/10000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 48, 30],⟨areaIndex (0,3,7),false,(8383/20000)⟩⟩, .regular ⟨.polynomial 2,[3, 31, 28],⟨areaIndex (4,5,7),false,(337843/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[55, 30, 53, 36, 6],⟨areaIndex (0,3,9),true,(100871/500000)⟩⟩, .regular ⟨.polynomial 4,[54, 30, 53, 33, 5],⟨areaIndex (0,3,7),true,(8637/50000)⟩⟩,
   .regular ⟨.polynomial 5,[45, 31, 44, 34, 6],⟨areaIndex (1,3,7),true,(41517/250000)⟩⟩, .regular ⟨.polynomial 6,[41, 32, 40, 35, 7],⟨areaIndex (2,3,7),true,(67227/500000)⟩⟩,
   .regular ⟨.polynomial 7,[54, 33, 52, 36, 5],⟨areaIndex (4,5,7),true,(123807/1000000)⟩⟩, .regular ⟨.polynomial 8,[38, 51, 34, 54, 37, 52, 5],⟨areaIndex (0,3,8),true,(128003/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 37, 51, 55, 61, 46, 27],⟨areaIndex (2,4,8),true,(26107/250000)⟩⟩, .regular ⟨.polynomial 10,[23, 5, 39],⟨areaIndex (0,4,7),false,(52541/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(52541/100000)⟩, ⟨areaIndex (2,4,8),true,(26107/250000)⟩, ⟨areaIndex (0,3,8),true,(128003/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(123807/1000000)⟩, ⟨areaIndex (2,3,7),true,(67227/500000)⟩, ⟨areaIndex (1,3,7),true,(41517/250000)⟩,
   ⟨areaIndex (0,3,7),true,(8637/50000)⟩, ⟨areaIndex (0,3,9),true,(100871/500000)⟩, ⟨areaIndex (4,5,7),false,(337843/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(8383/20000)⟩, ⟨areaIndex (3,7,8),false,(1913/10000)⟩, ⟨areaIndex (0,7,8),false,(1913/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[2, 55, 36],⟨areaIndex (0,3,5),true,(314003/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 44, 41],⟨areaIndex (2,3,4),true,(160227/500000)⟩⟩,
   .regular ⟨.polynomial 13,[42, 39, 5],⟨areaIndex (3,4,5),true,(309807/1000000)⟩⟩, .regular ⟨.polynomial 14,[64],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 15,[71],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (3,5,9),false,(34343/62500)⟩⟩,
   .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [13, 2] ⟨areaIndex (1,3,9),true,(35349/250000)⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,5),false,(690193/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(339773/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[37, 57, 66, 74, 75, 25],⟨areaIndex (1,5,8),false,(41317/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[10, 43, 64, 67, 71, 16],⟨areaIndex (0,3,8),true,(19177/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[2, 45, 53, 12, 80, 78, 77],⟨areaIndex (0,1,8),true,(23691/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(23691/200000)⟩, ⟨areaIndex (0,3,8),true,(19177/125000)⟩, ⟨areaIndex (1,5,8),false,(41317/125000)⟩,
   ⟨areaIndex (2,4,5),false,(339773/500000)⟩, ⟨areaIndex (2,3,5),false,(690193/1000000)⟩, ⟨areaIndex (1,3,9),true,(35349/250000)⟩,
   ⟨areaIndex (3,5,9),false,(34343/62500)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),true,(309807/1000000)⟩, ⟨areaIndex (2,3,4),true,(160227/500000)⟩, ⟨areaIndex (0,3,5),true,(314003/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[24, 15, 49, 52, 73, 11],⟨areaIndex (0,3,7),true,(89477/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[25, 16, 50, 53, 37, 72],⟨areaIndex (0,4,7),false,(15429/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[26, 17, 51, 54, 37, 36],⟨areaIndex (0,5,7),false,(626869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[27, 18, 52, 55, 10, 64],⟨areaIndex (1,4,7),false,(51933/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[28, 19, 53, 56, 14, 61],⟨areaIndex (2,3,7),true,(70281/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 74, 65],⟨areaIndex (0,1,4),true,(60891/200000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 73, 54],⟨areaIndex (0,3,5),true,(42427/125000)⟩⟩, .regular ⟨.polynomial 22,[2, 62, 59],⟨areaIndex (2,3,4),true,(163281/500000)⟩⟩,
   .regular ⟨.polynomial 23,[89, 81, 2, 83, 16],⟨areaIndex (0,2,4),true,(522437/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 42, 3, 28, 82],⟨areaIndex (0,1,9),false,(292687/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[83, 76, 9, 79, 8],⟨areaIndex (0,3,8),true,(10277/62500)⟩⟩, .regular ⟨.polynomial 26,[92, 74, 5, 76, 19],⟨areaIndex (1,2,4),true,(234531/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(234531/1000000)⟩, ⟨areaIndex (0,3,8),true,(10277/62500)⟩, ⟨areaIndex (0,1,9),false,(292687/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(522437/1000000)⟩, ⟨areaIndex (2,3,4),true,(163281/500000)⟩, ⟨areaIndex (0,3,5),true,(42427/125000)⟩,
   ⟨areaIndex (0,1,4),true,(60891/200000)⟩, ⟨areaIndex (2,3,7),true,(70281/500000)⟩, ⟨areaIndex (1,4,7),false,(51933/125000)⟩,
   ⟨areaIndex (0,5,7),false,(626869/1000000)⟩, ⟨areaIndex (0,4,7),false,(15429/31250)⟩, ⟨areaIndex (0,3,7),true,(89477/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 26,[20, 42, 93, 75, 6],⟨areaIndex (1,2,3),false,(260259/500000)⟩⟩, .regular ⟨.polynomial 27,[94, 75, 91, 78, 21],⟨areaIndex (1,2,5),true,(42639/250000)⟩⟩,
   .regular ⟨.polynomial 28,[95, 19, 94, 78, 4],⟨areaIndex (1,2,3),true,(111289/1000000)⟩⟩, .regular ⟨.polynomial 29,[1, 71, 79, 72, 2],⟨areaIndex (2,5,9),true,(57339/500000)⟩⟩,
   .regular ⟨.polynomial 30,[96, 66, 89, 21, 23],⟨areaIndex (0,3,9),true,(108459/500000)⟩⟩, .regular ⟨.polynomial 4,[90, 66, 10, 69, 41],⟨areaIndex (0,3,7),true,(91733/500000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 67, 75, 70, 42],⟨areaIndex (2,3,7),true,(70823/500000)⟩⟩, .regular ⟨.polynomial 31,[76, 63, 3, 71, 75, 34, 25],⟨areaIndex (2,4,7),true,(120129/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[101, 71, 5, 89, 95, 80, 28],⟨areaIndex (2,4,8),true,(106887/500000)⟩⟩, .regular ⟨.polynomial 32,[96, 66, 13, 87, 12, 68, 57],⟨areaIndex (2,7,8),true,(34151/250000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 89, 70],⟨areaIndex (0,3,5),true,(10951/31250)⟩⟩, .regular ⟨.polynomial 12,[4, 3, 75],⟨areaIndex (2,3,4),true,(14191/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(14191/40000)⟩, ⟨areaIndex (0,3,5),true,(10951/31250)⟩, ⟨areaIndex (2,7,8),true,(34151/250000)⟩,
   ⟨areaIndex (2,4,8),true,(106887/500000)⟩, ⟨areaIndex (2,4,7),true,(120129/1000000)⟩, ⟨areaIndex (2,3,7),true,(70823/500000)⟩,
   ⟨areaIndex (0,3,7),true,(91733/500000)⟩, ⟨areaIndex (0,3,9),true,(108459/500000)⟩, ⟨areaIndex (2,5,9),true,(57339/500000)⟩,
   ⟨areaIndex (1,2,3),true,(111289/1000000)⟩, ⟨areaIndex (1,2,5),true,(42639/250000)⟩, ⟨areaIndex (1,2,3),false,(260259/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[3, 78, 70],⟨areaIndex (2,4,5),true,(199887/500000)⟩⟩, .regular ⟨.polynomial 34,[79, 3, 68],⟨areaIndex (2,5,7),true,(80651/250000)⟩⟩,
   .regular ⟨.polynomial 15,[20],⟨areaIndex (1,3,4),false,(139109/200000)⟩⟩, .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [10, 35] ⟨areaIndex (1,3,9),true,(152033/1000000)⟩,
   .support 35 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [16, 24] ⟨areaIndex (1,2,7),true,(69641/500000)⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (2,4,5),false,(25809/40000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (2,3,4),false,(300113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[29, 76, 97, 100, 104, 13],⟨areaIndex (0,3,8),true,(165281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[60, 78, 91, 92, 17, 8, 89],⟨areaIndex (2,3,8),true,(108317/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[61, 79, 92, 93, 4, 13, 7],⟨areaIndex (2,7,8),true,(4963/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[3, 86, 14, 15, 9, 43],⟨areaIndex (4,5,7),true,(61973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[39, 83, 89, 2, 10, 44],⟨areaIndex (4,5,8),true,(23903/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(23903/250000)⟩, ⟨areaIndex (4,5,7),true,(61973/500000)⟩, ⟨areaIndex (2,7,8),true,(4963/31250)⟩,
   ⟨areaIndex (2,3,8),true,(108317/500000)⟩, ⟨areaIndex (0,3,8),true,(165281/1000000)⟩, ⟨areaIndex (2,3,4),false,(300113/500000)⟩,
   ⟨areaIndex (2,4,5),false,(25809/40000)⟩, ⟨areaIndex (1,2,7),true,(69641/500000)⟩, ⟨areaIndex (1,3,9),true,(152033/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(139109/200000)⟩, ⟨areaIndex (2,5,7),true,(80651/250000)⟩, ⟨areaIndex (2,4,5),true,(199887/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 0, 90, 15, 117, 30, 114],⟨areaIndex (0,1,8),true,(61739/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[61, 2, 86, 89, 110, 14],⟨areaIndex (0,3,7),true,(92711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[62, 3, 87, 90, 11, 99],⟨areaIndex (1,4,7),false,(49881/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[63, 4, 88, 91, 15, 96],⟨areaIndex (2,3,7),true,(29331/200000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 109, 100],⟨areaIndex (0,1,4),true,(154739/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 108, 89],⟨areaIndex (0,3,5),true,(351281/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 22, 94],⟨areaIndex (2,3,4),true,(44973/125000)⟩⟩, .regular ⟨.polynomial 36,[22, 97, 7],⟨areaIndex (2,4,5),true,(201193/500000)⟩⟩,
   .regular ⟨.polynomial 37,[98, 10, 87],⟨areaIndex (2,5,7),true,(21551/62500)⟩⟩, .regular ⟨.polynomial 2,[97, 94, 10],⟨areaIndex (3,4,5),true,(154973/500000)⟩⟩,
   .regular ⟨.polynomial 23,[127, 119, 5, 121, 54],⟨areaIndex (0,2,4),true,(65947/125000)⟩⟩, .regular ⟨.polynomial 23,[55, 85, 128, 120, 6],⟨areaIndex (0,2,3),false,(122877/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(122877/200000)⟩, ⟨areaIndex (0,2,4),true,(65947/125000)⟩, ⟨areaIndex (3,4,5),true,(154973/500000)⟩,
   ⟨areaIndex (2,5,7),true,(21551/62500)⟩, ⟨areaIndex (2,4,5),true,(201193/500000)⟩, ⟨areaIndex (2,3,4),true,(44973/125000)⟩,
   ⟨areaIndex (0,3,5),true,(351281/1000000)⟩, ⟨areaIndex (0,1,4),true,(154739/500000)⟩, ⟨areaIndex (2,3,7),true,(29331/200000)⟩,
   ⟨areaIndex (1,4,7),false,(49881/125000)⟩, ⟨areaIndex (0,3,7),true,(92711/500000)⟩, ⟨areaIndex (0,1,8),true,(61739/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[56, 81, 7, 31, 121],⟨areaIndex (0,1,9),false,(284459/1000000)⟩⟩, .regular ⟨.polynomial 25,[122, 115, 11, 118, 47],⟨areaIndex (0,3,8),true,(3313/20000)⟩⟩,
   .regular ⟨.polynomial 26,[131, 113, 9, 35, 58],⟨areaIndex (1,2,4),true,(50911/200000)⟩⟩, .regular ⟨.polynomial 26,[59, 81, 132, 114, 10],⟨areaIndex (1,2,3),false,(51207/100000)⟩⟩,
   .regular ⟨.polynomial 27,[133, 114, 130, 37, 60],⟨areaIndex (1,2,5),true,(88057/500000)⟩⟩, .regular ⟨.polynomial 28,[134, 25, 133, 117, 4],⟨areaIndex (1,2,3),true,(23597/200000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 110, 128, 11, 6],⟨areaIndex (2,4,9),true,(1679/12500)⟩⟩, .regular ⟨.polynomial 29,[2, 111, 119, 112, 3],⟨areaIndex (2,5,9),true,(117579/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 29, 136, 13, 129],⟨areaIndex (1,2,3),false,(507481/1000000)⟩⟩, .regular ⟨.polynomial 3,[132, 107, 130, 113, 26],⟨areaIndex (0,3,9),true,(31633/125000)⟩⟩,
   .regular ⟨.polynomial 4,[131, 107, 16, 110, 82],⟨areaIndex (0,3,7),true,(185573/1000000)⟩⟩, .regular ⟨.polynomial 6,[16, 108, 116, 111, 83],⟨areaIndex (2,3,7),true,(18443/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(18443/125000)⟩, ⟨areaIndex (0,3,7),true,(185573/1000000)⟩, ⟨areaIndex (0,3,9),true,(31633/125000)⟩,
   ⟨areaIndex (1,2,3),false,(507481/1000000)⟩, ⟨areaIndex (2,5,9),true,(117579/1000000)⟩, ⟨areaIndex (2,4,9),true,(1679/12500)⟩,
   ⟨areaIndex (1,2,3),true,(23597/200000)⟩, ⟨areaIndex (1,2,5),true,(88057/500000)⟩, ⟨areaIndex (1,2,3),false,(51207/100000)⟩,
   ⟨areaIndex (1,2,4),true,(50911/200000)⟩, ⟨areaIndex (0,3,8),true,(3313/20000)⟩, ⟨areaIndex (0,1,9),false,(284459/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 40,[117, 110, 116, 14, 29],⟨areaIndex (3,5,9),true,(66773/250000)⟩⟩, .regular ⟨.polynomial 41,[113, 0, 111, 110, 85],⟨areaIndex (3,7,9),true,(96949/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 114, 42, 16, 31],⟨areaIndex (4,5,7),true,(62189/500000)⟩⟩, .regular ⟨.polynomial 43,[19, 111, 117, 17, 67],⟨areaIndex (4,5,8),true,(95983/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[121, 108, 8, 116, 120, 1, 70],⟨areaIndex (2,4,7),true,(30179/250000)⟩⟩, .regular ⟨.polynomial 9,[146, 116, 11, 134, 140, 125, 73],⟨areaIndex (2,4,8),true,(215809/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 133, 114],⟨areaIndex (0,3,5),true,(7033/20000)⟩⟩, .regular ⟨.polynomial 44,[127, 126, 3],⟨areaIndex (1,4,5),true,(281983/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 3, 120],⟨areaIndex (2,3,4),true,(18063/50000)⟩⟩, .regular ⟨.polynomial 33,[3, 123, 5],⟨areaIndex (2,4,5),true,(50599/125000)⟩⟩,
   .regular ⟨.polynomial 13,[122, 119, 7],⟨areaIndex (3,4,5),true,(155189/500000)⟩⟩, .regular ⟨.polynomial 45,[123, 9, 115],⟨areaIndex (3,4,9),true,(282949/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(282949/1000000)⟩, ⟨areaIndex (3,4,5),true,(155189/500000)⟩, ⟨areaIndex (2,4,5),true,(50599/125000)⟩,
   ⟨areaIndex (2,3,4),true,(18063/50000)⟩, ⟨areaIndex (1,4,5),true,(281983/1000000)⟩, ⟨areaIndex (0,3,5),true,(7033/20000)⟩,
   ⟨areaIndex (2,4,8),true,(215809/1000000)⟩, ⟨areaIndex (2,4,7),true,(30179/250000)⟩, ⟨areaIndex (4,5,8),true,(95983/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(62189/500000)⟩, ⟨areaIndex (3,7,9),true,(96949/1000000)⟩, ⟨areaIndex (3,5,9),true,(66773/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[31],⟨areaIndex (1,3,4),false,(345261/500000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (3,5,9),false,(548917/1000000)⟩⟩,
   .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [16, 82] ⟨areaIndex (1,3,9),true,(177367/1000000)⟩, .support 35 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [24, 36] ⟨areaIndex (1,2,7),true,(155259/1000000)⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (2,3,5),false,(344811/500000)⟩⟩, .regular ⟨.polynomial 19,[8],⟨areaIndex (2,4,5),false,(31937/50000)⟩⟩,
   .regular ⟨.polynomial 19,[8],⟨areaIndex (2,3,4),false,(74401/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[77, 124, 145, 148, 152, 20],⟨areaIndex (0,3,8),true,(82839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[108, 16, 139, 140, 26, 11, 137],⟨areaIndex (2,3,8),true,(55531/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[109, 17, 140, 141, 5, 16, 36],⟨areaIndex (2,7,8),true,(166057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[3, 134, 17, 22, 12, 11],⟨areaIndex (4,5,7),true,(31549/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 131, 137, 2, 13, 12],⟨areaIndex (4,5,8),true,(19289/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(19289/200000)⟩, ⟨areaIndex (4,5,7),true,(31549/250000)⟩, ⟨areaIndex (2,7,8),true,(166057/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(55531/250000)⟩, ⟨areaIndex (0,3,8),true,(82839/500000)⟩, ⟨areaIndex (2,3,4),false,(74401/125000)⟩,
   ⟨areaIndex (2,4,5),false,(31937/50000)⟩, ⟨areaIndex (2,3,5),false,(344811/500000)⟩, ⟨areaIndex (1,2,7),true,(155259/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(177367/1000000)⟩, ⟨areaIndex (3,5,9),false,(548917/1000000)⟩, ⟨areaIndex (1,3,4),false,(345261/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 0, 138, 18, 165, 43, 162],⟨areaIndex (0,1,8),true,(124519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[109, 2, 134, 137, 158, 18],⟨areaIndex (0,3,7),true,(92819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[110, 3, 135, 138, 13, 18],⟨areaIndex (1,4,7),false,(197639/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[111, 4, 136, 139, 18, 144],⟨areaIndex (2,3,7),true,(73903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[112, 5, 137, 140, 16, 27],⟨areaIndex (3,7,9),true,(97651/1000000)⟩⟩, .support 46 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (20164/15625)⟩ [38, 16] ⟨areaIndex (1,2,3),true,(118347/1000000)⟩,
   .regular ⟨.polynomial 20,[5, 159, 150],⟨areaIndex (0,1,4),true,(310519/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 158, 139],⟨areaIndex (0,3,5),true,(175839/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 27, 144],⟨areaIndex (2,3,4),true,(180761/500000)⟩⟩, .regular ⟨.polynomial 36,[27, 147, 9],⟨areaIndex (2,4,5),true,(202627/500000)⟩⟩,
   .regular ⟨.polynomial 37,[148, 12, 137],⟨areaIndex (2,5,7),true,(352057/1000000)⟩⟩, .regular ⟨.polynomial 2,[147, 144, 12],⟨areaIndex (3,4,5),true,(78049/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(78049/250000)⟩, ⟨areaIndex (2,5,7),true,(352057/1000000)⟩, ⟨areaIndex (2,4,5),true,(202627/500000)⟩,
   ⟨areaIndex (2,3,4),true,(180761/500000)⟩, ⟨areaIndex (0,3,5),true,(175839/500000)⟩, ⟨areaIndex (0,1,4),true,(310519/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(118347/1000000)⟩, ⟨areaIndex (3,7,9),true,(97651/1000000)⟩, ⟨areaIndex (2,3,7),true,(73903/500000)⟩,
   ⟨areaIndex (1,4,7),false,(197639/500000)⟩, ⟨areaIndex (0,3,7),true,(92819/500000)⟩, ⟨areaIndex (0,1,8),true,(124519/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[148, 7, 140],⟨areaIndex (3,4,9),true,(283651/1000000)⟩⟩, .regular ⟨.polynomial 23,[178, 170, 6, 172, 105],⟨areaIndex (0,2,4),true,(264321/500000)⟩⟩,
   .regular ⟨.polynomial 23,[106, 136, 179, 171, 7],⟨areaIndex (0,2,3),false,(24493/40000)⟩⟩, .regular ⟨.polynomial 24,[107, 132, 8, 41, 172],⟨areaIndex (0,1,9),false,(267961/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[173, 166, 14, 169, 98],⟨areaIndex (0,3,8),true,(165691/1000000)⟩⟩, .regular ⟨.polynomial 26,[182, 164, 10, 11, 109],⟨areaIndex (1,2,4),true,(16381/62500)⟩⟩,
   .regular ⟨.polynomial 27,[183, 164, 180, 12, 110],⟨areaIndex (1,2,5),true,(178259/1000000)⟩⟩, .regular ⟨.polynomial 28,[184, 28, 183, 167, 3],⟨areaIndex (1,2,3),true,(67021/500000)⟩⟩,
   .regular ⟨.polynomial 48,[185, 49, 6, 168, 134],⟨areaIndex (0,2,9),true,(11679/125000)⟩⟩, .regular ⟨.polynomial 38,[7, 161, 0, 12, 6],⟨areaIndex (2,4,9),true,(135453/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 162, 170, 163, 49],⟨areaIndex (2,5,9),true,(23807/200000)⟩⟩, .regular ⟨.polynomial 39,[8, 34, 187, 14, 180],⟨areaIndex (1,2,3),false,(250231/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(250231/500000)⟩, ⟨areaIndex (2,5,9),true,(23807/200000)⟩, ⟨areaIndex (2,4,9),true,(135453/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(11679/125000)⟩, ⟨areaIndex (1,2,3),true,(67021/500000)⟩, ⟨areaIndex (1,2,5),true,(178259/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16381/62500)⟩, ⟨areaIndex (0,3,8),true,(165691/1000000)⟩, ⟨areaIndex (0,1,9),false,(267961/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(24493/40000)⟩, ⟨areaIndex (0,2,4),true,(264321/500000)⟩, ⟨areaIndex (3,4,9),true,(283651/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[188, 11, 181, 33, 35],⟨areaIndex (0,3,9),true,(264051/1000000)⟩⟩, .regular ⟨.polynomial 4,[182, 158, 17, 161, 133],⟨areaIndex (0,3,7),true,(185643/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 159, 167, 162, 134],⟨areaIndex (2,3,7),true,(147853/1000000)⟩⟩, .regular ⟨.polynomial 40,[168, 14, 167, 15, 32],⟨areaIndex (3,5,9),true,(136689/500000)⟩⟩,
   .regular ⟨.polynomial 41,[164, 0, 15, 161, 136],⟨areaIndex (3,7,9),true,(98891/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 165, 48, 17, 34],⟨areaIndex (4,5,7),true,(126637/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 162, 168, 18, 37],⟨areaIndex (4,5,8),true,(6047/62500)⟩⟩, .regular ⟨.polynomial 31,[172, 159, 8, 167, 171, 1, 41],⟨areaIndex (2,4,7),true,(121471/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[197, 167, 12, 185, 191, 176, 124],⟨areaIndex (2,4,8),true,(220689/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 184, 165],⟨areaIndex (0,3,5),true,(351691/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[178, 177, 3],⟨areaIndex (1,4,5),true,(4418/15625)⟩⟩, .regular ⟨.polynomial 12,[8, 3, 171],⟨areaIndex (2,3,4),true,(90581/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(90581/250000)⟩, ⟨areaIndex (1,4,5),true,(4418/15625)⟩, ⟨areaIndex (0,3,5),true,(351691/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(220689/1000000)⟩, ⟨areaIndex (2,4,7),true,(121471/1000000)⟩, ⟨areaIndex (4,5,8),true,(6047/62500)⟩,
   ⟨areaIndex (4,5,7),true,(126637/1000000)⟩, ⟨areaIndex (3,7,9),true,(98891/1000000)⟩, ⟨areaIndex (3,5,9),true,(136689/500000)⟩,
   ⟨areaIndex (2,3,7),true,(147853/1000000)⟩, ⟨areaIndex (0,3,7),true,(185643/1000000)⟩, ⟨areaIndex (0,3,9),true,(264051/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[3, 174, 5],⟨areaIndex (2,4,5),true,(410441/1000000)⟩⟩, .regular ⟨.polynomial 13,[173, 170, 7],⟨areaIndex (3,4,5),true,(312637/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[174, 9, 166],⟨areaIndex (3,4,9),true,(284891/1000000)⟩⟩, .regular ⟨.polynomial 15,[32],⟨areaIndex (1,3,4),false,(689481/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (3,5,9),false,(273329/500000)⟩⟩, .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [16, 133] ⟨areaIndex (1,3,9),true,(46267/250000)⟩,
   .support 35 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [24, 39] ⟨areaIndex (1,2,7),true,(20103/125000)⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (2,3,5),false,(687363/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8],⟨areaIndex (2,4,5),false,(159419/250000)⟩⟩, .regular ⟨.polynomial 19,[8],⟨areaIndex (2,3,4),false,(589559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[128, 175, 196, 199, 203, 20],⟨areaIndex (0,3,8),true,(41423/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[159, 16, 190, 191, 27, 11, 188],⟨areaIndex (2,3,8),true,(232761/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(232761/1000000)⟩, ⟨areaIndex (0,3,8),true,(41423/250000)⟩, ⟨areaIndex (2,3,4),false,(589559/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(159419/250000)⟩, ⟨areaIndex (2,3,5),false,(687363/1000000)⟩, ⟨areaIndex (1,2,7),true,(20103/125000)⟩,
   ⟨areaIndex (1,3,9),true,(46267/250000)⟩, ⟨areaIndex (3,5,9),false,(273329/500000)⟩, ⟨areaIndex (1,3,4),false,(689481/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(284891/1000000)⟩, ⟨areaIndex (3,4,5),true,(312637/1000000)⟩, ⟨areaIndex (2,4,5),true,(410441/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[160, 17, 191, 192, 5, 16, 37],⟨areaIndex (2,7,8),true,(42217/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[3, 185, 17, 22, 12, 11],⟨areaIndex (4,5,7),true,(129159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 182, 188, 2, 13, 12],⟨areaIndex (4,5,8),true,(12229/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 0, 189, 18, 216, 44, 213],⟨areaIndex (0,1,8),true,(124723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[160, 2, 185, 188, 209, 18],⟨areaIndex (0,3,7),true,(37129/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[161, 3, 186, 189, 13, 18],⟨areaIndex (1,4,7),false,(394471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[162, 4, 187, 190, 18, 195],⟨areaIndex (2,3,7),true,(29599/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[163, 5, 188, 191, 16, 27],⟨areaIndex (3,7,9),true,(99111/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 209, 200],⟨areaIndex (0,1,4),true,(310723/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 208, 189],⟨areaIndex (0,3,5),true,(87923/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 26, 194],⟨areaIndex (2,3,4),true,(181233/500000)⟩⟩, .regular ⟨.polynomial 36,[26, 197, 8],⟨areaIndex (2,4,5),true,(411521/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(411521/1000000)⟩, ⟨areaIndex (2,3,4),true,(181233/500000)⟩, ⟨areaIndex (0,3,5),true,(87923/250000)⟩,
   ⟨areaIndex (0,1,4),true,(310723/1000000)⟩, ⟨areaIndex (3,7,9),true,(99111/1000000)⟩, ⟨areaIndex (2,3,7),true,(29599/200000)⟩,
   ⟨areaIndex (1,4,7),false,(394471/1000000)⟩, ⟨areaIndex (0,3,7),true,(37129/200000)⟩, ⟨areaIndex (0,1,8),true,(124723/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(12229/125000)⟩, ⟨areaIndex (4,5,7),true,(129159/1000000)⟩, ⟨areaIndex (2,7,8),true,(42217/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[198, 11, 187],⟨areaIndex (2,5,7),true,(88717/250000)⟩⟩, .regular ⟨.polynomial 2,[197, 194, 11],⟨areaIndex (3,4,5),true,(315159/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[198, 6, 190],⟨areaIndex (3,4,9),true,(285111/1000000)⟩⟩, .regular ⟨.polynomial 23,[228, 220, 6, 222, 155],⟨areaIndex (0,2,4),true,(10577/20000)⟩⟩,
   .regular ⟨.polynomial 23,[156, 186, 229, 221, 7],⟨areaIndex (0,2,3),false,(611923/1000000)⟩⟩, .regular ⟨.polynomial 49,[230, 7, 227, 224, 157],⟨areaIndex (0,2,5),true,(202043/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[158, 183, 9, 41, 223],⟨areaIndex (0,1,9),false,(262967/1000000)⟩⟩, .regular ⟨.polynomial 26,[232, 214, 10, 47, 159],⟨areaIndex (1,2,4),true,(8691/31250)⟩⟩,
   .regular ⟨.polynomial 27,[233, 214, 230, 48, 160],⟨areaIndex (1,2,5),true,(183029/1000000)⟩⟩, .regular ⟨.polynomial 28,[234, 27, 233, 217, 2],⟨areaIndex (1,2,3),true,(139311/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[235, 48, 6, 218, 184],⟨areaIndex (0,2,9),true,(93621/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 211, 0, 12, 6],⟨areaIndex (2,4,9),true,(135829/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(135829/1000000)⟩, ⟨areaIndex (0,2,9),true,(93621/1000000)⟩, ⟨areaIndex (1,2,3),true,(139311/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(183029/1000000)⟩, ⟨areaIndex (1,2,4),true,(8691/31250)⟩, ⟨areaIndex (0,1,9),false,(262967/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(202043/1000000)⟩, ⟨areaIndex (0,2,3),false,(611923/1000000)⟩, ⟨areaIndex (0,2,4),true,(10577/20000)⟩,
   ⟨areaIndex (3,4,9),true,(285111/1000000)⟩, ⟨areaIndex (3,4,5),true,(315159/1000000)⟩, ⟨areaIndex (2,5,7),true,(88717/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[3, 212, 220, 213, 48],⟨areaIndex (2,5,9),true,(121591/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 33, 237, 14, 230],⟨areaIndex (1,2,3),false,(24943/50000)⟩⟩,
   .regular ⟨.polynomial 30,[238, 11, 231, 32, 34],⟨areaIndex (0,3,9),true,(272643/1000000)⟩⟩, .regular ⟨.polynomial 50,[221, 12, 33, 13, 35],⟨areaIndex (3,5,9),true,(55639/200000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 209, 217, 212, 184],⟨areaIndex (2,3,7),true,(7401/50000)⟩⟩, .regular ⟨.polynomial 41,[213, 1, 14, 210, 185],⟨areaIndex (3,7,9),true,(50003/500000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 214, 46, 16, 32],⟨areaIndex (4,5,7),true,(129849/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 211, 217, 17, 35],⟨areaIndex (4,5,8),true,(98319/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[221, 208, 7, 216, 220, 1, 39],⟨areaIndex (2,4,7),true,(61477/500000)⟩⟩, .regular ⟨.polynomial 9,[246, 216, 11, 234, 240, 225, 173],⟨areaIndex (2,4,8),true,(22229/100000)⟩⟩,
   .regular ⟨.polynomial 44,[226, 225, 2],⟨areaIndex (1,4,5),true,(284319/1000000)⟩⟩, .regular ⟨.polynomial 12,[6, 2, 219],⟨areaIndex (2,3,4),true,(181987/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(181987/500000)⟩, ⟨areaIndex (1,4,5),true,(284319/1000000)⟩, ⟨areaIndex (2,4,8),true,(22229/100000)⟩,
   ⟨areaIndex (2,4,7),true,(61477/500000)⟩, ⟨areaIndex (4,5,8),true,(98319/1000000)⟩, ⟨areaIndex (4,5,7),true,(129849/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(50003/500000)⟩, ⟨areaIndex (2,3,7),true,(7401/50000)⟩, ⟨areaIndex (3,5,9),true,(55639/200000)⟩,
   ⟨areaIndex (0,3,9),true,(272643/1000000)⟩, ⟨areaIndex (1,2,3),false,(24943/50000)⟩, ⟨areaIndex (2,5,9),true,(121591/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[2, 222, 4],⟨areaIndex (2,4,5),true,(413609/1000000)⟩⟩, .regular ⟨.polynomial 13,[221, 218, 6],⟨areaIndex (3,4,5),true,(315849/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[222, 8, 214],⟨areaIndex (3,4,9),true,(143003/500000)⟩⟩, .regular ⟨.polynomial 15,[30],⟨areaIndex (1,3,4),false,(689277/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (3,5,9),false,(271723/500000)⟩⟩, .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [14, 181] ⟨areaIndex (1,3,9),true,(191089/1000000)⟩,
   .support 51 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [236, 1] ⟨areaIndex (1,5,9),true,(13717/62500)⟩, .support 35 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [23, 37] ⟨areaIndex (1,2,7),true,(170871/1000000)⟩,
   .regular ⟨.polynomial 18,[6],⟨areaIndex (2,3,5),false,(684151/1000000)⟩⟩, .regular ⟨.polynomial 19,[9],⟨areaIndex (2,4,5),false,(318013/500000)⟩⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(586391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[207, 15, 238, 239, 25, 11, 236],⟨areaIndex (2,3,8),true,(118239/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(118239/500000)⟩, ⟨areaIndex (2,3,4),false,(586391/1000000)⟩, ⟨areaIndex (2,4,5),false,(318013/500000)⟩,
   ⟨areaIndex (2,3,5),false,(684151/1000000)⟩, ⟨areaIndex (1,2,7),true,(170871/1000000)⟩, ⟨areaIndex (1,5,9),true,(13717/62500)⟩,
   ⟨areaIndex (1,3,9),true,(191089/1000000)⟩, ⟨areaIndex (3,5,9),false,(271723/500000)⟩, ⟨areaIndex (1,3,4),false,(689277/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(143003/500000)⟩, ⟨areaIndex (3,4,5),true,(315849/1000000)⟩, ⟨areaIndex (2,4,5),true,(413609/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[208, 16, 239, 240, 4, 15, 35],⟨areaIndex (2,7,8),true,(172279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[2, 233, 16, 20, 12, 11],⟨areaIndex (4,5,7),true,(8239/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[3, 234, 17, 21, 16, 233],⟨areaIndex (4,7,8),true,(18751/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 231, 237, 3, 14, 13],⟨areaIndex (4,5,8),true,(49579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 0, 238, 18, 265, 43, 262],⟨areaIndex (0,1,8),true,(24967/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[209, 3, 234, 237, 13, 18],⟨areaIndex (1,4,7),false,(394061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[210, 4, 235, 238, 18, 243],⟨areaIndex (2,3,7),true,(2317/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[211, 5, 236, 239, 16, 27],⟨areaIndex (3,7,9),true,(25041/250000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 257, 248],⟨areaIndex (0,1,4),true,(62167/200000)⟩⟩, .regular ⟨.polynomial 22,[2, 24, 241],⟨areaIndex (2,3,4),true,(182121/500000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 244, 6],⟨areaIndex (2,4,5),true,(25903/62500)⟩⟩, .regular ⟨.polynomial 37,[245, 10, 234],⟨areaIndex (2,5,7),true,(358279/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(358279/1000000)⟩, ⟨areaIndex (2,4,5),true,(25903/62500)⟩, ⟨areaIndex (2,3,4),true,(182121/500000)⟩,
   ⟨areaIndex (0,1,4),true,(62167/200000)⟩, ⟨areaIndex (3,7,9),true,(25041/250000)⟩, ⟨areaIndex (2,3,7),true,(2317/15625)⟩,
   ⟨areaIndex (1,4,7),false,(394061/1000000)⟩, ⟨areaIndex (0,1,8),true,(24967/200000)⟩, ⟨areaIndex (4,5,8),true,(49579/500000)⟩,
   ⟨areaIndex (4,7,8),true,(18751/200000)⟩, ⟨areaIndex (4,5,7),true,(8239/62500)⟩, ⟨areaIndex (2,7,8),true,(172279/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 2,[244, 241, 10],⟨areaIndex (3,4,5),true,(4966/15625)⟩⟩, .regular ⟨.polynomial 52,[245, 240, 10],⟨areaIndex (3,4,8),true,(55951/200000)⟩⟩,
   .regular ⟨.polynomial 47,[246, 6, 238],⟨areaIndex (3,4,9),true,(71541/250000)⟩⟩, .regular ⟨.polynomial 23,[276, 268, 6, 270, 203],⟨areaIndex (0,2,4),true,(105793/200000)⟩⟩,
   .regular ⟨.polynomial 23,[204, 234, 277, 269, 7],⟨areaIndex (0,2,3),false,(305851/500000)⟩⟩, .regular ⟨.polynomial 24,[205, 230, 8, 38, 270],⟨areaIndex (0,1,9),false,(259077/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[279, 261, 9, 44, 206],⟨areaIndex (1,2,4),true,(283513/1000000)⟩⟩, .regular ⟨.polynomial 27,[280, 261, 277, 45, 207],⟨areaIndex (1,2,5),true,(184631/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[281, 26, 280, 264, 2],⟨areaIndex (1,2,3),true,(35891/250000)⟩⟩, .regular ⟨.polynomial 48,[282, 45, 5, 265, 231],⟨areaIndex (0,2,9),true,(9369/100000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 258, 0, 12, 5],⟨areaIndex (2,4,9),true,(136209/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 259, 267, 260, 45],⟨areaIndex (2,5,9),true,(3057/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(3057/25000)⟩, ⟨areaIndex (2,4,9),true,(136209/1000000)⟩, ⟨areaIndex (0,2,9),true,(9369/100000)⟩,
   ⟨areaIndex (1,2,3),true,(35891/250000)⟩, ⟨areaIndex (1,2,5),true,(184631/1000000)⟩, ⟨areaIndex (1,2,4),true,(283513/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(259077/1000000)⟩, ⟨areaIndex (0,2,3),false,(305851/500000)⟩, ⟨areaIndex (0,2,4),true,(105793/200000)⟩,
   ⟨areaIndex (3,4,9),true,(71541/250000)⟩, ⟨areaIndex (3,4,8),true,(55951/200000)⟩, ⟨areaIndex (3,4,5),true,(4966/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[7, 32, 284, 14, 277],⟨areaIndex (1,2,3),false,(248963/500000)⟩⟩, .regular ⟨.polynomial 30,[285, 10, 278, 31, 33],⟨areaIndex (0,3,9),true,(55821/200000)⟩⟩,
   .regular ⟨.polynomial 50,[268, 11, 32, 13, 34],⟨areaIndex (3,5,9),true,(70621/250000)⟩⟩, .regular ⟨.polynomial 6,[17, 256, 264, 259, 231],⟨areaIndex (2,3,7),true,(9271/62500)⟩⟩,
   .regular ⟨.polynomial 41,[260, 1, 13, 257, 232],⟨areaIndex (3,7,9),true,(50477/500000)⟩⟩, .regular ⟨.polynomial 42,[18, 261, 44, 16, 30],⟨areaIndex (4,5,7),true,(132371/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[45, 16, 44, 262, 31],⟨areaIndex (4,7,8),true,(93913/1000000)⟩⟩, .regular ⟨.polynomial 43,[20, 259, 265, 18, 34],⟨areaIndex (4,5,8),true,(99541/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[274, 256, 37, 264, 38, 2, 39],⟨areaIndex (1,4,7),true,(164223/1000000)⟩⟩, .regular ⟨.polynomial 31,[270, 257, 9, 265, 269, 3, 40],⟨areaIndex (2,4,7),true,(124231/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[295, 20, 13, 283, 289, 274, 222],⟨areaIndex (2,4,8),true,(55953/250000)⟩⟩, .regular ⟨.polynomial 55,[41, 284, 9, 275, 291, 21, 223],⟨areaIndex (4,8,9),true,(9249/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(9249/40000)⟩, ⟨areaIndex (2,4,8),true,(55953/250000)⟩, ⟨areaIndex (2,4,7),true,(124231/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(164223/1000000)⟩, ⟨areaIndex (4,5,8),true,(99541/1000000)⟩, ⟨areaIndex (4,7,8),true,(93913/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(132371/1000000)⟩, ⟨areaIndex (3,7,9),true,(50477/500000)⟩, ⟨areaIndex (2,3,7),true,(9271/62500)⟩,
   ⟨areaIndex (3,5,9),true,(70621/250000)⟩, ⟨areaIndex (0,3,9),true,(55821/200000)⟩, ⟨areaIndex (1,2,3),false,(248963/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[276, 275, 4],⟨areaIndex (1,4,5),true,(285541/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 3, 269],⟨areaIndex (2,3,4),true,(365567/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 272, 6],⟨areaIndex (2,4,5),true,(416353/1000000)⟩⟩, .regular ⟨.polynomial 13,[271, 268, 9],⟨areaIndex (3,4,5),true,(318371/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[272, 267, 9],⟨areaIndex (3,4,8),true,(279913/1000000)⟩⟩, .regular ⟨.polynomial 45,[273, 12, 265],⟨areaIndex (3,4,9),true,(143477/500000)⟩⟩,
   .regular ⟨.polynomial 15,[33],⟨areaIndex (1,3,4),false,(137833/200000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (3,5,9),false,(135231/250000)⟩⟩,
   .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [18, 232] ⟨areaIndex (1,3,9),true,(195619/1000000)⟩, .support 51 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [287, 1] ⟨areaIndex (1,5,9),true,(110313/500000)⟩,
   .support 35 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [27, 40] ⟨areaIndex (1,2,7),true,(174303/1000000)⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,5),false,(681629/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(681629/1000000)⟩, ⟨areaIndex (1,2,7),true,(174303/1000000)⟩, ⟨areaIndex (1,5,9),true,(110313/500000)⟩,
   ⟨areaIndex (1,3,9),true,(195619/1000000)⟩, ⟨areaIndex (3,5,9),false,(135231/250000)⟩, ⟨areaIndex (1,3,4),false,(137833/200000)⟩,
   ⟨areaIndex (3,4,9),true,(143477/500000)⟩, ⟨areaIndex (3,4,8),true,(279913/1000000)⟩, ⟨areaIndex (3,4,5),true,(318371/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(416353/1000000)⟩, ⟨areaIndex (2,3,4),true,(365567/1000000)⟩, ⟨areaIndex (1,4,5),true,(285541/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 19,[10],⟨areaIndex (2,4,5),false,(634433/1000000)⟩⟩, .regular ⟨.polynomial 19,[10],⟨areaIndex (2,3,4),false,(583647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[270, 290, 299, 45, 24, 5, 8],⟨areaIndex (3,8,9),true,(231593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,5, false⟩,[8, 283, 18, 248, 31, 3, 2],⟨areaIndex (2,5,7),false,(276679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[260, 20, 291, 292, 31, 14, 289],⟨areaIndex (2,3,8),true,(9581/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[261, 21, 292, 293, 6, 19, 41],⟨areaIndex (2,7,8),true,(174441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[4, 286, 20, 26, 15, 14],⟨areaIndex (4,5,7),true,(134109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[5, 287, 21, 27, 20, 14],⟨areaIndex (4,7,8),true,(95243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[8, 284, 290, 3, 17, 16],⟨areaIndex (4,5,8),true,(25061/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 0, 291, 22, 318, 48, 315],⟨areaIndex (0,1,8),true,(124931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[9, 1, 292, 23, 8, 262],⟨areaIndex (3,4,8),false,(95399/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[7, 282, 5, 293, 10, 25],⟨areaIndex (2,4,8),false,(400303/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(400303/1000000)⟩, ⟨areaIndex (3,4,8),false,(95399/200000)⟩, ⟨areaIndex (0,1,8),true,(124931/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25061/250000)⟩, ⟨areaIndex (4,7,8),true,(95243/1000000)⟩, ⟨areaIndex (4,5,7),true,(134109/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(174441/1000000)⟩, ⟨areaIndex (2,3,8),true,(9581/40000)⟩, ⟨areaIndex (2,5,7),false,(276679/500000)⟩,
   ⟨areaIndex (3,8,9),true,(231593/1000000)⟩, ⟨areaIndex (2,3,4),false,(583647/1000000)⟩, ⟨areaIndex (2,4,5),false,(634433/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[264, 5, 289, 292, 17, 23],⟨areaIndex (1,4,7),false,(98443/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[265, 6, 290, 293, 23, 298],⟨areaIndex (2,3,7),true,(148571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[3, 6, 289, 294, 20, 11],⟨areaIndex (3,7,9),true,(101101/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 312, 303],⟨areaIndex (0,1,4),true,(310931/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 30, 296],⟨areaIndex (2,3,4),true,(182901/500000)⟩⟩, .regular ⟨.polynomial 36,[30, 299, 8],⟨areaIndex (2,4,5),true,(13033/31250)⟩⟩,
   .regular ⟨.polynomial 37,[300, 12, 289],⟨areaIndex (2,5,7),true,(360441/1000000)⟩⟩, .regular ⟨.polynomial 2,[299, 296, 12],⟨areaIndex (3,4,5),true,(320109/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[300, 295, 12],⟨areaIndex (3,4,8),true,(281243/1000000)⟩⟩, .regular ⟨.polynomial 47,[301, 6, 293],⟨areaIndex (3,4,9),true,(287101/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[331, 323, 6, 325, 258],⟨areaIndex (0,2,4),true,(529063/1000000)⟩⟩, .regular ⟨.polynomial 23,[259, 289, 332, 324, 7],⟨areaIndex (0,2,3),false,(305757/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(305757/500000)⟩, ⟨areaIndex (0,2,4),true,(529063/1000000)⟩, ⟨areaIndex (3,4,9),true,(287101/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(281243/1000000)⟩, ⟨areaIndex (3,4,5),true,(320109/1000000)⟩, ⟨areaIndex (2,5,7),true,(360441/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(13033/31250)⟩, ⟨areaIndex (2,3,4),true,(182901/500000)⟩, ⟨areaIndex (0,1,4),true,(310931/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(101101/1000000)⟩, ⟨areaIndex (2,3,7),true,(148571/1000000)⟩, ⟨areaIndex (1,4,7),false,(98443/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[260, 285, 8, 46, 325],⟨areaIndex (0,1,9),false,(16009/62500)⟩⟩, .regular ⟨.polynomial 26,[334, 316, 9, 52, 261],⟨areaIndex (1,2,4),true,(143939/500000)⟩⟩,
   .regular ⟨.polynomial 27,[335, 316, 332, 53, 262],⟨areaIndex (1,2,5),true,(185923/1000000)⟩⟩, .regular ⟨.polynomial 28,[336, 30, 335, 319, 2],⟨areaIndex (1,2,3),true,(146853/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[337, 53, 5, 320, 286],⟨areaIndex (0,2,9),true,(46879/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 313, 0, 12, 5],⟨areaIndex (2,4,9),true,(27309/200000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 314, 322, 315, 53],⟨areaIndex (2,5,9),true,(122751/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 36, 339, 14, 332],⟨areaIndex (1,2,3),false,(497171/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[340, 10, 333, 35, 37],⟨areaIndex (0,3,9),true,(70999/250000)⟩⟩, .regular ⟨.polynomial 50,[323, 11, 36, 13, 38],⟨areaIndex (3,5,9),true,(57181/200000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 311, 319, 314, 286],⟨areaIndex (2,3,7),true,(148613/1000000)⟩⟩, .regular ⟨.polynomial 41,[315, 1, 13, 312, 287],⟨areaIndex (3,7,9),true,(3179/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(3179/31250)⟩, ⟨areaIndex (2,3,7),true,(148613/1000000)⟩, ⟨areaIndex (3,5,9),true,(57181/200000)⟩,
   ⟨areaIndex (0,3,9),true,(70999/250000)⟩, ⟨areaIndex (1,2,3),false,(497171/1000000)⟩, ⟨areaIndex (2,5,9),true,(122751/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(27309/200000)⟩, ⟨areaIndex (0,2,9),true,(46879/500000)⟩, ⟨areaIndex (1,2,3),true,(146853/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(185923/1000000)⟩, ⟨areaIndex (1,2,4),true,(143939/500000)⟩, ⟨areaIndex (0,1,9),false,(16009/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 42,[18, 316, 50, 16, 34],⟨areaIndex (4,5,7),true,(134591/1000000)⟩⟩, .regular ⟨.polynomial 53,[51, 16, 50, 317, 35],⟨areaIndex (4,7,8),true,(47763/500000)⟩⟩,
   .regular ⟨.polynomial 43,[20, 314, 320, 18, 38],⟨areaIndex (4,5,8),true,(100577/1000000)⟩⟩, .regular ⟨.polynomial 54,[329, 311, 41, 319, 42, 2, 43],⟨areaIndex (1,4,7),true,(167099/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[325, 312, 9, 320, 324, 3, 44],⟨areaIndex (2,4,7),true,(15659/125000)⟩⟩, .regular ⟨.polynomial 9,[350, 20, 13, 338, 344, 329, 277],⟨areaIndex (2,4,8),true,(14079/62500)⟩⟩,
   .regular ⟨.polynomial 57,[351, 54, 334, 339, 13, 330, 30],⟨areaIndex (0,1,9),true,(97107/1000000)⟩⟩, .regular ⟨.polynomial 55,[46, 340, 10, 331, 0, 22, 279],⟨areaIndex (4,8,9),true,(47003/200000)⟩⟩,
   .regular ⟨.polynomial 44,[332, 331, 5],⟨areaIndex (1,4,5),true,(286577/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 4, 325],⟨areaIndex (2,3,4),true,(73377/200000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 328, 7],⟨areaIndex (2,4,5),true,(418841/1000000)⟩⟩, .regular ⟨.polynomial 13,[327, 324, 10],⟨areaIndex (3,4,5),true,(320591/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(320591/1000000)⟩, ⟨areaIndex (2,4,5),true,(418841/1000000)⟩, ⟨areaIndex (2,3,4),true,(73377/200000)⟩,
   ⟨areaIndex (1,4,5),true,(286577/1000000)⟩, ⟨areaIndex (4,8,9),true,(47003/200000)⟩, ⟨areaIndex (0,1,9),true,(97107/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(14079/62500)⟩, ⟨areaIndex (2,4,7),true,(15659/125000)⟩, ⟨areaIndex (1,4,7),true,(167099/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(100577/1000000)⟩, ⟨areaIndex (4,7,8),true,(47763/500000)⟩, ⟨areaIndex (4,5,7),true,(134591/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 56,[328, 323, 10],⟨areaIndex (3,4,8),true,(140763/500000)⟩⟩, .regular ⟨.polynomial 45,[329, 13, 321],⟨areaIndex (3,4,9),true,(17983/62500)⟩⟩,
   .regular ⟨.polynomial 15,[34],⟨areaIndex (1,3,4),false,(689069/1000000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (3,5,9),false,(33669/62500)⟩⟩,
   .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [19, 288] ⟨areaIndex (1,3,9),true,(199047/1000000)⟩, .support 51 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [343, 1] ⟨areaIndex (1,5,9),true,(110821/500000)⟩,
   .support 35 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [28, 41] ⟨areaIndex (1,2,7),true,(44267/250000)⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,5),false,(679409/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10],⟨areaIndex (2,4,5),false,(126623/200000)⟩⟩, .regular ⟨.polynomial 19,[10],⟨areaIndex (2,3,4),false,(581159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[326, 346, 355, 48, 25, 5, 8],⟨areaIndex (3,8,9),true,(23467/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,5, false⟩,[8, 339, 19, 304, 32, 3, 2],⟨areaIndex (2,5,7),false,(551463/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(551463/1000000)⟩, ⟨areaIndex (3,8,9),true,(23467/100000)⟩, ⟨areaIndex (2,3,4),false,(581159/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(126623/200000)⟩, ⟨areaIndex (2,3,5),false,(679409/1000000)⟩, ⟨areaIndex (1,2,7),true,(44267/250000)⟩,
   ⟨areaIndex (1,5,9),true,(110821/500000)⟩, ⟨areaIndex (1,3,9),true,(199047/1000000)⟩, ⟨areaIndex (3,5,9),false,(33669/62500)⟩,
   ⟨areaIndex (1,3,4),false,(689069/1000000)⟩, ⟨areaIndex (3,4,9),true,(17983/62500)⟩, ⟨areaIndex (3,4,8),true,(140763/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[316, 21, 347, 348, 32, 14, 345],⟨areaIndex (2,3,8),true,(48379/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[317, 22, 348, 349, 6, 20, 42],⟨areaIndex (2,7,8),true,(176101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[4, 342, 21, 27, 15, 14],⟨areaIndex (4,5,7),true,(13613/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[5, 343, 22, 28, 21, 14],⟨areaIndex (4,7,8),true,(24183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[8, 340, 346, 3, 17, 16],⟨areaIndex (4,5,8),true,(3163/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 0, 347, 23, 374, 49, 371],⟨areaIndex (0,1,8),true,(31253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[9, 1, 348, 24, 8, 318],⟨areaIndex (3,4,8),false,(237699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[7, 338, 5, 349, 10, 26],⟨areaIndex (2,4,8),false,(398449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[320, 5, 345, 348, 17, 23],⟨areaIndex (1,4,7),false,(196763/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[321, 6, 346, 349, 23, 354],⟨areaIndex (2,3,7),true,(29761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[3, 6, 345, 350, 20, 11],⟨areaIndex (3,7,9),true,(51097/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 368, 359],⟨areaIndex (0,1,4),true,(77753/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(77753/250000)⟩, ⟨areaIndex (3,7,9),true,(51097/500000)⟩, ⟨areaIndex (2,3,7),true,(29761/200000)⟩,
   ⟨areaIndex (1,4,7),false,(196763/500000)⟩, ⟨areaIndex (2,4,8),false,(398449/1000000)⟩, ⟨areaIndex (3,4,8),false,(237699/500000)⟩,
   ⟨areaIndex (0,1,8),true,(31253/250000)⟩, ⟨areaIndex (4,5,8),true,(3163/31250)⟩, ⟨areaIndex (4,7,8),true,(24183/250000)⟩,
   ⟨areaIndex (4,5,7),true,(13613/100000)⟩, ⟨areaIndex (2,7,8),true,(176101/1000000)⟩, ⟨areaIndex (2,3,8),true,(48379/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 22,[2, 31, 352],⟨areaIndex (2,3,4),true,(367077/1000000)⟩⟩, .regular ⟨.polynomial 36,[31, 355, 8],⟨areaIndex (2,4,5),true,(10487/25000)⟩⟩,
   .regular ⟨.polynomial 37,[356, 12, 345],⟨areaIndex (2,5,7),true,(362101/1000000)⟩⟩, .regular ⟨.polynomial 2,[355, 352, 12],⟨areaIndex (3,4,5),true,(32213/100000)⟩⟩,
   .regular ⟨.polynomial 52,[356, 351, 12],⟨areaIndex (3,4,8),true,(70683/250000)⟩⟩, .regular ⟨.polynomial 47,[357, 6, 349],⟨areaIndex (3,4,9),true,(144097/500000)⟩⟩,
   .regular ⟨.polynomial 23,[387, 379, 6, 381, 314],⟨areaIndex (0,2,4),true,(264573/500000)⟩⟩, .regular ⟨.polynomial 23,[315, 345, 388, 380, 7],⟨areaIndex (0,2,3),false,(305677/500000)⟩⟩,
   .regular ⟨.polynomial 24,[316, 341, 8, 47, 381],⟨areaIndex (0,1,9),false,(253919/1000000)⟩⟩, .regular ⟨.polynomial 26,[390, 372, 9, 53, 317],⟨areaIndex (1,2,4),true,(291259/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[391, 372, 388, 54, 318],⟨areaIndex (1,2,5),true,(186923/1000000)⟩⟩, .regular ⟨.polynomial 28,[392, 30, 391, 375, 2],⟨areaIndex (1,2,3),true,(29879/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(29879/200000)⟩, ⟨areaIndex (1,2,5),true,(186923/1000000)⟩, ⟨areaIndex (1,2,4),true,(291259/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(253919/1000000)⟩, ⟨areaIndex (0,2,3),false,(305677/500000)⟩, ⟨areaIndex (0,2,4),true,(264573/500000)⟩,
   ⟨areaIndex (3,4,9),true,(144097/500000)⟩, ⟨areaIndex (3,4,8),true,(70683/250000)⟩, ⟨areaIndex (3,4,5),true,(32213/100000)⟩,
   ⟨areaIndex (2,5,7),true,(362101/1000000)⟩, ⟨areaIndex (2,4,5),true,(10487/25000)⟩, ⟨areaIndex (2,3,4),true,(367077/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 48,[393, 54, 5, 376, 342],⟨areaIndex (0,2,9),true,(93817/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 369, 0, 12, 5],⟨areaIndex (2,4,9),true,(5473/40000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 370, 378, 371, 54],⟨areaIndex (2,5,9),true,(197/1600)⟩⟩, .regular ⟨.polynomial 39,[7, 36, 395, 14, 388],⟨areaIndex (1,2,3),false,(15517/31250)⟩⟩,
   .regular ⟨.polynomial 30,[396, 10, 389, 35, 37],⟨areaIndex (0,3,9),true,(14391/50000)⟩⟩, .regular ⟨.polynomial 50,[379, 11, 36, 13, 38],⟨areaIndex (3,5,9),true,(288863/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 367, 375, 370, 342],⟨areaIndex (2,3,7),true,(148839/1000000)⟩⟩, .regular ⟨.polynomial 41,[371, 1, 13, 368, 343],⟨areaIndex (3,7,9),true,(102447/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 372, 51, 16, 34],⟨areaIndex (4,5,7),true,(34141/250000)⟩⟩, .regular ⟨.polynomial 53,[52, 16, 51, 373, 35],⟨areaIndex (4,7,8),true,(3031/31250)⟩⟩,
   .regular ⟨.polynomial 43,[20, 370, 376, 18, 38],⟨areaIndex (4,5,8),true,(50757/500000)⟩⟩, .regular ⟨.polynomial 54,[385, 367, 41, 375, 42, 2, 43],⟨areaIndex (1,4,7),true,(42387/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(42387/250000)⟩, ⟨areaIndex (4,5,8),true,(50757/500000)⟩, ⟨areaIndex (4,7,8),true,(3031/31250)⟩,
   ⟨areaIndex (4,5,7),true,(34141/250000)⟩, ⟨areaIndex (3,7,9),true,(102447/1000000)⟩, ⟨areaIndex (2,3,7),true,(148839/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(288863/1000000)⟩, ⟨areaIndex (0,3,9),true,(14391/50000)⟩, ⟨areaIndex (1,2,3),false,(15517/31250)⟩,
   ⟨areaIndex (2,5,9),true,(197/1600)⟩, ⟨areaIndex (2,4,9),true,(5473/40000)⟩, ⟨areaIndex (0,2,9),true,(93817/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 31,[381, 368, 9, 376, 380, 3, 44],⟨areaIndex (2,4,7),true,(63097/500000)⟩⟩, .regular ⟨.polynomial 9,[406, 20, 13, 394, 400, 385, 333],⟨areaIndex (2,4,8),true,(226489/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[407, 54, 390, 395, 13, 386, 30],⟨areaIndex (0,1,9),true,(98457/1000000)⟩⟩, .regular ⟨.polynomial 55,[46, 396, 10, 387, 0, 22, 335],⟨areaIndex (4,8,9),true,(238939/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 3, 380],⟨areaIndex (2,3,4),true,(368033/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 383, 6],⟨areaIndex (2,4,5),true,(421003/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[382, 379, 9],⟨areaIndex (3,4,5),true,(80641/250000)⟩⟩, .regular ⟨.polynomial 56,[383, 378, 9],⟨areaIndex (3,4,8),true,(17687/62500)⟩⟩,
   .regular ⟨.polynomial 45,[384, 12, 376],⟨areaIndex (3,4,9),true,(288447/1000000)⟩⟩, .regular ⟨.polynomial 15,[33],⟨areaIndex (1,3,4),false,(172247/250000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (3,5,9),false,(536731/1000000)⟩⟩, .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [18, 343] ⟨areaIndex (1,3,9),true,(201727/1000000)⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(201727/1000000)⟩, ⟨areaIndex (3,5,9),false,(536731/1000000)⟩, ⟨areaIndex (1,3,4),false,(172247/250000)⟩,
   ⟨areaIndex (3,4,9),true,(288447/1000000)⟩, ⟨areaIndex (3,4,8),true,(17687/62500)⟩, ⟨areaIndex (3,4,5),true,(80641/250000)⟩,
   ⟨areaIndex (2,4,5),true,(421003/1000000)⟩, ⟨areaIndex (2,3,4),true,(368033/1000000)⟩, ⟨areaIndex (4,8,9),true,(238939/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(98457/1000000)⟩, ⟨areaIndex (2,4,8),true,(226489/1000000)⟩, ⟨areaIndex (2,4,7),true,(63097/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.support 51 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [398, 1] ⟨areaIndex (1,5,9),true,(44509/200000)⟩, .support 35 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [27, 40] ⟨areaIndex (1,2,7),true,(179217/1000000)⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,5),false,(169359/250000)⟩⟩, .regular ⟨.polynomial 19,[10],⟨areaIndex (2,4,5),false,(631967/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10],⟨areaIndex (2,3,4),false,(578997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[381, 401, 410, 47, 24, 5, 8],⟨areaIndex (3,8,9),true,(237103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,5, false⟩,[8, 394, 18, 359, 31, 3, 2],⟨areaIndex (2,5,7),false,(109961/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[371, 20, 402, 403, 31, 14, 400],⟨areaIndex (2,3,8),true,(39/160)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[372, 21, 403, 404, 6, 19, 41],⟨areaIndex (2,7,8),true,(44369/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[4, 397, 20, 26, 15, 14],⟨areaIndex (4,5,7),true,(68963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[5, 398, 21, 27, 20, 14],⟨areaIndex (4,7,8),true,(49029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[8, 395, 401, 3, 17, 16],⟨areaIndex (4,5,8),true,(51039/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(51039/500000)⟩, ⟨areaIndex (4,7,8),true,(49029/500000)⟩, ⟨areaIndex (4,5,7),true,(68963/500000)⟩,
   ⟨areaIndex (2,7,8),true,(44369/250000)⟩, ⟨areaIndex (2,3,8),true,(39/160)⟩, ⟨areaIndex (2,5,7),false,(109961/200000)⟩,
   ⟨areaIndex (3,8,9),true,(237103/1000000)⟩, ⟨areaIndex (2,3,4),false,(578997/1000000)⟩, ⟨areaIndex (2,4,5),false,(631967/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(169359/250000)⟩, ⟨areaIndex (1,2,7),true,(179217/1000000)⟩, ⟨areaIndex (1,5,9),true,(44509/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 0, 402, 22, 429, 48, 426],⟨areaIndex (0,1,8),true,(62541/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[9, 1, 403, 23, 8, 373],⟨areaIndex (3,4,8),false,(237013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[7, 393, 5, 404, 10, 25],⟨areaIndex (2,4,8),false,(198413/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[375, 5, 400, 403, 39, 41, 40],⟨areaIndex (1,2,7),true,(181243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[376, 6, 401, 404, 23, 409],⟨areaIndex (2,3,7),true,(149009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[3, 6, 400, 405, 20, 11],⟨areaIndex (3,7,9),true,(25777/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 423, 414],⟨areaIndex (0,1,4),true,(155541/500000)⟩⟩, .regular ⟨.polynomial 22,[2, 30, 407],⟨areaIndex (2,3,4),true,(368203/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 410, 8],⟨areaIndex (2,4,5),true,(421567/1000000)⟩⟩, .regular ⟨.polynomial 37,[411, 12, 400],⟨areaIndex (2,5,7),true,(90869/250000)⟩⟩,
   .regular ⟨.polynomial 2,[410, 407, 12],⟨areaIndex (3,4,5),true,(161963/500000)⟩⟩, .regular ⟨.polynomial 52,[411, 406, 12],⟨areaIndex (3,4,8),true,(142029/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(142029/500000)⟩, ⟨areaIndex (3,4,5),true,(161963/500000)⟩, ⟨areaIndex (2,5,7),true,(90869/250000)⟩,
   ⟨areaIndex (2,4,5),true,(421567/1000000)⟩, ⟨areaIndex (2,3,4),true,(368203/1000000)⟩, ⟨areaIndex (0,1,4),true,(155541/500000)⟩,
   ⟨areaIndex (3,7,9),true,(25777/250000)⟩, ⟨areaIndex (2,3,7),true,(149009/1000000)⟩, ⟨areaIndex (1,2,7),true,(181243/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(198413/500000)⟩, ⟨areaIndex (3,4,8),false,(237013/500000)⟩, ⟨areaIndex (0,1,8),true,(62541/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 47,[412, 6, 404],⟨areaIndex (3,4,9),true,(72277/250000)⟩⟩, .regular ⟨.polynomial 23,[442, 434, 6, 436, 369],⟨areaIndex (0,2,4),true,(264609/500000)⟩⟩,
   .regular ⟨.polynomial 23,[370, 400, 443, 435, 7],⟨areaIndex (0,2,3),false,(611217/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 46, 36, 436, 371],⟨areaIndex (0,4,9),true,(515897/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[372, 397, 9, 47, 437],⟨areaIndex (0,1,9),false,(15761/62500)⟩⟩, .regular ⟨.polynomial 26,[446, 428, 10, 53, 373],⟨areaIndex (1,2,4),true,(293877/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[447, 428, 444, 54, 374],⟨areaIndex (1,2,5),true,(37539/200000)⟩⟩, .regular ⟨.polynomial 28,[448, 31, 447, 431, 2],⟨areaIndex (1,2,3),true,(18927/125000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 32, 41, 431, 376],⟨areaIndex (1,4,9),true,(35541/100000)⟩⟩, .regular ⟨.polynomial 48,[450, 55, 7, 433, 399],⟨areaIndex (0,2,9),true,(93867/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 426, 0, 14, 7],⟨areaIndex (2,4,9),true,(137069/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 427, 435, 428, 55],⟨areaIndex (2,5,9),true,(4937/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(4937/40000)⟩, ⟨areaIndex (2,4,9),true,(137069/1000000)⟩, ⟨areaIndex (0,2,9),true,(93867/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(35541/100000)⟩, ⟨areaIndex (1,2,3),true,(18927/125000)⟩, ⟨areaIndex (1,2,5),true,(37539/200000)⟩,
   ⟨areaIndex (1,2,4),true,(293877/1000000)⟩, ⟨areaIndex (0,1,9),false,(15761/62500)⟩, ⟨areaIndex (0,4,9),true,(515897/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(611217/1000000)⟩, ⟨areaIndex (0,2,4),true,(264609/500000)⟩, ⟨areaIndex (3,4,9),true,(72277/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 39,[9, 38, 452, 16, 445],⟨areaIndex (1,2,3),false,(247999/500000)⟩⟩, .regular ⟨.polynomial 30,[453, 12, 446, 37, 39],⟨areaIndex (0,3,9),true,(29083/100000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 423, 431, 426, 398],⟨areaIndex (2,3,7),true,(149039/1000000)⟩⟩, .regular ⟨.polynomial 59,[427, 33, 14, 422, 25],⟨areaIndex (3,7,9),true,(51619/500000)⟩⟩,
   .regular ⟨.polynomial 60,[409, 35, 14, 15, 449],⟨areaIndex (2,4,9),false,(100161/200000)⟩⟩, .regular ⟨.polynomial 42,[20, 429, 52, 18, 36],⟨areaIndex (4,5,7),true,(138313/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[53, 18, 52, 430, 37],⟨areaIndex (4,7,8),true,(9829/100000)⟩⟩, .regular ⟨.polynomial 43,[22, 427, 433, 20, 40],⟨areaIndex (4,5,8),true,(102343/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[442, 424, 43, 432, 44, 2, 45],⟨areaIndex (1,4,7),true,(171667/1000000)⟩⟩, .regular ⟨.polynomial 31,[438, 425, 9, 433, 437, 3, 46],⟨areaIndex (2,4,7),true,(127013/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[463, 22, 14, 451, 457, 442, 390],⟨areaIndex (2,4,8),true,(113753/500000)⟩⟩, .regular ⟨.polynomial 57,[464, 55, 447, 452, 13, 443, 32],⟨areaIndex (0,1,9),true,(99791/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(99791/1000000)⟩, ⟨areaIndex (2,4,8),true,(113753/500000)⟩, ⟨areaIndex (2,4,7),true,(127013/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(171667/1000000)⟩, ⟨areaIndex (4,5,8),true,(102343/1000000)⟩, ⟨areaIndex (4,7,8),true,(9829/100000)⟩,
   ⟨areaIndex (4,5,7),true,(138313/1000000)⟩, ⟨areaIndex (2,4,9),false,(100161/200000)⟩, ⟨areaIndex (3,7,9),true,(51619/500000)⟩,
   ⟨areaIndex (2,3,7),true,(149039/1000000)⟩, ⟨areaIndex (0,3,9),true,(29083/100000)⟩, ⟨areaIndex (1,2,3),false,(247999/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 55,[48, 453, 10, 444, 0, 24, 392],⟨areaIndex (4,8,9),true,(121167/500000)⟩⟩, .regular ⟨.polynomial 44,[445, 444, 5],⟨areaIndex (1,4,5),true,(288343/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 4, 438],⟨areaIndex (2,3,4),true,(92263/250000)⟩⟩, .regular ⟨.polynomial 33,[4, 441, 7],⟨areaIndex (2,4,5),true,(422849/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[440, 437, 10],⟨areaIndex (3,4,5),true,(324313/1000000)⟩⟩, .regular ⟨.polynomial 56,[441, 436, 10],⟨areaIndex (3,4,8),true,(28429/100000)⟩⟩,
   .regular ⟨.polynomial 45,[442, 14, 434],⟨areaIndex (3,4,9),true,(144619/500000)⟩⟩, .regular ⟨.polynomial 15,[36],⟨areaIndex (1,3,4),false,(344459/500000)⟩⟩,
   .regular ⟨.polynomial 61,[1],⟨areaIndex (4,5,9),false,(570057/1000000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (3,5,9),false,(267491/500000)⟩⟩,
   .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [20, 402] ⟨areaIndex (1,3,9),true,(50959/250000)⟩, .support 51 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [457, 1] ⟨areaIndex (1,5,9),true,(44669/200000)⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(44669/200000)⟩, ⟨areaIndex (1,3,9),true,(50959/250000)⟩, ⟨areaIndex (3,5,9),false,(267491/500000)⟩,
   ⟨areaIndex (4,5,9),false,(570057/1000000)⟩, ⟨areaIndex (1,3,4),false,(344459/500000)⟩, ⟨areaIndex (3,4,9),true,(144619/500000)⟩,
   ⟨areaIndex (3,4,8),true,(28429/100000)⟩, ⟨areaIndex (3,4,5),true,(324313/1000000)⟩, ⟨areaIndex (2,4,5),true,(422849/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(92263/250000)⟩, ⟨areaIndex (1,4,5),true,(288343/1000000)⟩, ⟨areaIndex (4,8,9),true,(121167/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,5),false,(675687/1000000)⟩⟩, .regular ⟨.polynomial 19,[10],⟨areaIndex (2,4,5),false,(157737/250000)⟩⟩,
   .regular ⟨.polynomial 19,[10],⟨areaIndex (2,3,4),false,(577151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[439, 459, 468, 50, 25, 4, 8],⟨areaIndex (3,8,9),true,(7471/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[436, 10, 469, 269, 408, 8],⟨areaIndex (1,3,8),false,(470339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[399, 22, 467, 470, 482, 35, 49],⟨areaIndex (1,2,8),true,(147459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[400, 23, 468, 471, 482, 465, 419],⟨areaIndex (1,3,8),true,(14457/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,5, false⟩,[11, 455, 22, 420, 36, 6, 5],⟨areaIndex (2,5,7),false,(548351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[432, 24, 463, 464, 36, 17, 461],⟨areaIndex (2,3,8),true,(61311/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[433, 25, 464, 465, 53, 23, 47],⟨areaIndex (2,7,8),true,(178707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 458, 24, 31, 4, 3, 466],⟨areaIndex (1,7,8),true,(132213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[8, 459, 25, 32, 19, 18],⟨areaIndex (4,5,7),true,(139507/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(139507/1000000)⟩, ⟨areaIndex (1,7,8),true,(132213/1000000)⟩, ⟨areaIndex (2,7,8),true,(178707/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(61311/250000)⟩, ⟨areaIndex (2,5,7),false,(548351/1000000)⟩, ⟨areaIndex (1,3,8),true,(14457/62500)⟩,
   ⟨areaIndex (1,2,8),true,(147459/1000000)⟩, ⟨areaIndex (1,3,8),false,(470339/1000000)⟩, ⟨areaIndex (3,8,9),true,(7471/31250)⟩,
   ⟨areaIndex (2,3,4),false,(577151/1000000)⟩, ⟨areaIndex (2,4,5),false,(157737/250000)⟩, ⟨areaIndex (2,3,5),false,(675687/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[9, 460, 26, 33, 25, 18],⟨areaIndex (4,7,8),true,(49611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 457, 463, 4, 12],⟨areaIndex (2,3,8),false,(489687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[13, 458, 464, 5, 435, 16],⟨areaIndex (3,8,9),false,(21899/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 459, 465, 6, 23, 22],⟨areaIndex (4,5,8),true,(102837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[15, 460, 466, 7, 35, 21, 19],⟨areaIndex (4,8,9),false,(221127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 1, 467, 30, 494, 58, 491],⟨areaIndex (0,1,8),true,(15643/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[16, 2, 468, 31, 15, 438],⟨areaIndex (3,4,8),false,(472859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[17, 3, 469, 32, 18, 26],⟨areaIndex (3,5,8),false,(71163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[12, 459, 10, 470, 18, 34],⟨areaIndex (2,4,8),false,(39539/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[441, 9, 466, 469, 49, 51, 50],⟨areaIndex (1,2,7),true,(45787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[442, 10, 467, 470, 26, 32],⟨areaIndex (1,4,7),false,(78623/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[443, 11, 468, 471, 24, 50, 23],⟨areaIndex (1,7,9),true,(234209/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(234209/1000000)⟩, ⟨areaIndex (1,4,7),false,(78623/200000)⟩, ⟨areaIndex (1,2,7),true,(45787/250000)⟩,
   ⟨areaIndex (2,4,8),false,(39539/100000)⟩, ⟨areaIndex (3,5,8),false,(71163/250000)⟩, ⟨areaIndex (3,4,8),false,(472859/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(15643/125000)⟩, ⟨areaIndex (4,8,9),false,(221127/500000)⟩, ⟨areaIndex (4,5,8),true,(102837/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(21899/50000)⟩, ⟨areaIndex (2,3,8),false,(489687/1000000)⟩, ⟨areaIndex (4,7,8),true,(49611/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[444, 12, 469, 472, 33, 477],⟨areaIndex (2,3,7),true,(14919/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[445, 13, 470, 473, 22, 33],⟨areaIndex (2,4,7),false,(297153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[7, 13, 469, 474, 31, 22],⟨areaIndex (3,7,9),true,(20781/200000)⟩⟩, .regular ⟨.polynomial 20,[9, 492, 483],⟨areaIndex (0,1,4),true,(38893/125000)⟩⟩,
   .regular ⟨.polynomial 62,[484, 483, 12],⟨areaIndex (1,4,5),true,(288837/1000000)⟩⟩, .regular ⟨.polynomial 63,[484, 18, 468],⟨areaIndex (1,5,7),true,(318213/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 44, 478],⟨areaIndex (2,3,4),true,(369203/1000000)⟩⟩, .regular ⟨.polynomial 36,[44, 481, 15],⟨areaIndex (2,4,5),true,(423343/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[482, 22, 471],⟨areaIndex (2,5,7),true,(364707/1000000)⟩⟩, .regular ⟨.polynomial 2,[481, 478, 21],⟨areaIndex (3,4,5),true,(325507/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[482, 477, 21],⟨areaIndex (3,4,8),true,(142611/500000)⟩⟩, .regular ⟨.polynomial 47,[483, 8, 475],⟨areaIndex (3,4,9),true,(57981/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(57981/200000)⟩, ⟨areaIndex (3,4,8),true,(142611/500000)⟩, ⟨areaIndex (3,4,5),true,(325507/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(364707/1000000)⟩, ⟨areaIndex (2,4,5),true,(423343/1000000)⟩, ⟨areaIndex (2,3,4),true,(369203/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(318213/1000000)⟩, ⟨areaIndex (1,4,5),true,(288837/1000000)⟩, ⟨areaIndex (0,1,4),true,(38893/125000)⟩,
   ⟨areaIndex (3,7,9),true,(20781/200000)⟩, ⟨areaIndex (2,4,7),false,(297153/1000000)⟩, ⟨areaIndex (2,3,7),true,(14919/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 23,[513, 505, 8, 507, 440],⟨areaIndex (0,2,4),true,(529281/1000000)⟩⟩, .regular ⟨.polynomial 23,[441, 471, 514, 506, 9],⟨areaIndex (0,2,3),false,(122219/200000)⟩⟩,
   .regular ⟨.polynomial 64,[515, 303, 20, 509, 442],⟨areaIndex (0,2,8),true,(178403/1000000)⟩⟩, .regular ⟨.polynomial 65,[70, 473, 516, 71, 11],⟨areaIndex (0,2,9),false,(260177/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 62, 52, 509, 444],⟨areaIndex (0,4,9),true,(261021/500000)⟩⟩, .regular ⟨.polynomial 24,[445, 470, 53, 510, 13],⟨areaIndex (0,3,9),false,(125531/200000)⟩⟩,
   .regular ⟨.polynomial 24,[446, 471, 14, 64, 511],⟨areaIndex (0,1,9),false,(250801/1000000)⟩⟩, .regular ⟨.polynomial 66,[517, 65, 55, 297, 447],⟨areaIndex (0,5,9),true,(203081/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[26, 66, 56, 309, 448],⟨areaIndex (0,8,9),true,(86487/500000)⟩⟩, .regular ⟨.polynomial 26,[522, 504, 17, 73, 449],⟨areaIndex (1,2,4),true,(147981/500000)⟩⟩,
   .regular ⟨.polynomial 27,[523, 504, 520, 74, 450],⟨areaIndex (1,2,5),true,(18831/100000)⟩⟩, .regular ⟨.polynomial 28,[524, 48, 523, 507, 4],⟨areaIndex (1,2,3),true,(38257/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(38257/250000)⟩, ⟨areaIndex (1,2,5),true,(18831/100000)⟩, ⟨areaIndex (1,2,4),true,(147981/500000)⟩,
   ⟨areaIndex (0,8,9),true,(86487/500000)⟩, ⟨areaIndex (0,5,9),true,(203081/1000000)⟩, ⟨areaIndex (0,1,9),false,(250801/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(125531/200000)⟩, ⟨areaIndex (0,4,9),true,(261021/500000)⟩, ⟨areaIndex (0,2,9),false,(260177/500000)⟩,
   ⟨areaIndex (0,2,8),true,(178403/1000000)⟩, ⟨areaIndex (0,2,3),false,(122219/200000)⟩, ⟨areaIndex (0,2,4),true,(529281/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 68,[5, 474, 525, 75, 20],⟨areaIndex (1,2,9),false,(212841/500000)⟩⟩, .regular ⟨.polynomial 58,[21, 50, 61, 508, 453],⟨areaIndex (1,4,9),true,(22477/62500)⟩⟩,
   .regular ⟨.polynomial 48,[527, 75, 13, 510, 476],⟨areaIndex (0,2,9),true,(9391/100000)⟩⟩, .regular ⟨.polynomial 38,[14, 503, 0, 20, 13],⟨areaIndex (2,4,9),true,(68643/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 504, 512, 505, 75],⟨areaIndex (2,5,9),true,(30919/250000)⟩⟩, .regular ⟨.polynomial 39,[15, 57, 529, 22, 522],⟨areaIndex (1,2,3),false,(247757/500000)⟩⟩,
   .regular ⟨.polynomial 30,[530, 18, 523, 55, 58],⟨areaIndex (0,3,9),true,(146613/500000)⟩⟩, .regular ⟨.polynomial 30,[13, 59, 531, 19, 524],⟨areaIndex (1,3,9),false,(66977/125000)⟩⟩,
   .regular ⟨.polynomial 50,[514, 20, 57, 22, 60],⟨areaIndex (3,5,9),true,(18333/62500)⟩⟩, .regular ⟨.polynomial 6,[26, 502, 510, 505, 477],⟨areaIndex (2,3,7),true,(4663/31250)⟩⟩,
   .regular ⟨.polynomial 59,[506, 54, 22, 501, 39],⟨areaIndex (3,7,9),true,(104037/1000000)⟩⟩, .regular ⟨.polynomial 69,[488, 63, 31, 23, 528],⟨areaIndex (1,4,9),false,(22757/31250)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(22757/31250)⟩, ⟨areaIndex (3,7,9),true,(104037/1000000)⟩, ⟨areaIndex (2,3,7),true,(4663/31250)⟩,
   ⟨areaIndex (3,5,9),true,(18333/62500)⟩, ⟨areaIndex (1,3,9),false,(66977/125000)⟩, ⟨areaIndex (0,3,9),true,(146613/500000)⟩,
   ⟨areaIndex (1,2,3),false,(247757/500000)⟩, ⟨areaIndex (2,5,9),true,(30919/250000)⟩, ⟨areaIndex (2,4,9),true,(68643/500000)⟩,
   ⟨areaIndex (0,2,9),true,(9391/100000)⟩, ⟨areaIndex (1,4,9),true,(22477/62500)⟩, ⟨areaIndex (1,2,9),false,(212841/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 60,[489, 57, 23, 24, 529],⟨areaIndex (2,4,9),false,(497871/1000000)⟩⟩, .regular ⟨.polynomial 70,[32, 25, 11, 27, 65],⟨areaIndex (4,5,9),true,(72867/250000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 510, 76, 28, 59],⟨areaIndex (4,5,7),true,(139849/1000000)⟩⟩, .regular ⟨.polynomial 53,[77, 28, 76, 511, 60],⟨areaIndex (4,7,8),true,(99427/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[32, 508, 514, 30, 63],⟨areaIndex (4,5,8),true,(103069/1000000)⟩⟩, .regular ⟨.polynomial 71,[494, 60, 29, 47, 10, 521, 534],⟨areaIndex (1,8,9),false,(24717/50000)⟩⟩,
   .regular ⟨.polynomial 72,[495, 65, 30, 312, 11, 34, 535],⟨areaIndex (2,5,9),false,(36153/62500)⟩⟩, .regular ⟨.polynomial 73,[543, 81, 536, 45, 39, 9, 71],⟨areaIndex (0,2,7),true,(72599/250000)⟩⟩,
   .regular ⟨.polynomial 74,[497, 54, 32, 29, 13, 81, 537],⟨areaIndex (2,8,9),false,(439363/1000000)⟩⟩, .regular ⟨.polynomial 54,[527, 509, 69, 517, 70, 6, 71],⟨areaIndex (1,4,7),true,(86749/500000)⟩⟩,
   .regular ⟨.polynomial 31,[72, 44, 17, 518, 522, 7, 523],⟨areaIndex (4,7,9),false,(71327/250000)⟩⟩, .regular ⟨.polynomial 31,[524, 511, 18, 519, 523, 8, 73],⟨areaIndex (2,4,7),true,(127739/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(127739/1000000)⟩, ⟨areaIndex (4,7,9),false,(71327/250000)⟩, ⟨areaIndex (1,4,7),true,(86749/500000)⟩,
   ⟨areaIndex (2,8,9),false,(439363/1000000)⟩, ⟨areaIndex (0,2,7),true,(72599/250000)⟩, ⟨areaIndex (2,5,9),false,(36153/62500)⟩,
   ⟨areaIndex (1,8,9),false,(24717/50000)⟩, ⟨areaIndex (4,5,8),true,(103069/1000000)⟩, ⟨areaIndex (4,7,8),true,(99427/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(139849/1000000)⟩, ⟨areaIndex (4,5,9),true,(72867/250000)⟩, ⟨areaIndex (2,4,9),false,(497871/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 9,[476, 51, 549, 37, 24, 537, 543],⟨areaIndex (1,4,8),false,(128127/500000)⟩⟩, .regular ⟨.polynomial 9,[550, 38, 25, 538, 544, 529, 477],⟨areaIndex (2,4,8),true,(4567/20000)⟩⟩,
   .regular ⟨.polynomial 57,[551, 85, 534, 539, 23, 530, 53],⟨areaIndex (0,1,9),true,(50481/500000)⟩⟩, .regular ⟨.polynomial 55,[76, 540, 20, 531, 0, 40, 479],⟨areaIndex (4,8,9),true,(122587/500000)⟩⟩,
   .regular ⟨.polynomial 75,[40, 43, 24, 521, 528, 13, 73],⟨areaIndex (5,7,9),true,(4557/20000)⟩⟩, .regular ⟨.polynomial 76,[553, 517, 546, 53, 49, 18, 81],⟨areaIndex (0,7,9),true,(311117/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[543, 540, 14],⟨areaIndex (0,4,7),true,(285427/1000000)⟩⟩, .regular ⟨.polynomial 77,[473, 541, 15],⟨areaIndex (0,4,8),false,(301301/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[84, 504, 46],⟨areaIndex (1,3,5),false,(896181/1000000)⟩⟩, .regular ⟨.polynomial 44,[537, 536, 16],⟨areaIndex (1,4,5),true,(289069/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[24, 10, 530],⟨areaIndex (2,3,4),true,(73991/200000)⟩⟩, .regular ⟨.polynomial 33,[9, 533, 18],⟨areaIndex (2,4,5),true,(424419/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(424419/1000000)⟩, ⟨areaIndex (2,3,4),true,(73991/200000)⟩, ⟨areaIndex (1,4,5),true,(289069/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(896181/1000000)⟩, ⟨areaIndex (0,4,8),false,(301301/1000000)⟩, ⟨areaIndex (0,4,7),true,(285427/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(311117/1000000)⟩, ⟨areaIndex (5,7,9),true,(4557/20000)⟩, ⟨areaIndex (4,8,9),true,(122587/500000)⟩,
   ⟨areaIndex (0,1,9),true,(50481/500000)⟩, ⟨areaIndex (2,4,8),true,(4567/20000)⟩, ⟨areaIndex (1,4,8),false,(128127/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 33,[82, 10, 534],⟨areaIndex (4,5,8),false,(154799/500000)⟩⟩, .regular ⟨.polynomial 13,[533, 530, 22],⟨areaIndex (3,4,5),true,(325849/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[534, 529, 22],⟨areaIndex (3,4,8),true,(285427/1000000)⟩⟩, .regular ⟨.polynomial 45,[535, 28, 527],⟨areaIndex (3,4,9),true,(290037/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[60],⟨areaIndex (1,3,4),false,(86107/125000)⟩⟩, .regular ⟨.polynomial 61,[27],⟨areaIndex (3,4,9),false,(567827/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[2],⟨areaIndex (4,5,9),false,(284629/500000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (3,5,9),false,(266723/500000)⟩⟩,
   .support 17 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [37, 496] ⟨areaIndex (1,3,9),true,(51379/250000)⟩, .support 51 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [551, 1] ⟨areaIndex (1,5,9),true,(14003/62500)⟩,
   .regular ⟨.polynomial 18,[8],⟨areaIndex (2,3,5),false,(674151/1000000)⟩⟩, .regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,5),false,(126009/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(126009/200000)⟩, ⟨areaIndex (2,3,5),false,(674151/1000000)⟩, ⟨areaIndex (1,5,9),true,(14003/62500)⟩,
   ⟨areaIndex (1,3,9),true,(51379/250000)⟩, ⟨areaIndex (3,5,9),false,(266723/500000)⟩, ⟨areaIndex (4,5,9),false,(284629/500000)⟩,
   ⟨areaIndex (3,4,9),false,(567827/1000000)⟩, ⟨areaIndex (1,3,4),false,(86107/125000)⟩, ⟨areaIndex (3,4,9),true,(290037/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(285427/1000000)⟩, ⟨areaIndex (3,4,5),true,(325849/1000000)⟩, ⟨areaIndex (4,5,8),false,(154799/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 19,[12],⟨areaIndex (2,3,4),false,(575581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[533, 553, 562, 79, 42, 4, 9],⟨areaIndex (3,8,9),true,(6017/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[534, 554, 563, 80, 20, 74, 538],⟨areaIndex (7,8,9),true,(155723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[533, 25, 564, 60, 48, 528],⟨areaIndex (0,8,9),false,(260119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,2, true⟩,[534, 26, 565, 61, 538, 526],⟨areaIndex (1,2,8),false,(454279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[533, 549, 22, 360, 505, 537],⟨areaIndex (0,1,7),false,(38833/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[534, 550, 23, 361, 534],⟨areaIndex (0,3,7),false,(412723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, true⟩,[535, 551, 24, 362, 507, 14],⟨areaIndex (1,3,7),false,(39533/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, false⟩,[536, 552, 25, 363, 358, 524],⟨areaIndex (3,5,7),false,(46387/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[537, 18, 570, 370, 509, 541],⟨areaIndex (0,1,8),false,(19619/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[538, 19, 571, 371, 68, 540],⟨areaIndex (0,2,8),false,(506019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,3, true⟩,[539, 20, 572, 372, 539],⟨areaIndex (0,3,8),false,(412723/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(412723/1000000)⟩, ⟨areaIndex (0,2,8),false,(506019/1000000)⟩, ⟨areaIndex (0,1,8),false,(19619/62500)⟩,
   ⟨areaIndex (3,5,7),false,(46387/200000)⟩, ⟨areaIndex (1,3,7),false,(39533/100000)⟩, ⟨areaIndex (0,3,7),false,(412723/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(38833/100000)⟩, ⟨areaIndex (1,2,8),false,(454279/1000000)⟩, ⟨areaIndex (0,8,9),false,(260119/500000)⟩,
   ⟨areaIndex (7,8,9),true,(155723/1000000)⟩, ⟨areaIndex (3,8,9),true,(6017/25000)⟩, ⟨areaIndex (2,3,4),false,(575581/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[540, 21, 573, 373, 512, 19],⟨areaIndex (1,3,8),false,(117439/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[503, 45, 571, 574, 586, 63, 87],⟨areaIndex (1,2,8),true,(148211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[504, 46, 572, 575, 586, 569, 523],⟨areaIndex (1,3,8),true,(231411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, true⟩,[505, 47, 573, 576, 9, 88],⟨areaIndex (1,7,8),false,(39763/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[506, 48, 574, 577, 37, 62, 88],⟨areaIndex (1,8,9),true,(2731/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,5, false⟩,[24, 561, 43, 526, 66, 18, 17],⟨areaIndex (2,5,7),false,(547081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[538, 49, 569, 570, 66, 31, 567],⟨areaIndex (2,3,8),true,(4929/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[539, 50, 570, 571, 93, 43, 82],⟨areaIndex (2,7,8),true,(179823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[540, 51, 571, 572, 576, 64, 63],⟨areaIndex (2,8,9),true,(21217/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[20, 565, 45, 59, 79, 551],⟨areaIndex (0,2,7),false,(324361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[21, 566, 46, 60, 67, 76, 547],⟨areaIndex (0,7,9),false,(657099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[22, 567, 47, 61, 65, 545],⟨areaIndex (1,2,7),false,(516789/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(516789/1000000)⟩, ⟨areaIndex (0,7,9),false,(657099/1000000)⟩, ⟨areaIndex (0,2,7),false,(324361/500000)⟩,
   ⟨areaIndex (2,8,9),true,(21217/200000)⟩, ⟨areaIndex (2,7,8),true,(179823/1000000)⟩, ⟨areaIndex (2,3,8),true,(4929/20000)⟩,
   ⟨areaIndex (2,5,7),false,(547081/1000000)⟩, ⟨areaIndex (1,8,9),true,(2731/15625)⟩, ⟨areaIndex (1,7,8),false,(39763/125000)⟩,
   ⟨areaIndex (1,3,8),true,(231411/1000000)⟩, ⟨areaIndex (1,2,8),true,(148211/1000000)⟩, ⟨areaIndex (1,3,8),false,(117439/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[23, 568, 48, 62, 10, 9, 576],⟨areaIndex (1,7,8),true,(66319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[24, 569, 49, 63, 581, 65, 61],⟨areaIndex (1,7,9),false,(552833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[25, 570, 50, 64, 25],⟨areaIndex (2,3,7),false,(177421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, true⟩,[26, 571, 51, 65, 544, 62],⟨areaIndex (2,7,9),false,(387983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, false⟩,[27, 572, 52, 66, 40, 38],⟨areaIndex (4,5,7),true,(140891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,8, false⟩,[28, 573, 53, 67, 51, 38],⟨areaIndex (4,7,8),true,(1253/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,8, true⟩,[29, 574, 54, 68, 576, 106, 41],⟨areaIndex (5,7,8),false,(59753/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, true⟩,[30, 575, 55, 69, 74, 35, 36],⟨areaIndex (5,7,9),false,(449349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,8,9, true⟩,[31, 576, 56, 70, 11, 113, 111],⟨areaIndex (7,8,9),false,(88177/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[34, 573, 579, 14, 34],⟨areaIndex (2,3,8),false,(488151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[35, 574, 580, 15, 551, 38],⟨areaIndex (3,8,9),false,(436647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[36, 575, 581, 16, 47, 45],⟨areaIndex (4,5,8),true,(207/2000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(207/2000)⟩, ⟨areaIndex (3,8,9),false,(436647/1000000)⟩, ⟨areaIndex (2,3,8),false,(488151/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(88177/250000)⟩, ⟨areaIndex (5,7,9),false,(449349/1000000)⟩, ⟨areaIndex (5,7,8),false,(59753/250000)⟩,
   ⟨areaIndex (4,7,8),true,(1253/12500)⟩, ⟨areaIndex (4,5,7),true,(140891/1000000)⟩, ⟨areaIndex (2,7,9),false,(387983/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(177421/500000)⟩, ⟨areaIndex (1,7,9),false,(552833/1000000)⟩, ⟨areaIndex (1,7,8),true,(66319/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[37, 576, 582, 17, 106, 580, 548],⟨areaIndex (4,7,8),false,(54559/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[38, 577, 583, 18, 72, 45, 42],⟨areaIndex (4,8,9),false,(44087/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[38, 2, 584, 60, 611, 106, 608],⟨areaIndex (0,1,8),true,(125199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[39, 3, 585, 61, 38, 555],⟨areaIndex (3,4,8),false,(471869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[40, 4, 586, 62, 41, 50],⟨areaIndex (3,5,8),false,(282207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[41, 5, 587, 63, 41],⟨areaIndex (4,5,8),false,(61739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[24, 577, 22, 588, 42, 66],⟨areaIndex (2,4,8),false,(98531/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[25, 578, 23, 589, 25],⟨areaIndex (2,5,8),false,(137129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[26, 579, 24, 590, 26],⟨areaIndex (2,7,8),false,(361081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[561, 16, 586, 589, 93, 95, 94],⟨areaIndex (1,2,7),true,(184667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[562, 17, 587, 590, 53, 60],⟨areaIndex (1,4,7),false,(196473/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[563, 18, 588, 591, 62, 567],⟨areaIndex (1,5,7),false,(672561/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(672561/1000000)⟩, ⟨areaIndex (1,4,7),false,(196473/500000)⟩, ⟨areaIndex (1,2,7),true,(184667/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(361081/1000000)⟩, ⟨areaIndex (2,5,8),false,(137129/500000)⟩, ⟨areaIndex (2,4,8),false,(98531/250000)⟩,
   ⟨areaIndex (4,5,8),false,(61739/200000)⟩, ⟨areaIndex (3,5,8),false,(282207/1000000)⟩, ⟨areaIndex (3,4,8),false,(471869/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125199/1000000)⟩, ⟨areaIndex (4,8,9),false,(44087/100000)⟩, ⟨areaIndex (4,7,8),false,(54559/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[564, 19, 589, 592, 51, 94, 50],⟨areaIndex (1,7,9),true,(118083/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[565, 20, 590, 593, 62, 598],⟨areaIndex (2,3,7),true,(2987/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[566, 21, 591, 594, 49, 62],⟨areaIndex (2,4,7),false,(147931/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[567, 22, 592, 595, 52, 51],⟨areaIndex (2,5,7),false,(136659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[568, 23, 593, 596, 600, 96, 95],⟨areaIndex (2,7,9),true,(26577/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[13, 23, 592, 597, 625, 121, 14],⟨areaIndex (0,1,7),true,(5613/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[14, 24, 593, 598, 14],⟨areaIndex (3,4,7),false,(278629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, true⟩,[15, 25, 594, 599, 63, 53],⟨areaIndex (3,7,9),true,(52299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[62, 592, 0, 600, 62],⟨areaIndex (3,7,9),false,(381827/1000000)⟩⟩, .support 79 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (1156/625)⟩ [69, 86] ⟨areaIndex (4,5,9),true,(58337/200000)⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(58337/200000)⟩, ⟨areaIndex (3,7,9),false,(381827/1000000)⟩, ⟨areaIndex (3,7,9),true,(52299/500000)⟩,
   ⟨areaIndex (3,4,7),false,(278629/1000000)⟩, ⟨areaIndex (0,1,7),true,(5613/31250)⟩, ⟨areaIndex (2,7,9),true,(26577/250000)⟩,
   ⟨areaIndex (2,5,7),false,(136659/250000)⟩, ⟨areaIndex (2,4,7),false,(147931/500000)⟩, ⟨areaIndex (2,3,7),true,(2987/20000)⟩,
   ⟨areaIndex (1,7,9),true,(118083/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(89613857691/500000000000)⟩, ⟨areaIndex (0,1,3),true,(104425081323/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(38893/125000)⟩, ⟨areaIndex (0,1,4),false,(53277/100000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(45161474421/100000000000)⟩, ⟨areaIndex (0,1,7),true,(5613/31250)⟩,
   ⟨areaIndex (0,1,7),false,(38833/100000)⟩, ⟨areaIndex (0,1,8),true,(125199/1000000)⟩, ⟨areaIndex (0,1,8),false,(19619/62500)⟩,
   ⟨areaIndex (0,1,9),true,(50481/500000)⟩, ⟨areaIndex (0,1,9),false,(250801/1000000)⟩, ⟨areaIndex (0,2,3),true,(156548364663/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(122219/200000)⟩, ⟨areaIndex (0,2,4),true,(529281/1000000)⟩, ⟨areaIndex (0,2,4),false,(416144373399/500000000000)⟩,
   ⟨areaIndex (0,2,5),true,(202043/1000000)⟩, ⟨areaIndex (0,2,5),false,(744796861701/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(72599/250000)⟩,
   ⟨areaIndex (0,2,7),false,(324361/500000)⟩, ⟨areaIndex (0,2,8),true,(178403/1000000)⟩, ⟨areaIndex (0,2,8),false,(506019/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(9391/100000)⟩, ⟨areaIndex (0,2,9),false,(260177/500000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(395574918677/500000000000)⟩, ⟨areaIndex (0,3,5),true,(87923/250000)⟩, ⟨areaIndex (0,3,5),false,(847673/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(37129/200000)⟩, ⟨areaIndex (0,3,7),false,(412723/1000000)⟩, ⟨areaIndex (0,3,8),true,(41423/250000)⟩,
   ⟨areaIndex (0,3,8),false,(412723/1000000)⟩, ⟨areaIndex (0,3,9),true,(146613/500000)⟩, ⟨areaIndex (0,3,9),false,(125531/200000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(45161474421/100000000000)⟩, ⟨areaIndex (0,4,7),true,(285427/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(15429/31250)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(301301/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(261021/500000)⟩, ⟨areaIndex (0,4,9),false,(432264310273/500000000000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),false,(626869/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(37278115521/100000000000)⟩,
   ⟨areaIndex (0,5,9),true,(203081/1000000)⟩, ⟨areaIndex (0,5,9),false,(847673/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(1913/10000)⟩, ⟨areaIndex (0,7,9),true,(311117/1000000)⟩, ⟨areaIndex (0,7,9),false,(657099/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(86487/500000)⟩, ⟨areaIndex (0,8,9),false,(260119/500000)⟩, ⟨areaIndex (1,2,3),true,(38257/250000)⟩,
   ⟨areaIndex (1,2,3),false,(247757/500000)⟩, ⟨areaIndex (1,2,4),true,(147981/500000)⟩, ⟨areaIndex (1,2,4),false,(659891/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(18831/100000)⟩, ⟨areaIndex (1,2,5),false,(647801136989/1000000000000)⟩, ⟨areaIndex (1,2,7),true,(184667/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(516789/1000000)⟩, ⟨areaIndex (1,2,8),true,(148211/1000000)⟩, ⟨areaIndex (1,2,8),false,(454279/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(212841/500000)⟩, ⟨areaIndex (1,3,4),true,(46723/100000)⟩,
   ⟨areaIndex (1,3,4),false,(86107/125000)⟩, ⟨areaIndex (1,3,5),true,(58523135523/125000000000)⟩, ⟨areaIndex (1,3,5),false,(896181/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(41517/250000)⟩, ⟨areaIndex (1,3,7),false,(39533/100000)⟩, ⟨areaIndex (1,3,8),true,(231411/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(117439/250000)⟩, ⟨areaIndex (1,3,9),true,(51379/250000)⟩, ⟨areaIndex (1,3,9),false,(66977/125000)⟩,
   ⟨areaIndex (1,4,5),true,(289069/1000000)⟩, ⟨areaIndex (1,4,5),false,(53277/100000)⟩, ⟨areaIndex (1,4,7),true,(86749/500000)⟩,
   ⟨areaIndex (1,4,7),false,(196473/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(128127/500000)⟩,
   ⟨areaIndex (1,4,9),true,(22477/62500)⟩, ⟨areaIndex (1,4,9),false,(22757/31250)⟩, ⟨areaIndex (1,5,7),true,(318213/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(672561/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(41317/125000)⟩,
   ⟨areaIndex (1,5,9),true,(14003/62500)⟩, ⟨areaIndex (1,5,9),false,(461328367767/500000000000)⟩, ⟨areaIndex (1,7,8),true,(66319/500000)⟩,
   ⟨areaIndex (1,7,8),false,(39763/125000)⟩, ⟨areaIndex (1,7,9),true,(118083/500000)⟩, ⟨areaIndex (1,7,9),false,(552833/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(2731/15625)⟩, ⟨areaIndex (1,8,9),false,(24717/50000)⟩, ⟨areaIndex (2,3,4),true,(73991/200000)⟩,
   ⟨areaIndex (2,3,4),false,(575581/1000000)⟩, ⟨areaIndex (2,3,5),true,(58911754863/125000000000)⟩, ⟨areaIndex (2,3,5),false,(674151/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2987/20000)⟩, ⟨areaIndex (2,3,7),false,(177421/500000)⟩, ⟨areaIndex (2,3,8),true,(4929/20000)⟩,
   ⟨areaIndex (2,3,8),false,(488151/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(36519627333/100000000000)⟩,
   ⟨areaIndex (2,4,5),true,(424419/1000000)⟩, ⟨areaIndex (2,4,5),false,(126009/200000)⟩, ⟨areaIndex (2,4,7),true,(127739/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(147931/500000)⟩, ⟨areaIndex (2,4,8),true,(4567/20000)⟩, ⟨areaIndex (2,4,8),false,(98531/250000)⟩,
   ⟨areaIndex (2,4,9),true,(68643/500000)⟩, ⟨areaIndex (2,4,9),false,(497871/1000000)⟩, ⟨areaIndex (2,5,7),true,(364707/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(136659/250000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(137129/500000)⟩,
   ⟨areaIndex (2,5,9),true,(30919/250000)⟩, ⟨areaIndex (2,5,9),false,(36153/62500)⟩, ⟨areaIndex (2,7,8),true,(179823/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(361081/1000000)⟩, ⟨areaIndex (2,7,9),true,(26577/250000)⟩, ⟨areaIndex (2,7,9),false,(387983/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(21217/200000)⟩, ⟨areaIndex (2,8,9),false,(439363/1000000)⟩, ⟨areaIndex (3,4,5),true,(325849/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(523843/1000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(278629/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(285427/1000000)⟩, ⟨areaIndex (3,4,8),false,(471869/1000000)⟩, ⟨areaIndex (3,4,9),true,(290037/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(567827/1000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(46387/200000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(282207/1000000)⟩, ⟨areaIndex (3,5,9),true,(18333/62500)⟩,
   ⟨areaIndex (3,5,9),false,(266723/500000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(1913/10000)⟩,
   ⟨areaIndex (3,7,9),true,(52299/500000)⟩, ⟨areaIndex (3,7,9),false,(381827/1000000)⟩, ⟨areaIndex (3,8,9),true,(6017/25000)⟩,
   ⟨areaIndex (3,8,9),false,(436647/1000000)⟩, ⟨areaIndex (4,5,7),true,(140891/1000000)⟩, ⟨areaIndex (4,5,7),false,(337843/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(207/2000)⟩, ⟨areaIndex (4,5,8),false,(61739/200000)⟩, ⟨areaIndex (4,5,9),true,(58337/200000)⟩,
   ⟨areaIndex (4,5,9),false,(284629/500000)⟩, ⟨areaIndex (4,7,8),true,(1253/12500)⟩, ⟨areaIndex (4,7,8),false,(54559/200000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(71327/250000)⟩, ⟨areaIndex (4,8,9),true,(122587/500000)⟩,
   ⟨areaIndex (4,8,9),false,(44087/100000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(59753/250000)⟩,
   ⟨areaIndex (5,7,9),true,(4557/20000)⟩, ⟨areaIndex (5,7,9),false,(449349/1000000)⟩, ⟨areaIndex (7,8,9),true,(155723/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(88177/250000)⟩]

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
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmpmStage0
