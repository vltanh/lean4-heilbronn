module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmppStage0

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
   Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true, Bracket.fact (1,5,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(2210404303/3125000000)⟩, ⟨areaIndex (3,4,5),false,(523843/1000000)⟩, ⟨areaIndex (2,3,9),false,(36519627333/100000000000)⟩,
   ⟨areaIndex (2,3,7),false,(534864249/1000000000)⟩, ⟨areaIndex (2,3,4),false,(18822969/25000000)⟩, ⟨areaIndex (1,5,9),false,(461328367767/500000000000)⟩,
   ⟨areaIndex (1,4,9),false,(390627/500000)⟩, ⟨areaIndex (1,4,5),false,(53277/100000)⟩, ⟨areaIndex (1,2,9),false,(234874343739/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(647801136989/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(659891/1000000)⟩, ⟨areaIndex (0,5,9),false,(847673/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(37278115521/100000000000)⟩, ⟨areaIndex (0,4,9),false,(432264310273/500000000000)⟩, ⟨areaIndex (0,4,5),false,(45161474421/100000000000)⟩,
   ⟨areaIndex (0,3,5),false,(847673/1000000)⟩, ⟨areaIndex (0,3,4),false,(395574918677/500000000000)⟩, ⟨areaIndex (0,2,5),false,(744796861701/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(416144373399/500000000000)⟩, ⟨areaIndex (0,1,5),false,(45161474421/100000000000)⟩, ⟨areaIndex (0,1,4),false,(53277/100000)⟩,
   ⟨areaIndex (0,1,3),false,(30506149623/50000000000)⟩, ⟨areaIndex (0,1,2),false,(89613857691/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(58911754863/125000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(58523135523/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(46723/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(156548364663/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(104425081323/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (2210404303/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,5) true (523843/1000000) (by decide) (by decide +kernel) (by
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
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (534864249/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (390627/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (234874343739/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (58911754863/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (3,4,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 8 3 4 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 2 4 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 0 1 2 3

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 9 2 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 7 0 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 0 3 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,4,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 3 5 0 4 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 8 0 2 3 4

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,1,2,3)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,5,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-1),[(0,4,9),(0,1,4)]), ((20164/15625),[(0,4,9)]), ((-20164/15625),[(1,4,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation49 : Relation := .fan (2,4,5) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,5,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 3 5 1 4 7 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,4,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,7,8,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((171859/200000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (1,4,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,5,7) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (1,3,4,5)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((171859/200000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms65 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation66 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 8 0 2 3 4

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hbox hs,
   clause65_holds S hs,
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 28],⟨areaIndex (0,7,8),false,(1913/10000)⟩⟩, .regular ⟨.polynomial 0,[17, 49],⟨areaIndex (3,7,8),false,(1913/10000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 50],⟨areaIndex (7,8,9),false,(264679/1000000)⟩⟩, .regular ⟨.polynomial 2,[19, 56, 36],⟨areaIndex (0,3,7),false,(8383/20000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 57, 28],⟨areaIndex (0,7,9),false,(492529/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 38, 35],⟨areaIndex (4,5,7),false,(337843/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[69, 57, 67, 63, 24],⟨areaIndex (0,1,9),true,(108723/1000000)⟩⟩, .regular ⟨.polynomial 6,[65, 38, 63, 46, 11],⟨areaIndex (0,3,9),true,(24879/200000)⟩⟩,
   .regular ⟨.polynomial 7,[64, 38, 63, 41, 9],⟨areaIndex (0,3,7),true,(8637/50000)⟩⟩, .regular ⟨.polynomial 8,[49, 36, 48, 39, 12],⟨areaIndex (3,5,9),true,(98117/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[66, 34, 63, 41, 23],⟨areaIndex (3,4,7),true,(26167/250000)⟩⟩, .regular ⟨.polynomial 10,[64, 41, 61, 0, 7],⟨areaIndex (4,5,7),true,(65787/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(65787/500000)⟩, ⟨areaIndex (3,4,7),true,(26167/250000)⟩, ⟨areaIndex (3,5,9),true,(98117/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(8637/50000)⟩, ⟨areaIndex (0,3,9),true,(24879/200000)⟩, ⟨areaIndex (0,1,9),true,(108723/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(337843/1000000)⟩, ⟨areaIndex (0,7,9),false,(492529/1000000)⟩, ⟨areaIndex (0,3,7),false,(8383/20000)⟩,
   ⟨areaIndex (7,8,9),false,(264679/1000000)⟩, ⟨areaIndex (3,7,8),false,(1913/10000)⟩, ⟨areaIndex (0,7,8),false,(1913/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[5, 49, 63, 58, 18],⟨areaIndex (0,2,9),true,(759/6250)⟩⟩, .regular ⟨.polynomial 12,[47, 61, 43, 65, 2, 62, 7],⟨areaIndex (0,3,8),true,(26243/200000)⟩⟩,
   .regular ⟨.polynomial 13,[52, 4, 38, 54, 51, 44, 15],⟨areaIndex (2,7,9),true,(150621/1000000)⟩⟩, .regular ⟨.polynomial 14,[78, 47, 62, 67, 73, 57, 36],⟨areaIndex (2,4,8),true,(26107/250000)⟩⟩,
   .regular ⟨.polynomial 15,[56, 40, 46, 53, 52, 47, 16],⟨areaIndex (2,3,7),true,(33833/250000)⟩⟩, .regular ⟨.polynomial 16,[48, 67, 68, 47, 9, 5, 33],⟨areaIndex (5,7,9),true,(16883/125000)⟩⟩,
   .regular ⟨.polynomial 17,[49, 66, 69, 46, 10, 43, 34],⟨areaIndex (7,8,9),true,(53567/500000)⟩⟩, .regular ⟨.polynomial 18,[35, 10, 8],⟨areaIndex (0,4,7),false,(256871/500000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 73, 9],⟨areaIndex (0,3,7),false,(203741/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 70, 50],⟨areaIndex (0,3,5),true,(63443/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 60, 11],⟨areaIndex (2,3,4),true,(333/1000)⟩⟩, .regular ⟨.polynomial 21,[7, 58, 49],⟨areaIndex (2,4,5),true,(72607/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(72607/250000)⟩, ⟨areaIndex (2,3,4),true,(333/1000)⟩, ⟨areaIndex (0,3,5),true,(63443/200000)⟩,
   ⟨areaIndex (0,3,7),false,(203741/500000)⟩, ⟨areaIndex (0,4,7),false,(256871/500000)⟩, ⟨areaIndex (7,8,9),true,(53567/500000)⟩,
   ⟨areaIndex (5,7,9),true,(16883/125000)⟩, ⟨areaIndex (2,3,7),true,(33833/250000)⟩, ⟨areaIndex (2,4,8),true,(26107/250000)⟩,
   ⟨areaIndex (2,7,9),true,(150621/1000000)⟩, ⟨areaIndex (0,3,8),true,(26243/200000)⟩, ⟨areaIndex (0,2,9),true,(759/6250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[62, 9, 48],⟨areaIndex (2,4,9),true,(336621/1000000)⟩⟩, .regular ⟨.polynomial 23,[26, 14, 55],⟨areaIndex (4,5,7),false,(13047/40000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 54, 51],⟨areaIndex (3,4,8),true,(72667/250000)⟩⟩, .regular ⟨.polynomial 25,[15, 51, 9],⟨areaIndex (4,5,9),true,(179819/500000)⟩⟩,
   .regular ⟨.polynomial 26,[84],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 27,[90],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,5),false,(663379/1000000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,5,9),false,(320181/500000)⟩⟩,
   .support 30 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [85, 52] ⟨areaIndex (1,4,7),true,(133699/1000000)⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(177393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[54, 76, 86, 93, 94, 41],⟨areaIndex (1,5,8),false,(41317/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[51, 24, 88, 26, 6, 55],⟨areaIndex (0,1,7),false,(76463/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(76463/200000)⟩, ⟨areaIndex (1,5,8),false,(41317/125000)⟩, ⟨areaIndex (2,3,4),false,(177393/250000)⟩,
   ⟨areaIndex (1,4,7),true,(133699/1000000)⟩, ⟨areaIndex (2,5,9),false,(320181/500000)⟩, ⟨areaIndex (2,4,5),false,(663379/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(179819/500000)⟩,
   ⟨areaIndex (3,4,8),true,(72667/250000)⟩, ⟨areaIndex (4,5,7),false,(13047/40000)⟩, ⟨areaIndex (2,4,9),true,(336621/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, true⟩,[52, 25, 89, 27, 7, 6],⟨areaIndex (1,3,7),false,(82367/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[53, 10, 89, 23, 8, 57],⟨areaIndex (0,1,8),false,(155187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,3, true⟩,[54, 11, 90, 24, 54],⟨areaIndex (0,3,8),false,(203741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[19, 64, 87, 91, 95, 30],⟨areaIndex (0,3,8),true,(156901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 66, 75, 24, 103, 101, 100],⟨areaIndex (0,1,8),true,(4763/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[42, 29, 71, 30, 97, 19],⟨areaIndex (0,3,7),true,(18659/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[43, 30, 72, 31, 58, 96],⟨areaIndex (0,4,7),false,(237017/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[44, 31, 73, 32, 58, 57],⟨areaIndex (0,5,7),false,(151997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[45, 32, 74, 33, 89, 88],⟨areaIndex (1,3,7),true,(11031/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[46, 33, 75, 34, 22, 85],⟨areaIndex (2,3,7),true,(153287/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[94, 27],⟨areaIndex (0,4,9),true,(88373/125000)⟩⟩, .regular ⟨.polynomial 32,[6, 99, 89],⟨areaIndex (0,1,4),true,(12203/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(12203/40000)⟩, ⟨areaIndex (0,4,9),true,(88373/125000)⟩, ⟨areaIndex (2,3,7),true,(153287/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(11031/62500)⟩, ⟨areaIndex (0,5,7),false,(151997/250000)⟩, ⟨areaIndex (0,4,7),false,(237017/500000)⟩,
   ⟨areaIndex (0,3,7),true,(18659/100000)⟩, ⟨areaIndex (0,1,8),true,(4763/40000)⟩, ⟨areaIndex (0,3,8),true,(156901/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(203741/500000)⟩, ⟨areaIndex (0,1,8),false,(155187/500000)⟩, ⟨areaIndex (1,3,7),false,(82367/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[8, 97, 77],⟨areaIndex (0,3,5),true,(342901/1000000)⟩⟩, .regular ⟨.polynomial 34,[6, 97, 74],⟨areaIndex (0,4,8),false,(144017/500000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 88, 39],⟨areaIndex (2,3,4),true,(70191/200000)⟩⟩, .regular ⟨.polynomial 36,[114, 107, 3, 109, 22],⟨areaIndex (0,2,4),true,(523071/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 70, 115, 108, 4],⟨areaIndex (0,2,3),false,(155813/250000)⟩⟩, .regular ⟨.polynomial 5,[116, 6, 5, 40, 71],⟨areaIndex (0,1,9),true,(15439/125000)⟩⟩,
   .regular ⟨.polynomial 37,[110, 102, 12, 106, 11],⟨areaIndex (0,3,8),true,(172761/1000000)⟩⟩, .regular ⟨.polynomial 38,[118, 100, 7, 102, 26],⟨areaIndex (1,2,4),true,(1467/6250)⟩⟩,
   .regular ⟨.polynomial 39,[119, 100, 116, 103, 27],⟨areaIndex (1,2,5),true,(42639/250000)⟩⟩, .regular ⟨.polynomial 40,[0, 96, 103, 97, 25],⟨areaIndex (1,2,3),true,(2913/31250)⟩⟩,
   .regular ⟨.polynomial 6,[116, 89, 114, 97, 24],⟨areaIndex (0,3,9),true,(26399/200000)⟩⟩, .regular ⟨.polynomial 7,[115, 89, 10, 48, 60],⟨areaIndex (0,3,7),true,(191723/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(191723/1000000)⟩, ⟨areaIndex (0,3,9),true,(26399/200000)⟩, ⟨areaIndex (1,2,3),true,(2913/31250)⟩,
   ⟨areaIndex (1,2,5),true,(42639/250000)⟩, ⟨areaIndex (1,2,4),true,(1467/6250)⟩, ⟨areaIndex (0,3,8),true,(172761/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(15439/125000)⟩, ⟨areaIndex (0,2,3),false,(155813/250000)⟩, ⟨areaIndex (0,2,4),true,(523071/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(70191/200000)⟩, ⟨areaIndex (0,4,8),false,(144017/500000)⟩, ⟨areaIndex (0,3,5),true,(342901/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[104, 87, 103, 90, 23],⟨areaIndex (3,5,9),true,(63363/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 91, 101, 50, 62],⟨areaIndex (2,3,7),true,(78237/500000)⟩⟩,
   .regular ⟨.polynomial 10,[115, 92, 112, 51, 41],⟨areaIndex (4,5,7),true,(135341/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 38, 16, 109, 69],⟨areaIndex (0,2,9),true,(4293/31250)⟩⟩,
   .regular ⟨.polynomial 43,[117, 3, 88, 15, 17, 94, 65],⟨areaIndex (0,7,9),true,(63471/250000)⟩⟩, .regular ⟨.polynomial 13,[103, 4, 89, 105, 40, 95, 66],⟨areaIndex (2,7,9),true,(16593/100000)⟩⟩,
   .regular ⟨.polynomial 14,[129, 39, 8, 118, 124, 108, 37],⟨areaIndex (2,4,8),true,(211827/1000000)⟩⟩, .regular ⟨.polynomial 44,[125, 92, 16, 115, 15, 95, 83],⟨areaIndex (2,7,8),true,(69773/500000)⟩⟩,
   .regular ⟨.polynomial 17,[99, 116, 21, 96, 9, 93, 84],⟨areaIndex (7,8,9),true,(54777/500000)⟩⟩, .regular ⟨.polynomial 45,[132, 40, 127],⟨areaIndex (1,2,3),true,(1564/15625)⟩⟩,
   .regular ⟨.polynomial 19,[15, 119, 99],⟨areaIndex (0,3,5),true,(358761/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 109, 60],⟨areaIndex (2,3,4),true,(177071/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(177071/500000)⟩, ⟨areaIndex (0,3,5),true,(358761/1000000)⟩, ⟨areaIndex (1,2,3),true,(1564/15625)⟩,
   ⟨areaIndex (7,8,9),true,(54777/500000)⟩, ⟨areaIndex (2,7,8),true,(69773/500000)⟩, ⟨areaIndex (2,4,8),true,(211827/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(16593/100000)⟩, ⟨areaIndex (0,7,9),true,(63471/250000)⟩, ⟨areaIndex (0,2,9),true,(4293/31250)⟩,
   ⟨areaIndex (4,5,7),true,(135341/1000000)⟩, ⟨areaIndex (2,3,7),true,(78237/500000)⟩, ⟨areaIndex (3,5,9),true,(63363/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[5, 107, 98],⟨areaIndex (2,4,5),true,(397827/1000000)⟩⟩, .regular ⟨.polynomial 22,[111, 7, 97],⟨areaIndex (2,4,9),true,(35193/100000)⟩⟩,
   .regular ⟨.polynomial 46,[109, 6, 97],⟨areaIndex (2,5,7),true,(162773/500000)⟩⟩, .regular ⟨.polynomial 23,[64, 105, 12],⟨areaIndex (3,4,5),true,(333009/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[0],⟨areaIndex (2,3,5),false,(666991/1000000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,4,5),false,(322929/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,4),false,(602173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[36, 104, 127, 131, 135, 19],⟨areaIndex (0,3,8),true,(21721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[37, 105, 128, 132, 142, 125, 35],⟨areaIndex (1,3,8),true,(119941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[94, 105, 16, 134, 144, 25, 127],⟨areaIndex (1,2,7),true,(67309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[95, 106, 17, 135, 29, 3, 121],⟨areaIndex (2,3,7),false,(192957/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[39, 106, 131, 132, 141, 123, 21],⟨areaIndex (2,3,8),true,(228587/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(228587/1000000)⟩, ⟨areaIndex (2,3,7),false,(192957/500000)⟩, ⟨areaIndex (1,2,7),true,(67309/500000)⟩,
   ⟨areaIndex (1,3,8),true,(119941/500000)⟩, ⟨areaIndex (0,3,8),true,(21721/125000)⟩, ⟨areaIndex (2,3,4),false,(602173/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(322929/500000)⟩, ⟨areaIndex (2,3,5),false,(666991/1000000)⟩, ⟨areaIndex (3,4,5),true,(333009/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(162773/500000)⟩, ⟨areaIndex (2,4,9),true,(35193/100000)⟩, ⟨areaIndex (2,4,5),true,(397827/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[91, 110, 125, 126, 2, 122, 9],⟨areaIndex (2,7,8),true,(140857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[8, 114, 120, 1, 12, 9],⟨areaIndex (4,5,8),true,(50951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 0, 121, 19, 149, 38, 146],⟨areaIndex (0,1,8),true,(123537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[88, 24, 117, 76, 143, 16],⟨areaIndex (0,3,7),true,(194891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[89, 25, 118, 77, 16, 128],⟨areaIndex (2,3,7),true,(1963/12500)⟩⟩, .support 48 ⟨areaIndex (0,4,9), areaIndex (0,1,4), areaIndex (1,4,9), (20164/15625)⟩ [42, 109] ⟨areaIndex (1,4,9),true,(415111/1000000)⟩,
   .regular ⟨.polynomial 1,[138, 21],⟨areaIndex (0,4,9),true,(177351/250000)⟩⟩, .regular ⟨.polynomial 32,[4, 143, 133],⟨areaIndex (0,1,4),true,(309537/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 141, 121],⟨areaIndex (0,3,5),true,(44971/125000)⟩⟩, .regular ⟨.polynomial 35,[4, 131, 82],⟨areaIndex (2,3,4),true,(88677/250000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 129, 8],⟨areaIndex (2,4,5),true,(406729/1000000)⟩⟩, .regular ⟨.polynomial 50,[130, 10, 118],⟨areaIndex (2,5,7),true,(326857/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(326857/1000000)⟩, ⟨areaIndex (2,4,5),true,(406729/1000000)⟩, ⟨areaIndex (2,3,4),true,(88677/250000)⟩,
   ⟨areaIndex (0,3,5),true,(44971/125000)⟩, ⟨areaIndex (0,1,4),true,(309537/1000000)⟩, ⟨areaIndex (0,4,9),true,(177351/250000)⟩,
   ⟨areaIndex (1,4,9),true,(415111/1000000)⟩, ⟨areaIndex (2,3,7),true,(1963/12500)⟩, ⟨areaIndex (0,3,7),true,(194891/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(123537/1000000)⟩, ⟨areaIndex (4,5,8),true,(50951/500000)⟩, ⟨areaIndex (2,7,8),true,(140857/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[67, 114, 159, 152, 4],⟨areaIndex (0,2,3),false,(614267/1000000)⟩⟩, .regular ⟨.polynomial 5,[160, 6, 5, 33, 115],⟨areaIndex (0,1,9),true,(3259/25000)⟩⟩,
   .regular ⟨.polynomial 37,[154, 146, 10, 150, 55],⟨areaIndex (0,3,8),true,(17439/100000)⟩⟩, .regular ⟨.polynomial 38,[162, 144, 7, 29, 70],⟨areaIndex (1,2,4),true,(121627/500000)⟩⟩,
   .regular ⟨.polynomial 39,[163, 144, 160, 30, 71],⟨areaIndex (1,2,5),true,(21589/125000)⟩⟩, .regular ⟨.polynomial 6,[159, 132, 157, 140, 22],⟨areaIndex (0,3,9),true,(9721/62500)⟩⟩,
   .regular ⟨.polynomial 42,[8, 132, 142, 91, 103],⟨areaIndex (2,3,7),true,(157141/1000000)⟩⟩, .regular ⟨.polynomial 8,[143, 130, 142, 133, 20],⟨areaIndex (3,5,9),true,(135987/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 133, 139, 28, 27],⟨areaIndex (4,5,8),true,(103143/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 31, 14, 151, 111],⟨areaIndex (0,2,9),true,(14317/100000)⟩⟩,
   .regular ⟨.polynomial 43,[159, 2, 130, 13, 15, 136, 107],⟨areaIndex (0,7,9),true,(262241/1000000)⟩⟩, .regular ⟨.polynomial 52,[74, 3, 131, 151, 17, 137, 108],⟨areaIndex (1,7,9),true,(95761/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(95761/500000)⟩, ⟨areaIndex (0,7,9),true,(262241/1000000)⟩, ⟨areaIndex (0,2,9),true,(14317/100000)⟩,
   ⟨areaIndex (4,5,8),true,(103143/1000000)⟩, ⟨areaIndex (3,5,9),true,(135987/1000000)⟩, ⟨areaIndex (2,3,7),true,(157141/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(9721/62500)⟩, ⟨areaIndex (1,2,5),true,(21589/125000)⟩, ⟨areaIndex (1,2,4),true,(121627/500000)⟩,
   ⟨areaIndex (0,3,8),true,(17439/100000)⟩, ⟨areaIndex (0,1,9),true,(3259/25000)⟩, ⟨areaIndex (0,2,3),false,(614267/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 13,[146, 4, 132, 148, 34, 138, 109],⟨areaIndex (2,7,9),true,(42573/250000)⟩⟩, .regular ⟨.polynomial 14,[172, 82, 39, 161, 167, 151, 80],⟨areaIndex (2,4,8),true,(106959/500000)⟩⟩,
   .regular ⟨.polynomial 17,[141, 158, 19, 138, 8, 135, 126],⟨areaIndex (7,8,9),true,(56303/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 160, 140],⟨areaIndex (0,3,5),true,(36039/100000)⟩⟩,
   .regular ⟨.polynomial 53,[79, 4, 136],⟨areaIndex (1,4,9),true,(418221/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 151, 102],⟨areaIndex (2,3,4),true,(354809/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 149, 9],⟨areaIndex (2,4,5),true,(410061/1000000)⟩⟩, .regular ⟨.polynomial 22,[153, 6, 139],⟨areaIndex (2,4,9),true,(89073/250000)⟩⟩,
   .regular ⟨.polynomial 28,[0],⟨areaIndex (2,4,5),false,(160927/250000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,4),false,(589939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[75, 143, 166, 170, 27, 11],⟨areaIndex (0,8,9),true,(61/320)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[132, 143, 12, 172, 135, 17],⟨areaIndex (0,3,7),false,(40053/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(40053/100000)⟩, ⟨areaIndex (0,8,9),true,(61/320)⟩, ⟨areaIndex (2,3,4),false,(589939/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(160927/250000)⟩, ⟨areaIndex (2,4,9),true,(89073/250000)⟩, ⟨areaIndex (2,4,5),true,(410061/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(354809/1000000)⟩, ⟨areaIndex (1,4,9),true,(418221/1000000)⟩, ⟨areaIndex (0,3,5),true,(36039/100000)⟩,
   ⟨areaIndex (7,8,9),true,(56303/500000)⟩, ⟨areaIndex (2,4,8),true,(106959/500000)⟩, ⟨areaIndex (2,7,9),true,(42573/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[133, 144, 13, 173, 183, 20, 166],⟨areaIndex (1,2,7),true,(138577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[134, 145, 14, 174, 24, 3, 160],⟨areaIndex (2,3,7),false,(378639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[78, 145, 170, 171, 180, 162, 19],⟨areaIndex (2,3,8),true,(4581/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[130, 18, 164, 165, 2, 161, 27],⟨areaIndex (2,7,8),true,(28529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[47, 153, 159, 1, 9, 48],⟨areaIndex (4,5,8),true,(103607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 0, 160, 15, 188, 33, 185],⟨areaIndex (0,1,8),true,(31071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[9, 1, 161, 16, 8, 127],⟨areaIndex (3,4,8),false,(482743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[128, 64, 157, 116, 183, 15],⟨areaIndex (0,3,7),true,(195217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[129, 65, 158, 117, 58, 28, 27],⟨areaIndex (1,2,7),true,(7001/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[130, 66, 159, 118, 15, 169],⟨areaIndex (2,3,7),true,(78579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[3, 155, 158, 119, 28, 39, 11],⟨areaIndex (0,7,9),true,(134923/500000)⟩⟩, .regular ⟨.polynomial 1,[179, 20],⟨areaIndex (0,4,9),true,(89057/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(89057/125000)⟩, ⟨areaIndex (0,7,9),true,(134923/500000)⟩, ⟨areaIndex (2,3,7),true,(78579/500000)⟩,
   ⟨areaIndex (1,2,7),true,(7001/50000)⟩, ⟨areaIndex (0,3,7),true,(195217/1000000)⟩, ⟨areaIndex (3,4,8),false,(482743/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(31071/250000)⟩, ⟨areaIndex (4,5,8),true,(103607/1000000)⟩, ⟨areaIndex (2,7,8),true,(28529/200000)⟩,
   ⟨areaIndex (2,3,8),true,(4581/20000)⟩, ⟨areaIndex (2,3,7),false,(378639/1000000)⟩, ⟨areaIndex (1,2,7),true,(138577/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[6, 184, 174],⟨areaIndex (0,1,4),true,(77571/250000)⟩⟩, .regular ⟨.polynomial 35,[3, 171, 122],⟨areaIndex (2,3,4),true,(177413/500000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 169, 9],⟨areaIndex (2,4,5),true,(16421/40000)⟩⟩, .regular ⟨.polynomial 50,[170, 11, 158],⟨areaIndex (2,5,7),true,(65729/200000)⟩⟩,
   .regular ⟨.polynomial 36,[107, 154, 199, 192, 3],⟨areaIndex (0,2,3),false,(612789/1000000)⟩⟩, .regular ⟨.polynomial 5,[200, 5, 4, 31, 155],⟨areaIndex (0,1,9),true,(16623/125000)⟩⟩,
   .regular ⟨.polynomial 37,[194, 186, 10, 190, 95],⟨areaIndex (0,3,8),true,(87227/500000)⟩⟩, .regular ⟨.polynomial 54,[191, 8, 7, 187, 96],⟨areaIndex (0,8,9),true,(48179/250000)⟩⟩,
   .regular ⟨.polynomial 6,[198, 171, 196, 179, 22],⟨areaIndex (0,3,9),true,(79381/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 171, 181, 130, 142],⟨areaIndex (2,3,7),true,(78581/500000)⟩⟩,
   .regular ⟨.polynomial 8,[182, 169, 181, 172, 20],⟨areaIndex (3,5,9),true,(138599/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 172, 178, 67, 66],⟨areaIndex (4,5,8),true,(12959/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12959/125000)⟩, ⟨areaIndex (3,5,9),true,(138599/1000000)⟩, ⟨areaIndex (2,3,7),true,(78581/500000)⟩,
   ⟨areaIndex (0,3,9),true,(79381/500000)⟩, ⟨areaIndex (0,8,9),true,(48179/250000)⟩, ⟨areaIndex (0,3,8),true,(87227/500000)⟩,
   ⟨areaIndex (0,1,9),true,(16623/125000)⟩, ⟨areaIndex (0,2,3),false,(612789/1000000)⟩, ⟨areaIndex (2,5,7),true,(65729/200000)⟩,
   ⟨areaIndex (2,4,5),true,(16421/40000)⟩, ⟨areaIndex (2,3,4),true,(177413/500000)⟩, ⟨areaIndex (0,1,4),true,(77571/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[197, 174, 194, 133, 24],⟨areaIndex (4,5,7),true,(13769/100000)⟩⟩, .regular ⟨.polynomial 11,[7, 29, 13, 191, 151],⟨areaIndex (0,2,9),true,(145457/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[113, 3, 170, 190, 33, 176, 147],⟨areaIndex (1,7,9),true,(192741/1000000)⟩⟩, .regular ⟨.polynomial 13,[185, 4, 171, 187, 31, 177, 148],⟨areaIndex (2,7,9),true,(17153/100000)⟩⟩,
   .regular ⟨.polynomial 17,[179, 196, 16, 176, 7, 173, 164],⟨areaIndex (7,8,9),true,(1771/15625)⟩⟩, .regular ⟨.polynomial 19,[10, 198, 178],⟨areaIndex (0,3,5),true,(180227/500000)⟩⟩,
   .regular ⟨.polynomial 53,[117, 3, 174],⟨areaIndex (1,4,9),true,(5243/12500)⟩⟩, .regular ⟨.polynomial 20,[9, 189, 140],⟨areaIndex (2,3,4),true,(35483/100000)⟩⟩,
   .regular ⟨.polynomial 21,[42, 187, 8],⟨areaIndex (2,4,5),true,(41059/100000)⟩⟩, .regular ⟨.polynomial 22,[191, 5, 177],⟨areaIndex (2,4,9),true,(35753/100000)⟩⟩,
   .regular ⟨.polynomial 23,[143, 184, 9],⟨areaIndex (3,4,5),true,(167679/500000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(64247/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(64247/100000)⟩, ⟨areaIndex (3,4,5),true,(167679/500000)⟩, ⟨areaIndex (2,4,9),true,(35753/100000)⟩,
   ⟨areaIndex (2,4,5),true,(41059/100000)⟩, ⟨areaIndex (2,3,4),true,(35483/100000)⟩, ⟨areaIndex (1,4,9),true,(5243/12500)⟩,
   ⟨areaIndex (0,3,5),true,(180227/500000)⟩, ⟨areaIndex (7,8,9),true,(1771/15625)⟩, ⟨areaIndex (2,7,9),true,(17153/100000)⟩,
   ⟨areaIndex (1,7,9),true,(192741/1000000)⟩, ⟨areaIndex (0,2,9),true,(145457/1000000)⟩, ⟨areaIndex (4,5,7),true,(13769/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[1],⟨areaIndex (2,3,5),false,(332321/500000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(58941/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[171, 182, 27, 211, 174, 17],⟨areaIndex (0,3,7),false,(399489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[172, 183, 28, 212, 22, 1, 198],⟨areaIndex (2,3,7),false,(377721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[116, 183, 208, 209, 218, 200, 18],⟨areaIndex (2,3,8),true,(45813/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[168, 17, 202, 203, 32, 199, 25],⟨areaIndex (2,7,8),true,(143283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[5, 191, 197, 1, 9, 7],⟨areaIndex (4,5,8),true,(13047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 0, 198, 53, 226, 30, 223],⟨areaIndex (0,1,8),true,(31113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[8, 1, 199, 54, 6, 165],⟨areaIndex (3,4,8),false,(24113/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[166, 20, 195, 154, 221, 15],⟨areaIndex (0,3,7),true,(19523/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 191, 194, 155, 25, 34, 26],⟨areaIndex (0,7,9),true,(136453/500000)⟩⟩, .regular ⟨.polynomial 1,[215, 18],⟨areaIndex (0,4,9),true,(356597/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(356597/500000)⟩, ⟨areaIndex (0,7,9),true,(136453/500000)⟩, ⟨areaIndex (0,3,7),true,(19523/100000)⟩,
   ⟨areaIndex (3,4,8),false,(24113/50000)⟩, ⟨areaIndex (0,1,8),true,(31113/250000)⟩, ⟨areaIndex (4,5,8),true,(13047/125000)⟩,
   ⟨areaIndex (2,7,8),true,(143283/1000000)⟩, ⟨areaIndex (2,3,8),true,(45813/200000)⟩, ⟨areaIndex (2,3,7),false,(377721/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(399489/1000000)⟩, ⟨areaIndex (2,3,4),false,(58941/100000)⟩, ⟨areaIndex (2,3,5),false,(332321/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[4, 220, 210],⟨areaIndex (0,1,4),true,(77613/250000)⟩⟩, .regular ⟨.polynomial 49,[59, 204, 6],⟨areaIndex (2,4,5),true,(205647/500000)⟩⟩,
   .regular ⟨.polynomial 50,[205, 8, 193],⟨areaIndex (2,5,7),true,(329283/1000000)⟩⟩, .regular ⟨.polynomial 36,[142, 189, 234, 227, 2],⟨areaIndex (0,2,3),false,(612457/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[235, 4, 3, 26, 190],⟨areaIndex (0,1,9),true,(133949/1000000)⟩⟩, .regular ⟨.polynomial 37,[229, 221, 7, 225, 130],⟨areaIndex (0,3,8),true,(21807/125000)⟩⟩,
   .regular ⟨.polynomial 54,[226, 7, 6, 222, 131],⟨areaIndex (0,8,9),true,(193461/1000000)⟩⟩, .regular ⟨.polynomial 38,[238, 220, 6, 105, 146],⟨areaIndex (1,2,4),true,(243553/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[234, 207, 232, 215, 18],⟨areaIndex (0,3,9),true,(19863/125000)⟩⟩, .regular ⟨.polynomial 8,[217, 204, 216, 207, 17],⟨areaIndex (3,5,9),true,(17367/125000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 207, 213, 23, 21],⟨areaIndex (4,5,8),true,(4179/40000)⟩⟩, .regular ⟨.polynomial 10,[232, 209, 229, 168, 20],⟨areaIndex (4,5,7),true,(138049/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(138049/1000000)⟩, ⟨areaIndex (4,5,8),true,(4179/40000)⟩, ⟨areaIndex (3,5,9),true,(17367/125000)⟩,
   ⟨areaIndex (0,3,9),true,(19863/125000)⟩, ⟨areaIndex (1,2,4),true,(243553/1000000)⟩, ⟨areaIndex (0,8,9),true,(193461/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(21807/125000)⟩, ⟨areaIndex (0,1,9),true,(133949/1000000)⟩, ⟨areaIndex (0,2,3),false,(612457/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(329283/1000000)⟩, ⟨areaIndex (2,4,5),true,(205647/500000)⟩, ⟨areaIndex (0,1,4),true,(77613/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[7, 26, 12, 226, 186],⟨areaIndex (0,2,9),true,(73099/500000)⟩⟩, .regular ⟨.polynomial 52,[148, 3, 205, 225, 30, 211, 182],⟨areaIndex (1,7,9),true,(193043/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[220, 4, 206, 222, 28, 212, 183],⟨areaIndex (2,7,9),true,(17181/100000)⟩⟩, .regular ⟨.polynomial 17,[214, 231, 15, 211, 6, 208, 199],⟨areaIndex (7,8,9),true,(113447/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 233, 213],⟨areaIndex (0,3,5),true,(45057/125000)⟩⟩, .regular ⟨.polynomial 53,[152, 3, 209],⟨areaIndex (1,4,9),true,(209871/500000)⟩⟩,
   .regular ⟨.polynomial 21,[76, 221, 7],⟨areaIndex (2,4,5),true,(411393/1000000)⟩⟩, .regular ⟨.polynomial 22,[225, 4, 211],⟨areaIndex (2,4,9),true,(35781/100000)⟩⟩,
   .regular ⟨.polynomial 23,[177, 218, 8],⟨areaIndex (3,4,5),true,(335717/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(64219/100000)⟩⟩,
   .regular ⟨.polynomial 47,[1],⟨areaIndex (2,3,5),false,(664283/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(588607/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(588607/1000000)⟩, ⟨areaIndex (2,3,5),false,(664283/1000000)⟩, ⟨areaIndex (2,4,5),false,(64219/100000)⟩,
   ⟨areaIndex (3,4,5),true,(335717/1000000)⟩, ⟨areaIndex (2,4,9),true,(35781/100000)⟩, ⟨areaIndex (2,4,5),true,(411393/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(209871/500000)⟩, ⟨areaIndex (0,3,5),true,(45057/125000)⟩, ⟨areaIndex (7,8,9),true,(113447/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(17181/100000)⟩, ⟨areaIndex (1,7,9),true,(193043/1000000)⟩, ⟨areaIndex (0,2,9),true,(73099/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[208, 165, 244, 18, 205, 223],⟨areaIndex (4,8,9),false,(112267/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[206, 217, 26, 246, 209, 16],⟨areaIndex (0,3,7),false,(399443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[207, 218, 27, 247, 257, 18, 240],⟨areaIndex (1,2,7),true,(5621/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[208, 219, 28, 248, 23, 3, 234],⟨areaIndex (2,3,7),false,(23579/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[203, 17, 237, 238, 1, 234, 25],⟨areaIndex (2,7,8),true,(35891/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 226, 232, 36, 10, 8],⟨areaIndex (4,5,8),true,(20919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 0, 233, 88, 261, 29, 258],⟨areaIndex (0,1,8),true,(12449/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[9, 1, 234, 89, 7, 200],⟨areaIndex (3,4,8),false,(240897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 225, 228, 189, 23, 32, 25],⟨areaIndex (0,7,9),true,(54681/200000)⟩⟩, .regular ⟨.polynomial 1,[249, 17],⟨areaIndex (0,4,9),true,(713297/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 254, 244],⟨areaIndex (0,1,4),true,(31049/100000)⟩⟩, .regular ⟨.polynomial 49,[93, 238, 5],⟨areaIndex (2,4,5),true,(411513/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(411513/1000000)⟩, ⟨areaIndex (0,1,4),true,(31049/100000)⟩, ⟨areaIndex (0,4,9),true,(713297/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(54681/200000)⟩, ⟨areaIndex (3,4,8),false,(240897/500000)⟩, ⟨areaIndex (0,1,8),true,(12449/100000)⟩,
   ⟨areaIndex (4,5,8),true,(20919/200000)⟩, ⟨areaIndex (2,7,8),true,(35891/250000)⟩, ⟨areaIndex (2,3,7),false,(23579/62500)⟩,
   ⟨areaIndex (1,2,7),true,(5621/40000)⟩, ⟨areaIndex (0,3,7),false,(399443/1000000)⟩, ⟨areaIndex (4,8,9),false,(112267/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 50,[239, 7, 227],⟨areaIndex (2,5,7),true,(82391/250000)⟩⟩, .regular ⟨.polynomial 36,[176, 223, 268, 261, 2],⟨areaIndex (0,2,3),false,(306191/500000)⟩⟩,
   .regular ⟨.polynomial 55,[269, 21, 266, 264, 177],⟨areaIndex (0,2,5),true,(204707/1000000)⟩⟩, .regular ⟨.polynomial 5,[270, 5, 4, 26, 225],⟨areaIndex (0,1,9),true,(134243/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[260, 7, 6, 256, 165],⟨areaIndex (0,8,9),true,(193579/1000000)⟩⟩, .regular ⟨.polynomial 38,[272, 254, 6, 139, 180],⟨areaIndex (1,2,4),true,(121783/500000)⟩⟩,
   .regular ⟨.polynomial 6,[268, 241, 266, 249, 18],⟨areaIndex (0,3,9),true,(159121/1000000)⟩⟩, .regular ⟨.polynomial 8,[251, 238, 250, 241, 15],⟨areaIndex (3,5,9),true,(27821/200000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 241, 247, 23, 21],⟨areaIndex (4,5,8),true,(26153/250000)⟩⟩, .regular ⟨.polynomial 10,[266, 243, 263, 202, 19],⟨areaIndex (4,5,7),true,(27613/200000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 26, 12, 260, 220],⟨areaIndex (0,2,9),true,(18299/125000)⟩⟩, .regular ⟨.polynomial 52,[182, 3, 239, 259, 29, 245, 216],⟨areaIndex (1,7,9),true,(9657/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(9657/50000)⟩, ⟨areaIndex (0,2,9),true,(18299/125000)⟩, ⟨areaIndex (4,5,7),true,(27613/200000)⟩,
   ⟨areaIndex (4,5,8),true,(26153/250000)⟩, ⟨areaIndex (3,5,9),true,(27821/200000)⟩, ⟨areaIndex (0,3,9),true,(159121/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(121783/500000)⟩, ⟨areaIndex (0,8,9),true,(193579/1000000)⟩, ⟨areaIndex (0,1,9),true,(134243/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(204707/1000000)⟩, ⟨areaIndex (0,2,3),false,(306191/500000)⟩, ⟨areaIndex (2,5,7),true,(82391/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 13,[254, 4, 240, 256, 28, 246, 217],⟨areaIndex (2,7,9),true,(17189/100000)⟩⟩, .regular ⟨.polynomial 17,[248, 265, 15, 245, 6, 242, 233],⟨areaIndex (7,8,9),true,(22697/200000)⟩⟩,
   .regular ⟨.polynomial 53,[185, 2, 242],⟨areaIndex (1,4,9),true,(419839/1000000)⟩⟩, .regular ⟨.polynomial 21,[109, 254, 6],⟨areaIndex (2,4,5),true,(41153/100000)⟩⟩,
   .regular ⟨.polynomial 22,[258, 3, 244],⟨areaIndex (2,4,9),true,(35789/100000)⟩⟩, .regular ⟨.polynomial 23,[210, 251, 7],⟨areaIndex (3,4,5),true,(335733/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(64211/100000)⟩⟩, .regular ⟨.polynomial 47,[1],⟨areaIndex (2,3,5),false,(664267/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(58847/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[238, 249, 24, 278, 241, 14],⟨areaIndex (0,3,7),false,(399373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[239, 250, 25, 279, 289, 16, 272],⟨areaIndex (1,2,7),true,(17577/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[240, 251, 26, 280, 21, 2, 266],⟨areaIndex (2,3,7),false,(18859/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(18859/50000)⟩, ⟨areaIndex (1,2,7),true,(17577/125000)⟩, ⟨areaIndex (0,3,7),false,(399373/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(58847/100000)⟩, ⟨areaIndex (2,3,5),false,(664267/1000000)⟩, ⟨areaIndex (2,4,5),false,(64211/100000)⟩,
   ⟨areaIndex (3,4,5),true,(335733/1000000)⟩, ⟨areaIndex (2,4,9),true,(35789/100000)⟩, ⟨areaIndex (2,4,5),true,(41153/100000)⟩,
   ⟨areaIndex (1,4,9),true,(419839/1000000)⟩, ⟨areaIndex (7,8,9),true,(22697/200000)⟩, ⟨areaIndex (2,7,9),true,(17189/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[235, 15, 269, 270, 1, 266, 23],⟨areaIndex (2,7,8),true,(35911/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[5, 258, 264, 68, 9, 7],⟨areaIndex (4,5,8),true,(104619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 0, 265, 120, 293, 27, 290],⟨areaIndex (0,1,8),true,(249/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[8, 1, 266, 121, 6, 232],⟨areaIndex (3,4,8),false,(481709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 257, 260, 221, 21, 30, 23],⟨areaIndex (0,7,9),true,(136799/500000)⟩⟩, .regular ⟨.polynomial 1,[281, 15],⟨areaIndex (0,4,9),true,(142667/200000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 286, 276],⟨areaIndex (0,1,4),true,(621/2000)⟩⟩, .regular ⟨.polynomial 49,[125, 270, 5],⟨areaIndex (2,4,5),true,(411537/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[271, 7, 259],⟨areaIndex (2,5,7),true,(82411/250000)⟩⟩, .regular ⟨.polynomial 36,[208, 255, 300, 293, 2],⟨areaIndex (0,2,3),false,(306181/500000)⟩⟩,
   .regular ⟨.polynomial 5,[301, 4, 3, 23, 256],⟨areaIndex (0,1,9),true,(67161/500000)⟩⟩, .regular ⟨.polynomial 54,[291, 6, 5, 287, 196],⟨areaIndex (0,8,9),true,(24203/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(24203/125000)⟩, ⟨areaIndex (0,1,9),true,(67161/500000)⟩, ⟨areaIndex (0,2,3),false,(306181/500000)⟩,
   ⟨areaIndex (2,5,7),true,(82411/250000)⟩, ⟨areaIndex (2,4,5),true,(411537/1000000)⟩, ⟨areaIndex (0,1,4),true,(621/2000)⟩,
   ⟨areaIndex (0,4,9),true,(142667/200000)⟩, ⟨areaIndex (0,7,9),true,(136799/500000)⟩, ⟨areaIndex (3,4,8),false,(481709/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(249/2000)⟩, ⟨areaIndex (4,5,8),true,(104619/1000000)⟩, ⟨areaIndex (2,7,8),true,(35911/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[303, 285, 5, 170, 211],⟨areaIndex (1,2,4),true,(243569/1000000)⟩⟩, .regular ⟨.polynomial 6,[299, 272, 297, 280, 16],⟨areaIndex (0,3,9),true,(79579/500000)⟩⟩,
   .regular ⟨.polynomial 8,[282, 269, 281, 272, 14],⟨areaIndex (3,5,9),true,(2174/15625)⟩⟩, .regular ⟨.polynomial 51,[7, 272, 278, 21, 19],⟨areaIndex (4,5,8),true,(5231/50000)⟩⟩,
   .regular ⟨.polynomial 10,[297, 274, 294, 233, 18],⟨areaIndex (4,5,7),true,(138089/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 24, 11, 291, 251],⟨areaIndex (0,2,9),true,(146447/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[213, 3, 270, 290, 27, 276, 247],⟨areaIndex (1,7,9),true,(38633/200000)⟩⟩, .regular ⟨.polynomial 13,[285, 4, 271, 287, 26, 277, 248],⟨areaIndex (2,7,9),true,(171909/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[279, 296, 14, 276, 6, 273, 264],⟨areaIndex (7,8,9),true,(56747/500000)⟩⟩, .regular ⟨.polynomial 53,[216, 2, 273],⟨areaIndex (1,4,9),true,(52483/125000)⟩⟩,
   .regular ⟨.polynomial 21,[140, 285, 6],⟨areaIndex (2,4,5),true,(205769/500000)⟩⟩, .regular ⟨.polynomial 22,[289, 3, 275],⟨areaIndex (2,4,9),true,(357909/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(357909/1000000)⟩, ⟨areaIndex (2,4,5),true,(205769/500000)⟩, ⟨areaIndex (1,4,9),true,(52483/125000)⟩,
   ⟨areaIndex (7,8,9),true,(56747/500000)⟩, ⟨areaIndex (2,7,9),true,(171909/1000000)⟩, ⟨areaIndex (1,7,9),true,(38633/200000)⟩,
   ⟨areaIndex (0,2,9),true,(146447/1000000)⟩, ⟨areaIndex (4,5,7),true,(138089/1000000)⟩, ⟨areaIndex (4,5,8),true,(5231/50000)⟩,
   ⟨areaIndex (3,5,9),true,(2174/15625)⟩, ⟨areaIndex (0,3,9),true,(79579/500000)⟩, ⟨areaIndex (1,2,4),true,(243569/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[241, 282, 7],⟨areaIndex (3,4,5),true,(335757/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,5),false,(642091/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[1],⟨areaIndex (2,3,5),false,(664243/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(294231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[272, 229, 308, 82, 18, 274],⟨areaIndex (0,2,8),false,(250327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[270, 281, 24, 310, 273, 15],⟨areaIndex (0,3,7),false,(399361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[271, 282, 25, 311, 321, 17, 304],⟨areaIndex (1,2,7),true,(2813/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[272, 283, 26, 312, 21, 3, 298],⟨areaIndex (2,3,7),false,(75433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[267, 16, 301, 302, 1, 298, 23],⟨areaIndex (2,7,8),true,(28733/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 290, 296, 100, 10, 8],⟨areaIndex (4,5,8),true,(26157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 0, 297, 152, 325, 27, 322],⟨areaIndex (0,1,8),true,(62251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[9, 1, 298, 153, 7, 264],⟨areaIndex (3,4,8),false,(240851/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(240851/500000)⟩, ⟨areaIndex (0,1,8),true,(62251/500000)⟩, ⟨areaIndex (4,5,8),true,(26157/250000)⟩,
   ⟨areaIndex (2,7,8),true,(28733/200000)⟩, ⟨areaIndex (2,3,7),false,(75433/200000)⟩, ⟨areaIndex (1,2,7),true,(2813/20000)⟩,
   ⟨areaIndex (0,3,7),false,(399361/1000000)⟩, ⟨areaIndex (0,2,8),false,(250327/500000)⟩, ⟨areaIndex (2,3,4),false,(294231/500000)⟩,
   ⟨areaIndex (2,3,5),false,(664243/1000000)⟩, ⟨areaIndex (2,4,5),false,(642091/1000000)⟩, ⟨areaIndex (3,4,5),true,(335757/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 289, 292, 253, 22, 30, 24],⟨areaIndex (0,7,9),true,(273639/1000000)⟩⟩, .regular ⟨.polynomial 1,[313, 16],⟨areaIndex (0,4,9),true,(11146/15625)⟩⟩,
   .regular ⟨.polynomial 32,[3, 318, 308],⟨areaIndex (0,1,4),true,(155251/500000)⟩⟩, .regular ⟨.polynomial 49,[157, 302, 5],⟨areaIndex (2,4,5),true,(205773/500000)⟩⟩,
   .regular ⟨.polynomial 50,[303, 7, 291],⟨areaIndex (2,5,7),true,(65933/200000)⟩⟩, .regular ⟨.polynomial 36,[332, 325, 2, 327, 240],⟨areaIndex (0,2,4),true,(33039/62500)⟩⟩,
   .regular ⟨.polynomial 36,[241, 288, 333, 326, 3],⟨areaIndex (0,2,3),false,(306179/500000)⟩⟩, .regular ⟨.polynomial 5,[334, 5, 4, 25, 289],⟨areaIndex (0,1,9),true,(16793/125000)⟩⟩,
   .regular ⟨.polynomial 54,[324, 7, 6, 320, 229],⟨areaIndex (0,8,9),true,(96817/500000)⟩⟩, .regular ⟨.polynomial 6,[331, 304, 329, 312, 17],⟨areaIndex (0,3,9),true,(3979/25000)⟩⟩,
   .regular ⟨.polynomial 8,[314, 301, 313, 304, 14],⟨areaIndex (3,5,9),true,(139141/1000000)⟩⟩, .regular ⟨.polynomial 51,[7, 304, 310, 22, 20],⟨areaIndex (4,5,8),true,(104629/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(104629/1000000)⟩, ⟨areaIndex (3,5,9),true,(139141/1000000)⟩, ⟨areaIndex (0,3,9),true,(3979/25000)⟩,
   ⟨areaIndex (0,8,9),true,(96817/500000)⟩, ⟨areaIndex (0,1,9),true,(16793/125000)⟩, ⟨areaIndex (0,2,3),false,(306179/500000)⟩,
   ⟨areaIndex (0,2,4),true,(33039/62500)⟩, ⟨areaIndex (2,5,7),true,(65933/200000)⟩, ⟨areaIndex (2,4,5),true,(205773/500000)⟩,
   ⟨areaIndex (0,1,4),true,(155251/500000)⟩, ⟨areaIndex (0,4,9),true,(11146/15625)⟩, ⟨areaIndex (0,7,9),true,(273639/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 10,[329, 306, 326, 265, 18],⟨areaIndex (4,5,7),true,(69047/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 25, 11, 323, 283],⟨areaIndex (0,2,9),true,(146461/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[245, 3, 302, 322, 28, 308, 279],⟨areaIndex (1,7,9),true,(193171/1000000)⟩⟩, .regular ⟨.polynomial 13,[317, 4, 303, 319, 27, 309, 280],⟨areaIndex (2,7,9),true,(85957/500000)⟩⟩,
   .regular ⟨.polynomial 17,[311, 328, 14, 308, 6, 305, 296],⟨areaIndex (7,8,9),true,(22699/200000)⟩⟩, .regular ⟨.polynomial 56,[323, 322, 5],⟨areaIndex (1,4,5),true,(290629/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[249, 3, 306],⟨areaIndex (1,4,9),true,(41987/100000)⟩⟩, .regular ⟨.polynomial 21,[173, 318, 7],⟨areaIndex (2,4,5),true,(411547/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[322, 4, 308],⟨areaIndex (2,4,9),true,(178957/500000)⟩⟩, .regular ⟨.polynomial 23,[274, 315, 8],⟨areaIndex (3,4,5),true,(167881/500000)⟩⟩,
   .regular ⟨.polynomial 23,[287, 316, 9],⟨areaIndex (3,4,7),false,(292749/1000000)⟩⟩, .regular ⟨.polynomial 57,[312, 311, 6],⟨areaIndex (4,8,9),true,(59899/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(59899/200000)⟩, ⟨areaIndex (3,4,7),false,(292749/1000000)⟩, ⟨areaIndex (3,4,5),true,(167881/500000)⟩,
   ⟨areaIndex (2,4,9),true,(178957/500000)⟩, ⟨areaIndex (2,4,5),true,(411547/1000000)⟩, ⟨areaIndex (1,4,9),true,(41987/100000)⟩,
   ⟨areaIndex (1,4,5),true,(290629/1000000)⟩, ⟨areaIndex (7,8,9),true,(22699/200000)⟩, ⟨areaIndex (2,7,9),true,(85957/500000)⟩,
   ⟨areaIndex (1,7,9),true,(193171/1000000)⟩, ⟨areaIndex (0,2,9),true,(146461/1000000)⟩, ⟨areaIndex (4,5,7),true,(69047/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 27,[21],⟨areaIndex (1,3,4),false,(344749/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(321043/500000)⟩⟩,
   .regular ⟨.polynomial 58,[4],⟨areaIndex (3,5,9),false,(523533/1000000)⟩⟩, .regular ⟨.polynomial 47,[5],⟨areaIndex (2,3,5),false,(332119/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(588453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[250, 318, 341, 345, 356, 52, 34],⟨areaIndex (1,2,8),true,(8243/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[307, 318, 29, 347, 357, 53, 340],⟨areaIndex (1,2,7),true,(140657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[308, 319, 30, 348, 24, 2, 334],⟨areaIndex (2,3,7),false,(9429/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[309, 8, 23, 348, 309],⟨areaIndex (0,8,9),false,(236017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[304, 21, 338, 339, 2, 335, 28],⟨areaIndex (2,7,8),true,(143671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 287, 336, 156, 4, 217, 340],⟨areaIndex (1,7,8),true,(12313/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 328, 334, 138, 7],⟨areaIndex (2,3,8),false,(239119/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(239119/500000)⟩, ⟨areaIndex (1,7,8),true,(12313/100000)⟩, ⟨areaIndex (2,7,8),true,(143671/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(236017/500000)⟩, ⟨areaIndex (2,3,7),false,(9429/25000)⟩, ⟨areaIndex (1,2,7),true,(140657/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(8243/62500)⟩, ⟨areaIndex (2,3,4),false,(588453/1000000)⟩, ⟨areaIndex (2,3,5),false,(332119/500000)⟩,
   ⟨areaIndex (3,5,9),false,(523533/1000000)⟩, ⟨areaIndex (2,4,5),false,(321043/500000)⟩, ⟨areaIndex (1,3,4),false,(344749/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[8, 329, 335, 139, 302, 9],⟨areaIndex (3,8,9),false,(85613/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 330, 336, 140, 17, 15],⟨areaIndex (4,5,8),true,(10463/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 0, 337, 192, 365, 35, 362],⟨areaIndex (0,1,8),true,(124503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[13, 1, 338, 193, 10, 304],⟨areaIndex (3,4,8),false,(15053/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[305, 27, 334, 293, 362, 34, 97],⟨areaIndex (0,2,7),true,(145393/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[306, 28, 335, 294, 16, 23],⟨areaIndex (1,4,7),false,(92813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[307, 29, 336, 295, 14, 16],⟨areaIndex (2,5,7),false,(263793/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[3, 332, 335, 296, 369, 40, 4],⟨areaIndex (0,1,7),true,(88349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[4, 333, 336, 297, 34, 42, 35],⟨areaIndex (0,7,9),true,(54729/200000)⟩⟩, .regular ⟨.polynomial 1,[357, 28],⟨areaIndex (0,4,9),true,(142669/200000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 362, 352],⟨areaIndex (0,1,4),true,(310503/1000000)⟩⟩, .regular ⟨.polynomial 59,[353, 352, 9],⟨areaIndex (1,4,5),true,(29063/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(29063/100000)⟩, ⟨areaIndex (0,1,4),true,(310503/1000000)⟩, ⟨areaIndex (0,4,9),true,(142669/200000)⟩,
   ⟨areaIndex (0,7,9),true,(54729/200000)⟩, ⟨areaIndex (0,1,7),true,(88349/500000)⟩, ⟨areaIndex (2,5,7),false,(263793/500000)⟩,
   ⟨areaIndex (1,4,7),false,(92813/250000)⟩, ⟨areaIndex (0,2,7),true,(145393/500000)⟩, ⟨areaIndex (3,4,8),false,(15053/31250)⟩,
   ⟨areaIndex (0,1,8),true,(124503/1000000)⟩, ⟨areaIndex (4,5,8),true,(10463/100000)⟩, ⟨areaIndex (3,8,9),false,(85613/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 60,[353, 13, 335],⟨areaIndex (1,5,7),true,(30913/100000)⟩⟩, .regular ⟨.polynomial 49,[203, 348, 11],⟨areaIndex (2,4,5),true,(102887/250000)⟩⟩,
   .regular ⟨.polynomial 50,[349, 16, 337],⟨areaIndex (2,5,7),true,(329671/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 350, 338],⟨areaIndex (2,7,8),false,(170793/500000)⟩⟩,
   .regular ⟨.polynomial 36,[379, 372, 5, 374, 287],⟨areaIndex (0,2,4),true,(4229/8000)⟩⟩, .regular ⟨.polynomial 36,[288, 335, 380, 373, 6],⟨areaIndex (0,2,3),false,(153089/250000)⟩⟩,
   .regular ⟨.polynomial 61,[381, 144, 15, 376, 289],⟨areaIndex (0,2,8),true,(180411/1000000)⟩⟩, .regular ⟨.polynomial 5,[382, 9, 8, 41, 337],⟨areaIndex (0,1,9),true,(134349/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[291, 333, 9, 46, 376],⟨areaIndex (0,1,9),false,(15499/50000)⟩⟩, .regular ⟨.polynomial 54,[373, 12, 11, 369, 278],⟨areaIndex (0,8,9),true,(48409/250000)⟩⟩,
   .regular ⟨.polynomial 38,[385, 367, 11, 252, 293],⟨areaIndex (1,2,4),true,(24357/100000)⟩⟩, .regular ⟨.polynomial 6,[381, 354, 379, 362, 30],⟨areaIndex (0,3,9),true,(159163/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(159163/1000000)⟩, ⟨areaIndex (1,2,4),true,(24357/100000)⟩, ⟨areaIndex (0,8,9),true,(48409/250000)⟩,
   ⟨areaIndex (0,1,9),false,(15499/50000)⟩, ⟨areaIndex (0,1,9),true,(134349/1000000)⟩, ⟨areaIndex (0,2,8),true,(180411/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(153089/250000)⟩, ⟨areaIndex (0,2,4),true,(4229/8000)⟩, ⟨areaIndex (2,7,8),false,(170793/500000)⟩,
   ⟨areaIndex (2,5,7),true,(329671/1000000)⟩, ⟨areaIndex (2,4,5),true,(102887/250000)⟩, ⟨areaIndex (1,5,7),true,(30913/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 8,[364, 351, 363, 354, 28],⟨areaIndex (3,5,9),true,(139143/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 40, 15, 371, 331],⟨areaIndex (0,2,9),true,(29293/200000)⟩⟩,
   .regular ⟨.polynomial 52,[293, 1, 350, 370, 43, 356, 327],⟨areaIndex (1,7,9),true,(193173/1000000)⟩⟩, .regular ⟨.polynomial 13,[365, 2, 351, 367, 42, 357, 328],⟨areaIndex (2,7,9),true,(34383/200000)⟩⟩,
   .regular ⟨.polynomial 16,[359, 378, 18, 358, 4, 51, 344],⟨areaIndex (5,7,9),true,(9027/62500)⟩⟩, .regular ⟨.polynomial 63,[40, 336, 43],⟨areaIndex (1,3,5),false,(443253/500000)⟩⟩,
   .regular ⟨.polynomial 53,[297, 3, 354],⟨areaIndex (1,4,9),true,(13121/31250)⟩⟩, .regular ⟨.polynomial 22,[369, 3, 355],⟨areaIndex (2,4,9),true,(71583/200000)⟩⟩,
   .regular ⟨.polynomial 25,[55, 356, 3],⟨areaIndex (4,5,9),true,(187763/500000)⟩⟩, .regular ⟨.polynomial 27,[22],⟨areaIndex (1,3,4),false,(689497/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20],⟨areaIndex (2,4,9),false,(147113/250000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,5),false,(128417/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(128417/200000)⟩, ⟨areaIndex (2,4,9),false,(147113/250000)⟩, ⟨areaIndex (1,3,4),false,(689497/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(187763/500000)⟩, ⟨areaIndex (2,4,9),true,(71583/200000)⟩, ⟨areaIndex (1,4,9),true,(13121/31250)⟩,
   ⟨areaIndex (1,3,5),false,(443253/500000)⟩, ⟨areaIndex (5,7,9),true,(9027/62500)⟩, ⟨areaIndex (2,7,9),true,(34383/200000)⟩,
   ⟨areaIndex (1,7,9),true,(193173/1000000)⟩, ⟨areaIndex (0,2,9),true,(29293/200000)⟩, ⟨areaIndex (3,5,9),true,(139143/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 29,[3],⟨areaIndex (2,5,9),false,(312237/500000)⟩⟩, .regular ⟨.polynomial 64,[4],⟨areaIndex (3,4,9),false,(483769/1000000)⟩⟩,
   .support 65 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [14, 309] ⟨areaIndex (1,3,9),true,(55777/500000)⟩, .regular ⟨.polynomial 31,[25],⟨areaIndex (2,3,4),false,(147113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, true⟩,[356, 329, 393, 174, 22, 358],⟨areaIndex (0,2,7),false,(644619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[357, 314, 393, 167, 312, 7],⟨areaIndex (1,3,8),false,(9351/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, true⟩,[299, 367, 390, 394, 306, 36],⟨areaIndex (1,7,8),false,(305139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[300, 368, 391, 395, 17, 11, 15],⟨areaIndex (2,8,9),true,(96471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[357, 368, 35, 397, 360, 20],⟨areaIndex (0,3,7),false,(1248/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[358, 369, 36, 398, 408, 22, 391],⟨areaIndex (1,2,7),true,(140659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,3, true⟩,[359, 370, 37, 399, 317, 12, 7],⟨areaIndex (1,3,7),false,(389729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, true⟩,[360, 371, 38, 400, 26, 353],⟨areaIndex (1,7,9),false,(14951/31250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(14951/31250)⟩, ⟨areaIndex (1,3,7),false,(389729/1000000)⟩, ⟨areaIndex (1,2,7),true,(140659/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(1248/3125)⟩, ⟨areaIndex (2,8,9),true,(96471/500000)⟩, ⟨areaIndex (1,7,8),false,(305139/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(9351/20000)⟩, ⟨areaIndex (0,2,7),false,(644619/1000000)⟩, ⟨areaIndex (2,3,4),false,(147113/250000)⟩,
   ⟨areaIndex (1,3,9),true,(55777/500000)⟩, ⟨areaIndex (3,4,9),false,(483769/1000000)⟩, ⟨areaIndex (2,5,9),false,(312237/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[361, 372, 39, 401, 30, 8, 387],⟨areaIndex (2,3,7),false,(188579/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,5, false⟩,[362, 373, 40, 402, 164, 350, 24],⟨areaIndex (3,5,7),false,(107379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, true⟩,[363, 62, 28, 402, 29, 356],⟨areaIndex (1,8,9),false,(533951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[307, 374, 399, 400, 27, 26, 378],⟨areaIndex (3,8,9),true,(55089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[359, 50, 393, 394, 6, 390, 37],⟨areaIndex (2,7,8),true,(17959/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[17, 51, 388, 243, 61, 67],⟨areaIndex (3,5,8),false,(298099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[18, 52, 389, 244, 18],⟨areaIndex (4,5,8),false,(335167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[20, 379, 27, 393, 20],⟨areaIndex (2,7,9),false,(100613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[49, 379, 3, 391, 20, 394],⟨areaIndex (2,4,8),false,(15973/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[50, 380, 4, 392, 20, 1],⟨areaIndex (2,8,9),false,(475259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[359, 81, 388, 347, 24, 46],⟨areaIndex (1,4,7),false,(371251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[360, 82, 389, 348, 29, 366],⟨areaIndex (1,5,7),false,(25863/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(25863/40000)⟩, ⟨areaIndex (1,4,7),false,(371251/1000000)⟩, ⟨areaIndex (2,8,9),false,(475259/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(15973/40000)⟩, ⟨areaIndex (2,7,9),false,(100613/250000)⟩, ⟨areaIndex (4,5,8),false,(335167/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(298099/1000000)⟩, ⟨areaIndex (2,7,8),true,(17959/125000)⟩, ⟨areaIndex (3,8,9),true,(55089/500000)⟩,
   ⟨areaIndex (1,8,9),false,(533951/1000000)⟩, ⟨areaIndex (3,5,7),false,(107379/500000)⟩, ⟨areaIndex (2,3,7),false,(188579/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[56, 385, 388, 349, 36, 50, 38],⟨areaIndex (0,7,9),true,(17103/62500)⟩⟩, .regular ⟨.polynomial 3,[374, 414, 0],⟨areaIndex (4,7,9),false,(311881/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[397, 9, 385],⟨areaIndex (2,5,7),true,(41209/125000)⟩⟩, .regular ⟨.polynomial 5,[426, 53, 52, 37, 381],⟨areaIndex (0,1,9),true,(134351/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[43, 382, 427, 54, 53],⟨areaIndex (0,2,9),false,(617231/1000000)⟩⟩, .regular ⟨.polynomial 62,[336, 378, 1, 421, 54],⟨areaIndex (0,3,9),false,(275853/500000)⟩⟩,
   .regular ⟨.polynomial 62,[337, 379, 55, 42, 422],⟨areaIndex (0,1,9),false,(309979/1000000)⟩⟩, .regular ⟨.polynomial 66,[427, 43, 3, 182, 338],⟨areaIndex (0,5,9),true,(206633/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[428, 29, 4, 412, 339],⟨areaIndex (1,5,9),true,(119731/500000)⟩⟩, .regular ⟨.polynomial 68,[162, 37, 43, 55, 387],⟨areaIndex (2,5,9),true,(32091/200000)⟩⟩,
   .regular ⟨.polynomial 69,[52, 36, 432, 218, 426],⟨areaIndex (1,2,3),false,(250801/500000)⟩⟩, .regular ⟨.polynomial 70,[5, 37, 433, 402, 427],⟨areaIndex (1,3,9),false,(26007/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,9),false,(26007/50000)⟩, ⟨areaIndex (1,2,3),false,(250801/500000)⟩, ⟨areaIndex (2,5,9),true,(32091/200000)⟩,
   ⟨areaIndex (1,5,9),true,(119731/500000)⟩, ⟨areaIndex (0,5,9),true,(206633/1000000)⟩, ⟨areaIndex (0,1,9),false,(309979/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(275853/500000)⟩, ⟨areaIndex (0,2,9),false,(617231/1000000)⟩, ⟨areaIndex (0,1,9),true,(134351/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(41209/125000)⟩, ⟨areaIndex (4,7,9),false,(311881/1000000)⟩, ⟨areaIndex (0,7,9),true,(17103/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 8,[412, 399, 411, 402, 23],⟨areaIndex (3,5,9),true,(17393/125000)⟩⟩, .regular ⟨.polynomial 11,[9, 41, 63, 419, 379],⟨areaIndex (0,2,9),true,(73233/500000)⟩⟩,
   .regular ⟨.polynomial 71,[392, 32, 432, 416, 222, 71, 430],⟨areaIndex (1,2,8),false,(455103/1000000)⟩⟩, .regular ⟨.polynomial 14,[346, 18, 438, 348, 305, 427, 433],⟨areaIndex (1,4,8),false,(54841/200000)⟩⟩,
   .regular ⟨.polynomial 63,[42, 383, 90],⟨areaIndex (1,3,5),false,(177301/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,9, false⟩,[393, 366, 430, 211, 11, 39],⟨areaIndex (3,7,9),false,(170191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[335, 403, 426, 430, 441, 55, 32],⟨areaIndex (1,2,8),true,(13189/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[336, 404, 427, 431, 15, 48, 52],⟨areaIndex (1,8,9),true,(201907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, false⟩,[393, 404, 19, 433, 63, 45],⟨areaIndex (2,4,7),false,(282023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, true⟩,[394, 405, 20, 434, 13, 381],⟨areaIndex (5,7,9),false,(380743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[389, 80, 423, 424, 36, 420, 19],⟨areaIndex (2,7,8),true,(143673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[43, 372, 421, 241, 12, 393],⟨areaIndex (1,2,7),false,(207/400)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(207/400)⟩, ⟨areaIndex (2,7,8),true,(143673/1000000)⟩, ⟨areaIndex (5,7,9),false,(380743/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(282023/1000000)⟩, ⟨areaIndex (1,8,9),true,(201907/1000000)⟩, ⟨areaIndex (1,2,8),true,(13189/100000)⟩,
   ⟨areaIndex (3,7,9),false,(170191/500000)⟩, ⟨areaIndex (1,3,5),false,(177301/200000)⟩, ⟨areaIndex (1,4,8),false,(54841/200000)⟩,
   ⟨areaIndex (1,2,8),false,(455103/1000000)⟩, ⟨areaIndex (0,2,9),true,(73233/500000)⟩, ⟨areaIndex (3,5,9),true,(17393/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,8, true⟩,[44, 373, 422, 242, 419, 30, 29],⟨areaIndex (5,7,8),false,(253151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[93, 414, 420, 224, 4, 374, 359],⟨areaIndex (4,7,8),false,(259671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[79, 409, 3, 421, 79],⟨areaIndex (2,5,8),false,(290913/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(290913/1000000)⟩, ⟨areaIndex (4,7,8),false,(259671/1000000)⟩, ⟨areaIndex (5,7,8),false,(253151/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(89613857691/500000000000)⟩, ⟨areaIndex (0,1,3),true,(104425081323/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(310503/1000000)⟩, ⟨areaIndex (0,1,4),false,(53277/100000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(45161474421/100000000000)⟩, ⟨areaIndex (0,1,7),true,(88349/500000)⟩,
   ⟨areaIndex (0,1,7),false,(76463/200000)⟩, ⟨areaIndex (0,1,8),true,(124503/1000000)⟩, ⟨areaIndex (0,1,8),false,(155187/500000)⟩,
   ⟨areaIndex (0,1,9),true,(134351/1000000)⟩, ⟨areaIndex (0,1,9),false,(309979/1000000)⟩, ⟨areaIndex (0,2,3),true,(156548364663/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(153089/250000)⟩, ⟨areaIndex (0,2,4),true,(4229/8000)⟩, ⟨areaIndex (0,2,4),false,(416144373399/500000000000)⟩,
   ⟨areaIndex (0,2,5),true,(204707/1000000)⟩, ⟨areaIndex (0,2,5),false,(744796861701/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(145393/500000)⟩,
   ⟨areaIndex (0,2,7),false,(644619/1000000)⟩, ⟨areaIndex (0,2,8),true,(180411/1000000)⟩, ⟨areaIndex (0,2,8),false,(250327/500000)⟩,
   ⟨areaIndex (0,2,9),true,(73233/500000)⟩, ⟨areaIndex (0,2,9),false,(617231/1000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(395574918677/500000000000)⟩, ⟨areaIndex (0,3,5),true,(45057/125000)⟩, ⟨areaIndex (0,3,5),false,(847673/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(19523/100000)⟩, ⟨areaIndex (0,3,7),false,(1248/3125)⟩, ⟨areaIndex (0,3,8),true,(21807/125000)⟩,
   ⟨areaIndex (0,3,8),false,(203741/500000)⟩, ⟨areaIndex (0,3,9),true,(159163/1000000)⟩, ⟨areaIndex (0,3,9),false,(275853/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(45161474421/100000000000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),false,(237017/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(144017/500000)⟩,
   ⟨areaIndex (0,4,9),true,(142669/200000)⟩, ⟨areaIndex (0,4,9),false,(432264310273/500000000000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),false,(151997/250000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(37278115521/100000000000)⟩,
   ⟨areaIndex (0,5,9),true,(206633/1000000)⟩, ⟨areaIndex (0,5,9),false,(847673/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(1913/10000)⟩, ⟨areaIndex (0,7,9),true,(17103/62500)⟩, ⟨areaIndex (0,7,9),false,(492529/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(48409/250000)⟩, ⟨areaIndex (0,8,9),false,(236017/500000)⟩, ⟨areaIndex (1,2,3),true,(1564/15625)⟩,
   ⟨areaIndex (1,2,3),false,(250801/500000)⟩, ⟨areaIndex (1,2,4),true,(24357/100000)⟩, ⟨areaIndex (1,2,4),false,(659891/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(21589/125000)⟩, ⟨areaIndex (1,2,5),false,(647801136989/1000000000000)⟩, ⟨areaIndex (1,2,7),true,(140659/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(207/400)⟩, ⟨areaIndex (1,2,8),true,(13189/100000)⟩, ⟨areaIndex (1,2,8),false,(455103/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(234874343739/500000000000)⟩, ⟨areaIndex (1,3,4),true,(46723/100000)⟩,
   ⟨areaIndex (1,3,4),false,(689497/1000000)⟩, ⟨areaIndex (1,3,5),true,(58523135523/125000000000)⟩, ⟨areaIndex (1,3,5),false,(177301/200000)⟩,
   ⟨areaIndex (1,3,7),true,(11031/62500)⟩, ⟨areaIndex (1,3,7),false,(389729/1000000)⟩, ⟨areaIndex (1,3,8),true,(119941/500000)⟩,
   ⟨areaIndex (1,3,8),false,(9351/20000)⟩, ⟨areaIndex (1,3,9),true,(55777/500000)⟩, ⟨areaIndex (1,3,9),false,(26007/50000)⟩,
   ⟨areaIndex (1,4,5),true,(29063/100000)⟩, ⟨areaIndex (1,4,5),false,(53277/100000)⟩, ⟨areaIndex (1,4,7),true,(133699/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(371251/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(54841/200000)⟩,
   ⟨areaIndex (1,4,9),true,(13121/31250)⟩, ⟨areaIndex (1,4,9),false,(390627/500000)⟩, ⟨areaIndex (1,5,7),true,(30913/100000)⟩,
   ⟨areaIndex (1,5,7),false,(25863/40000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(41317/125000)⟩,
   ⟨areaIndex (1,5,9),true,(119731/500000)⟩, ⟨areaIndex (1,5,9),false,(461328367767/500000000000)⟩, ⟨areaIndex (1,7,8),true,(12313/100000)⟩,
   ⟨areaIndex (1,7,8),false,(305139/1000000)⟩, ⟨areaIndex (1,7,9),true,(193173/1000000)⟩, ⟨areaIndex (1,7,9),false,(14951/31250)⟩,
   ⟨areaIndex (1,8,9),true,(201907/1000000)⟩, ⟨areaIndex (1,8,9),false,(533951/1000000)⟩, ⟨areaIndex (2,3,4),true,(35483/100000)⟩,
   ⟨areaIndex (2,3,4),false,(147113/250000)⟩, ⟨areaIndex (2,3,5),true,(58911754863/125000000000)⟩, ⟨areaIndex (2,3,5),false,(332119/500000)⟩,
   ⟨areaIndex (2,3,7),true,(78581/500000)⟩, ⟨areaIndex (2,3,7),false,(188579/500000)⟩, ⟨areaIndex (2,3,8),true,(45813/200000)⟩,
   ⟨areaIndex (2,3,8),false,(239119/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(36519627333/100000000000)⟩,
   ⟨areaIndex (2,4,5),true,(102887/250000)⟩, ⟨areaIndex (2,4,5),false,(128417/200000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(282023/1000000)⟩, ⟨areaIndex (2,4,8),true,(106959/500000)⟩, ⟨areaIndex (2,4,8),false,(15973/40000)⟩,
   ⟨areaIndex (2,4,9),true,(71583/200000)⟩, ⟨areaIndex (2,4,9),false,(147113/250000)⟩, ⟨areaIndex (2,5,7),true,(41209/125000)⟩,
   ⟨areaIndex (2,5,7),false,(263793/500000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(290913/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(32091/200000)⟩, ⟨areaIndex (2,5,9),false,(312237/500000)⟩, ⟨areaIndex (2,7,8),true,(143673/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(170793/500000)⟩, ⟨areaIndex (2,7,9),true,(34383/200000)⟩, ⟨areaIndex (2,7,9),false,(100613/250000)⟩,
   ⟨areaIndex (2,8,9),true,(96471/500000)⟩, ⟨areaIndex (2,8,9),false,(475259/1000000)⟩, ⟨areaIndex (3,4,5),true,(167881/500000)⟩,
   ⟨areaIndex (3,4,5),false,(523843/1000000)⟩, ⟨areaIndex (3,4,7),true,(26167/250000)⟩, ⟨areaIndex (3,4,7),false,(292749/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(72667/250000)⟩, ⟨areaIndex (3,4,8),false,(15053/31250)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(483769/1000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(107379/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(298099/1000000)⟩, ⟨areaIndex (3,5,9),true,(17393/125000)⟩,
   ⟨areaIndex (3,5,9),false,(523533/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(1913/10000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(170191/500000)⟩, ⟨areaIndex (3,8,9),true,(55089/500000)⟩,
   ⟨areaIndex (3,8,9),false,(85613/200000)⟩, ⟨areaIndex (4,5,7),true,(69047/500000)⟩, ⟨areaIndex (4,5,7),false,(13047/40000)⟩,
   ⟨areaIndex (4,5,8),true,(10463/100000)⟩, ⟨areaIndex (4,5,8),false,(335167/1000000)⟩, ⟨areaIndex (4,5,9),true,(187763/500000)⟩,
   ⟨areaIndex (4,5,9),false,(2210404303/3125000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(259671/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(311881/1000000)⟩, ⟨areaIndex (4,8,9),true,(59899/200000)⟩,
   ⟨areaIndex (4,8,9),false,(112267/200000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(253151/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(9027/62500)⟩, ⟨areaIndex (5,7,9),false,(380743/1000000)⟩, ⟨areaIndex (7,8,9),true,(22699/200000)⟩,
   ⟨areaIndex (7,8,9),false,(264679/1000000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmppStage0
